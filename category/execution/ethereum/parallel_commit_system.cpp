// Copyright (C) 2025 Category Labs, Inc.
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License for more details.
//
// You should have received a copy of the GNU General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.

#include <category/execution/ethereum/parallel_commit_system.hpp>
#include <category/execution/ethereum/static_footprint_analyzer.hpp>

#include <category/core/assert.h>
#include <category/core/likely.h>
#include <category/core/log.hpp>
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/fmt/address_fmt.hpp>
#include <category/execution/ethereum/core/fmt/bytes_fmt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/account_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>

#include <ankerl/unordered_dense.h>

#include <algorithm>
#include <cerrno>
#include <cstring>
#include <fcntl.h>
#include <format>
#include <stdexcept>
#include <sys/mman.h>
#include <sys/stat.h>
#include <system_error>
#include <unistd.h>
#include <utility>

MONAD_NAMESPACE_BEGIN

namespace
{
    // 8-byte aligned binary layout for zero-copy std::span<uint64_t const>
    constexpr char FOOTPRINT_FILE_MAGIC[8] = {
        'M', 'F', 'P', '_', 'R', 'W', '0', '4'};

    constexpr uint64_t FP_FLAG_TOUCHES_FEE = 1ULL << 0;
    constexpr uint64_t FP_FLAG_INFINITE = 1ULL << 1;

    struct FileHeader
    {
        char magic[8];
        uint64_t start_block;
        uint64_t num_blocks;
        uint64_t reserved;
    };
    static_assert(sizeof(FileHeader) == 32);

    struct DiskBlockHeader
    {
        uint64_t block_number;
        uint64_t txn_count;
    };
    static_assert(sizeof(DiskBlockHeader) == 16);

    struct DiskTxHeader
    {
        uint64_t flags;
        uint32_t n_reads;
        uint32_t n_writes;
    };
    static_assert(sizeof(DiskTxHeader) == 16);

    struct IdentityHash
    {
        using is_avalanching = void;
        [[nodiscard]] constexpr uint64_t operator()(uint64_t const k) const noexcept
        {
            return fp_mix64(k);
        }
    };

    struct KeyAccessTrack
    {
        int32_t last_writer{-1};
        int32_t readers_head{-1};
        int32_t last_reader{-1};
        uint32_t epoch{0};
    };

    struct ReaderNode
    {
        uint32_t tx;
        int32_t next;
    };

    struct DagScratch
    {
        ankerl::unordered_dense::map<uint64_t, KeyAccessTrack, IdentityHash>
            key_map{};
        std::vector<ReaderNode> reader_nodes{};
        std::vector<uint32_t> visited_stamp{};
        std::vector<uint32_t> deps_buf{};
        std::vector<uint32_t> out_degree{};
        std::vector<uint32_t> cursor{};
        std::vector<std::pair<uint32_t, uint32_t>> edges_buf{};

        std::vector<uint32_t> exec_visited_stamp{};
        std::vector<uint32_t> exec_deps_buf{};
        std::vector<uint32_t> exec_out_degree{};
        std::vector<std::pair<uint32_t, uint32_t>> exec_edges_buf{};
        std::vector<uint32_t> crit_len{};
    };

    void write_all(int const fd, void const *const buf, size_t count)
    {
        auto const *ptr = static_cast<uint8_t const *>(buf);
        while (count > 0) {
            ssize_t const n = ::write(fd, ptr, count);
            if (n < 0) {
                if (errno == EINTR) {
                    continue;
                }
                throw std::system_error(errno, std::generic_category());
            }
            ptr += static_cast<size_t>(n);
            count -= static_cast<size_t>(n);
        }
    }

    template <typename T>
    void append_pod(std::vector<uint8_t> &buf, T const &val)
    {
        size_t const old_size = buf.size();
        buf.resize(old_size + sizeof(T));
        std::memcpy(buf.data() + old_size, &val, sizeof(T));
    }

    void append_u64_vec(std::vector<uint8_t> &buf, std::vector<uint64_t> const &v)
    {
        if (v.empty()) {
            return;
        }
        size_t const off = buf.size();
        size_t const bytes = v.size() * sizeof(uint64_t);
        buf.resize(off + bytes);
        std::memcpy(buf.data() + off, v.data(), bytes);
    }

    template <typename T>
    T read_pod(uint8_t const *const base, size_t const limit, size_t &offset)
    {
        MONAD_ASSERT_THROW(
            offset + sizeof(T) <= limit, "truncated ideal footprint file");
        T val{};
        std::memcpy(&val, base + offset, sizeof(T));
        offset += sizeof(T);
        return val;
    }

    inline void bloom_add(
        std::array<uint64_t, 4> &b, uint64_t const ck) noexcept
    {
        uint64_t const h1 = ck & 255ULL;
        uint64_t const h2 = (ck >> 17) & 255ULL;
        b[h1 >> 6] |= (1ULL << (h1 & 63ULL));
        b[h2 >> 6] |= (1ULL << (h2 & 63ULL));
    }

    [[nodiscard]] bool sorted_intersects(
        std::vector<uint64_t> const &a,
        std::vector<uint64_t> const &b) noexcept
    {
        size_t ia = 0;
        size_t ib = 0;
        size_t const na = a.size();
        size_t const nb = b.size();
        while (ia < na && ib < nb) {
            uint64_t const va = a[ia];
            uint64_t const vb = b[ib];
            if (va == vb) {
                return true;
            }
            if (va < vb) {
                ++ia;
            }
            else {
                ++ib;
            }
        }
        return false;
    }
} // namespace

FeeSinkDeferralInfo evaluate_fee_sink_before_reward(
    State const &state, Address const &fee_sink,
    bool const had_fee_sink_before_fee,
    bool const fee_sink_initially_dead) noexcept
{
    if (!had_fee_sink_before_fee) {
        return {.can_defer = true, .modified_before_fee = false};
    }
    if (fee_sink_initially_dead) {
        return {.can_defer = false, .modified_before_fee = true};
    }

    auto const &original = state.original();
    auto const orig_it = original.find(fee_sink);
    if (orig_it == original.end()) {
        return {.can_defer = true, .modified_before_fee = false};
    }

    auto const &orig_state = orig_it->second;
    auto const &orig_acct = orig_state.account();
    if (is_dead(orig_acct) || orig_state.is_destructed() ||
        orig_state.exact_balance_read() || orig_state.min_balance() != 0 ||
        !orig_state.storage_.empty()) {
        return {.can_defer = false, .modified_before_fee = true};
    }

    auto const &current = state.current();
    auto const curr_it = current.find(fee_sink);
    if (curr_it == current.end()) {
        return {.can_defer = true, .modified_before_fee = false};
    }

    auto const &curr_state = curr_it->second.recent();
    auto const &curr_acct = curr_state.account();
    if (is_dead(curr_acct) || curr_state.is_destructed() ||
        !curr_state.storage_.empty()) {
        return {.can_defer = false, .modified_before_fee = true};
    }

    if (curr_acct->code_hash != orig_acct->code_hash ||
        curr_acct->incarnation != orig_acct->incarnation ||
        curr_acct->nonce != orig_acct->nonce ||
        curr_acct->balance < orig_acct->balance) {
        return {.can_defer = false, .modified_before_fee = true};
    }

    return {
        .can_defer = true,
        .modified_before_fee = (curr_acct->balance != orig_acct->balance)};
}

TxFootprint extract_tx_footprint(
    State const &state, [[maybe_unused]] Address const &sender,
    Address const &fee_recipient, FeeSinkDeferralInfo const fee_info,
    bool const had_fee_recipient_before_fee, bool const merged)
{
    TxFootprint fp{};
    fp.infinite = false;
    fp.touches_fee_recipient = !fee_info.can_defer;

    auto const &original = state.original();
    auto const &current = state.current();
    bool const relaxed = state.relaxed_validation();

    fp.reads.reserve(original.size() * 2u);
    if (merged) {
        fp.writes.reserve(current.size() * 2u);
    }

    for (auto const &[addr, orig_state] : original) {
        if (addr == fee_recipient) {
            if (!had_fee_recipient_before_fee) {
                continue;
            }
            if (fee_info.can_defer) {
                fp.reads.push_back(hash_account_key(addr));
                if (merged && fee_info.modified_before_fee) {
                    fp.writes.push_back(hash_acct_bal_relaxed_key(addr));
                }
                continue;
            }
            fp.touches_fee_recipient = true;
        }

        auto const curr_it = merged ? current.find(addr) : current.end();
        bool const has_curr = merged && curr_it != current.end();

        auto const &orig_acct = orig_state.account();
        bool const acct_modified =
            has_curr &&
            (curr_it->second.recent().account() != orig_acct ||
             curr_it->second.recent().is_destructed() !=
                 orig_state.is_destructed());

        bool const can_split_meta_bal = [&] {
            if (!relaxed || is_dead(orig_acct) || orig_state.is_destructed()) {
                return false;
            }
            if (!has_curr) {
                return true;
            }
            auto const &curr_state = curr_it->second.recent();
            auto const &curr_acct = curr_state.account();
            if (is_dead(curr_acct) || curr_state.is_destructed()) {
                return false;
            }
            return curr_acct->code_hash == orig_acct->code_hash &&
                   curr_acct->incarnation == orig_acct->incarnation &&
                   curr_acct->nonce == orig_acct->nonce;
        }();

        uint64_t const meta_k = hash_account_key(addr);
        if (can_split_meta_bal) {
            fp.reads.push_back(meta_k);
            bool const bal_modified =
                has_curr &&
                curr_it->second.recent().account()->balance !=
                    orig_acct->balance;
            bool const exact_bal = orig_state.exact_balance_read();
            uint64_t const bal_k = exact_bal ? hash_acct_bal_exact_key(addr)
                                             : hash_acct_bal_relaxed_key(addr);
            if (bal_modified) {
                fp.writes.push_back(bal_k);
            }
            else if (exact_bal || orig_state.min_balance() != 0) {
                fp.reads.push_back(bal_k);
            }
        }
        else {
            uint64_t const bal_k = hash_acct_bal_exact_key(addr);
            if (acct_modified) {
                fp.writes.push_back(meta_k);
                fp.writes.push_back(bal_k);
            }
            else {
                fp.reads.push_back(meta_k);
                fp.reads.push_back(bal_k);
            }
        }

        for (auto const &[slot, orig_val] : orig_state.storage_) {
            bool slot_modified = false;
            if (has_curr) {
                auto const &curr_state = curr_it->second.recent();
                auto const &curr_acct = curr_state.account();
                if (!curr_acct.has_value() || !orig_acct.has_value() ||
                    curr_acct->incarnation != orig_acct->incarnation) {
                    slot_modified = (orig_val != bytes32_t{});
                    if (!slot_modified) {
                        if (auto const *const cv =
                                curr_state.storage_.find(slot);
                            cv != nullptr && *cv != bytes32_t{}) {
                            slot_modified = true;
                        }
                    }
                }
                else if (
                    auto const *const cv = curr_state.storage_.find(slot);
                    cv != nullptr && *cv != orig_val) {
                    slot_modified = true;
                }
            }

            uint64_t const sk = hash_slot_key(addr, slot);
            if (slot_modified) {
                fp.writes.push_back(sk);
            }
            else {
                fp.reads.push_back(sk);
            }
        }

        if (has_curr) {
            auto const &curr_state = curr_it->second.recent();
            for (auto const &[slot, curr_val] : curr_state.storage_) {
                if (orig_state.storage_.find(slot) == nullptr &&
                    curr_val != bytes32_t{}) {
                    fp.writes.push_back(hash_slot_key(addr, slot));
                }
            }
        }
    }

    return fp;
}

ParallelCommitSystem::ParallelCommitSystem(
    uint32_t const txn_count, DeferDagInitTag,
    bool const fee_recipient_immortal_eoa)
    : txn_count_{txn_count}
    , enable_exec_gate_{false}
    , fee_recipient_immortal_eoa_{fee_recipient_immortal_eoa}
    , pending_deps_{std::make_unique<std::atomic<uint32_t>[]>(txn_count)}
    , commit_waiters_{std::make_unique<FiberWaitSlot[]>(txn_count)}
    , dependents_offset_{std::make_unique_for_overwrite<uint32_t[]>(
          static_cast<size_t>(txn_count) + 1u)}
    , must_sync_fee_recipient_{
          std::make_unique_for_overwrite<uint8_t[]>(txn_count)}
    , is_infinite_tx_{std::make_unique_for_overwrite<uint8_t[]>(txn_count)}
    , dag_ready_state_{1u}
{
    MONAD_ASSERT(txn_count < WAIT_BIT);
}

void ParallelCommitSystem::wait_for_dag_ready() noexcept
{
    if (MONAD_LIKELY(is_dag_ready())) {
        return;
    }
    std::unique_lock<boost::fibers::mutex> lk{dag_ready_waiter_.mtx};
    uint32_t const prev =
        dag_ready_state_.fetch_or(WAIT_BIT, std::memory_order_acq_rel);
    if ((prev & COUNT_MASK) != 0u) {
        dag_ready_waiter_.cv.wait(lk, [this] { return is_dag_ready(); });
    }
}

void ParallelCommitSystem::finish_deferred_init(
    std::span<TxFootprintView const> const footprints,
    Address const &fee_recipient,
    bool const fee_recipient_initially_dead,
    bool const fee_recipient_immortal_eoa,
    std::span<PrestateGuard const> const prestate_guards,
    bool const enable_dynamic_promotion,
    std::span<TxFootprintView const> const live_verify_views,
    StaticFootprintStats *const live_verify_stats,
    std::span<Address const> const extra_fee_recipients)
{
    MONAD_ASSERT(!is_dag_ready());
    fee_recipient_immortal_eoa_ = fee_recipient_immortal_eoa;
    prestate_guards_.assign(prestate_guards.begin(), prestate_guards.end());
    live_verify_views_ = live_verify_views;
    live_verify_stats_ = live_verify_stats;
    init_from_views(
        footprints,
        fee_recipient,
        /*strict_account_exec_gate=*/false,
        fee_recipient_initially_dead,
        fee_recipient_immortal_eoa,
        enable_dynamic_promotion,
        extra_fee_recipients);

    uint32_t const prev =
        dag_ready_state_.fetch_sub(1u, std::memory_order_acq_rel);
    if (MONAD_UNLIKELY(prev == (WAIT_BIT | 1u))) {
        {
            std::lock_guard<boost::fibers::mutex> const lk{
                dag_ready_waiter_.mtx};
        }
        dag_ready_waiter_.cv.notify_all();
    }
}

void ParallelCommitSystem::abort_deferred_init() noexcept
{
    if (is_dag_ready()) {
        return;
    }
    for (uint32_t i = 0; i < txn_count_; ++i) {
        pending_deps_[i].store(0u, std::memory_order_relaxed);
        dependents_offset_[i] = 0u;
        must_sync_fee_recipient_[i] = 1u;
        is_infinite_tx_[i] = 1u;
    }
    dependents_offset_[txn_count_] = 0u;
    serial_cursor_.store(0u, std::memory_order_release);
    serial_fallback_.store(true, std::memory_order_release);

    uint32_t const prev =
        dag_ready_state_.fetch_sub(1u, std::memory_order_acq_rel);
    if ((prev & WAIT_BIT) != 0u) {
        {
            std::lock_guard<boost::fibers::mutex> const lk{
                dag_ready_waiter_.mtx};
        }
        dag_ready_waiter_.cv.notify_all();
    }
}

ParallelCommitSystem::ParallelCommitSystem(
    uint32_t const txn_count,
    std::span<TxFootprintView const> const footprints,
    Address const &fee_recipient, bool const enable_exec_gate,
    bool const strict_account_exec_gate,
    bool const fee_recipient_initially_dead,
    bool const fee_recipient_immortal_eoa,
    std::span<PrestateGuard const> const prestate_guards,
    bool const enable_dynamic_promotion,
    std::span<Address const> const extra_fee_recipients)
    : txn_count_{txn_count}
    , enable_exec_gate_{enable_exec_gate}
    , fee_recipient_immortal_eoa_{fee_recipient_immortal_eoa}
    , pending_deps_{std::make_unique<std::atomic<uint32_t>[]>(txn_count)}
    , commit_waiters_{std::make_unique<FiberWaitSlot[]>(txn_count)}
    , dependents_offset_{std::make_unique_for_overwrite<uint32_t[]>(
          static_cast<size_t>(txn_count) + 1u)}
    , must_sync_fee_recipient_{
          std::make_unique_for_overwrite<uint8_t[]>(txn_count)}
    , is_infinite_tx_{std::make_unique_for_overwrite<uint8_t[]>(txn_count)}
    , prestate_guards_{prestate_guards.begin(), prestate_guards.end()}
{
    init_from_views(
        footprints,
        fee_recipient,
        strict_account_exec_gate,
        fee_recipient_initially_dead,
        fee_recipient_immortal_eoa,
        enable_dynamic_promotion,
        extra_fee_recipients);
}

ParallelCommitSystem::ParallelCommitSystem(
    uint32_t const txn_count, std::span<TxFootprint const> const footprints,
    Address const &fee_recipient, bool const enable_exec_gate,
    bool const strict_account_exec_gate,
    bool const fee_recipient_initially_dead,
    bool const fee_recipient_immortal_eoa,
    std::span<PrestateGuard const> const prestate_guards,
    bool const enable_dynamic_promotion,
    std::span<Address const> const extra_fee_recipients)
    : txn_count_{txn_count}
    , enable_exec_gate_{enable_exec_gate}
    , fee_recipient_immortal_eoa_{fee_recipient_immortal_eoa}
    , pending_deps_{std::make_unique<std::atomic<uint32_t>[]>(txn_count)}
    , commit_waiters_{std::make_unique<FiberWaitSlot[]>(txn_count)}
    , dependents_offset_{std::make_unique_for_overwrite<uint32_t[]>(
          static_cast<size_t>(txn_count) + 1u)}
    , must_sync_fee_recipient_{
          std::make_unique_for_overwrite<uint8_t[]>(txn_count)}
    , is_infinite_tx_{std::make_unique_for_overwrite<uint8_t[]>(txn_count)}
    , prestate_guards_{prestate_guards.begin(), prestate_guards.end()}
{
    MONAD_ASSERT(footprints.size() == txn_count);
    std::vector<TxFootprintView> views(txn_count);
    for (uint32_t i = 0; i < txn_count; ++i) {
        views[i] = TxFootprintView{
            .infinite = footprints[i].infinite,
            .touches_fee_recipient = footprints[i].touches_fee_recipient,
            .reads = footprints[i].reads,
            .writes = footprints[i].writes};
    }
    init_from_views(
        views,
        fee_recipient,
        strict_account_exec_gate,
        fee_recipient_initially_dead,
        fee_recipient_immortal_eoa,
        enable_dynamic_promotion,
        extra_fee_recipients);
}

void ParallelCommitSystem::init_from_views(
    std::span<TxFootprintView const> const footprints,
    Address const &fee_recipient, bool const strict_account_exec_gate,
    bool const fee_recipient_initially_dead,
    bool const fee_recipient_immortal_eoa,
    bool const enable_dynamic_promotion,
    std::span<Address const> const extra_fee_recipients)
{
    uint32_t const txn_count = txn_count_;
    MONAD_ASSERT(footprints.size() == txn_count);
    MONAD_ASSERT(txn_count < WAIT_BIT);

    if (txn_count > 0) {
        std::memset(must_sync_fee_recipient_.get(), 0, txn_count);
        std::memset(is_infinite_tx_.get(), 0, txn_count);
    }

    std::vector<uint64_t> all_fee_keys{};
    auto const push_fee_keys = [&](Address const &r) {
        uint64_t const mk = canonical_commit_key(hash_account_key(r));
        uint64_t const bk =
            canonical_commit_key(hash_acct_bal_exact_key(r));
        if (std::find(all_fee_keys.begin(), all_fee_keys.end(), mk) ==
            all_fee_keys.end()) {
            all_fee_keys.push_back(mk);
            all_fee_keys.push_back(bk);
        }
    };
    push_fee_keys(fee_recipient);
    for (Address const &r : extra_fee_recipients) {
        push_fee_keys(r);
    }

    bool has_any_inf = false;
    if (enable_dynamic_promotion && !enable_exec_gate_ &&
        !fee_recipient_initially_dead) {
        for (uint32_t i = 0; i < txn_count; ++i) {
            if (footprints[i].infinite) {
                has_any_inf = true;
                break;
            }
        }
    }

    if (has_any_inf) {
        dynamic_mode_ = true;
        exec_immediately_unblocked_ = txn_count;
        immediately_unblocked_ = txn_count > 0 ? 1u : 0u;
        dyn_cvs_ =
            std::make_unique<boost::fibers::condition_variable[]>(txn_count);
        dyn_state_ = std::make_unique_for_overwrite<DynTxState[]>(txn_count);
        dyn_waiting_ = std::make_unique<uint8_t[]>(txn_count);
        dyn_promoted_ = std::make_unique<uint8_t[]>(txn_count);
        dyn_demoted_ = std::make_unique<uint8_t[]>(txn_count);
        guard_tripped_.assign(prestate_guards_.size(), 0u);
        guard_by_addr_.clear();
        if (!prestate_guards_.empty()) {
            guard_by_addr_.reserve(prestate_guards_.size());
            for (uint32_t gi = 0; gi < prestate_guards_.size(); ++gi) {
                guard_by_addr_[prestate_guards_[gi].addr].push_back(gi);
            }
        }
        dyn_fps_.resize(txn_count);
        dyn_committed_prefix_.store(0u, std::memory_order_relaxed);

        uint32_t sync_cnt = 0;
        for (uint32_t i = 0; i < txn_count; ++i) {
            auto const &fp = footprints[i];
            is_infinite_tx_[i] = fp.infinite ? 1u : 0u;
            if (fp.infinite) {
                dyn_state_[i] = DynTxState::UnresolvedInf;
                continue;
            }
            dyn_state_[i] = DynTxState::StaticFinite;
            auto &cfp = dyn_fps_[i];
            cfp.writes_sorted.reserve(
                fp.writes.size() +
                (fp.touches_fee_recipient ? all_fee_keys.size() : 0u));
            for (uint64_t const raw_k : fp.writes) {
                uint64_t const ck = canonical_commit_key(raw_k);
                cfp.writes_sorted.push_back(ck);
                bloom_add(cfp.w_bloom, ck);
            }
            if (fp.touches_fee_recipient) {
                must_sync_fee_recipient_[i] = 1u;
                ++sync_cnt;
                for (uint64_t const fk : all_fee_keys) {
                    cfp.writes_sorted.push_back(fk);
                    bloom_add(cfp.w_bloom, fk);
                }
            }
            std::sort(cfp.writes_sorted.begin(), cfp.writes_sorted.end());
            cfp.writes_sorted.erase(
                std::unique(
                    cfp.writes_sorted.begin(), cfp.writes_sorted.end()),
                cfp.writes_sorted.end());

            cfp.reads_sorted.reserve(fp.reads.size());
            for (uint64_t const raw_k : fp.reads) {
                uint64_t const ck = canonical_commit_key(raw_k);
                cfp.reads_sorted.push_back(ck);
                bloom_add(cfp.r_bloom, ck);
            }
            std::sort(cfp.reads_sorted.begin(), cfp.reads_sorted.end());
            cfp.reads_sorted.erase(
                std::unique(cfp.reads_sorted.begin(), cfp.reads_sorted.end()),
                cfp.reads_sorted.end());
        }
        fee_sync_txs_.store(sync_cnt, std::memory_order_relaxed);
        dependents_offset_[0] = 0u;
        return;
    }

    if (enable_exec_gate_) {
        pending_exec_deps_ =
            std::make_unique<std::atomic<uint32_t>[]>(txn_count);
        exec_waiters_ = std::make_unique<FiberWaitSlot[]>(txn_count);
        exec_dependents_offset_ =
            std::make_unique_for_overwrite<uint32_t[]>(
                static_cast<size_t>(txn_count) + 1u);
        submit_priorities_ =
            std::make_unique_for_overwrite<uint64_t[]>(txn_count);
    }

    if (!prestate_guards_.empty()) {
        dyn_demoted_ = std::make_unique<uint8_t[]>(txn_count);
        guard_tripped_.assign(prestate_guards_.size(), 0u);
        guard_by_addr_.clear();
        guard_by_addr_.reserve(prestate_guards_.size());
        for (uint32_t gi = 0; gi < prestate_guards_.size(); ++gi) {
            guard_by_addr_[prestate_guards_[gi].addr].push_back(gi);
        }
    }

    thread_local DagScratch sc{};
    sc.key_map.clear();
    if (sc.key_map.bucket_count() < static_cast<size_t>(txn_count) * 8u) {
        sc.key_map.reserve(static_cast<size_t>(txn_count) * 8u);
    }
    sc.reader_nodes.clear();
    sc.visited_stamp.assign(txn_count, 0u);
    sc.out_degree.assign(txn_count, 0u);
    sc.edges_buf.clear();

    if (enable_exec_gate_) {
        sc.exec_visited_stamp.assign(txn_count, 0u);
        sc.exec_out_degree.assign(txn_count, 0u);
        sc.exec_edges_buf.clear();
    }

    auto const is_any_fee_key = [&](uint64_t const ck) noexcept -> bool {
        for (uint64_t const fk : all_fee_keys) {
            if (ck == fk) {
                return true;
            }
        }
        return false;
    };

    uint32_t key_epoch = 1u;

    auto const push_reader = [&](KeyAccessTrack &entry, uint32_t const tx) {
        if (entry.epoch != key_epoch) {
            entry = KeyAccessTrack{
                .last_writer = -1,
                .readers_head = -1,
                .last_reader = -1,
                .epoch = key_epoch};
        }
        auto const tx_i32 = static_cast<int32_t>(tx);
        if (entry.last_writer != tx_i32 && entry.last_reader != tx_i32) {
            auto const node_idx = static_cast<int32_t>(sc.reader_nodes.size());
            sc.reader_nodes.push_back(
                ReaderNode{.tx = tx, .next = entry.readers_head});
            entry.readers_head = node_idx;
            entry.last_reader = tx_i32;
        }
    };

    auto const set_writer = [&](KeyAccessTrack &entry, uint32_t const tx) {
        entry.last_writer = static_cast<int32_t>(tx);
        entry.readers_head = -1;
        entry.last_reader = -1;
        entry.epoch = key_epoch;
    };

    int32_t last_inf = -1;
    int32_t last_prefix_barrier = -1;
    bool fee_maybe_dead = fee_recipient_initially_dead;

    for (uint32_t i = 0; i < txn_count; ++i) {
        auto const &fp = footprints[i];
        is_infinite_tx_[i] = fp.infinite ? 1u : 0u;
        uint32_t const stamp = i + 1u;
        sc.deps_buf.clear();
        if (enable_exec_gate_) {
            sc.exec_deps_buf.clear();
        }

        auto const add_dep = [&](uint32_t const dep) {
            MONAD_DEBUG_ASSERT(dep < i);
            if (sc.visited_stamp[dep] != stamp) {
                sc.visited_stamp[dep] = stamp;
                sc.deps_buf.push_back(dep);
            }
        };

        auto const add_exec_dep = [&](uint32_t const dep) {
            MONAD_DEBUG_ASSERT(dep < i);
            if (sc.exec_visited_stamp[dep] != stamp) {
                sc.exec_visited_stamp[dep] = stamp;
                sc.exec_deps_buf.push_back(dep);
            }
        };

        bool touches_fee = fp.touches_fee_recipient;
        if (!touches_fee && !fp.infinite && fee_maybe_dead) {
            for (uint64_t const raw_k : fp.reads) {
                uint64_t const ck = canonical_commit_key(raw_k);
                if (is_any_fee_key(ck)) {
                    touches_fee = true;
                    break;
                }
            }
            if (!touches_fee) {
                for (uint64_t const raw_k : fp.writes) {
                    uint64_t const ck = canonical_commit_key(raw_k);
                    if (is_any_fee_key(ck)) {
                        touches_fee = true;
                        break;
                    }
                }
            }
        }

        bool const sync_fee = fp.infinite || touches_fee;
        if (sync_fee) {
            if (!fee_recipient_immortal_eoa) {
                fee_maybe_dead = true;
            }
            must_sync_fee_recipient_[i] = 1u;
            fee_sync_txs_.fetch_add(1u, std::memory_order_relaxed);

            uint32_t const start =
                last_prefix_barrier >= 0
                    ? static_cast<uint32_t>(last_prefix_barrier)
                    : 0u;
            for (uint32_t j = start; j < i; ++j) {
                add_dep(j);
                if (enable_exec_gate_) {
                    add_exec_dep(j);
                }
            }
            last_prefix_barrier = static_cast<int32_t>(i);

            if (fp.infinite) {
                last_inf = static_cast<int32_t>(i);
                ++key_epoch;
                sc.reader_nodes.clear();
            }
            else {
                for (uint64_t const raw_k : fp.reads) {
                    push_reader(sc.key_map[canonical_commit_key(raw_k)], i);
                }
                for (uint64_t const raw_k : fp.writes) {
                    set_writer(sc.key_map[canonical_commit_key(raw_k)], i);
                }
                for (uint64_t const fk : all_fee_keys) {
                    set_writer(sc.key_map[fk], i);
                }
            }
        }
        else {
            if (last_inf >= 0) {
                add_dep(static_cast<uint32_t>(last_inf));
                if (enable_exec_gate_) {
                    add_exec_dep(static_cast<uint32_t>(last_inf));
                }
            }

            for (uint64_t const raw_k : fp.reads) {
                uint64_t const ck = canonical_commit_key(raw_k);
                if (auto const it = sc.key_map.find(ck);
                    it != sc.key_map.end() && it->second.epoch == key_epoch &&
                    it->second.last_writer >= 0) {
                    auto const lw = static_cast<uint32_t>(it->second.last_writer);
                    add_dep(lw);
                    if (enable_exec_gate_ &&
                        (strict_account_exec_gate || is_hard_retry_key(raw_k))) {
                        add_exec_dep(lw);
                    }
                }
            }

            for (uint64_t const raw_k : fp.writes) {
                uint64_t const ck = canonical_commit_key(raw_k);
                if (auto const it = sc.key_map.find(ck);
                    it != sc.key_map.end() && it->second.epoch == key_epoch) {
                    for (int32_t cur = it->second.readers_head; cur >= 0;
                         cur = sc.reader_nodes[static_cast<size_t>(cur)].next) {
                        add_dep(sc.reader_nodes[static_cast<size_t>(cur)].tx);
                    }
                    if (it->second.last_writer >= 0) {
                        auto const lw =
                            static_cast<uint32_t>(it->second.last_writer);
                        add_dep(lw);
                        if (enable_exec_gate_ &&
                            (strict_account_exec_gate ||
                             is_hard_retry_key(raw_k))) {
                            add_exec_dep(lw);
                        }
                    }
                }
            }

            for (uint64_t const raw_k : fp.reads) {
                push_reader(sc.key_map[canonical_commit_key(raw_k)], i);
            }
            for (uint64_t const raw_k : fp.writes) {
                set_writer(sc.key_map[canonical_commit_key(raw_k)], i);
            }
        }

        auto const num_deps = static_cast<uint32_t>(sc.deps_buf.size());
        pending_deps_[i].store(num_deps, std::memory_order_relaxed);
        total_edges_ += num_deps;

        if (num_deps == 0u) {
            ++immediately_unblocked_;
        }
        else {
            for (uint32_t const d : sc.deps_buf) {
                ++sc.out_degree[d];
                sc.edges_buf.emplace_back(d, i);
            }
        }

        if (enable_exec_gate_) {
            auto const num_exec_deps =
                static_cast<uint32_t>(sc.exec_deps_buf.size());
            pending_exec_deps_[i].store(
                num_exec_deps, std::memory_order_relaxed);
            total_exec_edges_ += num_exec_deps;
            if (num_exec_deps == 0u) {
                ++exec_immediately_unblocked_;
            }
            else {
                for (uint32_t const d : sc.exec_deps_buf) {
                    ++sc.exec_out_degree[d];
                    sc.exec_edges_buf.emplace_back(d, i);
                }
            }
        }
        else {
            ++exec_immediately_unblocked_;
        }
    }

    dependents_offset_[0] = 0u;
    for (uint32_t i = 0; i < txn_count; ++i) {
        dependents_offset_[i + 1u] = dependents_offset_[i] + sc.out_degree[i];
    }
    if (!sc.edges_buf.empty()) {
        dependents_data_ =
            std::make_unique_for_overwrite<uint32_t[]>(sc.edges_buf.size());
        sc.cursor.assign(
            dependents_offset_.get(), dependents_offset_.get() + txn_count);
        for (auto const [src, dst] : sc.edges_buf) {
            dependents_data_[sc.cursor[src]++] = dst;
        }
    }

    if (enable_exec_gate_) {
        exec_dependents_offset_[0] = 0u;
        for (uint32_t i = 0; i < txn_count; ++i) {
            exec_dependents_offset_[i + 1u] =
                exec_dependents_offset_[i] + sc.exec_out_degree[i];
        }
        if (!sc.exec_edges_buf.empty()) {
            exec_dependents_data_ =
                std::make_unique_for_overwrite<uint32_t[]>(
                    sc.exec_edges_buf.size());
            sc.cursor.assign(
                exec_dependents_offset_.get(),
                exec_dependents_offset_.get() + txn_count);
            for (auto const [src, dst] : sc.exec_edges_buf) {
                exec_dependents_data_[sc.cursor[src]++] = dst;
            }
        }

        sc.crit_len.assign(txn_count, 1u);
        uint32_t max_crit = 1u;
        for (uint32_t idx = txn_count; idx > 0u; --idx) {
            uint32_t const u = idx - 1u;
            uint32_t best = 0u;
            uint32_t const beg = dependents_offset_[u];
            uint32_t const end = dependents_offset_[u + 1u];
            for (uint32_t e = beg; e < end; ++e) {
                best = std::max(best, sc.crit_len[dependents_data_[e]]);
            }
            sc.crit_len[u] = 1u + best;
            max_crit = std::max(max_crit, sc.crit_len[u]);
        }
        for (uint32_t i = 0; i < txn_count; ++i) {
            submit_priorities_[i] =
                (static_cast<uint64_t>(max_crit - sc.crit_len[i]) << 20) |
                static_cast<uint64_t>(i);
        }
    }
}

void ParallelCommitSystem::activate_serial_fallback(
    uint32_t const next_tx) noexcept
{
    if (dynamic_mode_) {
        std::lock_guard<boost::fibers::mutex> const lk{dyn_mtx_};
        serial_fallback_.store(true, std::memory_order_release);
        wake_eligible_locked();
        return;
    }
    uint32_t wake_idx = UINT32_MAX;
    {
        std::lock_guard<boost::fibers::mutex> const lk{serial_waiter_.mtx};
        if (!serial_fallback_.load(std::memory_order_relaxed)) {
            serial_cursor_.store(next_tx, std::memory_order_release);
            serial_fallback_.store(true, std::memory_order_release);
            wake_idx = next_tx;
        }
    }
    if (wake_idx < txn_count_) {
        auto &slot = commit_waiters_[wake_idx];
        {
            std::lock_guard<boost::fibers::mutex> const lk{slot.mtx};
        }
        slot.cv.notify_one();
    }
    if (has_any_demoted_.load(std::memory_order_acquire)) {
        std::lock_guard<boost::fibers::mutex> const lk{demote_mtx_};
        for (BarrierWaitNode *const w : barrier_waiters_) {
            w->woken = true;
            w->cv.notify_one();
        }
        barrier_waiters_.clear();
    }
}

bool ParallelCommitSystem::can_lock_or_commit_locked(
    uint32_t const i) const noexcept
{
    uint32_t const pfx = dyn_committed_prefix_.load(std::memory_order_relaxed);
    if (i <= pfx) {
        return true;
    }
    if (serial_fallback_.load(std::memory_order_relaxed) ||
        std::atomic_ref<uint8_t const>(must_sync_fee_recipient_[i])
                .load(std::memory_order_relaxed) != 0u) {
        return false;
    }
    auto const &my_fp = dyn_fps_[i];
    for (uint32_t j = pfx; j < i; ++j) {
        DynTxState const jst = dyn_state_[j];
        if (jst == DynTxState::Committed) {
            continue;
        }
        if (jst != DynTxState::StaticFinite &&
            jst != DynTxState::CommittingStatic &&
            jst != DynTxState::CommittingPromoted) {
            return false;
        }
        if (!fee_recipient_immortal_eoa_ &&
            std::atomic_ref<uint8_t const>(must_sync_fee_recipient_[j])
                    .load(std::memory_order_relaxed) != 0u) {
            return false;
        }
        auto const &jfp = dyn_fps_[j];
        uint64_t const hit =
            ((jfp.w_bloom[0] & my_fp.r_bloom[0]) |
             (jfp.w_bloom[0] & my_fp.w_bloom[0]) |
             (jfp.r_bloom[0] & my_fp.w_bloom[0])) |
            ((jfp.w_bloom[1] & my_fp.r_bloom[1]) |
             (jfp.w_bloom[1] & my_fp.w_bloom[1]) |
             (jfp.r_bloom[1] & my_fp.w_bloom[1])) |
            ((jfp.w_bloom[2] & my_fp.r_bloom[2]) |
             (jfp.w_bloom[2] & my_fp.w_bloom[2]) |
             (jfp.r_bloom[2] & my_fp.w_bloom[2])) |
            ((jfp.w_bloom[3] & my_fp.r_bloom[3]) |
             (jfp.w_bloom[3] & my_fp.w_bloom[3]) |
             (jfp.r_bloom[3] & my_fp.w_bloom[3]));
        if (hit != 0ULL &&
            (sorted_intersects(jfp.writes_sorted, my_fp.reads_sorted) ||
             sorted_intersects(jfp.writes_sorted, my_fp.writes_sorted) ||
             sorted_intersects(jfp.reads_sorted, my_fp.writes_sorted))) {
            return false;
        }
    }
    return true;
}

void ParallelCommitSystem::wake_eligible_locked() noexcept
{
    uint32_t pfx = dyn_committed_prefix_.load(std::memory_order_relaxed);
    while (pfx < txn_count_ && dyn_state_[pfx] == DynTxState::Committed) {
        ++pfx;
    }
    dyn_committed_prefix_.store(pfx, std::memory_order_release);
    if (pfx >= txn_count_) {
        return;
    }
    if (serial_fallback_.load(std::memory_order_relaxed)) {
        if (dyn_waiting_[pfx] != 0u) {
            dyn_cvs_[pfx].notify_one();
        }
        return;
    }

    for (uint32_t k = pfx; k < txn_count_; ++k) {
        DynTxState const st = dyn_state_[k];
        if (st == DynTxState::Committed || st == DynTxState::CommittingStatic ||
            st == DynTxState::CommittingPromoted) {
            continue;
        }
        if (st == DynTxState::StaticFinite) {
            if (dyn_waiting_[k] != 0u && can_lock_or_commit_locked(k)) {
                dyn_cvs_[k].notify_one();
            }
            continue;
        }
        if (st == DynTxState::SpecReady) {
            if (dyn_waiting_[k] != 0u && can_lock_or_commit_locked(k)) {
                dyn_cvs_[k].notify_one();
            }
            break;
        }
        // UnresolvedInf, CheckingMerge, or MustRetryFrontier:
        if (st == DynTxState::MustRetryFrontier && k == pfx &&
            dyn_waiting_[k] != 0u) {
            dyn_cvs_[pfx].notify_one();
        }
        break;
    }
}

void ParallelCommitSystem::demote_guard_locked(
    uint32_t const guard_idx, uint32_t const committed_tx) noexcept
{
    if (guard_idx >= guard_tripped_.size() || guard_tripped_[guard_idx] != 0u) {
        return;
    }
    guard_tripped_[guard_idx] = 1u;
    auto const &g = prestate_guards_[guard_idx];
    if (g.dependent_txs.empty()) {
        // Legacy manual PrestateGuard without dependent_txs list: conservative
        // full serial fallback.
        serial_fallback_.store(true, std::memory_order_release);
        return;
    }
    for (uint32_t const k : g.dependent_txs) {
        if (k > committed_tx && k < txn_count_ &&
            dyn_state_[k] == DynTxState::StaticFinite) {
            dyn_state_[k] = DynTxState::MustRetryFrontier;
            std::atomic_ref<uint8_t>(must_sync_fee_recipient_[k])
                .store(1u, std::memory_order_release);
            std::atomic_ref<uint8_t>(dyn_demoted_[k])
                .store(1u, std::memory_order_release);
            demoted_txs_.fetch_add(1u, std::memory_order_relaxed);
        }
    }
}

void ParallelCommitSystem::demote_violated_guards_dynamic(
    uint32_t const committed_tx, BlockState const &block_state) noexcept
{
    if (!dynamic_mode_ || prestate_guards_.empty() ||
        serial_fallback_.load(std::memory_order_acquire)) {
        return;
    }
    std::vector<uint32_t> tripped{};
    for (uint32_t gi = 0; gi < prestate_guards_.size(); ++gi) {
        if (std::atomic_ref<uint8_t const>(guard_tripped_[gi])
                .load(std::memory_order_relaxed) != 0u) {
            continue;
        }
        auto const &g = prestate_guards_[gi];
        if (g.max_tx_idx <= committed_tx) {
            continue;
        }
        if (!block_state.check_prestate_guards(
                committed_tx, std::span<PrestateGuard const>{&g, 1u})) {
            tripped.push_back(gi);
        }
    }
    if (tripped.empty()) {
        return;
    }
    std::lock_guard<boost::fibers::mutex> const lk{dyn_mtx_};
    for (uint32_t const gi : tripped) {
        demote_guard_locked(gi, committed_tx);
    }
}

void ParallelCommitSystem::check_and_demote_guards_after_merge(
    uint32_t const committed_tx, State const &state,
    BlockState const &block_state) noexcept
{
    if (guard_by_addr_.empty() ||
        serial_fallback_.load(std::memory_order_acquire)) {
        return;
    }
    if (!((is_infinite_tx(committed_tx) && !was_promoted(committed_tx)) ||
          was_demoted(committed_tx))) {
        return;
    }

    std::vector<uint32_t> tripped{};
    auto const check_addr = [&](Address const &addr) {
        auto const git = guard_by_addr_.find(addr);
        if (git == guard_by_addr_.end()) {
            return;
        }
        for (uint32_t const gi : git->second) {
            if (std::atomic_ref<uint8_t const>(guard_tripped_[gi])
                    .load(std::memory_order_relaxed) != 0u) {
                continue;
            }
            auto const &g = prestate_guards_[gi];
            if (g.max_tx_idx <= committed_tx) {
                continue;
            }
            if (!block_state.check_prestate_guards(
                    committed_tx, std::span<PrestateGuard const>{&g, 1u})) {
                tripped.push_back(gi);
            }
        }
    };

    for (auto const &[addr, _] : state.current()) {
        check_addr(addr);
    }
    if (must_sync_fee_recipient(committed_tx)) {
        if (block_state.has_multi_fee_recipients()) {
            for (Address const &r : block_state.multi_fee_recipients()) {
                check_addr(r);
            }
        }
        else if (block_state.parallel_fee_enabled()) {
            check_addr(block_state.fee_recipient());
        }
    }

    if (tripped.empty()) {
        return;
    }
    if (tripped.size() > 1u) {
        std::sort(tripped.begin(), tripped.end());
        tripped.erase(std::unique(tripped.begin(), tripped.end()), tripped.end());
    }

    if (dynamic_mode_) {
        std::lock_guard<boost::fibers::mutex> const lk{dyn_mtx_};
        for (uint32_t const gi : tripped) {
            demote_guard_locked(gi, committed_tx);
        }
        return;
    }

    for (uint32_t const gi : tripped) {
        if (prestate_guards_[gi].dependent_txs.empty()) {
            activate_serial_fallback(committed_tx + 1u);
            return;
        }
    }

    std::lock_guard<boost::fibers::mutex> const lk{demote_mtx_};
    if (serial_fallback_.load(std::memory_order_relaxed)) {
        return;
    }
    if (!has_any_demoted_.load(std::memory_order_relaxed)) {
        static_committed_.assign(txn_count_, 0u);
        static_committed_prefix_ = committed_tx;
        has_any_demoted_.store(true, std::memory_order_release);
    }
    bool added_any = false;
    for (uint32_t const gi : tripped) {
        if (guard_tripped_[gi] != 0u) {
            continue;
        }
        guard_tripped_[gi] = 1u;
        for (uint32_t const k : prestate_guards_[gi].dependent_txs) {
            if (k > committed_tx && k < txn_count_ &&
                is_infinite_tx_[k] == 0u && dyn_demoted_[k] == 0u) {
                std::atomic_ref<uint8_t>(dyn_demoted_[k])
                    .store(1u, std::memory_order_release);
                std::atomic_ref<uint8_t>(must_sync_fee_recipient_[k])
                    .store(1u, std::memory_order_release);
                demoted_barriers_.push_back(k);
                demoted_txs_.fetch_add(1u, std::memory_order_relaxed);
                added_any = true;
            }
        }
    }
    if (added_any) {
        std::sort(demoted_barriers_.begin(), demoted_barriers_.end());
        next_demoted_barrier_.store(
            demoted_barriers_.front(), std::memory_order_release);
    }
}

void ParallelCommitSystem::wait_for_demoted_barrier(uint32_t const i) noexcept
{
    std::unique_lock<boost::fibers::mutex> lk{demote_mtx_};
    for (;;) {
        if (serial_fallback_.load(std::memory_order_relaxed)) {
            return;
        }
        uint32_t const nb =
            next_demoted_barrier_.load(std::memory_order_relaxed);
        if (i < nb || (i == nb && static_committed_prefix_ == i)) {
            return;
        }
        BarrierWaitNode node{.tx = i};
        barrier_waiters_.push_back(&node);
        node.cv.wait(lk, [&] { return node.woken; });
    }
}

bool ParallelCommitSystem::resolve_and_wait_infinite(
    uint32_t const i, BlockState const &block_state, State &state,
    Address const &sender, Address const &fee_sink, bool const exec_succeeded)
{
    bool can_try_promote =
        exec_succeeded && !serial_fallback_.load(std::memory_order_acquire);
    CompactFootprint spec_cfp{};
    std::vector<uint32_t> tripped_guards{};

    if (can_try_promote) {
        bool const had_fee_sink = state.original().contains(fee_sink);
        FeeSinkDeferralInfo const fee_info = evaluate_fee_sink_before_reward(
            state, fee_sink, had_fee_sink, /*fee_sink_initially_dead=*/false);
        if (!fee_info.can_defer) {
            can_try_promote = false;
        }
        if (can_try_promote && block_state.has_multi_fee_recipients()) {
            for (Address const &r : block_state.multi_fee_recipients()) {
                if (r != fee_sink && state.original().contains(r)) {
                    auto const r_info = evaluate_fee_sink_before_reward(
                        state, r, true, block_state.fee_recipient_initially_dead());
                    if (!r_info.can_defer) {
                        can_try_promote = false;
                        break;
                    }
                }
            }
        }
        if (can_try_promote) {
            auto const &orig = state.original();
            for (auto const &[addr, stack] : state.current()) {
                auto const &cs = stack.recent();
                if (cs.is_destructed()) {
                    can_try_promote = false;
                    break;
                }
                if (addr == fee_sink && is_dead(cs.account())) {
                    can_try_promote = false;
                    break;
                }
                if (block_state.has_multi_fee_recipients() &&
                    is_dead(cs.account())) {
                    for (Address const &r :
                         block_state.multi_fee_recipients()) {
                        if (addr == r) {
                            can_try_promote = false;
                            break;
                        }
                    }
                    if (!can_try_promote) {
                        break;
                    }
                }
                if (auto const oit = orig.find(addr);
                    oit != orig.end() && oit->second.account().has_value() &&
                    is_dead(oit->second.account())) {
                    can_try_promote = false;
                    break;
                }
            }
        }
        if (can_try_promote && !guard_by_addr_.empty()) {
            auto const &curr = state.current();
            for (auto const &[addr, stack] : curr) {
                auto const git = guard_by_addr_.find(addr);
                if (git == guard_by_addr_.end()) {
                    continue;
                }
                auto const &recent = stack.recent();
                auto const &acct = recent.account();
                for (uint32_t const gi : git->second) {
                    if (std::atomic_ref<uint8_t const>(guard_tripped_[gi])
                            .load(std::memory_order_relaxed) != 0u) {
                        continue;
                    }
                    auto const &g = prestate_guards_[gi];
                    if (g.max_tx_idx <= i) {
                        continue;
                    }
                    bool violated = false;
                    switch (g.kind) {
                    case PrestateGuardKind::AccountDead:
                        violated = !is_dead(acct);
                        break;
                    case PrestateGuardKind::AccountSameCodeAndIncarnation:
                        violated =
                            is_dead(acct) ||
                            acct->incarnation != g.expected_incarnation ||
                            acct->code_hash != g.expected_hash_or_val;
                        break;
                    case PrestateGuardKind::SlotUnchanged: {
                        if (!acct.has_value() ||
                            acct->incarnation != g.expected_incarnation) {
                            violated = true;
                        }
                        else if (
                            auto const *const sv = recent.storage_.find(g.slot);
                            sv != nullptr && *sv != g.expected_hash_or_val) {
                            violated = true;
                        }
                        break;
                    }
                    }
                    if (violated) {
                        if (g.dependent_txs.empty()) {
                            can_try_promote = false;
                            break;
                        }
                        tripped_guards.push_back(gi);
                    }
                }
                if (!can_try_promote) {
                    break;
                }
            }
        }
        if (can_try_promote) {
            TxFootprint fp = extract_tx_footprint(
                state,
                sender,
                fee_sink,
                fee_info,
                had_fee_sink,
                /*merged=*/true);
            auto const &orig = state.original();
            auto const &curr = state.current();
            for (auto const &[addr, orig_state] : orig) {
                bool any_slot = !orig_state.storage_.empty();
                bool any_slot_write = false;
                auto const cit = curr.find(addr);
                if (cit != curr.end()) {
                    auto const &cs = cit->second.recent();
                    auto const &orig_acct = orig_state.account();
                    auto const &curr_acct = cs.account();
                    for (auto const &[slot, orig_val] : orig_state.storage_) {
                        if (!curr_acct.has_value() || !orig_acct.has_value() ||
                            curr_acct->incarnation != orig_acct->incarnation) {
                            if (orig_val != bytes32_t{}) {
                                any_slot_write = true;
                                break;
                            }
                            if (auto const *const cv = cs.storage_.find(slot);
                                cv != nullptr && *cv != bytes32_t{}) {
                                any_slot_write = true;
                                break;
                            }
                        }
                        else if (
                            auto const *const cv = cs.storage_.find(slot);
                            cv != nullptr && *cv != orig_val) {
                            any_slot_write = true;
                            break;
                        }
                    }
                    if (!any_slot_write) {
                        for (auto const &[slot, curr_val] : cs.storage_) {
                            if (orig_state.storage_.find(slot) == nullptr &&
                                curr_val != bytes32_t{}) {
                                any_slot = true;
                                any_slot_write = true;
                                break;
                            }
                        }
                    }
                }
                if (any_slot || any_slot_write) {
                    fp.reads.push_back(hash_storage_wildcard_write_key(addr));
                }
                if (any_slot_write) {
                    fp.reads.push_back(hash_storage_wildcard_read_key(addr));
                }
            }

            spec_cfp.writes_sorted.reserve(fp.writes.size());
            for (uint64_t const raw_k : fp.writes) {
                uint64_t const ck = canonical_commit_key(raw_k);
                spec_cfp.writes_sorted.push_back(ck);
                bloom_add(spec_cfp.w_bloom, ck);
            }
            std::sort(
                spec_cfp.writes_sorted.begin(), spec_cfp.writes_sorted.end());
            spec_cfp.writes_sorted.erase(
                std::unique(
                    spec_cfp.writes_sorted.begin(),
                    spec_cfp.writes_sorted.end()),
                spec_cfp.writes_sorted.end());

            spec_cfp.reads_sorted.reserve(fp.reads.size());
            for (uint64_t const raw_k : fp.reads) {
                uint64_t const ck = canonical_commit_key(raw_k);
                spec_cfp.reads_sorted.push_back(ck);
                bloom_add(spec_cfp.r_bloom, ck);
            }
            std::sort(
                spec_cfp.reads_sorted.begin(), spec_cfp.reads_sorted.end());
            spec_cfp.reads_sorted.erase(
                std::unique(
                    spec_cfp.reads_sorted.begin(), spec_cfp.reads_sorted.end()),
                spec_cfp.reads_sorted.end());
        }
    }

    std::unique_lock<boost::fibers::mutex> lk{dyn_mtx_};
    if (!can_try_promote || serial_fallback_.load(std::memory_order_relaxed)) {
        dyn_state_[i] = DynTxState::MustRetryFrontier;
        std::atomic_ref<uint8_t>(must_sync_fee_recipient_[i])
            .store(1u, std::memory_order_release);
        fee_sync_txs_.fetch_add(1u, std::memory_order_relaxed);
        while (dyn_committed_prefix_.load(std::memory_order_relaxed) != i) {
            dyn_waiting_[i] = 1u;
            dyn_cvs_[i].wait(lk);
            dyn_waiting_[i] = 0u;
        }
        return false;
    }

    dyn_fps_[i] = std::move(spec_cfp);
    dyn_state_[i] = DynTxState::SpecReady;
    for (;;) {
        if (serial_fallback_.load(std::memory_order_relaxed)) {
            dyn_state_[i] = DynTxState::MustRetryFrontier;
            std::atomic_ref<uint8_t>(must_sync_fee_recipient_[i])
                .store(1u, std::memory_order_release);
            fee_sync_txs_.fetch_add(1u, std::memory_order_relaxed);
            while (dyn_committed_prefix_.load(std::memory_order_relaxed) != i) {
                dyn_waiting_[i] = 1u;
                dyn_cvs_[i].wait(lk);
                dyn_waiting_[i] = 0u;
            }
            return false;
        }
        if (can_lock_or_commit_locked(i)) {
            dyn_state_[i] = DynTxState::CheckingMerge;
            lk.unlock();
            bool const merge_ok = block_state.can_merge(state);
            lk.lock();
            if (merge_ok && !serial_fallback_.load(std::memory_order_relaxed)) {
                for (uint32_t const gi : tripped_guards) {
                    demote_guard_locked(gi, i);
                }
                dyn_state_[i] = DynTxState::CommittingPromoted;
                std::atomic_ref<uint8_t>(dyn_promoted_[i])
                    .store(1u, std::memory_order_release);
                promoted_inf_txs_.fetch_add(1u, std::memory_order_relaxed);
                wake_eligible_locked();
                return true;
            }
            dyn_state_[i] = DynTxState::MustRetryFrontier;
            std::atomic_ref<uint8_t>(must_sync_fee_recipient_[i])
                .store(1u, std::memory_order_release);
            fee_sync_txs_.fetch_add(1u, std::memory_order_relaxed);
            while (dyn_committed_prefix_.load(std::memory_order_relaxed) != i) {
                dyn_waiting_[i] = 1u;
                dyn_cvs_[i].wait(lk);
                dyn_waiting_[i] = 0u;
            }
            return false;
        }
        dyn_waiting_[i] = 1u;
        dyn_cvs_[i].wait(lk);
        dyn_waiting_[i] = 0u;
    }
}

void ParallelCommitSystem::verify_committed_tx_state(
    uint64_t const block_number, uint32_t const tx_index, Transaction const &tx,
    State const &state, Address const &fee_recipient,
    FeeSinkDeferralInfo const fee_info,
    bool const had_fee_recipient_before_fee, bool const merged) const
{
    if (!live_verify_enabled() || tx_index >= live_verify_views_.size() ||
        serial_fallback_.load(std::memory_order_acquire) ||
        was_demoted(tx_index)) {
        return;
    }
    auto const &sfp = live_verify_views_[tx_index];
    if (sfp.infinite) {
        return;
    }

    static std::atomic<uint64_t> logged_live_violations{0};
    constexpr uint64_t MAX_LOGGED_LIVE_VIOLATIONS = 64;
    auto const sel_of_tx = [&]() noexcept -> uint32_t {
        if (tx.data.size() < 4) {
            return 0u;
        }
        return (static_cast<uint32_t>(tx.data[0]) << 24) |
               (static_cast<uint32_t>(tx.data[1]) << 16) |
               (static_cast<uint32_t>(tx.data[2]) << 8) |
               static_cast<uint32_t>(tx.data[3]);
    };

    if (!fee_info.can_defer && !sfp.touches_fee_recipient) {
        if (logged_live_violations.fetch_add(1u, std::memory_order_relaxed) <
            MAX_LOGGED_LIVE_VIOLATIONS) {
            LOG_ERROR(
                "LIVE SOUNDNESS VIOLATION block={} tx={} to={} sel=0x{:08x}: "
                "missed touches_fee_recipient!",
                block_number,
                tx_index,
                tx.to.value_or(Address{}),
                sel_of_tx());
        }
        live_verify_stats_->soundness_violations.fetch_add(
            1u, std::memory_order_relaxed);
        return;
    }

    ankerl::unordered_dense::set<uint64_t, IdentityHash> s_reads{};
    ankerl::unordered_dense::set<uint64_t, IdentityHash> s_writes{};
    s_reads.reserve(sfp.reads.size() * 2u + 4u);
    s_writes.reserve(sfp.writes.size() * 2u + 4u);
    for (uint64_t const k : sfp.writes) {
        s_writes.insert(canonical_commit_key(k));
    }
    for (uint64_t const k : sfp.reads) {
        s_reads.insert(canonical_commit_key(k));
    }

    auto const &original = state.original();
    auto const &current = state.current();
    bool const relaxed = state.relaxed_validation();

    auto const check_read_key = [&](uint64_t const k, Address const &a) -> bool {
        uint64_t const ck = canonical_commit_key(k);
        if (s_reads.contains(ck) || s_writes.contains(ck)) {
            return true;
        }
        if (logged_live_violations.fetch_add(1u, std::memory_order_relaxed) <
            MAX_LOGGED_LIVE_VIOLATIONS) {
            LOG_ERROR(
                "LIVE SOUNDNESS VIOLATION block={} tx={} to={} sel=0x{:08x}: "
                "missed ACCT READ addr={} tag={}",
                block_number,
                tx_index,
                tx.to.value_or(Address{}),
                sel_of_tx(),
                a,
                k >> 62);
        }
        return false;
    };

    auto const check_write_key = [&](uint64_t const k, Address const &a) -> bool {
        uint64_t const ck = canonical_commit_key(k);
        if (s_writes.contains(ck)) {
            return true;
        }
        if (logged_live_violations.fetch_add(1u, std::memory_order_relaxed) <
            MAX_LOGGED_LIVE_VIOLATIONS) {
            LOG_ERROR(
                "LIVE SOUNDNESS VIOLATION block={} tx={} to={} sel=0x{:08x}: "
                "missed ACCT WRITE addr={} tag={}",
                block_number,
                tx_index,
                tx.to.value_or(Address{}),
                sel_of_tx(),
                a,
                k >> 62);
        }
        return false;
    };

    for (auto const &[addr, orig_state] : original) {
        if (addr == fee_recipient) {
            if (!had_fee_recipient_before_fee) {
                continue;
            }
            if (fee_info.can_defer) {
                if (!check_read_key(hash_account_key(addr), addr)) {
                    live_verify_stats_->soundness_violations.fetch_add(
                        1u, std::memory_order_relaxed);
                    return;
                }
                if (merged && fee_info.modified_before_fee &&
                    !check_write_key(hash_acct_bal_relaxed_key(addr), addr)) {
                    live_verify_stats_->soundness_violations.fetch_add(
                        1u, std::memory_order_relaxed);
                    return;
                }
                continue;
            }
            if (!sfp.touches_fee_recipient) {
                live_verify_stats_->soundness_violations.fetch_add(
                    1u, std::memory_order_relaxed);
                return;
            }
        }

        auto const curr_it = merged ? current.find(addr) : current.end();
        bool const has_curr = merged && curr_it != current.end();
        auto const &orig_acct = orig_state.account();
        bool const acct_modified =
            has_curr &&
            (curr_it->second.recent().account() != orig_acct ||
             curr_it->second.recent().is_destructed() !=
                 orig_state.is_destructed());

        bool const can_split_meta_bal = [&] {
            if (!relaxed || is_dead(orig_acct) || orig_state.is_destructed()) {
                return false;
            }
            if (!has_curr) {
                return true;
            }
            auto const &curr_state = curr_it->second.recent();
            auto const &curr_acct = curr_state.account();
            if (is_dead(curr_acct) || curr_state.is_destructed()) {
                return false;
            }
            return curr_acct->code_hash == orig_acct->code_hash &&
                   curr_acct->incarnation == orig_acct->incarnation &&
                   curr_acct->nonce == orig_acct->nonce;
        }();

        uint64_t const meta_k = hash_account_key(addr);
        if (can_split_meta_bal) {
            if (!check_read_key(meta_k, addr)) {
                live_verify_stats_->soundness_violations.fetch_add(
                    1u, std::memory_order_relaxed);
                return;
            }
            bool const bal_modified =
                has_curr &&
                curr_it->second.recent().account()->balance !=
                    orig_acct->balance;
            bool const exact_bal = orig_state.exact_balance_read();
            uint64_t const bal_k = exact_bal ? hash_acct_bal_exact_key(addr)
                                             : hash_acct_bal_relaxed_key(addr);
            if (bal_modified) {
                if (!check_write_key(bal_k, addr)) {
                    live_verify_stats_->soundness_violations.fetch_add(
                        1u, std::memory_order_relaxed);
                    return;
                }
            }
            else if (exact_bal || orig_state.min_balance() != 0) {
                if (!check_read_key(bal_k, addr)) {
                    live_verify_stats_->soundness_violations.fetch_add(
                        1u, std::memory_order_relaxed);
                    return;
                }
            }
        }
        else {
            uint64_t const bal_k = hash_acct_bal_exact_key(addr);
            if (acct_modified) {
                if (!check_write_key(meta_k, addr) ||
                    !check_write_key(bal_k, addr)) {
                    live_verify_stats_->soundness_violations.fetch_add(
                        1u, std::memory_order_relaxed);
                    return;
                }
            }
            else {
                if (!check_read_key(meta_k, addr) ||
                    !check_read_key(bal_k, addr)) {
                    live_verify_stats_->soundness_violations.fetch_add(
                        1u, std::memory_order_relaxed);
                    return;
                }
            }
        }

        uint64_t const wcard_w =
            canonical_commit_key(hash_storage_wildcard_write_key(addr));
        uint64_t const wcard_r =
            canonical_commit_key(hash_storage_wildcard_read_key(addr));
        bool const has_all_write =
            s_writes.contains(wcard_w) && s_writes.contains(wcard_r);
        bool const has_all_read =
            has_all_write ||
            (s_writes.contains(wcard_r) &&
             (s_reads.contains(wcard_w) || s_writes.contains(wcard_w)));

        for (auto const &[slot, orig_val] : orig_state.storage_) {
            bool slot_modified = false;
            if (has_curr) {
                auto const &curr_state = curr_it->second.recent();
                auto const &curr_acct = curr_state.account();
                if (!curr_acct.has_value() || !orig_acct.has_value() ||
                    curr_acct->incarnation != orig_acct->incarnation) {
                    slot_modified = (orig_val != bytes32_t{});
                    if (!slot_modified) {
                        if (auto const *const cv =
                                curr_state.storage_.find(slot);
                            cv != nullptr && *cv != bytes32_t{}) {
                            slot_modified = true;
                        }
                    }
                }
                else if (
                    auto const *const cv = curr_state.storage_.find(slot);
                    cv != nullptr && *cv != orig_val) {
                    slot_modified = true;
                }
            }

            uint64_t const sk =
                canonical_commit_key(hash_slot_key(addr, slot));
            if (slot_modified) {
                bool const exact_ok =
                    s_writes.contains(sk) &&
                    (s_reads.contains(wcard_w) || s_writes.contains(wcard_w)) &&
                    (s_reads.contains(wcard_r) || s_writes.contains(wcard_r));
                if (!exact_ok && !has_all_write) {
                    if (logged_live_violations.fetch_add(
                            1u, std::memory_order_relaxed) <
                        MAX_LOGGED_LIVE_VIOLATIONS) {
                        LOG_ERROR(
                            "LIVE SOUNDNESS VIOLATION block={} tx={} to={} "
                            "sel=0x{:08x}: missed SLOT WRITE addr={} slot={}",
                            block_number,
                            tx_index,
                            tx.to.value_or(Address{}),
                            sel_of_tx(),
                            addr,
                            slot);
                    }
                    live_verify_stats_->soundness_violations.fetch_add(
                        1u, std::memory_order_relaxed);
                    return;
                }
            }
            else {
                bool const exact_ok =
                    (s_reads.contains(sk) || s_writes.contains(sk)) &&
                    (s_reads.contains(wcard_w) || s_writes.contains(wcard_w));
                if (!exact_ok && !has_all_read) {
                    if (logged_live_violations.fetch_add(
                            1u, std::memory_order_relaxed) <
                        MAX_LOGGED_LIVE_VIOLATIONS) {
                        LOG_ERROR(
                            "LIVE SOUNDNESS VIOLATION block={} tx={} to={} "
                            "sel=0x{:08x}: missed SLOT READ addr={} slot={}",
                            block_number,
                            tx_index,
                            tx.to.value_or(Address{}),
                            sel_of_tx(),
                            addr,
                            slot);
                    }
                    live_verify_stats_->soundness_violations.fetch_add(
                        1u, std::memory_order_relaxed);
                    return;
                }
            }
        }

        if (has_curr) {
            auto const &curr_state = curr_it->second.recent();
            for (auto const &[slot, curr_val] : curr_state.storage_) {
                if (orig_state.storage_.find(slot) == nullptr &&
                    curr_val != bytes32_t{}) {
                    uint64_t const sk =
                        canonical_commit_key(hash_slot_key(addr, slot));
                    bool const exact_ok =
                        s_writes.contains(sk) &&
                        (s_reads.contains(wcard_w) ||
                         s_writes.contains(wcard_w)) &&
                        (s_reads.contains(wcard_r) ||
                         s_writes.contains(wcard_r));
                    if (!exact_ok && !has_all_write) {
                        if (logged_live_violations.fetch_add(
                                1u, std::memory_order_relaxed) <
                            MAX_LOGGED_LIVE_VIOLATIONS) {
                            LOG_ERROR(
                                "LIVE SOUNDNESS VIOLATION block={} tx={} to={} "
                                "sel=0x{:08x}: missed NEW SLOT WRITE addr={} "
                                "slot={}",
                                block_number,
                                tx_index,
                                tx.to.value_or(Address{}),
                                sel_of_tx(),
                                addr,
                                slot);
                        }
                        live_verify_stats_->soundness_violations.fetch_add(
                            1u, std::memory_order_relaxed);
                        return;
                    }
                }
            }
        }
    }
}

void ParallelCommitSystem::wait_for_commit_ready(uint32_t const i) noexcept
{
    wait_for_dag_ready();
    if (dynamic_mode_) {
        std::unique_lock<boost::fibers::mutex> lk{dyn_mtx_};
        if (is_infinite_tx_[i] != 0u) {
            dyn_state_[i] = DynTxState::MustRetryFrontier;
            std::atomic_ref<uint8_t>(must_sync_fee_recipient_[i])
                .store(1u, std::memory_order_release);
            fee_sync_txs_.fetch_add(1u, std::memory_order_relaxed);
            while (dyn_committed_prefix_.load(std::memory_order_relaxed) != i) {
                dyn_waiting_[i] = 1u;
                dyn_cvs_[i].wait(lk);
                dyn_waiting_[i] = 0u;
            }
            return;
        }
        for (;;) {
            if (serial_fallback_.load(std::memory_order_relaxed) ||
                dyn_state_[i] == DynTxState::MustRetryFrontier) {
                dyn_state_[i] = DynTxState::MustRetryFrontier;
                std::atomic_ref<uint8_t>(must_sync_fee_recipient_[i])
                    .store(1u, std::memory_order_release);
                while (dyn_committed_prefix_.load(std::memory_order_relaxed) !=
                       i) {
                    dyn_waiting_[i] = 1u;
                    dyn_cvs_[i].wait(lk);
                    dyn_waiting_[i] = 0u;
                }
                return;
            }
            if (can_lock_or_commit_locked(i)) {
                dyn_state_[i] = DynTxState::CommittingStatic;
                return;
            }
            dyn_waiting_[i] = 1u;
            dyn_cvs_[i].wait(lk);
            dyn_waiting_[i] = 0u;
        }
    }

    if (MONAD_UNLIKELY(
            (pending_deps_[i].load(std::memory_order_acquire) & COUNT_MASK) !=
            0u)) {
        auto &slot = commit_waiters_[i];
        std::unique_lock<boost::fibers::mutex> lk{slot.mtx};
        uint32_t const prev =
            pending_deps_[i].fetch_or(WAIT_BIT, std::memory_order_acq_rel);
        if ((prev & COUNT_MASK) != 0u) {
            slot.cv.wait(lk, [this, i] {
                return (pending_deps_[i].load(std::memory_order_acquire) &
                        COUNT_MASK) == 0u;
            });
        }
    }
    if (MONAD_UNLIKELY(
            next_demoted_barrier_.load(std::memory_order_acquire) <= i)) {
        wait_for_demoted_barrier(i);
    }
    if (MONAD_UNLIKELY(serial_fallback_.load(std::memory_order_acquire))) {
        if (serial_cursor_.load(std::memory_order_acquire) != i) {
            auto &slot = commit_waiters_[i];
            std::unique_lock<boost::fibers::mutex> lk{slot.mtx};
            slot.cv.wait(lk, [this, i] {
                return serial_cursor_.load(std::memory_order_acquire) == i;
            });
        }
    }
}

void ParallelCommitSystem::wait_for_exec_ready(uint32_t const i) noexcept
{
    if (!enable_exec_gate_ ||
        MONAD_LIKELY(
            (pending_exec_deps_[i].load(std::memory_order_acquire) &
             COUNT_MASK) == 0u)) {
        return;
    }
    auto &slot = exec_waiters_[i];
    std::unique_lock<boost::fibers::mutex> lk{slot.mtx};
    uint32_t const prev =
        pending_exec_deps_[i].fetch_or(WAIT_BIT, std::memory_order_acq_rel);
    if ((prev & COUNT_MASK) != 0u) {
        slot.cv.wait(lk, [this, i] {
            return (pending_exec_deps_[i].load(std::memory_order_acquire) &
                    COUNT_MASK) == 0u;
        });
    }
}

void ParallelCommitSystem::on_tx_committed(uint32_t const i) noexcept
{
    MONAD_DEBUG_ASSERT(i < txn_count_);
    if (dynamic_mode_) {
        std::lock_guard<boost::fibers::mutex> const lk{dyn_mtx_};
        dyn_state_[i] = DynTxState::Committed;
        wake_eligible_locked();
        return;
    }
    if (MONAD_UNLIKELY(has_any_demoted_.load(std::memory_order_acquire))) {
        std::lock_guard<boost::fibers::mutex> const lk{demote_mtx_};
        static_committed_[i] = 1u;
        while (static_committed_prefix_ < txn_count_ &&
               static_committed_[static_committed_prefix_] != 0u) {
            ++static_committed_prefix_;
        }
        if (!demoted_barriers_.empty() && demoted_barriers_.front() == i) {
            demoted_barriers_.erase(demoted_barriers_.begin());
            uint32_t const new_nb = demoted_barriers_.empty()
                                        ? UINT32_MAX
                                        : demoted_barriers_.front();
            next_demoted_barrier_.store(new_nb, std::memory_order_release);
        }
        uint32_t const nb =
            next_demoted_barrier_.load(std::memory_order_relaxed);
        size_t out = 0;
        for (size_t k = 0; k < barrier_waiters_.size(); ++k) {
            BarrierWaitNode *const w = barrier_waiters_[k];
            if (w->tx < nb ||
                (w->tx == nb && static_committed_prefix_ == w->tx)) {
                w->woken = true;
                w->cv.notify_one();
            }
            else {
                barrier_waiters_[out++] = w;
            }
        }
        barrier_waiters_.resize(out);
    }
    uint32_t const beg = dependents_offset_[i];
    uint32_t const end = dependents_offset_[i + 1u];
    for (uint32_t idx = beg; idx < end; ++idx) {
        uint32_t const dep = dependents_data_[idx];
        uint32_t const prev =
            pending_deps_[dep].fetch_sub(1u, std::memory_order_acq_rel);
        if (MONAD_UNLIKELY(prev == (WAIT_BIT | 1u))) {
            auto &slot = commit_waiters_[dep];
            {
                std::lock_guard<boost::fibers::mutex> const lk{slot.mtx};
            }
            slot.cv.notify_one();
        }
    }
    if (enable_exec_gate_) {
        uint32_t const ebeg = exec_dependents_offset_[i];
        uint32_t const eend = exec_dependents_offset_[i + 1u];
        for (uint32_t idx = ebeg; idx < eend; ++idx) {
            uint32_t const dep = exec_dependents_data_[idx];
            uint32_t const prev = pending_exec_deps_[dep].fetch_sub(
                1u, std::memory_order_acq_rel);
            if (MONAD_UNLIKELY(prev == (WAIT_BIT | 1u))) {
                auto &slot = exec_waiters_[dep];
                {
                    std::lock_guard<boost::fibers::mutex> const lk{slot.mtx};
                }
                slot.cv.notify_one();
            }
        }
    }
    if (MONAD_UNLIKELY(serial_fallback_.load(std::memory_order_acquire))) {
        uint32_t next = UINT32_MAX;
        {
            std::lock_guard<boost::fibers::mutex> const lk{serial_waiter_.mtx};
            if (serial_cursor_.load(std::memory_order_relaxed) == i) {
                next = i + 1u;
                serial_cursor_.store(next, std::memory_order_release);
            }
        }
        if (next < txn_count_) {
            auto &slot = commit_waiters_[next];
            {
                std::lock_guard<boost::fibers::mutex> const lk{slot.mtx};
            }
            slot.cv.notify_one();
        }
    }
}

IdealFootprintWriter::IdealFootprintWriter(std::filesystem::path const &path)
{
    fd_ = ::open(
        path.c_str(), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0644);
    if (fd_ < 0) {
        throw std::system_error(errno, std::generic_category(), path.string());
    }
    write_header();
}

IdealFootprintWriter::~IdealFootprintWriter()
{
    if (fd_ >= 0) {
        try {
            flush_header();
        }
        catch (...) {
        }
        ::close(fd_);
    }
}

void IdealFootprintWriter::write_header()
{
    FileHeader hdr{};
    std::memcpy(hdr.magic, FOOTPRINT_FILE_MAGIC, sizeof(hdr.magic));
    hdr.start_block = start_block_;
    hdr.num_blocks = num_blocks_;
    hdr.reserved = 0;
    if (::lseek(fd_, 0, SEEK_SET) < 0) {
        throw std::system_error(errno, std::generic_category());
    }
    write_all(fd_, &hdr, sizeof(hdr));
    if (::lseek(fd_, 0, SEEK_END) < 0) {
        throw std::system_error(errno, std::generic_category());
    }
}

void IdealFootprintWriter::flush_header()
{
    write_header();
    ::fsync(fd_);
}

void IdealFootprintWriter::begin_block(
    uint64_t const block_number, uint32_t const txn_count)
{
    if (num_blocks_ == 0) {
        start_block_ = block_number;
    }
    else {
        MONAD_ASSERT(block_number == start_block_ + num_blocks_);
    }
    current_block_ = block_number;
    current_txs_.assign(txn_count, TxFootprint{});
}

void IdealFootprintWriter::record_tx(uint32_t const tx_index, TxFootprint &&fp)
{
    MONAD_ASSERT(tx_index < current_txs_.size());
    current_txs_[tx_index] = std::move(fp);
}

void IdealFootprintWriter::finish_block()
{
    io_buf_.clear();
    DiskBlockHeader const bhdr{
        .block_number = current_block_, .txn_count = current_txs_.size()};
    append_pod(io_buf_, bhdr);

    for (auto const &fp : current_txs_) {
        uint64_t flags = 0;
        if (fp.touches_fee_recipient) {
            flags |= FP_FLAG_TOUCHES_FEE;
        }
        if (fp.infinite || fp.reads.size() > UINT32_MAX ||
            fp.writes.size() > UINT32_MAX) {
            flags |= FP_FLAG_INFINITE;
            DiskTxHeader const thdr{
                .flags = flags, .n_reads = 0u, .n_writes = 0u};
            append_pod(io_buf_, thdr);
            continue;
        }
        DiskTxHeader const thdr{
            .flags = flags,
            .n_reads = static_cast<uint32_t>(fp.reads.size()),
            .n_writes = static_cast<uint32_t>(fp.writes.size())};
        append_pod(io_buf_, thdr);
        append_u64_vec(io_buf_, fp.reads);
        append_u64_vec(io_buf_, fp.writes);
    }

    write_all(fd_, io_buf_.data(), io_buf_.size());
    ++num_blocks_;
    if ((num_blocks_ & 1023u) == 0u) {
        write_header();
    }
}

IdealFootprintReader::IdealFootprintReader(std::filesystem::path const &path)
{
    fd_ = ::open(path.c_str(), O_RDONLY | O_CLOEXEC);
    if (fd_ < 0) {
        throw std::system_error(errno, std::generic_category(), path.string());
    }
    struct stat st{};
    if (::fstat(fd_, &st) < 0) {
        ::close(fd_);
        throw std::system_error(errno, std::generic_category(), path.string());
    }
    mapped_size_ = static_cast<size_t>(st.st_size);
    MONAD_ASSERT_THROW(
        mapped_size_ >= sizeof(FileHeader), "footprint file smaller than header");

    int mmap_flags = MAP_PRIVATE;
#ifdef MAP_POPULATE
    mmap_flags |= MAP_POPULATE;
#endif
    void *ptr = ::mmap(nullptr, mapped_size_, PROT_READ, mmap_flags, fd_, 0);
    if (ptr == MAP_FAILED) {
        ptr = ::mmap(nullptr, mapped_size_, PROT_READ, MAP_PRIVATE, fd_, 0);
        if (ptr == MAP_FAILED) {
            ::close(fd_);
            throw std::system_error(errno, std::generic_category());
        }
    }
    mapped_ = static_cast<uint8_t const *>(ptr);
    MONAD_ASSERT((reinterpret_cast<uintptr_t>(mapped_) & 7u) == 0u);

    size_t offset = 0;
    auto const hdr = read_pod<FileHeader>(mapped_, mapped_size_, offset);
    MONAD_ASSERT_THROW(
        std::memcmp(hdr.magic, FOOTPRINT_FILE_MAGIC, sizeof(hdr.magic)) == 0,
        "invalid ideal footprint file magic");

    start_block_ = hdr.start_block;
    num_blocks_ = hdr.num_blocks;
    block_offsets_.reserve(num_blocks_);

    for (uint64_t b = 0; b < num_blocks_; ++b) {
        if (offset >= mapped_size_) {
            num_blocks_ = b;
            break;
        }
        block_offsets_.push_back(offset);
        auto const bhdr =
            read_pod<DiskBlockHeader>(mapped_, mapped_size_, offset);
        MONAD_ASSERT_THROW(
            bhdr.block_number == start_block_ + b,
            "non-contiguous block in footprint file");
        for (uint64_t i = 0; i < bhdr.txn_count; ++i) {
            auto const thdr =
                read_pod<DiskTxHeader>(mapped_, mapped_size_, offset);
            size_t const key_bytes =
                (static_cast<size_t>(thdr.n_reads) +
                 static_cast<size_t>(thdr.n_writes)) *
                sizeof(uint64_t);
            MONAD_ASSERT_THROW(
                offset + key_bytes <= mapped_size_,
                "truncated key array in footprint file");
            offset += key_bytes;
        }
    }
}

IdealFootprintReader::~IdealFootprintReader()
{
    if (mapped_ != nullptr) {
        ::munmap(const_cast<uint8_t *>(mapped_), mapped_size_);
    }
    if (fd_ >= 0) {
        ::close(fd_);
    }
}

bool IdealFootprintReader::load_block_views(
    uint64_t const block_number, uint32_t const expected_txn_count,
    std::vector<TxFootprintView> &out) const
{
    if (block_number < start_block_ ||
        block_number >= start_block_ + block_offsets_.size()) {
        return false;
    }
    size_t offset =
        block_offsets_[static_cast<size_t>(block_number - start_block_)];
    auto const bhdr = read_pod<DiskBlockHeader>(mapped_, mapped_size_, offset);
    MONAD_ASSERT(bhdr.block_number == block_number);
    MONAD_ASSERT_THROW(
        bhdr.txn_count == expected_txn_count,
        "footprint file transaction count mismatch");

    out.resize(expected_txn_count);
    for (uint32_t i = 0; i < expected_txn_count; ++i) {
        auto const thdr = read_pod<DiskTxHeader>(mapped_, mapped_size_, offset);
        auto const *const r_ptr =
            reinterpret_cast<uint64_t const *>(mapped_ + offset);
        offset += static_cast<size_t>(thdr.n_reads) * sizeof(uint64_t);
        auto const *const w_ptr =
            reinterpret_cast<uint64_t const *>(mapped_ + offset);
        offset += static_cast<size_t>(thdr.n_writes) * sizeof(uint64_t);

        out[i] = TxFootprintView{
            .infinite = (thdr.flags & FP_FLAG_INFINITE) != 0,
            .touches_fee_recipient = (thdr.flags & FP_FLAG_TOUCHES_FEE) != 0,
            .reads = {r_ptr, thdr.n_reads},
            .writes = {w_ptr, thdr.n_writes}};
    }
    return true;
}

bool IdealFootprintReader::load_block(
    uint64_t const block_number, uint32_t const expected_txn_count,
    std::vector<TxFootprint> &out) const
{
    std::vector<TxFootprintView> views;
    if (!load_block_views(block_number, expected_txn_count, views)) {
        return false;
    }
    out.clear();
    out.resize(expected_txn_count);
    for (uint32_t i = 0; i < expected_txn_count; ++i) {
        out[i].infinite = views[i].infinite;
        out[i].touches_fee_recipient = views[i].touches_fee_recipient;
        out[i].reads.assign(views[i].reads.begin(), views[i].reads.end());
        out[i].writes.assign(views[i].writes.begin(), views[i].writes.end());
    }
    return true;
}

std::string ParallelCommitRuntimeConfig::format_stats() const
{
    uint64_t const blks = blocks_executed.load(std::memory_order_relaxed);
    uint64_t const txs = txs_executed.load(std::memory_order_relaxed);
    if (blks == 0) {
        return static_stats != nullptr ? static_stats->format() : std::string{};
    }
    uint64_t const unblocked =
        txs_immediately_unblocked.load(std::memory_order_relaxed);
    uint64_t const exec_unblocked =
        txs_exec_immediately_unblocked.load(std::memory_order_relaxed);
    uint64_t const edges = total_dag_edges.load(std::memory_order_relaxed);
    uint64_t const exec_edges =
        total_exec_dag_edges.load(std::memory_order_relaxed);
    uint64_t const fee_sync = fee_sync_txs.load(std::memory_order_relaxed);
    uint64_t const promoted = promoted_inf_txs.load(std::memory_order_relaxed);
    uint64_t const demoted = demoted_txs.load(std::memory_order_relaxed);
    uint64_t const build_us =
        dag_build_ns.load(std::memory_order_relaxed) / 1'000u;
    uint64_t const fallbacks =
        serial_fallback_blocks.load(std::memory_order_relaxed);
    double const unblocked_pct =
        txs > 0 ? (100.0 * static_cast<double>(unblocked) /
                   static_cast<double>(txs))
                : 0.0;
    double const exec_unblocked_pct =
        txs > 0 ? (100.0 * static_cast<double>(exec_unblocked) /
                   static_cast<double>(txs))
                : 0.0;
    return std::format(
        ", par_commit={{blks={}, txs={}, imm_unblocked={} ({:.2f}%), "
        "exec_imm={} ({:.2f}%), edges={}, exec_edges={}, "
        "fee_sync={}, promoted={}, demoted={}, fallbacks={}, dag_build={}us}}{}",
        blks,
        txs,
        unblocked,
        unblocked_pct,
        exec_unblocked,
        exec_unblocked_pct,
        edges,
        exec_edges,
        fee_sync,
        promoted,
        demoted,
        fallbacks,
        build_us,
        static_stats != nullptr ? static_stats->format() : std::string{});
}

ParallelCommitRuntimeConfig &parallel_commit_runtime_config() noexcept
{
    static ParallelCommitRuntimeConfig instance{};
    return instance;
}

ScopedParallelCommitConfig::ScopedParallelCommitConfig(
    bool const enabled, IdealFootprintReader const *const reader,
    IdealFootprintWriter *const writer, CustomFootprintProvider provider,
    bool const exec_gate, StaticSummaryStore const *const static_summaries,
    IdealFootprintReader const *const verify_ideal_reader,
    StaticFootprintStats *const static_stats, bool const verify_live_state,
    bool const dynamic_promotion)
{
    auto &cfg = parallel_commit_runtime_config();
    prev_enabled_ = cfg.enabled;
    prev_exec_gate_ = cfg.exec_gate;
    prev_reader_ = cfg.footprint_reader;
    prev_writer_ = cfg.footprint_writer;
    prev_provider_ = std::move(cfg.custom_provider);
    prev_static_summaries_ = cfg.static_summaries;
    prev_verify_ideal_reader_ = cfg.verify_ideal_reader;
    prev_static_stats_ = cfg.static_stats;
    prev_verify_live_state_ = cfg.verify_live_state;
    prev_dynamic_promotion_ = cfg.dynamic_promotion;

    cfg.enabled = enabled;
    cfg.exec_gate = exec_gate;
    cfg.footprint_reader = reader;
    cfg.footprint_writer = writer;
    cfg.custom_provider = std::move(provider);
    cfg.static_summaries = static_summaries;
    cfg.verify_ideal_reader = verify_ideal_reader;
    cfg.static_stats = static_stats;
    cfg.verify_live_state = verify_live_state;
    cfg.dynamic_promotion = dynamic_promotion;
}

ScopedParallelCommitConfig::~ScopedParallelCommitConfig()
{
    auto &cfg = parallel_commit_runtime_config();
    cfg.enabled = prev_enabled_;
    cfg.exec_gate = prev_exec_gate_;
    cfg.footprint_reader = prev_reader_;
    cfg.footprint_writer = prev_writer_;
    cfg.custom_provider = std::move(prev_provider_);
    cfg.static_summaries = prev_static_summaries_;
    cfg.verify_ideal_reader = prev_verify_ideal_reader_;
    cfg.static_stats = prev_static_stats_;
    cfg.verify_live_state = prev_verify_live_state_;
    cfg.dynamic_promotion = prev_dynamic_promotion_;
}

MONAD_NAMESPACE_END
