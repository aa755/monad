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
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/core/account.hpp>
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
    uint32_t const txn_count,
    std::span<TxFootprintView const> const footprints,
    Address const &fee_recipient, bool const enable_exec_gate,
    bool const strict_account_exec_gate,
    bool const fee_recipient_initially_dead,
    bool const fee_recipient_immortal_eoa,
    std::span<PrestateGuard const> const prestate_guards)
    : txn_count_{txn_count}
    , enable_exec_gate_{enable_exec_gate}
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
        fee_recipient_immortal_eoa);
}

ParallelCommitSystem::ParallelCommitSystem(
    uint32_t const txn_count, std::span<TxFootprint const> const footprints,
    Address const &fee_recipient, bool const enable_exec_gate,
    bool const strict_account_exec_gate,
    bool const fee_recipient_initially_dead,
    bool const fee_recipient_immortal_eoa,
    std::span<PrestateGuard const> const prestate_guards)
    : txn_count_{txn_count}
    , enable_exec_gate_{enable_exec_gate}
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
        fee_recipient_immortal_eoa);
}

void ParallelCommitSystem::init_from_views(
    std::span<TxFootprintView const> const footprints,
    Address const &fee_recipient, bool const strict_account_exec_gate,
    bool const fee_recipient_initially_dead,
    bool const fee_recipient_immortal_eoa)
{
    uint32_t const txn_count = txn_count_;
    MONAD_ASSERT(footprints.size() == txn_count);
    MONAD_ASSERT(txn_count < WAIT_BIT);

    if (txn_count > 0) {
        std::memset(must_sync_fee_recipient_.get(), 0, txn_count);
        std::memset(is_infinite_tx_.get(), 0, txn_count);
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

    uint64_t const fee_meta_key = hash_account_key(fee_recipient);
    uint64_t const fee_bal_key =
        canonical_commit_key(hash_acct_bal_relaxed_key(fee_recipient));

    auto const push_reader = [&](KeyAccessTrack &entry, uint32_t const tx) {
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
                if (ck == fee_meta_key || ck == fee_bal_key) {
                    touches_fee = true;
                    break;
                }
            }
            if (!touches_fee) {
                for (uint64_t const raw_k : fp.writes) {
                    uint64_t const ck = canonical_commit_key(raw_k);
                    if (ck == fee_meta_key || ck == fee_bal_key) {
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
            ++fee_sync_txs_;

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
                sc.key_map.clear();
                sc.reader_nodes.clear();
            }
            else {
                for (uint64_t const raw_k : fp.reads) {
                    push_reader(sc.key_map[canonical_commit_key(raw_k)], i);
                }
                for (uint64_t const raw_k : fp.writes) {
                    set_writer(sc.key_map[canonical_commit_key(raw_k)], i);
                }
                set_writer(sc.key_map[fee_meta_key], i);
                set_writer(sc.key_map[fee_bal_key], i);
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
                    it != sc.key_map.end() && it->second.last_writer >= 0) {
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
                if (auto const it = sc.key_map.find(ck); it != sc.key_map.end()) {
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
    {
        std::lock_guard<boost::fibers::mutex> const lk{serial_waiter_.mtx};
        if (!serial_fallback_.load(std::memory_order_relaxed)) {
            serial_cursor_.store(next_tx, std::memory_order_release);
            serial_fallback_.store(true, std::memory_order_release);
        }
    }
    serial_waiter_.cv.notify_all();
}

void ParallelCommitSystem::wait_for_commit_ready(uint32_t const i) noexcept
{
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
    if (MONAD_UNLIKELY(serial_fallback_.load(std::memory_order_acquire))) {
        if (serial_cursor_.load(std::memory_order_acquire) != i) {
            std::unique_lock<boost::fibers::mutex> lk{serial_waiter_.mtx};
            serial_waiter_.cv.wait(lk, [this, i] {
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
        bool advanced = false;
        {
            std::lock_guard<boost::fibers::mutex> const lk{serial_waiter_.mtx};
            if (serial_cursor_.load(std::memory_order_relaxed) == i) {
                serial_cursor_.store(i + 1u, std::memory_order_release);
                advanced = true;
            }
        }
        if (advanced) {
            serial_waiter_.cv.notify_all();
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
        "fee_sync={}, fallbacks={}, dag_build={}us}}{}",
        blks,
        txs,
        unblocked,
        unblocked_pct,
        exec_unblocked,
        exec_unblocked_pct,
        edges,
        exec_edges,
        fee_sync,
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
    StaticFootprintStats *const static_stats)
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

    cfg.enabled = enabled;
    cfg.exec_gate = exec_gate;
    cfg.footprint_reader = reader;
    cfg.footprint_writer = writer;
    cfg.custom_provider = std::move(provider);
    cfg.static_summaries = static_summaries;
    cfg.verify_ideal_reader = verify_ideal_reader;
    cfg.static_stats = static_stats;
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
}

MONAD_NAMESPACE_END
