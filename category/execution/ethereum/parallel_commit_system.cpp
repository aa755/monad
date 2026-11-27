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
#include <numeric>
#include <stdexcept>
#include <sys/mman.h>
#include <sys/stat.h>
#include <system_error>
#include <unistd.h>
#include <utility>

MONAD_NAMESPACE_BEGIN

namespace
{
    constexpr char FOOTPRINT_FILE_MAGIC[8] = {
        'M', 'F', 'P', '_', 'R', 'W', '0', '2'};

    constexpr uint8_t FP_FLAG_TOUCHES_FEE = 1u << 0;
    constexpr uint8_t FP_FLAG_INFINITE = 1u << 1;

    struct FileHeader
    {
        char magic[8];
        uint64_t start_block;
        uint64_t num_blocks;
        uint64_t reserved;
    };
    static_assert(sizeof(FileHeader) == 32);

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

    void read_u64_vec(
        uint8_t const *const base, size_t const limit, size_t &offset,
        uint16_t const count, std::vector<uint64_t> &out)
    {
        if (count == 0) {
            return;
        }
        size_t const bytes = static_cast<size_t>(count) * sizeof(uint64_t);
        MONAD_ASSERT_THROW(
            offset + bytes <= limit, "truncated key array in footprint file");
        out.resize(count);
        std::memcpy(out.data(), base + offset, bytes);
        offset += bytes;
    }
} // namespace

FeeSinkDeferralInfo evaluate_fee_sink_before_reward(
    State const &state, Address const &fee_sink,
    bool const had_fee_sink_before_fee) noexcept
{
    if (!had_fee_sink_before_fee) {
        return {.can_defer = true, .modified_before_fee = false};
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
    State const &state, Address const &sender, Address const &fee_recipient,
    FeeSinkDeferralInfo const fee_info, bool const had_fee_recipient_before_fee,
    bool const merged)
{
    TxFootprint fp{};
    fp.infinite = false;
    fp.touches_fee_recipient = !fee_info.can_defer;

    auto const &original = state.original();
    auto const &current = state.current();

    fp.reads.reserve(original.size() * 2u);
    fp.exec_reads.reserve(original.size() * 3u);
    if (merged) {
        fp.writes.reserve(current.size() * 2u);
        fp.exec_writes.reserve(current.size() * 2u);
    }

    for (auto const &[addr, orig_state] : original) {
        if (addr == fee_recipient) {
            if (!had_fee_recipient_before_fee) {
                continue;
            }
            if (fee_info.can_defer) {
                uint64_t const acct_k = hash_account_key(addr);
                if (merged && fee_info.modified_before_fee) {
                    fp.writes.push_back(acct_k);
                    fp.exec_writes.push_back(hash_acct_exact_bal_key(addr));
                }
                else {
                    fp.reads.push_back(acct_k);
                }
                continue;
            }
            fp.touches_fee_recipient = true;
        }

        auto const curr_it = merged ? current.find(addr) : current.end();
        bool const has_curr = merged && curr_it != current.end();

        auto const &orig_acct = orig_state.account();
        bool const acct_modified =
            has_curr && curr_it->second.recent().account() != orig_acct;

        uint64_t const acct_k = hash_account_key(addr);
        if (acct_modified) {
            fp.writes.push_back(acct_k);
        }
        else {
            fp.reads.push_back(acct_k);
        }

        fp.exec_reads.push_back(hash_acct_struct_key(addr));
        if (addr != sender) {
            fp.exec_reads.push_back(hash_acct_nonce_key(addr));
        }
        if (orig_state.exact_balance_read()) {
            fp.exec_reads.push_back(hash_acct_exact_bal_key(addr));
        }

        if (acct_modified) {
            auto const &curr_acct = curr_it->second.recent().account();
            fp.exec_writes.push_back(hash_acct_exact_bal_key(addr));
            bool const struct_changed =
                is_dead(orig_acct) != is_dead(curr_acct) ||
                orig_acct->code_hash != curr_acct->code_hash ||
                orig_acct->incarnation != curr_acct->incarnation;
            if (struct_changed) {
                fp.exec_writes.push_back(hash_acct_struct_key(addr));
                fp.exec_writes.push_back(hash_acct_nonce_key(addr));
            }
            else if (orig_acct->nonce != curr_acct->nonce) {
                fp.exec_writes.push_back(hash_acct_nonce_key(addr));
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
            fp.exec_reads.push_back(sk);
            if (slot_modified) {
                fp.writes.push_back(sk);
                fp.exec_writes.push_back(sk);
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
                    uint64_t const sk = hash_slot_key(addr, slot);
                    fp.writes.push_back(sk);
                    fp.exec_writes.push_back(sk);
                }
            }
        }
    }

    return fp;
}

ParallelCommitSystem::ParallelCommitSystem(
    uint32_t const txn_count, std::span<TxFootprint const> const footprints,
    Address const &fee_recipient, bool const enable_exec_gate,
    bool const strict_account_exec_gate)
    : txn_count_{txn_count}
    , enable_exec_gate_{enable_exec_gate}
    , ready_promises_{std::make_unique<boost::fibers::promise<void>[]>(
          txn_count)}
    , ready_futures_{std::make_unique<boost::fibers::future<void>[]>(txn_count)}
    , pending_deps_{std::make_unique<std::atomic<uint32_t>[]>(txn_count)}
    , dependents_(txn_count)
    , must_sync_fee_recipient_(txn_count, 0u)
    , task_priorities_(txn_count, 0u)
    , execution_order_(txn_count, 0u)
{
    MONAD_ASSERT(footprints.size() == txn_count);

    for (uint32_t i = 0; i < txn_count; ++i) {
        ready_futures_[i] = ready_promises_[i].get_future();
    }

    if (enable_exec_gate_) {
        exec_ready_promises_ =
            std::make_unique<boost::fibers::promise<void>[]>(txn_count);
        exec_ready_futures_ =
            std::make_unique<boost::fibers::future<void>[]>(txn_count);
        pending_exec_deps_ =
            std::make_unique<std::atomic<uint32_t>[]>(txn_count);
        exec_dependents_.resize(txn_count);
        for (uint32_t i = 0; i < txn_count; ++i) {
            exec_ready_futures_[i] = exec_ready_promises_[i].get_future();
        }
    }

    struct KeyAccessTrack
    {
        int64_t last_writer{-1};
        std::vector<uint32_t> readers_since_write{};
    };

    ankerl::unordered_dense::map<uint64_t, KeyAccessTrack> key_map;
    key_map.reserve(static_cast<size_t>(txn_count) * 8u);

    ankerl::unordered_dense::map<uint64_t, uint32_t> hard_last_writer;
    if (enable_exec_gate_) {
        hard_last_writer.reserve(static_cast<size_t>(txn_count) * 6u);
    }

    uint64_t const fee_acct_key = hash_account_key(fee_recipient);
    uint64_t const fee_bal_key = hash_acct_exact_bal_key(fee_recipient);

    std::vector<uint32_t> visited_stamp(txn_count, 0u);
    std::vector<uint32_t> deps_buf;
    deps_buf.reserve(64);

    std::vector<uint32_t> exec_visited_stamp;
    std::vector<uint32_t> exec_deps_buf;
    if (enable_exec_gate_) {
        exec_visited_stamp.assign(txn_count, 0u);
        exec_deps_buf.reserve(32);
    }

    int64_t last_inf = -1;
    int64_t last_prefix_barrier = -1;

    for (uint32_t i = 0; i < txn_count; ++i) {
        auto const &fp = footprints[i];
        uint32_t const stamp = i + 1u;
        deps_buf.clear();
        exec_deps_buf.clear();

        auto const add_dep = [&](uint32_t const dep) {
            MONAD_DEBUG_ASSERT(dep < i);
            if (visited_stamp[dep] != stamp) {
                visited_stamp[dep] = stamp;
                deps_buf.push_back(dep);
            }
        };

        auto const add_exec_dep = [&](uint32_t const dep) {
            MONAD_DEBUG_ASSERT(dep < i);
            if (exec_visited_stamp[dep] != stamp) {
                exec_visited_stamp[dep] = stamp;
                exec_deps_buf.push_back(dep);
            }
        };

        bool const sync_fee = fp.infinite || fp.touches_fee_recipient;
        if (sync_fee) {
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
            last_prefix_barrier = static_cast<int64_t>(i);

            if (fp.infinite) {
                last_inf = static_cast<int64_t>(i);
                key_map.clear();
                if (enable_exec_gate_) {
                    hard_last_writer.clear();
                }
            }
            else {
                for (uint64_t const k : fp.reads) {
                    auto &entry = key_map[k];
                    if (entry.last_writer != static_cast<int64_t>(i) &&
                        (entry.readers_since_write.empty() ||
                         entry.readers_since_write.back() != i)) {
                        entry.readers_since_write.push_back(i);
                    }
                }
                for (uint64_t const k : fp.writes) {
                    auto &entry = key_map[k];
                    entry.last_writer = static_cast<int64_t>(i);
                    entry.readers_since_write.clear();
                }
                {
                    auto &fee_entry = key_map[fee_acct_key];
                    fee_entry.last_writer = static_cast<int64_t>(i);
                    fee_entry.readers_since_write.clear();
                }
                if (enable_exec_gate_) {
                    for (uint64_t const k : fp.exec_writes) {
                        hard_last_writer[k] = i;
                    }
                    hard_last_writer[fee_bal_key] = i;
                    if (strict_account_exec_gate ||
                        (fp.exec_reads.empty() && fp.exec_writes.empty())) {
                        for (uint64_t const k : fp.writes) {
                            hard_last_writer[k] = i;
                        }
                        hard_last_writer[fee_acct_key] = i;
                    }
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

            for (uint64_t const k : fp.reads) {
                if (auto const it = key_map.find(k); it != key_map.end()) {
                    if (it->second.last_writer >= 0) {
                        add_dep(static_cast<uint32_t>(it->second.last_writer));
                    }
                }
            }

            for (uint64_t const k : fp.writes) {
                if (auto const it = key_map.find(k); it != key_map.end()) {
                    for (uint32_t const r : it->second.readers_since_write) {
                        add_dep(r);
                    }
                    if (it->second.last_writer >= 0) {
                        add_dep(static_cast<uint32_t>(it->second.last_writer));
                    }
                }
            }

            if (enable_exec_gate_) {
                if (!fp.exec_reads.empty() || !fp.exec_writes.empty()) {
                    for (uint64_t const k : fp.exec_reads) {
                        if (auto const it = hard_last_writer.find(k);
                            it != hard_last_writer.end()) {
                            add_exec_dep(it->second);
                        }
                    }
                    if (strict_account_exec_gate) {
                        for (uint64_t const k : fp.reads) {
                            if (is_account_conflict_key(k)) {
                                if (auto const it = hard_last_writer.find(k);
                                    it != hard_last_writer.end()) {
                                    add_exec_dep(it->second);
                                }
                            }
                        }
                        for (uint64_t const k : fp.writes) {
                            if (is_account_conflict_key(k)) {
                                if (auto const it = hard_last_writer.find(k);
                                    it != hard_last_writer.end()) {
                                    add_exec_dep(it->second);
                                }
                            }
                        }
                    }
                }
                else {
                    // Synthetic/unit-test footprints without explicit exec_*
                    // sets: treat commit RAW/WAW edges as exec edges.
                    for (uint64_t const k : fp.reads) {
                        if (auto const it = hard_last_writer.find(k);
                            it != hard_last_writer.end()) {
                            add_exec_dep(it->second);
                        }
                    }
                    for (uint64_t const k : fp.writes) {
                        if (auto const it = hard_last_writer.find(k);
                            it != hard_last_writer.end()) {
                            add_exec_dep(it->second);
                        }
                    }
                }
            }

            for (uint64_t const k : fp.reads) {
                auto &entry = key_map[k];
                if (entry.last_writer != static_cast<int64_t>(i) &&
                    (entry.readers_since_write.empty() ||
                     entry.readers_since_write.back() != i)) {
                    entry.readers_since_write.push_back(i);
                }
            }
            for (uint64_t const k : fp.writes) {
                auto &entry = key_map[k];
                entry.last_writer = static_cast<int64_t>(i);
                entry.readers_since_write.clear();
            }

            if (enable_exec_gate_) {
                for (uint64_t const k : fp.exec_writes) {
                    hard_last_writer[k] = i;
                }
                if (strict_account_exec_gate ||
                    (fp.exec_reads.empty() && fp.exec_writes.empty())) {
                    for (uint64_t const k : fp.writes) {
                        hard_last_writer[k] = i;
                    }
                }
            }
        }

        auto const num_deps = static_cast<uint32_t>(deps_buf.size());
        pending_deps_[i].store(num_deps, std::memory_order_relaxed);
        total_edges_ += num_deps;

        if (num_deps == 0u) {
            ++immediately_unblocked_;
            ready_promises_[i].set_value();
        }
        else {
            for (uint32_t const d : deps_buf) {
                dependents_[d].push_back(i);
            }
        }

        if (enable_exec_gate_) {
            auto const num_exec_deps =
                static_cast<uint32_t>(exec_deps_buf.size());
            pending_exec_deps_[i].store(
                num_exec_deps, std::memory_order_relaxed);
            total_exec_edges_ += num_exec_deps;
            if (num_exec_deps == 0u) {
                ++exec_immediately_unblocked_;
                exec_ready_promises_[i].set_value();
            }
            else {
                for (uint32_t const d : exec_deps_buf) {
                    exec_dependents_[d].push_back(i);
                }
            }
        }
        else {
            ++exec_immediately_unblocked_;
        }
    }

    if (txn_count > 0) {
        std::vector<uint32_t> heights(txn_count, 1u);
        for (uint32_t idx = txn_count; idx-- > 0;) {
            uint32_t h = 1u;
            for (uint32_t const dep : dependents_[idx]) {
                h = std::max(h, heights[dep] + 1u);
            }
            if (enable_exec_gate_) {
                for (uint32_t const dep : exec_dependents_[idx]) {
                    h = std::max(h, heights[dep] + 1u);
                }
            }
            heights[idx] = h;
            max_critical_path_ = std::max(max_critical_path_, h);
        }

        for (uint32_t i = 0; i < txn_count; ++i) {
            task_priorities_[i] =
                (static_cast<uint64_t>(max_critical_path_ - heights[i]) << 32) |
                static_cast<uint64_t>(i);
        }

        std::iota(execution_order_.begin(), execution_order_.end(), 0u);
        std::sort(
            execution_order_.begin(),
            execution_order_.end(),
            [this](uint32_t const a, uint32_t const b) noexcept {
                return task_priorities_[a] < task_priorities_[b];
            });
    }
}

void ParallelCommitSystem::on_tx_committed(uint32_t const i) noexcept
{
    MONAD_DEBUG_ASSERT(i < txn_count_);
    for (uint32_t const dep : dependents_[i]) {
        if (pending_deps_[dep].fetch_sub(1u, std::memory_order_acq_rel) == 1u) {
            ready_promises_[dep].set_value();
        }
    }
    if (enable_exec_gate_) {
        for (uint32_t const dep : exec_dependents_[i]) {
            if (pending_exec_deps_[dep].fetch_sub(
                    1u, std::memory_order_acq_rel) == 1u) {
                exec_ready_promises_[dep].set_value();
            }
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
    auto const txn_count = static_cast<uint32_t>(current_txs_.size());
    append_pod(io_buf_, current_block_);
    append_pod(io_buf_, txn_count);

    for (auto const &fp : current_txs_) {
        uint8_t flags = 0;
        if (fp.touches_fee_recipient) {
            flags |= FP_FLAG_TOUCHES_FEE;
        }
        if (fp.infinite || fp.reads.size() > UINT16_MAX ||
            fp.writes.size() > UINT16_MAX ||
            fp.exec_reads.size() > UINT16_MAX ||
            fp.exec_writes.size() > UINT16_MAX) {
            flags |= FP_FLAG_INFINITE;
            append_pod(io_buf_, flags);
            uint16_t const zero = 0;
            append_pod(io_buf_, zero);
            append_pod(io_buf_, zero);
            append_pod(io_buf_, zero);
            append_pod(io_buf_, zero);
            continue;
        }
        append_pod(io_buf_, flags);
        auto const n_reads = static_cast<uint16_t>(fp.reads.size());
        auto const n_writes = static_cast<uint16_t>(fp.writes.size());
        auto const n_exec_reads = static_cast<uint16_t>(fp.exec_reads.size());
        auto const n_exec_writes = static_cast<uint16_t>(fp.exec_writes.size());
        append_pod(io_buf_, n_reads);
        append_pod(io_buf_, n_writes);
        append_pod(io_buf_, n_exec_reads);
        append_pod(io_buf_, n_exec_writes);
        append_u64_vec(io_buf_, fp.reads);
        append_u64_vec(io_buf_, fp.writes);
        append_u64_vec(io_buf_, fp.exec_reads);
        append_u64_vec(io_buf_, fp.exec_writes);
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
        auto const blk_num = read_pod<uint64_t>(mapped_, mapped_size_, offset);
        MONAD_ASSERT_THROW(
            blk_num == start_block_ + b, "non-contiguous block in footprint file");
        auto const txn_count =
            read_pod<uint32_t>(mapped_, mapped_size_, offset);
        for (uint32_t i = 0; i < txn_count; ++i) {
            (void)read_pod<uint8_t>(mapped_, mapped_size_, offset);
            auto const n_reads =
                read_pod<uint16_t>(mapped_, mapped_size_, offset);
            auto const n_writes =
                read_pod<uint16_t>(mapped_, mapped_size_, offset);
            auto const n_exec_reads =
                read_pod<uint16_t>(mapped_, mapped_size_, offset);
            auto const n_exec_writes =
                read_pod<uint16_t>(mapped_, mapped_size_, offset);
            size_t const key_bytes =
                (static_cast<size_t>(n_reads) + static_cast<size_t>(n_writes) +
                 static_cast<size_t>(n_exec_reads) +
                 static_cast<size_t>(n_exec_writes)) *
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

bool IdealFootprintReader::load_block(
    uint64_t const block_number, uint32_t const expected_txn_count,
    std::vector<TxFootprint> &out) const
{
    if (block_number < start_block_ ||
        block_number >= start_block_ + block_offsets_.size()) {
        return false;
    }
    size_t offset =
        block_offsets_[static_cast<size_t>(block_number - start_block_)];
    auto const blk_num = read_pod<uint64_t>(mapped_, mapped_size_, offset);
    auto const txn_count = read_pod<uint32_t>(mapped_, mapped_size_, offset);
    MONAD_ASSERT(blk_num == block_number);
    MONAD_ASSERT_THROW(
        txn_count == expected_txn_count,
        "footprint file transaction count mismatch");

    out.clear();
    out.resize(txn_count);
    for (uint32_t i = 0; i < txn_count; ++i) {
        auto &fp = out[i];
        auto const flags = read_pod<uint8_t>(mapped_, mapped_size_, offset);
        auto const n_reads = read_pod<uint16_t>(mapped_, mapped_size_, offset);
        auto const n_writes = read_pod<uint16_t>(mapped_, mapped_size_, offset);
        auto const n_exec_reads =
            read_pod<uint16_t>(mapped_, mapped_size_, offset);
        auto const n_exec_writes =
            read_pod<uint16_t>(mapped_, mapped_size_, offset);
        fp.touches_fee_recipient = (flags & FP_FLAG_TOUCHES_FEE) != 0;
        fp.infinite = (flags & FP_FLAG_INFINITE) != 0;
        read_u64_vec(mapped_, mapped_size_, offset, n_reads, fp.reads);
        read_u64_vec(mapped_, mapped_size_, offset, n_writes, fp.writes);
        read_u64_vec(
            mapped_, mapped_size_, offset, n_exec_reads, fp.exec_reads);
        read_u64_vec(
            mapped_, mapped_size_, offset, n_exec_writes, fp.exec_writes);
    }
    return true;
}

std::string ParallelCommitRuntimeConfig::format_stats() const
{
    uint64_t const blks = blocks_executed.load(std::memory_order_relaxed);
    uint64_t const txs = txs_executed.load(std::memory_order_relaxed);
    if (blks == 0) {
        return "";
    }
    uint64_t const unblocked =
        txs_immediately_unblocked.load(std::memory_order_relaxed);
    uint64_t const exec_unblocked =
        txs_exec_immediately_unblocked.load(std::memory_order_relaxed);
    uint64_t const edges = total_dag_edges.load(std::memory_order_relaxed);
    uint64_t const exec_edges =
        total_exec_dag_edges.load(std::memory_order_relaxed);
    uint64_t const crit_sum =
        total_critical_path.load(std::memory_order_relaxed);
    uint64_t const fee_sync = fee_sync_txs.load(std::memory_order_relaxed);
    uint64_t const build_us =
        dag_build_ns.load(std::memory_order_relaxed) / 1'000u;
    double const unblocked_pct =
        txs > 0 ? (100.0 * static_cast<double>(unblocked) /
                   static_cast<double>(txs))
                : 0.0;
    double const exec_unblocked_pct =
        txs > 0 ? (100.0 * static_cast<double>(exec_unblocked) /
                   static_cast<double>(txs))
                : 0.0;
    double const avg_crit =
        blks > 0 ? (static_cast<double>(crit_sum) / static_cast<double>(blks))
                 : 0.0;
    return std::format(
        ", par_commit={{blks={}, txs={}, imm_unblocked={} ({:.2f}%), "
        "exec_imm={} ({:.2f}%), edges={}, exec_edges={}, avg_crit={:.2f}, "
        "fee_sync={}, dag_build={}us}}",
        blks,
        txs,
        unblocked,
        unblocked_pct,
        exec_unblocked,
        exec_unblocked_pct,
        edges,
        exec_edges,
        avg_crit,
        fee_sync,
        build_us);
}

ParallelCommitRuntimeConfig &parallel_commit_runtime_config() noexcept
{
    static ParallelCommitRuntimeConfig instance{};
    return instance;
}

ScopedParallelCommitConfig::ScopedParallelCommitConfig(
    bool const enabled, IdealFootprintReader const *const reader,
    IdealFootprintWriter *const writer, CustomFootprintProvider provider,
    bool const exec_gate)
{
    auto &cfg = parallel_commit_runtime_config();
    prev_enabled_ = cfg.enabled;
    prev_exec_gate_ = cfg.exec_gate;
    prev_reader_ = cfg.footprint_reader;
    prev_writer_ = cfg.footprint_writer;
    prev_provider_ = std::move(cfg.custom_provider);

    cfg.enabled = enabled;
    cfg.exec_gate = exec_gate;
    cfg.footprint_reader = reader;
    cfg.footprint_writer = writer;
    cfg.custom_provider = std::move(provider);
}

ScopedParallelCommitConfig::~ScopedParallelCommitConfig()
{
    auto &cfg = parallel_commit_runtime_config();
    cfg.enabled = prev_enabled_;
    cfg.exec_gate = prev_exec_gate_;
    cfg.footprint_reader = prev_reader_;
    cfg.footprint_writer = prev_writer_;
    cfg.custom_provider = std::move(prev_provider_);
}

MONAD_NAMESPACE_END
