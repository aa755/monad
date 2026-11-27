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
#include <category/execution/ethereum/state3/account_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>

#include <ankerl/unordered_dense.h>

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
    constexpr char FOOTPRINT_FILE_MAGIC[8] = {
        'M', 'F', 'P', '_', 'R', 'W', '0', '1'};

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

TxFootprint extract_tx_footprint(
    State const &state, Address const &fee_recipient,
    bool const had_fee_recipient_before_fee, bool const merged)
{
    TxFootprint fp{};
    fp.infinite = false;
    fp.touches_fee_recipient = had_fee_recipient_before_fee;

    auto const &original = state.original();
    auto const &current = state.current();

    fp.reads.reserve(original.size());
    if (merged) {
        fp.writes.reserve(current.size());
    }

    for (auto const &[addr, orig_state] : original) {
        if (addr == fee_recipient) {
            if (!had_fee_recipient_before_fee) {
                continue;
            }
            fp.touches_fee_recipient = true;
        }

        bool modified = false;
        if (merged) {
            auto const curr_it = current.find(addr);
            if (curr_it != current.end()) {
                modified =
                    is_account_modified(curr_it->second.recent(), orig_state);
            }
        }

        if (modified) {
            fp.writes.push_back(addr);
        }
        else if (addr != fee_recipient) {
            fp.reads.push_back(addr);
        }
    }

    return fp;
}

ParallelCommitSystem::ParallelCommitSystem(
    uint32_t const txn_count, std::span<TxFootprint const> const footprints)
    : txn_count_{txn_count}
    , ready_promises_{std::make_unique<boost::fibers::promise<void>[]>(
          txn_count)}
    , ready_futures_{std::make_unique<boost::fibers::future<void>[]>(txn_count)}
    , pending_deps_{std::make_unique<std::atomic<uint32_t>[]>(txn_count)}
    , dependents_(txn_count)
    , must_sync_fee_recipient_(txn_count, 0u)
{
    MONAD_ASSERT(footprints.size() == txn_count);

    for (uint32_t i = 0; i < txn_count; ++i) {
        ready_futures_[i] = ready_promises_[i].get_future();
    }

    struct AddrAccessTrack
    {
        int64_t last_writer{-1};
        std::vector<uint32_t> readers_since_write{};
    };

    ankerl::unordered_dense::map<Address, AddrAccessTrack> addr_map;
    addr_map.reserve(static_cast<size_t>(txn_count) * 3u);

    std::vector<uint32_t> visited_stamp(txn_count, 0u);
    std::vector<uint32_t> deps_buf;
    deps_buf.reserve(64);

    int64_t last_inf = -1;
    int64_t last_prefix_barrier = -1;

    for (uint32_t i = 0; i < txn_count; ++i) {
        auto const &fp = footprints[i];
        uint32_t const stamp = i + 1u;
        deps_buf.clear();

        auto const add_dep = [&](uint32_t const dep) {
            MONAD_DEBUG_ASSERT(dep < i);
            if (visited_stamp[dep] != stamp) {
                visited_stamp[dep] = stamp;
                deps_buf.push_back(dep);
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
            }
            last_prefix_barrier = static_cast<int64_t>(i);

            if (fp.infinite) {
                last_inf = static_cast<int64_t>(i);
                addr_map.clear();
            }
            else {
                for (Address const &a : fp.reads) {
                    auto &entry = addr_map[a];
                    if (entry.last_writer != static_cast<int64_t>(i) &&
                        (entry.readers_since_write.empty() ||
                         entry.readers_since_write.back() != i)) {
                        entry.readers_since_write.push_back(i);
                    }
                }
                for (Address const &a : fp.writes) {
                    auto &entry = addr_map[a];
                    entry.last_writer = static_cast<int64_t>(i);
                    entry.readers_since_write.clear();
                }
            }
        }
        else {
            if (last_inf >= 0) {
                add_dep(static_cast<uint32_t>(last_inf));
            }

            for (Address const &a : fp.reads) {
                if (auto const it = addr_map.find(a); it != addr_map.end()) {
                    if (it->second.last_writer >= 0) {
                        add_dep(static_cast<uint32_t>(it->second.last_writer));
                    }
                }
            }

            for (Address const &a : fp.writes) {
                if (auto const it = addr_map.find(a); it != addr_map.end()) {
                    for (uint32_t const r : it->second.readers_since_write) {
                        add_dep(r);
                    }
                    if (it->second.last_writer >= 0) {
                        add_dep(static_cast<uint32_t>(it->second.last_writer));
                    }
                }
            }

            for (Address const &a : fp.reads) {
                auto &entry = addr_map[a];
                if (entry.last_writer != static_cast<int64_t>(i) &&
                    (entry.readers_since_write.empty() ||
                     entry.readers_since_write.back() != i)) {
                    entry.readers_since_write.push_back(i);
                }
            }
            for (Address const &a : fp.writes) {
                auto &entry = addr_map[a];
                entry.last_writer = static_cast<int64_t>(i);
                entry.readers_since_write.clear();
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
            fp.writes.size() > UINT16_MAX) {
            flags |= FP_FLAG_INFINITE;
            append_pod(io_buf_, flags);
            uint16_t const zero = 0;
            append_pod(io_buf_, zero);
            append_pod(io_buf_, zero);
            continue;
        }
        append_pod(io_buf_, flags);
        auto const n_reads = static_cast<uint16_t>(fp.reads.size());
        auto const n_writes = static_cast<uint16_t>(fp.writes.size());
        append_pod(io_buf_, n_reads);
        append_pod(io_buf_, n_writes);
        if (n_reads > 0) {
            size_t const off = io_buf_.size();
            size_t const bytes = static_cast<size_t>(n_reads) * sizeof(Address);
            io_buf_.resize(off + bytes);
            std::memcpy(io_buf_.data() + off, fp.reads.data(), bytes);
        }
        if (n_writes > 0) {
            size_t const off = io_buf_.size();
            size_t const bytes =
                static_cast<size_t>(n_writes) * sizeof(Address);
            io_buf_.resize(off + bytes);
            std::memcpy(io_buf_.data() + off, fp.writes.data(), bytes);
        }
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
            size_t const addr_bytes =
                (static_cast<size_t>(n_reads) + static_cast<size_t>(n_writes)) *
                sizeof(Address);
            MONAD_ASSERT_THROW(
                offset + addr_bytes <= mapped_size_,
                "truncated address array in footprint file");
            offset += addr_bytes;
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
        fp.touches_fee_recipient = (flags & FP_FLAG_TOUCHES_FEE) != 0;
        fp.infinite = (flags & FP_FLAG_INFINITE) != 0;
        if (n_reads > 0) {
            fp.reads.resize(n_reads);
            size_t const bytes = static_cast<size_t>(n_reads) * sizeof(Address);
            std::memcpy(fp.reads.data(), mapped_ + offset, bytes);
            offset += bytes;
        }
        if (n_writes > 0) {
            fp.writes.resize(n_writes);
            size_t const bytes =
                static_cast<size_t>(n_writes) * sizeof(Address);
            std::memcpy(fp.writes.data(), mapped_ + offset, bytes);
            offset += bytes;
        }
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
    uint64_t const edges = total_dag_edges.load(std::memory_order_relaxed);
    uint64_t const fee_sync = fee_sync_txs.load(std::memory_order_relaxed);
    uint64_t const build_us =
        dag_build_ns.load(std::memory_order_relaxed) / 1'000u;
    double const unblocked_pct =
        txs > 0 ? (100.0 * static_cast<double>(unblocked) /
                   static_cast<double>(txs))
                : 0.0;
    return std::format(
        ", par_commit={{blks={}, txs={}, imm_unblocked={} ({:.2f}%), "
        "edges={}, fee_sync={}, dag_build={}us}}",
        blks,
        txs,
        unblocked,
        unblocked_pct,
        edges,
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
    IdealFootprintWriter *const writer, CustomFootprintProvider provider)
{
    auto &cfg = parallel_commit_runtime_config();
    prev_enabled_ = cfg.enabled;
    prev_reader_ = cfg.footprint_reader;
    prev_writer_ = cfg.footprint_writer;
    prev_provider_ = std::move(cfg.custom_provider);

    cfg.enabled = enabled;
    cfg.footprint_reader = reader;
    cfg.footprint_writer = writer;
    cfg.custom_provider = std::move(provider);
}

ScopedParallelCommitConfig::~ScopedParallelCommitConfig()
{
    auto &cfg = parallel_commit_runtime_config();
    cfg.enabled = prev_enabled_;
    cfg.footprint_reader = prev_reader_;
    cfg.footprint_writer = prev_writer_;
    cfg.custom_provider = std::move(prev_provider_);
}

MONAD_NAMESPACE_END
