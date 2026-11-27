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

#pragma once

#include <category/core/address.hpp>
#include <category/core/config.hpp>

#include <boost/fiber/future/future.hpp>
#include <boost/fiber/future/promise.hpp>

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <functional>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <vector>

MONAD_NAMESPACE_BEGIN

struct BlockHeader;
struct Transaction;
class State;

struct TxFootprint
{
    bool infinite{true};
    bool touches_fee_recipient{false};
    // Accounts only read (R_i \ W_i), excluding fee_recipient unless touched
    std::vector<Address> reads{};
    // Accounts mutated (W_i), implicitly also read
    std::vector<Address> writes{};
};

TxFootprint extract_tx_footprint(
    State const &state, Address const &fee_recipient,
    bool had_fee_recipient_before_fee, bool merged);

class ParallelCommitSystem final
{
    uint32_t txn_count_{0};
    uint32_t immediately_unblocked_{0};
    uint32_t fee_sync_txs_{0};
    uint64_t total_edges_{0};

    std::unique_ptr<boost::fibers::promise<void>[]> ready_promises_{};
    std::unique_ptr<boost::fibers::future<void>[]> ready_futures_{};
    std::unique_ptr<std::atomic<uint32_t>[]> pending_deps_{};
    std::vector<std::vector<uint32_t>> dependents_{};
    std::vector<uint8_t> must_sync_fee_recipient_{};

public:
    ParallelCommitSystem(
        uint32_t txn_count, std::span<TxFootprint const> footprints);

    ParallelCommitSystem(ParallelCommitSystem const &) = delete;
    ParallelCommitSystem &operator=(ParallelCommitSystem const &) = delete;

    [[nodiscard]] boost::fibers::future<void> &
    ready_future(uint32_t const i) noexcept
    {
        return ready_futures_[i];
    }

    [[nodiscard]] bool is_ready(uint32_t const i) const noexcept
    {
        return pending_deps_[i].load(std::memory_order_acquire) == 0u;
    }

    [[nodiscard]] bool must_sync_fee_recipient(uint32_t const i) const noexcept
    {
        return must_sync_fee_recipient_[i] != 0;
    }

    void on_tx_committed(uint32_t i) noexcept;

    [[nodiscard]] uint32_t txn_count() const noexcept
    {
        return txn_count_;
    }

    [[nodiscard]] uint32_t immediately_unblocked() const noexcept
    {
        return immediately_unblocked_;
    }

    [[nodiscard]] uint32_t fee_sync_txs() const noexcept
    {
        return fee_sync_txs_;
    }

    [[nodiscard]] uint64_t total_edges() const noexcept
    {
        return total_edges_;
    }
};

class IdealFootprintWriter final
{
    int fd_{-1};
    uint64_t start_block_{0};
    uint64_t num_blocks_{0};
    uint64_t current_block_{0};
    std::vector<TxFootprint> current_txs_{};
    std::vector<uint8_t> io_buf_{};

    void write_header();

public:
    explicit IdealFootprintWriter(std::filesystem::path const &path);
    ~IdealFootprintWriter();

    IdealFootprintWriter(IdealFootprintWriter const &) = delete;
    IdealFootprintWriter &operator=(IdealFootprintWriter const &) = delete;

    void begin_block(uint64_t block_number, uint32_t txn_count);
    void record_tx(uint32_t tx_index, TxFootprint &&fp);
    void finish_block();
    void flush_header();
};

class IdealFootprintReader final
{
    int fd_{-1};
    uint8_t const *mapped_{nullptr};
    size_t mapped_size_{0};
    uint64_t start_block_{0};
    uint64_t num_blocks_{0};
    std::vector<size_t> block_offsets_{};

public:
    explicit IdealFootprintReader(std::filesystem::path const &path);
    ~IdealFootprintReader();

    IdealFootprintReader(IdealFootprintReader const &) = delete;
    IdealFootprintReader &operator=(IdealFootprintReader const &) = delete;

    [[nodiscard]] uint64_t start_block() const noexcept
    {
        return start_block_;
    }

    [[nodiscard]] uint64_t num_blocks() const noexcept
    {
        return num_blocks_;
    }

    bool load_block(
        uint64_t block_number, uint32_t expected_txn_count,
        std::vector<TxFootprint> &out) const;
};

using CustomFootprintProvider = std::function<std::vector<TxFootprint>(
    BlockHeader const &, std::span<Transaction const>,
    std::span<Address const>,
    std::span<std::vector<std::optional<Address>> const>)>;

struct ParallelCommitRuntimeConfig
{
    bool enabled{false};
    IdealFootprintReader const *footprint_reader{nullptr};
    IdealFootprintWriter *footprint_writer{nullptr};
    CustomFootprintProvider custom_provider{};

    std::atomic<uint64_t> blocks_executed{0};
    std::atomic<uint64_t> txs_executed{0};
    std::atomic<uint64_t> txs_immediately_unblocked{0};
    std::atomic<uint64_t> total_dag_edges{0};
    std::atomic<uint64_t> fee_sync_txs{0};
    std::atomic<uint64_t> dag_build_ns{0};

    void reset_stats() noexcept
    {
        blocks_executed.store(0, std::memory_order_relaxed);
        txs_executed.store(0, std::memory_order_relaxed);
        txs_immediately_unblocked.store(0, std::memory_order_relaxed);
        total_dag_edges.store(0, std::memory_order_relaxed);
        fee_sync_txs.store(0, std::memory_order_relaxed);
        dag_build_ns.store(0, std::memory_order_relaxed);
    }

    [[nodiscard]] std::string format_stats() const;
};

ParallelCommitRuntimeConfig &parallel_commit_runtime_config() noexcept;

class ScopedParallelCommitConfig final
{
    bool prev_enabled_;
    IdealFootprintReader const *prev_reader_;
    IdealFootprintWriter *prev_writer_;
    CustomFootprintProvider prev_provider_;

public:
    ScopedParallelCommitConfig(
        bool enabled, IdealFootprintReader const *reader = nullptr,
        IdealFootprintWriter *writer = nullptr,
        CustomFootprintProvider provider = {});
    ~ScopedParallelCommitConfig();

    ScopedParallelCommitConfig(ScopedParallelCommitConfig const &) = delete;
    ScopedParallelCommitConfig &
    operator=(ScopedParallelCommitConfig const &) = delete;
};

MONAD_NAMESPACE_END
