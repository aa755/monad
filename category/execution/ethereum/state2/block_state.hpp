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

#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/db/db.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/vm/vm.hpp>

#include <ankerl/unordered_dense.h>

#include <cstddef>
#include <cstdint>
#include <memory>
#include <mutex>
#include <span>
#include <vector>

MONAD_NAMESPACE_BEGIN

class State;
class ParallelCommitSystem;
class IdealFootprintWriter;
struct PrestateGuard;

using SelfDestructStorageReads = ankerl::unordered_dense::segmented_map<
    Address, ankerl::unordered_dense::segmented_set<bytes32_t>>;

class BlockState final
{
    struct DeferredFeeEntry
    {
        uint256_t value{0};
        Address recipient{};
        uint64_t block_number{0};
        bool active{false};
    };

    Db &db_;
    vm::VM &vm_;
    std::unique_ptr<StateDeltas> state_;
    Code code_;
    /// Storage slot reads done against a pre-state account before it got
    /// SELFDESTRUCTed in the same block. `merge()` clears
    /// `state_deltas[addr].storage` for destroyed accounts, which would
    /// erase these entries from the witness access set.
    ///
    /// Populated at most once per address — on the *first* SELFDESTRUCT
    /// — and only when the address had an account in pre-state. Later
    /// destructs in the same block can only target a within-block
    /// incarnation (which, by definition, has no pre-state storage), so
    /// the slots they wipe are not pre-state reads and must not be added.
    SelfDestructStorageReads self_destruct_storage_reads_;
    std::mutex self_destruct_mutex_{};

    bool parallel_fee_enabled_{false};
    bool multi_fee_recipients_mode_{false};
    bool fee_recipient_initially_dead_{false};
    bool fee_recipient_immortal_eoa_{false};
    Address fee_recipient_{};
    std::vector<Address> multi_fee_recipients_{};
    std::vector<uint8_t> multi_fee_initially_dead_{};
    uint64_t block_number_{0};
    uint64_t flushed_up_to_{0};
    std::vector<DeferredFeeEntry> fee_entries_{};
    ParallelCommitSystem *pcs_{nullptr};
    IdealFootprintWriter *footprint_writer_{nullptr};
    Address footprint_fee_recipient_{};
    bool footprint_fee_initially_dead_{false};

public:
    BlockState(Db &, vm::VM &);

    vm::VM &vm()
    {
        return vm_;
    }

    std::optional<Account> read_account(Address const &);

    bytes32_t read_storage(Address const &, Incarnation, bytes32_t const &key);

    vm::SharedVarcode read_code(bytes32_t const &);

    bool try_read_account_cached(
        Address const &, std::optional<Account> &) const;

    bool try_read_storage_cached(
        Address const &, Incarnation, bytes32_t const &key,
        bytes32_t &out) const;

    vm::SharedIntercode
    try_find_intercode_cached(bytes32_t const &code_hash) const;

    [[nodiscard]] bool can_read_cached_concurrently() const noexcept
    {
        return db_.can_read_cached_concurrently();
    }

    [[nodiscard]] bool check_prestate_guards(
        uint32_t committed_tx, std::span<PrestateGuard const> guards) const;

    bool can_merge(State &) const;

    void merge(State const &);

    void init_parallel_fee_recipient(
        Address const &fee_recipient, uint64_t block_number, size_t txn_count);

    void init_parallel_fee_recipients(
        std::span<Address const> fee_recipients, size_t node_count);

    [[nodiscard]] bool parallel_fee_enabled() const noexcept
    {
        return parallel_fee_enabled_;
    }

    [[nodiscard]] bool has_multi_fee_recipients() const noexcept
    {
        return multi_fee_recipients_mode_;
    }

    [[nodiscard]] std::span<Address const>
    multi_fee_recipients() const noexcept
    {
        return multi_fee_recipients_;
    }

    [[nodiscard]] bool fee_recipient_initially_dead() const noexcept
    {
        return fee_recipient_initially_dead_;
    }

    [[nodiscard]] bool
    is_fee_recipient_initially_dead(Address const &r) const noexcept
    {
        if (!multi_fee_recipients_mode_) {
            return fee_recipient_initially_dead_;
        }
        for (size_t i = 0; i < multi_fee_recipients_.size(); ++i) {
            if (multi_fee_recipients_[i] == r) {
                return multi_fee_initially_dead_[i] != 0u;
            }
        }
        return fee_recipient_initially_dead_;
    }

    [[nodiscard]] bool fee_recipient_immortal_eoa() const noexcept
    {
        return fee_recipient_immortal_eoa_;
    }

    [[nodiscard]] Address const &fee_recipient() const noexcept
    {
        return fee_recipient_;
    }

    void record_deferred_fee(uint64_t tx_index, uint256_t const &reward) noexcept;

    void record_deferred_fee(
        uint64_t tx_index, uint256_t const &reward, Address const &recipient,
        uint64_t block_number) noexcept;

    void flush_fee_entries_up_to(uint64_t limit);

    void mark_fee_flushed_through(uint64_t next_index) noexcept;

    void set_parallel_commit_system(ParallelCommitSystem *const pcs) noexcept
    {
        pcs_ = pcs;
    }

    [[nodiscard]] ParallelCommitSystem *parallel_commit_system() const noexcept
    {
        return pcs_;
    }

    void set_footprint_writer(
        IdealFootprintWriter *writer, Address const &fee_recipient);

    [[nodiscard]] IdealFootprintWriter *footprint_writer() const noexcept
    {
        return footprint_writer_;
    }

    [[nodiscard]] Address const &footprint_fee_recipient() const noexcept
    {
        return footprint_fee_recipient_;
    }

    [[nodiscard]] bool footprint_fee_initially_dead() const noexcept
    {
        return footprint_fee_initially_dead_;
    }

    struct ReleasedState
    {
        std::unique_ptr<StateDeltas> state;
        Code code;
        SelfDestructStorageReads self_destruct_storage_reads;
    };

    ReleasedState release() &&;

    void log_debug();
};

MONAD_NAMESPACE_END
