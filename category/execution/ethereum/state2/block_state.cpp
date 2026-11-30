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

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/likely.h>
#include <category/core/log.hpp>
#include <category/core/monad_exception.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/fmt/bytes_fmt.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/db/db.hpp>
#include <category/execution/ethereum/parallel_commit_system.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/fmt/state_deltas_fmt.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/state3/account_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/types/incarnation.hpp>
#include <category/vm/code.hpp>
#include <category/vm/vm.hpp>

#include <ankerl/unordered_dense.h>

#include <quill/std/Optional.h>

#include <limits>
#include <memory>
#include <mutex>
#include <optional>
#include <utility>
#include <vector>

MONAD_NAMESPACE_BEGIN

BlockState::BlockState(Db &db, vm::VM &monad_vm)
    : db_{db}
    , vm_{monad_vm}
    , state_(std::make_unique<StateDeltas>())
{
}

std::optional<Account> BlockState::read_account(Address const &address)
{
    // block state
    {
        StateDeltas::const_accessor it{};
        MONAD_ASSERT(state_);
        if (MONAD_LIKELY(state_->find(it, address))) {
            return it->second.account.second;
        }
    }
    // database
    {
        auto const result = db_.read_account(address);
        StateDeltas::const_accessor it{};
        state_->emplace(
            it,
            address,
            StateDelta{.account = {result, result}, .storage = {}});
        return it->second.account.second;
    }
}

bytes32_t BlockState::read_storage(
    Address const &address, Incarnation const incarnation, bytes32_t const &key)
{
    bool read_storage = false;
    // block state
    {
        StateDeltas::const_accessor it{};
        MONAD_ASSERT(state_);
        MONAD_ASSERT(state_->find(it, address));
        auto const &account = it->second.account.second;
        if (!account || incarnation != account->incarnation) {
            return {};
        }
        auto const &storage = it->second.storage;
        {
            StorageDeltas::const_accessor it2{};
            if (MONAD_LIKELY(storage.find(it2, key))) {
                return it2->second.second;
            }
        }
        auto const &orig_account = it->second.account.first;
        if (orig_account && incarnation == orig_account->incarnation) {
            read_storage = true;
        }
    }
    // database
    {
        bytes32_t result{};
        if (read_storage) {
            result = db_.read_storage(address, incarnation, key);
        }
        StateDeltas::const_accessor it{};
        MONAD_ASSERT(state_->find(it, address));
        auto const &account = it->second.account.second;
        if (!account || incarnation != account->incarnation) {
            return result;
        }
        auto &storage = it->second.storage;
        {
            StorageDeltas::const_accessor it2{};
            storage.emplace(it2, key, std::make_pair(result, result));
            return it2->second.second;
        }
    }
}

vm::SharedVarcode BlockState::read_code(bytes32_t const &code_hash)
{
    // vm
    if (auto vcode = vm_.find_varcode(code_hash)) {
        return *vcode;
    }
    // block state
    {
        Code::const_accessor it{};
        if (code_.find(it, code_hash)) {
            return vm_.try_insert_varcode(code_hash, it->second);
        }
    }
    // database
    {
        auto const result = db_.read_code(code_hash);
        MONAD_ASSERT(result);
        MONAD_ASSERT_PRINTF(
            code_hash == NULL_HASH || result->size() != 0,
            "code_hash %s, code size %zu, block_number %lu",
            fmt::format("{}", code_hash).c_str(),
            result->size(),
            db_.get_block_number());
        return vm_.try_insert_varcode(code_hash, result);
    }
}

bool BlockState::try_read_account_cached(
    Address const &address, std::optional<Account> &out) const
{
    if (state_) {
        StateDeltas::const_accessor it{};
        if (state_->find(it, address)) {
            out = it->second.account.second;
            return true;
        }
    }
    return db_.try_read_account_cached(address, out);
}

bool BlockState::try_read_storage_cached(
    Address const &address, Incarnation const incarnation, bytes32_t const &key,
    bytes32_t &out) const
{
    if (state_) {
        StateDeltas::const_accessor it{};
        if (state_->find(it, address)) {
            auto const &account = it->second.account.second;
            if (!account || incarnation != account->incarnation) {
                out = {};
                return true;
            }
            StorageDeltas::const_accessor it2{};
            if (it->second.storage.find(it2, key)) {
                out = it2->second.second;
                return true;
            }
            auto const &orig_account = it->second.account.first;
            if (!orig_account || incarnation != orig_account->incarnation) {
                out = {};
                return true;
            }
        }
    }
    return db_.try_read_storage_cached(address, incarnation, key, out);
}

vm::SharedIntercode
BlockState::try_find_intercode_cached(bytes32_t const &code_hash) const
{
    if (code_hash == NULL_HASH) {
        return vm::make_shared_intercode({});
    }
    if (auto vcode = vm_.find_varcode(code_hash)) {
        return (*vcode)->intercode();
    }
    {
        Code::const_accessor it{};
        if (code_.find(it, code_hash)) {
            return it->second;
        }
    }
    return db_.try_read_code_cached(code_hash);
}

bool BlockState::check_prestate_guards(
    uint32_t const committed_tx,
    std::span<PrestateGuard const> const guards) const
{
    if (!state_) {
        return true;
    }
    for (auto const &g : guards) {
        if (g.max_tx_idx <= committed_tx) {
            continue;
        }
        StateDeltas::const_accessor it{};
        if (!state_->find(it, g.addr)) {
            continue;
        }
        auto const &acct = it->second.account.second;
        switch (g.kind) {
        case PrestateGuardKind::AccountDead:
            if (!is_dead(acct)) {
                return false;
            }
            break;
        case PrestateGuardKind::AccountSameCodeAndIncarnation:
            if (is_dead(acct) || acct->incarnation != g.expected_incarnation ||
                acct->code_hash != g.expected_hash_or_val) {
                return false;
            }
            break;
        case PrestateGuardKind::SlotUnchanged: {
            if (!acct.has_value() ||
                acct->incarnation != g.expected_incarnation) {
                return false;
            }
            StorageDeltas::const_accessor sit{};
            if (it->second.storage.find(sit, g.slot) &&
                sit->second.second != g.expected_hash_or_val) {
                return false;
            }
            break;
        }
        }
    }
    return true;
}

bool BlockState::can_merge(State &state) const
{
    MONAD_ASSERT(state_);
    auto const &original = state.original();
    for (auto &kv : original) {
        Address const &address = kv.first;
        OriginalAccountState const &account_state = kv.second;
        auto const &account = account_state.account_;
        auto const &storage = account_state.storage_;
        StateDeltas::const_accessor it{};
        MONAD_ASSERT(state_->find(it, address));
        if (account != it->second.account.second) {
            // RELAXED MERGE
            // try to fix original and current in `state` to match the block
            // state up until this transaction
            if (!state.try_fix_account_mismatch(
                    address, it->second.account.second)) {
                return false;
            }
        }
        // TODO account.has_value()???
        for (auto const &[key, value] : storage) {
            StorageDeltas::const_accessor it2{};
            if (it->second.storage.find(it2, key)) {
                if (value != it2->second.second) {
                    return false;
                }
            }
            else {
                if (value) {
                    return false;
                }
            }
        }
    }
    return true;
}

void BlockState::merge(State const &state)
{
    ankerl::unordered_dense::segmented_set<bytes32_t> code_hashes;

    auto const &original = state.original();
    auto const &current = state.current();
    for (auto const &[address, stack] : current) {
        MONAD_ASSERT(stack.size() == 1);
        MONAD_ASSERT(stack.version() == 0);
        auto const &account_state = stack.recent();
        if (auto const orig_it = original.find(address);
            orig_it != original.end() &&
            !is_account_modified(account_state, orig_it->second)) {
            continue;
        }
        auto const &account = account_state.account_;
        if (account.has_value()) {
            code_hashes.insert(account.value().code_hash);
        }
    }

    auto const &code = state.code();
    for (auto const &code_hash : code_hashes) {
        auto const it = code.find(code_hash);
        if (it == code.end()) {
            continue;
        }
        code_.emplace(code_hash, it->second->intercode()); // TODO try_emplace
    }

    MONAD_ASSERT(state_);
    for (auto const &[address, stack] : current) {
        auto const &account_state = stack.recent();
        auto const orig_it = original.find(address);
        if (orig_it != original.end() &&
            !is_account_modified(account_state, orig_it->second)) {
            continue;
        }
        auto const &account = account_state.account_;
        auto const &storage = account_state.storage_;
        if (account.has_value() && orig_it != original.end() &&
            orig_it->second.account_ == account &&
            !account_state.is_destructed() &&
            !orig_it->second.is_destructed()) {
            StateDeltas::const_accessor cit{};
            MONAD_ASSERT(state_->find(cit, address));
            MONAD_ASSERT(
                cit->second.account.second.has_value() &&
                cit->second.account.second->incarnation == account->incarnation);
            bool const same_incarnation =
                orig_it->second.account_.has_value() &&
                orig_it->second.account_->incarnation == account->incarnation;
            for (auto const &[key, value] : storage) {
                if (same_incarnation) {
                    if (auto const *const orig_val =
                            orig_it->second.storage_.find(key);
                        orig_val != nullptr && *orig_val == value) {
                        continue;
                    }
                }
                StorageDeltas::accessor it2{};
                if (cit->second.storage.find(it2, key)) {
                    it2->second.second = value;
                }
                else {
                    cit->second.storage.emplace(
                        key, std::make_pair(bytes32_t{}, value));
                }
            }
            continue;
        }
        StateDeltas::accessor it{};
        MONAD_ASSERT(state_->find(it, address));
        it->second.account.second = account;
        if (account.has_value()) {
            for (auto const &[key, value] : storage) {
                StorageDeltas::accessor it2{};
                if (it->second.storage.find(it2, key)) {
                    it2->second.second = value;
                }
                else {
                    it->second.storage.emplace(
                        key, std::make_pair(bytes32_t{}, value));
                }
            }
        }
        else {
            if (it->second.account.first.has_value()) {
                std::lock_guard<std::mutex> const lock{self_destruct_mutex_};
                auto const [iter, inserted] =
                    self_destruct_storage_reads_.try_emplace(address);
                if (inserted) {
                    for (auto const &kv : it->second.storage) {
                        iter->second.insert(kv.first);
                    }
                }
            }
            it->second.storage.clear();
        }
    }
}

void BlockState::init_parallel_fee_recipient(
    Address const &fee_recipient, uint64_t const block_number,
    size_t const txn_count)
{
    auto const init_acct = read_account(fee_recipient);
    fee_recipient_initially_dead_ = is_dead(init_acct);
    fee_recipient_immortal_eoa_ =
        init_acct.has_value() && init_acct->code_hash == NULL_HASH &&
        init_acct->nonce > 0;
    parallel_fee_enabled_ = true;
    multi_fee_recipients_mode_ = false;
    multi_fee_recipients_.clear();
    multi_fee_initially_dead_.clear();
    fee_recipient_ = fee_recipient;
    block_number_ = block_number;
    flushed_up_to_ = 0;
    fee_entries_.assign(txn_count, DeferredFeeEntry{});
}

void BlockState::init_parallel_fee_recipients(
    std::span<Address const> const fee_recipients, size_t const node_count)
{
    MONAD_ASSERT(!fee_recipients.empty());
    bool any_dead = false;
    bool all_immortal_eoa = true;
    multi_fee_recipients_.assign(fee_recipients.begin(), fee_recipients.end());
    multi_fee_initially_dead_.resize(multi_fee_recipients_.size(), 0u);
    for (size_t i = 0; i < multi_fee_recipients_.size(); ++i) {
        auto const init_acct = read_account(multi_fee_recipients_[i]);
        if (is_dead(init_acct)) {
            any_dead = true;
            multi_fee_initially_dead_[i] = 1u;
        }
        if (!(init_acct.has_value() && init_acct->code_hash == NULL_HASH &&
              init_acct->nonce > 0)) {
            all_immortal_eoa = false;
        }
    }
    fee_recipient_initially_dead_ = any_dead;
    fee_recipient_immortal_eoa_ = all_immortal_eoa;
    parallel_fee_enabled_ = true;
    multi_fee_recipients_mode_ = true;
    fee_recipient_ = multi_fee_recipients_.front();
    block_number_ = 0;
    flushed_up_to_ = 0;
    fee_entries_.assign(node_count, DeferredFeeEntry{});
}

void BlockState::set_footprint_writer(
    IdealFootprintWriter *const writer, Address const &fee_recipient)
{
    footprint_writer_ = writer;
    footprint_fee_recipient_ = fee_recipient;
    footprint_fee_initially_dead_ =
        writer != nullptr ? is_dead(read_account(fee_recipient)) : false;
}

void BlockState::record_deferred_fee(
    uint64_t const tx_index, uint256_t const &reward) noexcept
{
    MONAD_ASSERT(tx_index < fee_entries_.size());
    fee_entries_[tx_index] = DeferredFeeEntry{
        .value = reward,
        .recipient = fee_recipient_,
        .block_number = block_number_,
        .active = true};
}

void BlockState::record_deferred_fee(
    uint64_t const tx_index, uint256_t const &reward,
    Address const &recipient, uint64_t const block_number) noexcept
{
    MONAD_ASSERT(tx_index < fee_entries_.size());
    fee_entries_[tx_index] = DeferredFeeEntry{
        .value = reward,
        .recipient = recipient,
        .block_number = block_number,
        .active = true};
}

void BlockState::flush_fee_entries_up_to(uint64_t const limit)
{
    if (!parallel_fee_enabled_ || flushed_up_to_ >= limit) {
        return;
    }
    MONAD_ASSERT(limit <= fee_entries_.size());

    auto const apply_one = [&](StateDeltas::accessor &it,
                               Address const &recip,
                               uint64_t const blk_num,
                               uint64_t const k,
                               uint256_t const &val,
                               std::optional<Account> &acct) {
        if (!acct.has_value()) {
            if (val != 0) {
                acct = Account{
                    .balance = val,
                    .incarnation = Incarnation{blk_num, k + 1}};
            }
        }
        else {
            MONAD_ASSERT_THROW(
                std::numeric_limits<uint256_t>::max() - val >= acct->balance,
                "balance overflow");
            acct->balance += val;
            if (is_dead(acct)) {
                if (it->second.account.first.has_value()) {
                    std::lock_guard<std::mutex> const lock{
                        self_destruct_mutex_};
                    auto const [iter, inserted] =
                        self_destruct_storage_reads_.try_emplace(recip);
                    if (inserted) {
                        for (auto const &kv : it->second.storage) {
                            iter->second.insert(kv.first);
                        }
                    }
                }
                it->second.storage.clear();
                acct.reset();
            }
        }
    };

    if (!multi_fee_recipients_mode_) {
        StateDeltas::accessor it{};
        MONAD_ASSERT(state_->find(it, fee_recipient_));
        std::optional<Account> acct = it->second.account.second;
        for (uint64_t k = flushed_up_to_; k < limit; ++k) {
            auto const &entry = fee_entries_[k];
            if (!entry.active) {
                continue;
            }
            apply_one(it, fee_recipient_, block_number_, k, entry.value, acct);
        }
        it->second.account.second = acct;
        flushed_up_to_ = limit;
        return;
    }

    bool have_open = false;
    Address open_recip{};
    StateDeltas::accessor it{};
    std::optional<Account> acct{};
    for (uint64_t k = flushed_up_to_; k < limit; ++k) {
        auto const &entry = fee_entries_[k];
        if (!entry.active) {
            continue;
        }
        if (!have_open || entry.recipient != open_recip) {
            if (have_open) {
                it->second.account.second = acct;
                it.release();
            }
            open_recip = entry.recipient;
            MONAD_ASSERT(state_->find(it, open_recip));
            acct = it->second.account.second;
            have_open = true;
        }
        apply_one(
            it, open_recip, entry.block_number, k, entry.value, acct);
    }
    if (have_open) {
        it->second.account.second = acct;
    }
    flushed_up_to_ = limit;
}

void BlockState::mark_fee_flushed_through(uint64_t const next_index) noexcept
{
    MONAD_ASSERT(flushed_up_to_ + 1 == next_index);
    flushed_up_to_ = next_index;
}

BlockState::ReleasedState BlockState::release() &&
{
    return {
        std::move(state_),
        std::move(code_),
        std::move(self_destruct_storage_reads_)};
}

void BlockState::log_debug()
{
    MONAD_ASSERT(state_);
    LOG_DEBUG("State Deltas: {}", *state_);
    LOG_DEBUG("Code Deltas: {}", code_);
}

MONAD_NAMESPACE_END
