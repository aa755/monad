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
#include <category/core/fiber/fiber_group.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/int.hpp>
#include <category/core/likely.h>
#include <category/core/monad_exception.hpp>
#include <category/core/result.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/block_reward.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/fmt/transaction_fmt.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/units.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/dispatch_transaction.hpp>
#include <category/execution/ethereum/event/exec_event_ctypes.h>
#include <category/execution/ethereum/event/exec_event_recorder.hpp>
#include <category/execution/ethereum/event/record_txn_events.hpp>
#include <category/execution/ethereum/execute_block.hpp>
#include <category/execution/ethereum/execute_block_header.hpp>
#include <category/execution/ethereum/execute_transaction.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/parallel_commit_system.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/process_requests.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state3/state.hpp>
#include <category/execution/ethereum/static_footprint_analyzer.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/event_trace.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/ethereum/validate_block.hpp>
#include <category/execution/monad/staking/priority_fee.hpp>
#include <category/execution/monad/staking/util/constants.hpp>
#include <category/vm/evm/explicit_traits.hpp>
#include <category/vm/evm/traits.hpp>

#include <ankerl/unordered_dense.h>

#include <boost/fiber/future/promise.hpp>
#include <boost/outcome/try.hpp>

#include <quill/std/Optional.h>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <memory>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

MONAD_ANONYMOUS_NAMESPACE_BEGIN

using namespace monad::literals;

bool all_noop_state_tracers(
    std::span<std::unique_ptr<trace::StateTracer>> const tracers) noexcept
{
    for (auto const &t : tracers) {
        if (t != nullptr && !std::holds_alternative<std::monostate>(*t)) {
            return false;
        }
    }
    return true;
}

// EIP-4895
void process_withdrawal(
    State &state, std::optional<std::vector<Withdrawal>> const &withdrawals)
{
    if (withdrawals.has_value()) {
        for (auto const &withdrawal : withdrawals.value()) {
            state.add_to_balance(
                withdrawal.recipient, uint256_t{withdrawal.amount} * GWEI);
        }
    }
}

MONAD_ANONYMOUS_NAMESPACE_END

MONAD_NAMESPACE_BEGIN

std::vector<std::optional<Address>> recover_senders(
    std::span<Transaction const> const transactions,
    fiber::PriorityPool &priority_pool)
{
    std::vector<std::optional<Address>> senders{transactions.size()};

    std::shared_ptr<boost::fibers::promise<void>[]> promises{
        new boost::fibers::promise<void>[transactions.size()]};

    for (unsigned i = 0; i < transactions.size(); ++i) {
        priority_pool.submit(
            i,
            [i = i,
             promises = promises,
             &sender = senders[i],
             &transaction = transactions[i]] {
                sender = recover_sender(transaction);
                promises[i].set_value();
            });
    }

    for (unsigned i = 0; i < transactions.size(); ++i) {
        promises[i].get_future().wait();
    }

    return senders;
}

std::vector<std::vector<std::optional<Address>>> recover_authorities(
    std::span<Transaction const> const transactions,
    fiber::PriorityPool &priority_pool)
{
    std::vector<std::vector<std::optional<Address>>> authorities{
        transactions.size()};
    std::vector<std::shared_ptr<boost::fibers::promise<void>[]>> promises{
        transactions.size()};

    for (auto i = 0u; i < transactions.size(); ++i) {
        authorities[i] = std::vector<std::optional<Address>>{
            transactions[i].authorization_list.size()};
        promises[i] = std::shared_ptr<boost::fibers::promise<void>[]>{
            new boost::fibers::promise<void>[authorities[i].size()]};

        for (auto j = 0u; j < authorities[i].size(); ++j) {
            priority_pool.submit(
                i,
                [j = j,
                 auth_promises = promises[i],
                 &auth = authorities[i][j],
                 &auth_entry = transactions[i].authorization_list[j]]() {
                    auth = recover_authority(auth_entry);
                    auth_promises[j].set_value();
                });
        }
    }

    for (auto i = 0u; i < transactions.size(); ++i) {
        for (auto j = 0u; j < transactions[i].authorization_list.size(); ++j) {
            promises[i][j].get_future().wait();
        }
    }

    return authorities;
}

template <Traits traits>
Result<std::vector<Receipt>> execute_block_transactions(
    Chain const &chain, BlockHeader const &header,
    std::span<Transaction const> const transactions,
    std::span<Address const> const senders,
    std::span<std::vector<std::optional<Address>> const> const authorities,
    BlockState &block_state, BlockHashBuffer const &block_hash_buffer,
    fiber::FiberGroup &priority_pool, BlockMetrics &block_metrics,
    std::span<std::unique_ptr<CallTracerBase>> const call_tracers,
    std::span<std::unique_ptr<trace::StateTracer>> const state_tracers,
    ChainContext<traits> const &chain_ctx,
    ExecutionEventRecorder *const exec_recorder, bool const trace_transfers)
{
    MONAD_ASSERT(senders.size() == transactions.size());
    MONAD_ASSERT(senders.size() == call_tracers.size());
    MONAD_ASSERT(senders.size() == state_tracers.size());

    size_t const txn_count = transactions.size();
    Address const fee_recipient = traits::mip_11_active()
                                      ? staking::PRIORITY_FEE_DIST_ADDRESS
                                      : header.beneficiary;

    auto &pcfg = parallel_commit_runtime_config();
    IdealFootprintWriter *const fp_writer = pcfg.footprint_writer;

    struct FootprintWriterScopeReset
    {
        BlockState &bs;
        ~FootprintWriterScopeReset()
        {
            bs.set_footprint_writer(nullptr, Address{});
        }
    } const fw_reset{block_state};

    if (fp_writer != nullptr) {
        fp_writer->begin_block(header.number, static_cast<uint32_t>(txn_count));
        block_state.set_footprint_writer(fp_writer, fee_recipient);
    }

    std::shared_ptr<std::optional<Result<Receipt>>[]> const results{
        new std::optional<Result<Receipt>>[txn_count]};

    bool const use_parallel_commit =
        pcfg.enabled && fp_writer == nullptr && exec_recorder == nullptr &&
        all_noop_state_tracers(state_tracers);

    if (use_parallel_commit) {
        if (txn_count == 0) {
            block_metrics.tx_exec_time = std::chrono::microseconds{0};
            pcfg.blocks_executed.fetch_add(1u, std::memory_order_relaxed);
            return std::vector<Receipt>{};
        }

        auto const tx_exec_begin = std::chrono::steady_clock::now();

        static constexpr uint32_t LATCH_WAIT_BIT = 0x8000'0000u;
        static constexpr uint32_t LATCH_COUNT_MASK = ~LATCH_WAIT_BIT;
        struct BlockCompletionLatch
        {
            std::atomic<uint32_t> remaining;
            boost::fibers::mutex mtx{};
            boost::fibers::condition_variable cv{};

            void count_down() noexcept
            {
                uint32_t const prev =
                    remaining.fetch_sub(1u, std::memory_order_acq_rel);
                if (MONAD_UNLIKELY(prev == (LATCH_WAIT_BIT | 1u))) {
                    {
                        std::lock_guard<boost::fibers::mutex> const lk{mtx};
                    }
                    cv.notify_one();
                }
            }

            void wait() noexcept
            {
                if ((remaining.load(std::memory_order_acquire) &
                     LATCH_COUNT_MASK) == 0u) {
                    return;
                }
                std::unique_lock<boost::fibers::mutex> lk{mtx};
                uint32_t const prev =
                    remaining.fetch_or(LATCH_WAIT_BIT, std::memory_order_acq_rel);
                if ((prev & LATCH_COUNT_MASK) != 0u) {
                    cv.wait(lk, [this] {
                        return (remaining.load(std::memory_order_acquire) &
                                LATCH_COUNT_MASK) == 0u;
                    });
                }
            }
        };

        thread_local std::vector<TxFootprintView> footprint_views;
        thread_local std::vector<TxFootprint> owned_footprints;
        thread_local std::vector<PrestateGuard> prestate_guards;
        prestate_guards.clear();

        struct ColdTarget
        {
            Address addr{};
            uint32_t first_idx{0};
        };
        thread_local std::vector<ColdTarget> cold_targets;
        cold_targets.clear();

        if (pcfg.static_summaries != nullptr) {
            for (uint32_t i = 0; i < txn_count; ++i) {
                if (!transactions[i].to.has_value()) {
                    continue;
                }
                Address const &to = *transactions[i].to;
                std::optional<Account> tmp;
                bool need = false;
                if (!block_state.try_read_account_cached(to, tmp)) {
                    if (transactions[i].data.empty()) {
                        need = true;
                    }
                }
                else if (tmp.has_value() && tmp->code_hash != NULL_HASH) {
                    auto const *const cs =
                        pcfg.static_summaries->find(tmp->code_hash);
                    if (cs == nullptr) {
                        if (!pcfg.static_summaries->has_async_workers() &&
                            block_state.try_find_intercode_cached(
                                tmp->code_hash) == nullptr) {
                            need = true;
                        }
                    }
                    else if (
                        pcfg.static_summaries->abstract_pe_enabled() &&
                        pcfg.static_summaries->find_pe_artifact(
                            tmp->code_hash) == nullptr &&
                        block_state.try_find_intercode_cached(tmp->code_hash) ==
                            nullptr) {
                        auto const &td = transactions[i].data;
                        bool const sel_inf =
                            (td.size() >= 1u && td.size() < 4u) ||
                            cs->summaries[cs->lookup_calldata_idx(
                                              {td.data(), td.size()})]
                                .is_infinite;
                        if (sel_inf) {
                            need = true;
                        }
                    }
                }
                if (need) {
                    bool dup = false;
                    for (auto const &ct : cold_targets) {
                        if (ct.addr == to) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) {
                        cold_targets.push_back(ColdTarget{to, i});
                    }
                }
            }
        }

        block_state.init_parallel_fee_recipient(
            fee_recipient, header.number, txn_count);

        bool const enable_dyn_promo =
            pcfg.dynamic_promotion &&
            (pcfg.static_summaries != nullptr ||
             pcfg.footprint_reader != nullptr ||
             static_cast<bool>(pcfg.custom_provider));

        bool const pipeline_dag =
            !pcfg.exec_gate && !pcfg.custom_provider &&
            block_state.can_read_cached_concurrently();

        auto const compute_footprints_onto_views = [&]() -> bool {
            bool fallback_to_ideal = false;
            if (pcfg.custom_provider) {
                owned_footprints = pcfg.custom_provider(
                    header, transactions, senders, authorities);
                MONAD_ASSERT(owned_footprints.size() == txn_count);
                footprint_views.resize(txn_count);
                for (size_t i = 0; i < txn_count; ++i) {
                    footprint_views[i] = TxFootprintView{
                        .infinite = owned_footprints[i].infinite,
                        .touches_fee_recipient =
                            owned_footprints[i].touches_fee_recipient,
                        .reads = owned_footprints[i].reads,
                        .writes = owned_footprints[i].writes};
                }
            }
            else if (pcfg.static_summaries != nullptr) {
                BlockStaticEnv const static_env{
                    .chain_id = chain.get_chain_id(),
                    .is_monad_chain = ::monad::is_monad_trait_v<traits>,
                    .eip_3651_active = traits::eip_3651_active(),
                    .eip_6780_active = traits::eip_6780_active(),
                    .eip_7702_active = traits::eip_7702_active(),
                    .eip_8246_active = traits::eip_8246_active(),
                    .eip_2935_active = traits::eip_2935_active(),
                    .is_pure_precompile = &::monad::is_eth_precompile<traits>,
                    .fee_recipient = fee_recipient};
                instantiate_block_static_footprints(
                    *pcfg.static_summaries,
                    block_state,
                    header,
                    static_env,
                    transactions,
                    senders,
                    authorities,
                    owned_footprints,
                    pcfg.static_stats,
                    &prestate_guards);
                MONAD_ASSERT(owned_footprints.size() == txn_count);

                if (pcfg.verify_ideal_reader != nullptr) {
                    thread_local std::vector<TxFootprintView> ideal_views;
                    if (pcfg.verify_ideal_reader->load_block_views(
                            header.number,
                            static_cast<uint32_t>(txn_count),
                            ideal_views)) {
                        uint64_t const viol =
                            verify_static_footprints_against_ideal(
                                header.number,
                                transactions,
                                owned_footprints,
                                ideal_views,
                                prestate_guards);
                        if (pcfg.static_stats != nullptr) {
                            pcfg.static_stats->verified_blocks.fetch_add(
                                1u, std::memory_order_relaxed);
                            pcfg.static_stats->verified_txs.fetch_add(
                                txn_count, std::memory_order_relaxed);
                            pcfg.static_stats->soundness_violations.fetch_add(
                                viol, std::memory_order_relaxed);
                        }
                        if (viol > 0) {
                            footprint_views = ideal_views;
                            prestate_guards.clear();
                            fallback_to_ideal = true;
                        }
                    }
                }

                if (!fallback_to_ideal) {
                    footprint_views.resize(txn_count);
                    for (size_t i = 0; i < txn_count; ++i) {
                        footprint_views[i] = TxFootprintView{
                            .infinite = owned_footprints[i].infinite,
                            .touches_fee_recipient =
                                owned_footprints[i].touches_fee_recipient,
                            .reads = owned_footprints[i].reads,
                            .writes = owned_footprints[i].writes};
                    }
                }
            }
            else if (
                pcfg.footprint_reader == nullptr ||
                !pcfg.footprint_reader->load_block_views(
                    header.number,
                    static_cast<uint32_t>(txn_count),
                    footprint_views)) {
                footprint_views.assign(
                    txn_count, TxFootprintView{.infinite = true});
            }
            MONAD_ASSERT(footprint_views.size() == txn_count);
            return fallback_to_ideal;
        };

        std::optional<ParallelCommitSystem> pcs_storage;
        uint64_t dag_ns = 0;
        if (pipeline_dag) {
            pcs_storage.emplace(
                static_cast<uint32_t>(txn_count),
                ParallelCommitSystem::DeferDagInitTag{},
                block_state.fee_recipient_immortal_eoa());
        }
        else {
            if (!cold_targets.empty()) {
                BlockCompletionLatch prewarm_latch{
                    .remaining = static_cast<uint32_t>(cold_targets.size())};
                for (auto const &ct : cold_targets) {
                    priority_pool.submit(
                        ct.first_idx,
                        [addr = ct.addr,
                         &block_state,
                         summaries = pcfg.static_summaries,
                         &prewarm_latch]() {
                            auto const acct = block_state.read_account(addr);
                            if (acct.has_value() &&
                                acct->code_hash != NULL_HASH) {
                                bool const need_sum =
                                    !summaries->has_async_workers() &&
                                    summaries->find(acct->code_hash) == nullptr;
                                bool const need_pe =
                                    summaries->abstract_pe_enabled() &&
                                    summaries->find_pe_artifact(
                                        acct->code_hash) == nullptr;
                                if ((need_sum || need_pe) &&
                                    block_state.try_find_intercode_cached(
                                        acct->code_hash) == nullptr) {
                                    (void)block_state.read_code(
                                        acct->code_hash);
                                }
                            }
                            prewarm_latch.count_down();
                        });
                }
                prewarm_latch.wait();
            }

            bool const fallback_to_ideal = compute_footprints_onto_views();
            auto const dag_begin = std::chrono::steady_clock::now();
            pcs_storage.emplace(
                static_cast<uint32_t>(txn_count),
                std::span<TxFootprintView const>{
                    footprint_views.data(), txn_count},
                fee_recipient,
                pcfg.exec_gate,
                /*strict_account_exec_gate=*/false,
                block_state.fee_recipient_initially_dead(),
                block_state.fee_recipient_immortal_eoa(),
                prestate_guards,
                enable_dyn_promo);
            dag_ns = static_cast<uint64_t>(
                std::chrono::duration_cast<std::chrono::nanoseconds>(
                    std::chrono::steady_clock::now() - dag_begin)
                    .count());

            if (pcfg.static_summaries != nullptr &&
                pcfg.static_stats != nullptr &&
                (pcfg.verify_ideal_reader != nullptr ||
                 pcfg.verify_live_state) &&
                !fallback_to_ideal) {
                if (pcfg.verify_ideal_reader == nullptr) {
                    pcfg.static_stats->verified_blocks.fetch_add(
                        1u, std::memory_order_relaxed);
                    pcfg.static_stats->verified_txs.fetch_add(
                        txn_count, std::memory_order_relaxed);
                }
                pcs_storage->enable_live_verification(
                    std::span<TxFootprintView const>{
                        footprint_views.data(), txn_count},
                    pcfg.static_stats);
            }
        }

        ParallelCommitSystem &pcs = *pcs_storage;
        block_state.set_parallel_commit_system(&pcs);

        struct PcsScopeReset
        {
            BlockState &bs;
            ~PcsScopeReset()
            {
                bs.set_parallel_commit_system(nullptr);
            }
        } const pcs_reset{block_state};

        // Dummy already-satisfied future passed to ExecuteTransaction signature;
        // actual commit barrier uses pcs.wait_for_commit_ready(i) lock-freely.
        boost::fibers::promise<void> dummy_ready_promise{};
        dummy_ready_promise.set_value();
        boost::fibers::future<void> dummy_ready_future =
            dummy_ready_promise.get_future();

        std::vector<std::exception_ptr> exceptions(txn_count, nullptr);
        BlockCompletionLatch completion_latch{
            .remaining = static_cast<uint32_t>(txn_count)};

        BlockCompletionLatch pipeline_prewarm_latch{
            .remaining = pipeline_dag
                             ? static_cast<uint32_t>(cold_targets.size())
                             : 0u};
        if (pipeline_dag && !cold_targets.empty()) {
            for (auto const &ct : cold_targets) {
                priority_pool.submit(
                    0u,
                    [addr = ct.addr,
                     &block_state,
                     summaries = pcfg.static_summaries,
                     &pipeline_prewarm_latch]() {
                        auto const acct = block_state.read_account(addr);
                        if (acct.has_value() &&
                            acct->code_hash != NULL_HASH) {
                            bool const need_sum =
                                !summaries->has_async_workers() &&
                                summaries->find(acct->code_hash) == nullptr;
                            bool const need_pe =
                                summaries->abstract_pe_enabled() &&
                                summaries->find_pe_artifact(acct->code_hash) ==
                                    nullptr;
                            if ((need_sum || need_pe) &&
                                block_state.try_find_intercode_cached(
                                    acct->code_hash) == nullptr) {
                                (void)block_state.read_code(acct->code_hash);
                            }
                        }
                        pipeline_prewarm_latch.count_down();
                    });
            }
        }

        struct ParallelExecCtx
        {
            Chain const &chain;
            BlockHeader const &header;
            std::span<Transaction const> transactions;
            std::span<Address const> senders;
            std::span<std::vector<std::optional<Address>> const> authorities;
            BlockState &block_state;
            BlockHashBuffer const &block_hash_buffer;
            BlockMetrics &block_metrics;
            std::span<std::unique_ptr<CallTracerBase>> call_tracers;
            std::span<std::unique_ptr<trace::StateTracer>> state_tracers;
            ChainContext<traits> const &chain_ctx;
            ExecutionEventRecorder *exec_recorder;
            bool trace_transfers;
            std::optional<Result<Receipt>> *results;
            std::exception_ptr *exceptions;
            ParallelCommitSystem *pcs;
            boost::fibers::future<void> *dummy_future;
            BlockCompletionLatch *latch;
        } const exec_ctx{
            .chain = chain,
            .header = header,
            .transactions = transactions,
            .senders = senders,
            .authorities = authorities,
            .block_state = block_state,
            .block_hash_buffer = block_hash_buffer,
            .block_metrics = block_metrics,
            .call_tracers = call_tracers,
            .state_tracers = state_tracers,
            .chain_ctx = chain_ctx,
            .exec_recorder = exec_recorder,
            .trace_transfers = trace_transfers,
            .results = results.get(),
            .exceptions = exceptions.data(),
            .pcs = &pcs,
            .dummy_future = &dummy_ready_future,
            .latch = &completion_latch};

        uint64_t const prio_off =
            (pipeline_dag && !cold_targets.empty()) ? 1u : 0u;
        auto const submit_tx = [&](uint32_t const i) {
            auto task = [ctx = &exec_ctx, i]() {
                std::exception_ptr current_exception = nullptr;
                try {
                    if (!ctx->pcs->is_exec_ready(i)) {
                        // Pre-warm cold sender / recipient / EIP-2930 access
                        // list over io_uring in parallel while waiting on RAW
                        // predecessors!
                        auto const &tx = ctx->transactions[i];
                        (void)ctx->block_state.read_account(ctx->senders[i]);
                        if (tx.to.has_value()) {
                            (void)ctx->block_state.read_account(*tx.to);
                        }
                        for (auto const &ae : tx.access_list) {
                            auto const acct =
                                ctx->block_state.read_account(ae.a);
                            if (acct.has_value()) {
                                for (auto const &k : ae.keys) {
                                    (void)ctx->block_state.read_storage(
                                        ae.a, acct->incarnation, k);
                                }
                            }
                        }
                        ctx->pcs->wait_for_exec_ready(i);
                    }
                    record_txn_marker_event(
                        ctx->exec_recorder, MONAD_EXEC_TXN_PERF_EVM_ENTER, i);
                    ctx->results[i] = dispatch_transaction<traits>(
                        ctx->chain,
                        i,
                        ctx->transactions[i],
                        ctx->senders[i],
                        ctx->authorities[i],
                        ctx->header,
                        ctx->block_hash_buffer,
                        ctx->block_state,
                        ctx->block_metrics,
                        *ctx->dummy_future,
                        *ctx->call_tracers[i],
                        *ctx->state_tracers[i],
                        ctx->chain_ctx,
                        ctx->exec_recorder,
                        ctx->trace_transfers);
                    if (ctx->results[i]->has_error()) {
                        record_txn_error_event(
                            ctx->exec_recorder, i, ctx->results[i]->error());
                    }
                    record_txn_marker_event(
                        ctx->exec_recorder, MONAD_EXEC_TXN_PERF_EVM_EXIT, i);
                }
                catch (...) {
                    current_exception = std::current_exception();
                }

                if (MONAD_UNLIKELY(current_exception)) {
                    ctx->pcs->wait_for_commit_ready(i);
                    ctx->exceptions[i] = current_exception;
                }
                else if (
                    !ctx->pcs->serial_fallback_active() &&
                    !ctx->block_state.fee_recipient_immortal_eoa() &&
                    ctx->pcs->must_sync_fee_recipient(i) &&
                    MONAD_UNLIKELY(is_dead(ctx->block_state.read_account(
                        ctx->block_state.fee_recipient())))) {
                    ctx->pcs->activate_serial_fallback(i + 1u);
                }
                ctx->pcs->on_tx_committed(i);
                ctx->latch->count_down();
            };
            static_assert(sizeof(task) <= 2 * sizeof(void *));
            uint64_t const prio =
                pipeline_dag ? (static_cast<uint64_t>(i) + prio_off)
                             : pcs.submit_priority(i);
            priority_pool.submit(prio, std::move(task));
        };

        // FiberGroup::channel_ has bounded capacity (1024). In pipeline_dag
        // mode, worker fibers wait on dag_ready until finish_deferred_init(),
        // so cap pre-DAG submissions below channel capacity to avoid deadlock.
        uint32_t const initial_batch =
            pipeline_dag
                ? std::min<uint32_t>(
                      static_cast<uint32_t>(txn_count),
                      std::min<uint32_t>(priority_pool.num_fibers(), 512u))
                : static_cast<uint32_t>(txn_count);
        for (uint32_t i = 0; i < initial_batch; ++i) {
            submit_tx(i);
        }

        if (pipeline_dag) {
            try {
                if (!cold_targets.empty()) {
                    pipeline_prewarm_latch.wait();
                }
                bool const fallback_to_ideal = compute_footprints_onto_views();
                std::span<TxFootprintView const> live_views{};
                StaticFootprintStats *live_stats = nullptr;
                if (pcfg.static_summaries != nullptr &&
                    pcfg.static_stats != nullptr &&
                    (pcfg.verify_ideal_reader != nullptr ||
                     pcfg.verify_live_state) &&
                    !fallback_to_ideal) {
                    if (pcfg.verify_ideal_reader == nullptr) {
                        pcfg.static_stats->verified_blocks.fetch_add(
                            1u, std::memory_order_relaxed);
                        pcfg.static_stats->verified_txs.fetch_add(
                            txn_count, std::memory_order_relaxed);
                    }
                    live_views = std::span<TxFootprintView const>{
                        footprint_views.data(), txn_count};
                    live_stats = pcfg.static_stats;
                }

                auto const dag_begin = std::chrono::steady_clock::now();
                pcs.finish_deferred_init(
                    std::span<TxFootprintView const>{
                        footprint_views.data(), txn_count},
                    fee_recipient,
                    block_state.fee_recipient_initially_dead(),
                    block_state.fee_recipient_immortal_eoa(),
                    prestate_guards,
                    enable_dyn_promo,
                    live_views,
                    live_stats);
                dag_ns = static_cast<uint64_t>(
                    std::chrono::duration_cast<std::chrono::nanoseconds>(
                        std::chrono::steady_clock::now() - dag_begin)
                        .count());
            }
            catch (...) {
                pipeline_prewarm_latch.wait();
                pcs.abort_deferred_init();
                for (uint32_t i = initial_batch; i < txn_count; ++i) {
                    completion_latch.count_down();
                }
                completion_latch.wait();
                throw;
            }
            for (uint32_t i = initial_batch; i < txn_count; ++i) {
                submit_tx(i);
            }
        }

        completion_latch.wait();
        block_metrics.tx_exec_time =
            std::chrono::duration_cast<std::chrono::microseconds>(
                std::chrono::steady_clock::now() - tx_exec_begin);

        for (size_t i = 0; i < txn_count; ++i) {
            if (MONAD_UNLIKELY(exceptions[i] != nullptr)) {
                std::rethrow_exception(exceptions[i]);
            }
        }

        block_state.flush_fee_entries_up_to(txn_count);

        pcfg.blocks_executed.fetch_add(1u, std::memory_order_relaxed);
        pcfg.txs_executed.fetch_add(txn_count, std::memory_order_relaxed);
        pcfg.txs_immediately_unblocked.fetch_add(
            pcs.immediately_unblocked(), std::memory_order_relaxed);
        pcfg.txs_exec_immediately_unblocked.fetch_add(
            pcs.exec_immediately_unblocked(), std::memory_order_relaxed);
        pcfg.total_dag_edges.fetch_add(
            pcs.total_edges(), std::memory_order_relaxed);
        pcfg.total_exec_dag_edges.fetch_add(
            pcs.total_exec_edges(), std::memory_order_relaxed);
        pcfg.fee_sync_txs.fetch_add(
            pcs.fee_sync_txs(), std::memory_order_relaxed);
        pcfg.promoted_inf_txs.fetch_add(
            pcs.promoted_inf_txs(), std::memory_order_relaxed);
        pcfg.demoted_txs.fetch_add(
            pcs.demoted_txs(), std::memory_order_relaxed);
        pcfg.dag_build_ns.fetch_add(dag_ns, std::memory_order_relaxed);
        if (pcs.serial_fallback_active()) {
            pcfg.serial_fallback_blocks.fetch_add(
                1u, std::memory_order_relaxed);
        }
    }
    else {
        if (txn_count > 0 && pcfg.static_summaries != nullptr &&
            pcfg.verify_ideal_reader != nullptr) {
            thread_local std::vector<TxFootprint> seq_static_fps;
            thread_local std::vector<TxFootprintView> seq_ideal_views;
            thread_local std::vector<PrestateGuard> seq_guards;
            BlockStaticEnv const static_env{
                .chain_id = chain.get_chain_id(),
                .is_monad_chain = ::monad::is_monad_trait_v<traits>,
                .eip_3651_active = traits::eip_3651_active(),
                .eip_6780_active = traits::eip_6780_active(),
                .eip_7702_active = traits::eip_7702_active(),
                .eip_8246_active = traits::eip_8246_active(),
                .eip_2935_active = traits::eip_2935_active(),
                .is_pure_precompile = &::monad::is_eth_precompile<traits>,
                .fee_recipient = fee_recipient};
            instantiate_block_static_footprints(
                *pcfg.static_summaries,
                block_state,
                header,
                static_env,
                transactions,
                senders,
                authorities,
                seq_static_fps,
                pcfg.static_stats,
                &seq_guards);
            if (pcfg.verify_ideal_reader->load_block_views(
                    header.number,
                    static_cast<uint32_t>(txn_count),
                    seq_ideal_views)) {
                uint64_t const viol = verify_static_footprints_against_ideal(
                    header.number,
                    transactions,
                    seq_static_fps,
                    seq_ideal_views,
                    seq_guards);
                if (pcfg.static_stats != nullptr) {
                    pcfg.static_stats->verified_blocks.fetch_add(
                        1u, std::memory_order_relaxed);
                    pcfg.static_stats->verified_txs.fetch_add(
                        txn_count, std::memory_order_relaxed);
                    pcfg.static_stats->soundness_violations.fetch_add(
                        viol, std::memory_order_relaxed);
                }
            }
        }
        std::shared_ptr<boost::fibers::promise<void>[]> promises{
            new boost::fibers::promise<void>[txn_count + 1]};
        std::shared_ptr<boost::fibers::future<void>[]> futures{
            new boost::fibers::future<void>[txn_count + 1]};
        for (auto i = 0u; i < txn_count + 1; ++i) {
            futures[i] = promises[i].get_future();
        }
        promises[0].set_value();

        auto const tx_exec_begin = std::chrono::steady_clock::now();
        for (unsigned i = 0; i < txn_count; ++i) {
            priority_pool.submit(
                i,
                [&chain = chain,
                 i = i,
                 results = results,
                 promises = promises,
                 futures = futures,
                 &transaction = transactions[i],
                 &sender = senders[i],
                 &authorities = authorities[i],
                 &header = header,
                 &block_hash_buffer = block_hash_buffer,
                 &block_state,
                 &block_metrics,
                 &call_tracer = *call_tracers[i],
                 &state_tracer = *state_tracers[i],
                 &chain_ctx = chain_ctx,
                 exec_recorder = exec_recorder,
                 trace_transfers = trace_transfers] {
                    record_txn_marker_event(
                        exec_recorder, MONAD_EXEC_TXN_PERF_EVM_ENTER, i);
                    std::exception_ptr current_exception = nullptr;
                    try {
                        results[i] = dispatch_transaction<traits>(
                            chain,
                            i,
                            transaction,
                            sender,
                            authorities,
                            header,
                            block_hash_buffer,
                            block_state,
                            block_metrics,
                            futures[i],
                            call_tracer,
                            state_tracer,
                            chain_ctx,
                            exec_recorder,
                            trace_transfers);
                        if (results[i]->has_error()) {
                            record_txn_error_event(
                                exec_recorder, i, results[i]->error());
                        }
                        record_txn_marker_event(
                            exec_recorder, MONAD_EXEC_TXN_PERF_EVM_EXIT, i);
                    }
                    catch (...) {
                        current_exception = std::current_exception();
                    }

                    // Call `promises[i + 1].set_{exception,value}` as the last
                    // thing, signalling that this transaction has finished.
                    if (MONAD_UNLIKELY(current_exception)) {
                        // An exception occurred during the execution of this
                        // transaction. We must wait on the predecessor
                        // transaction here to maintain the invariant that
                        // execution of every transaction has finished before
                        // processing the results. We wait here rather than
                        // inside the catch block, because Boost Fiber does not
                        // support suspending within an exception handler.
                        futures[i].wait();
                        promises[i + 1].set_exception(current_exception);
                    }
                    else {
                        promises[i + 1].set_value();
                    }
                });
        }

        auto const last = static_cast<ptrdiff_t>(txn_count);
        futures[last].get();
        block_metrics.tx_exec_time =
            std::chrono::duration_cast<std::chrono::microseconds>(
                std::chrono::steady_clock::now() - tx_exec_begin);
    }

    std::vector<Receipt> retvals;
    retvals.reserve(txn_count);
    for (unsigned i = 0; i < txn_count; ++i) {
        MONAD_ASSERT_THROW(
            results[i].has_value(), "missing transaction result");
        if (MONAD_UNLIKELY(results[i].value().has_error())) {
            LOG_ERROR(
                "tx {} {} validation failed: {}",
                i,
                transactions[i],
                results[i].value().assume_error().message().c_str());
        }
        BOOST_OUTCOME_TRY(auto retval, std::move(results[i].value()));
        retvals.push_back(std::move(retval));
    }

    if (fp_writer != nullptr) {
        fp_writer->finish_block();
    }

    // YP eq. 22
    uint64_t cumulative_gas_used = 0;
    for (auto &receipt : retvals) {
        cumulative_gas_used += receipt.gas_used;
        receipt.gas_used = cumulative_gas_used;
    }

    return retvals;
}

template <Traits traits>
Result<std::vector<Receipt>> execute_block(
    Chain const &chain, Block const &block,
    std::span<Address const> const senders,
    std::span<std::vector<std::optional<Address>> const> const authorities,
    BlockState &block_state, BlockHashBuffer const &block_hash_buffer,
    fiber::FiberGroup &priority_pool, BlockMetrics &block_metrics,
    std::span<std::unique_ptr<CallTracerBase>> const call_tracers,
    std::span<std::unique_ptr<trace::StateTracer>> const state_tracers,
    trace::StateTracer &system_call_state_tracer,
    ChainContext<traits> const &chain_ctx,
    ExecutionEventRecorder *const exec_recorder, bool const trace_transfers)
{
    static_assert(traits::evm_rev() >= MONAD_ETH_SPURIOUS_DRAGON);

    TRACE_BLOCK_EVENT(StartBlock);

    MONAD_ASSERT(senders.size() == block.transactions.size());
    MONAD_ASSERT(senders.size() == call_tracers.size());
    MONAD_ASSERT(senders.size() == state_tracers.size());

    execute_block_header<traits>(block_state, block.header, exec_recorder);

    BOOST_OUTCOME_TRY(
        auto const retvals,
        execute_block_transactions<traits>(
            chain,
            block.header,
            block.transactions,
            senders,
            authorities,
            block_state,
            block_hash_buffer,
            priority_pool,
            block_metrics,
            call_tracers,
            state_tracers,
            chain_ctx,
            exec_recorder,
            trace_transfers));

    State state{
        block_state, Incarnation{block.header.number, Incarnation::LAST_TX}};

    if constexpr (traits::eip_4895_active()) {
        process_withdrawal(state, block.withdrawals);
    }

    if constexpr (traits::eip_7685_active()) {
        MONAD_ASSERT_THROW(
            block.header.requests_hash.has_value(),
            "block header must have requests hash when EIP-7685 is active");
        BOOST_OUTCOME_TRY(
            auto const computed_requests_hash,
            process_requests<traits>(
                chain,
                state,
                block_hash_buffer,
                block.header,
                system_call_state_tracer,
                chain_ctx,
                retvals));
        if (MONAD_UNLIKELY(
                computed_requests_hash != block.header.requests_hash.value())) {
            return BlockError::InvalidRequestsHash;
        }
    }

    if constexpr (traits::eip_7928_active()) {
        MONAD_ASSERT_THROW(
            block.header.block_access_list_hash.has_value(),
            "block header must have block access list hash when EIP-7928 is "
            "active");
        // TODO(EIP-7928) compute and validate hash
    }

    apply_block_reward<traits>(state, block);

    // TODO: move to execute_monad_block
    if constexpr (traits::mip_11_active()) {
        staking::distribute_priority_fees(state);
    }

    state.destruct_touched_dead();

    MONAD_ASSERT_THROW(
        block_state.can_merge(state), "block state cannot be merged");
    block_state.merge(state);
    record_account_access_events(
        exec_recorder, MONAD_ACCT_ACCESS_BLOCK_EPILOGUE, state);

    return retvals;
}

template <Traits traits>
Result<std::vector<Receipt>> execute_superblock(
    Chain const &chain, std::span<Block const> const blocks,
    std::span<std::vector<Address> const> const all_senders,
    std::span<std::vector<std::vector<std::optional<Address>>> const> const
        all_authorities,
    BlockState &block_state, BlockHashBuffer const &block_hash_buffer,
    fiber::FiberGroup &priority_pool, BlockMetrics &block_metrics,
    std::span<std::vector<std::unique_ptr<CallTracerBase>>> const
        all_call_tracers,
    std::span<std::vector<std::unique_ptr<trace::StateTracer>>> const
        all_state_tracers,
    trace::StateTracer &system_call_state_tracer,
    ChainContext<traits> const &chain_ctx,
    ExecutionEventRecorder *const exec_recorder, bool const trace_transfers)
{
    static_assert(traits::evm_rev() >= MONAD_ETH_SPURIOUS_DRAGON);

    size_t const num_subblocks = blocks.size();
    MONAD_ASSERT(num_subblocks > 0);
    MONAD_ASSERT(all_senders.size() == num_subblocks);
    MONAD_ASSERT(all_authorities.size() == num_subblocks);
    MONAD_ASSERT(all_call_tracers.size() == num_subblocks);
    MONAD_ASSERT(all_state_tracers.size() == num_subblocks);

    struct NodeDesc
    {
        uint32_t subblock{0};
        uint32_t local_tx{0};
        bool is_epilogue{false};
    };

    std::vector<NodeDesc> nodes;
    size_t total_txs = 0;
    bool all_noop = true;
    for (size_t j = 0; j < num_subblocks; ++j) {
        size_t const n = blocks[j].transactions.size();
        MONAD_ASSERT(all_senders[j].size() == n);
        MONAD_ASSERT(all_authorities[j].size() == n);
        MONAD_ASSERT(all_call_tracers[j].size() == n);
        MONAD_ASSERT(all_state_tracers[j].size() == n);
        if (!all_noop_state_tracers(all_state_tracers[j])) {
            all_noop = false;
        }
        total_txs += n;
    }
    size_t const total_nodes = total_txs + num_subblocks;
    nodes.reserve(total_nodes);
    for (uint32_t j = 0; j < num_subblocks; ++j) {
        uint32_t const n = static_cast<uint32_t>(blocks[j].transactions.size());
        for (uint32_t i = 0; i < n; ++i) {
            nodes.push_back(
                NodeDesc{.subblock = j, .local_tx = i, .is_epilogue = false});
        }
        nodes.push_back(
            NodeDesc{.subblock = j, .local_tx = 0, .is_epilogue = true});
    }

    auto &pcfg = parallel_commit_runtime_config();
    bool const use_parallel_commit =
        pcfg.enabled && pcfg.footprint_writer == nullptr &&
        exec_recorder == nullptr && all_noop &&
        !traits::eip_4788_active() && !traits::eip_2935_active() &&
        !traits::eip_7685_active() && !traits::mip_11_active();

    std::shared_ptr<std::optional<Result<Receipt>>[]> const results{
        new std::optional<Result<Receipt>>[total_nodes]};

    if (use_parallel_commit) {
        auto const tx_exec_begin = std::chrono::steady_clock::now();

        static constexpr uint32_t LATCH_WAIT_BIT = 0x8000'0000u;
        static constexpr uint32_t LATCH_COUNT_MASK = ~LATCH_WAIT_BIT;
        struct SuperblockLatch
        {
            std::atomic<uint32_t> remaining;
            boost::fibers::mutex mtx{};
            boost::fibers::condition_variable cv{};

            void count_down() noexcept
            {
                uint32_t const prev =
                    remaining.fetch_sub(1u, std::memory_order_acq_rel);
                if (MONAD_UNLIKELY(prev == (LATCH_WAIT_BIT | 1u))) {
                    {
                        std::lock_guard<boost::fibers::mutex> const lk{mtx};
                    }
                    cv.notify_one();
                }
            }

            void wait() noexcept
            {
                if ((remaining.load(std::memory_order_acquire) &
                     LATCH_COUNT_MASK) == 0u) {
                    return;
                }
                std::unique_lock<boost::fibers::mutex> lk{mtx};
                uint32_t const prev = remaining.fetch_or(
                    LATCH_WAIT_BIT, std::memory_order_acq_rel);
                if ((prev & LATCH_COUNT_MASK) != 0u) {
                    cv.wait(lk, [this] {
                        return (remaining.load(std::memory_order_acquire) &
                                LATCH_COUNT_MASK) == 0u;
                    });
                }
            }
        };

        std::vector<Address> all_fee_recipients;
        all_fee_recipients.reserve(num_subblocks);
        for (size_t j = 0; j < num_subblocks; ++j) {
            Address const r = blocks[j].header.beneficiary;
            if (std::find(
                    all_fee_recipients.begin(), all_fee_recipients.end(), r) ==
                all_fee_recipients.end()) {
                all_fee_recipients.push_back(r);
            }
        }
        block_state.init_parallel_fee_recipients(
            all_fee_recipients, total_nodes);

        thread_local std::vector<TxFootprintView> footprint_views;
        thread_local std::vector<TxFootprint> owned_footprints;
        thread_local std::vector<TxFootprint> owned_epilogue_fps;
        thread_local std::vector<PrestateGuard> prestate_guards;
        prestate_guards.clear();

        struct ColdTarget
        {
            Address addr{};
            uint32_t first_idx{0};
        };
        thread_local std::vector<ColdTarget> cold_targets;
        thread_local ankerl::unordered_dense::set<Address> cold_seen;
        cold_targets.clear();
        cold_seen.clear();

        if (pcfg.static_summaries != nullptr) {
            for (uint32_t g = 0; g < total_nodes; ++g) {
                if (nodes[g].is_epilogue) {
                    continue;
                }
                auto const &tx =
                    blocks[nodes[g].subblock].transactions[nodes[g].local_tx];
                if (!tx.to.has_value()) {
                    continue;
                }
                Address const &to = *tx.to;
                if (cold_seen.contains(to)) {
                    continue;
                }
                std::optional<Account> tmp;
                bool need = false;
                if (!block_state.try_read_account_cached(to, tmp)) {
                    if (tx.data.empty()) {
                        need = true;
                    }
                }
                else if (tmp.has_value() && tmp->code_hash != NULL_HASH) {
                    auto const *const cs =
                        pcfg.static_summaries->find(tmp->code_hash);
                    if (cs == nullptr) {
                        if (!pcfg.static_summaries->has_async_workers() &&
                            block_state.try_find_intercode_cached(
                                tmp->code_hash) == nullptr) {
                            need = true;
                        }
                    }
                    else if (
                        pcfg.static_summaries->abstract_pe_enabled() &&
                        pcfg.static_summaries->find_pe_artifact(
                            tmp->code_hash) == nullptr &&
                        block_state.try_find_intercode_cached(tmp->code_hash) ==
                            nullptr) {
                        bool const sel_inf =
                            (tx.data.size() >= 1u && tx.data.size() < 4u) ||
                            cs->summaries[cs->lookup_calldata_idx(
                                              {tx.data.data(), tx.data.size()})]
                                .is_infinite;
                        if (sel_inf) {
                            need = true;
                        }
                    }
                }
                if (need) {
                    cold_seen.insert(to);
                    cold_targets.push_back(ColdTarget{to, g});
                }
            }
        }

        bool const enable_dyn_promo =
            pcfg.dynamic_promotion &&
            (pcfg.static_summaries != nullptr ||
             pcfg.footprint_reader != nullptr);

        bool const pipeline_dag =
            !pcfg.exec_gate && !pcfg.custom_provider &&
            block_state.can_read_cached_concurrently();

        auto const build_epilogue_fp = [&](size_t const j,
                                           TxFootprint &efp) {
            efp.touches_fee_recipient = false;
            efp.has_wildcard_storage = false;
            efp.reads.clear();
            efp.writes.clear();
            bool const is_barrier = !blocks[j].ommers.empty() ||
                                    traits::evm_rev() < MONAD_ETH_PARIS;
            if (is_barrier) {
                efp.infinite = true;
                return;
            }
            efp.infinite = false;
            if constexpr (traits::eip_4895_active()) {
                if (blocks[j].withdrawals.has_value()) {
                    for (auto const &w : *blocks[j].withdrawals) {
                        efp.writes.push_back(hash_account_key(w.recipient));
                        efp.writes.push_back(
                            hash_acct_bal_exact_key(w.recipient));
                        if (std::find(
                                all_fee_recipients.begin(),
                                all_fee_recipients.end(),
                                w.recipient) != all_fee_recipients.end()) {
                            efp.touches_fee_recipient = true;
                        }
                    }
                }
            }
            if (efp.touches_fee_recipient) {
                for (Address const &r : all_fee_recipients) {
                    efp.writes.push_back(hash_account_key(r));
                    efp.writes.push_back(hash_acct_bal_exact_key(r));
                }
            }
        };

        auto const compute_footprints_onto_views = [&]() {
            if (pcfg.static_summaries != nullptr) {
                std::vector<SuperblockSubBlockInput> sb_inputs(num_subblocks);
                for (size_t j = 0; j < num_subblocks; ++j) {
                    std::span<Withdrawal const> w_span{};
                    if constexpr (traits::eip_4895_active()) {
                        if (blocks[j].withdrawals.has_value()) {
                            w_span = *blocks[j].withdrawals;
                        }
                    }
                    sb_inputs[j] = SuperblockSubBlockInput{
                        .header = &blocks[j].header,
                        .env =
                            BlockStaticEnv{
                                .chain_id = chain.get_chain_id(),
                                .is_monad_chain =
                                    ::monad::is_monad_trait_v<traits>,
                                .eip_3651_active = traits::eip_3651_active(),
                                .eip_6780_active = traits::eip_6780_active(),
                                .eip_7702_active = traits::eip_7702_active(),
                                .eip_8246_active = traits::eip_8246_active(),
                                .eip_2935_active = traits::eip_2935_active(),
                                .is_pure_precompile =
                                    &::monad::is_eth_precompile<traits>,
                                .fee_recipient = blocks[j].header.beneficiary,
                                .extra_fee_recipients = all_fee_recipients},
                        .transactions = blocks[j].transactions,
                        .senders = all_senders[j],
                        .authorities = all_authorities[j],
                        .withdrawals = w_span,
                        .epilogue_is_barrier =
                            (!blocks[j].ommers.empty() ||
                             traits::evm_rev() < MONAD_ETH_PARIS)};
                }
                instantiate_superblock_static_footprints(
                    *pcfg.static_summaries,
                    block_state,
                    sb_inputs,
                    all_fee_recipients,
                    owned_footprints,
                    pcfg.static_stats,
                    &prestate_guards);
                MONAD_ASSERT(owned_footprints.size() == total_nodes);
                footprint_views.resize(total_nodes);
                for (size_t g = 0; g < total_nodes; ++g) {
                    footprint_views[g] = TxFootprintView{
                        .infinite = owned_footprints[g].infinite,
                        .touches_fee_recipient =
                            owned_footprints[g].touches_fee_recipient,
                        .reads = owned_footprints[g].reads,
                        .writes = owned_footprints[g].writes};
                }
            }
            else if (pcfg.footprint_reader != nullptr) {
                owned_epilogue_fps.resize(num_subblocks);
                footprint_views.clear();
                footprint_views.reserve(total_nodes);

                struct FeeKeyPair
                {
                    Address addr;
                    uint64_t meta_k;
                    uint64_t bal_k;
                };
                std::vector<FeeKeyPair> fee_key_pairs;
                fee_key_pairs.reserve(all_fee_recipients.size());
                for (Address const &r : all_fee_recipients) {
                    fee_key_pairs.push_back(FeeKeyPair{
                        .addr = r,
                        .meta_k = canonical_commit_key(hash_account_key(r)),
                        .bal_k =
                            canonical_commit_key(hash_acct_bal_exact_key(r))});
                }

                thread_local std::vector<TxFootprintView> sub_views;
                for (size_t j = 0; j < num_subblocks; ++j) {
                    uint32_t const n_tx =
                        static_cast<uint32_t>(blocks[j].transactions.size());
                    Address const &own_fee = blocks[j].header.beneficiary;
                    if (pcfg.footprint_reader->load_block_views(
                            blocks[j].header.number, n_tx, sub_views)) {
                        for (uint32_t i = 0; i < n_tx; ++i) {
                            TxFootprintView v = sub_views[i];
                            if (!v.infinite && !v.touches_fee_recipient) {
                                auto const touches_other_fee =
                                    [&](uint64_t const raw_k) noexcept {
                                        uint64_t const ck =
                                            canonical_commit_key(raw_k);
                                        for (auto const &fk : fee_key_pairs) {
                                            if (fk.addr != own_fee &&
                                                (ck == fk.meta_k ||
                                                 ck == fk.bal_k)) {
                                                return true;
                                            }
                                        }
                                        return false;
                                    };
                                for (uint64_t const k : v.reads) {
                                    if (touches_other_fee(k)) {
                                        v.touches_fee_recipient = true;
                                        break;
                                    }
                                }
                                if (!v.touches_fee_recipient) {
                                    for (uint64_t const k : v.writes) {
                                        if (touches_other_fee(k)) {
                                            v.touches_fee_recipient = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            footprint_views.push_back(v);
                        }
                    }
                    else {
                        for (uint32_t i = 0; i < n_tx; ++i) {
                            footprint_views.push_back(
                                TxFootprintView{.infinite = true});
                        }
                    }
                    build_epilogue_fp(j, owned_epilogue_fps[j]);
                    footprint_views.push_back(TxFootprintView{
                        .infinite = owned_epilogue_fps[j].infinite,
                        .touches_fee_recipient =
                            owned_epilogue_fps[j].touches_fee_recipient,
                        .reads = owned_epilogue_fps[j].reads,
                        .writes = owned_epilogue_fps[j].writes});
                }
            }
            else {
                footprint_views.assign(
                    total_nodes, TxFootprintView{.infinite = true});
            }
            MONAD_ASSERT(footprint_views.size() == total_nodes);
        };

        std::optional<ParallelCommitSystem> pcs_storage;
        uint64_t dag_ns = 0;
        if (pipeline_dag) {
            pcs_storage.emplace(
                static_cast<uint32_t>(total_nodes),
                ParallelCommitSystem::DeferDagInitTag{},
                block_state.fee_recipient_immortal_eoa());
        }
        else {
            if (!cold_targets.empty()) {
                SuperblockLatch prewarm_latch{
                    .remaining = static_cast<uint32_t>(cold_targets.size())};
                for (auto const &ct : cold_targets) {
                    priority_pool.submit(
                        ct.first_idx,
                        [addr = ct.addr,
                         &block_state,
                         summaries = pcfg.static_summaries,
                         &prewarm_latch]() {
                            auto const acct = block_state.read_account(addr);
                            if (acct.has_value() &&
                                acct->code_hash != NULL_HASH) {
                                bool const need_sum =
                                    !summaries->has_async_workers() &&
                                    summaries->find(acct->code_hash) == nullptr;
                                bool const need_pe =
                                    summaries->abstract_pe_enabled() &&
                                    summaries->find_pe_artifact(
                                        acct->code_hash) == nullptr;
                                if ((need_sum || need_pe) &&
                                    block_state.try_find_intercode_cached(
                                        acct->code_hash) == nullptr) {
                                    (void)block_state.read_code(
                                        acct->code_hash);
                                }
                            }
                            prewarm_latch.count_down();
                        });
                }
                prewarm_latch.wait();
            }

            compute_footprints_onto_views();
            auto const dag_begin = std::chrono::steady_clock::now();
            pcs_storage.emplace(
                static_cast<uint32_t>(total_nodes),
                std::span<TxFootprintView const>{
                    footprint_views.data(), total_nodes},
                all_fee_recipients.front(),
                pcfg.exec_gate,
                /*strict_account_exec_gate=*/false,
                block_state.fee_recipient_initially_dead(),
                block_state.fee_recipient_immortal_eoa(),
                prestate_guards,
                enable_dyn_promo,
                all_fee_recipients);
            dag_ns = static_cast<uint64_t>(
                std::chrono::duration_cast<std::chrono::nanoseconds>(
                    std::chrono::steady_clock::now() - dag_begin)
                    .count());

            if (pcfg.static_summaries != nullptr &&
                pcfg.static_stats != nullptr && pcfg.verify_live_state) {
                pcfg.static_stats->verified_blocks.fetch_add(
                    num_subblocks, std::memory_order_relaxed);
                pcfg.static_stats->verified_txs.fetch_add(
                    total_txs, std::memory_order_relaxed);
                pcs_storage->enable_live_verification(
                    std::span<TxFootprintView const>{
                        footprint_views.data(), total_nodes},
                    pcfg.static_stats);
            }
        }

        ParallelCommitSystem &pcs = *pcs_storage;
        block_state.set_parallel_commit_system(&pcs);

        struct PcsScopeReset
        {
            BlockState &bs;
            ~PcsScopeReset()
            {
                bs.set_parallel_commit_system(nullptr);
            }
        } const pcs_reset{block_state};

        boost::fibers::promise<void> dummy_ready_promise{};
        dummy_ready_promise.set_value();
        boost::fibers::future<void> dummy_ready_future =
            dummy_ready_promise.get_future();

        std::vector<std::exception_ptr> exceptions(total_nodes, nullptr);
        SuperblockLatch completion_latch{
            .remaining = static_cast<uint32_t>(total_nodes)};

        SuperblockLatch pipeline_prewarm_latch{
            .remaining = pipeline_dag
                             ? static_cast<uint32_t>(cold_targets.size())
                             : 0u};
        if (pipeline_dag && !cold_targets.empty()) {
            for (auto const &ct : cold_targets) {
                priority_pool.submit(
                    0u,
                    [addr = ct.addr,
                     &block_state,
                     summaries = pcfg.static_summaries,
                     &pipeline_prewarm_latch]() {
                        auto const acct = block_state.read_account(addr);
                        if (acct.has_value() &&
                            acct->code_hash != NULL_HASH) {
                            bool const need_sum =
                                !summaries->has_async_workers() &&
                                summaries->find(acct->code_hash) == nullptr;
                            bool const need_pe =
                                summaries->abstract_pe_enabled() &&
                                summaries->find_pe_artifact(acct->code_hash) ==
                                    nullptr;
                            if ((need_sum || need_pe) &&
                                block_state.try_find_intercode_cached(
                                    acct->code_hash) == nullptr) {
                                (void)block_state.read_code(acct->code_hash);
                            }
                        }
                        pipeline_prewarm_latch.count_down();
                    });
            }
        }

        struct SuperblockExecCtx
        {
            Chain const &chain;
            std::span<Block const> blocks;
            std::span<std::vector<Address> const> all_senders;
            std::span<std::vector<std::vector<std::optional<Address>>> const>
                all_authorities;
            std::span<NodeDesc const> nodes;
            BlockState &block_state;
            BlockHashBuffer const &block_hash_buffer;
            BlockMetrics &block_metrics;
            std::span<std::vector<std::unique_ptr<CallTracerBase>>>
                all_call_tracers;
            std::span<std::vector<std::unique_ptr<trace::StateTracer>>>
                all_state_tracers;
            ChainContext<traits> const &chain_ctx;
            ExecutionEventRecorder *exec_recorder;
            bool trace_transfers;
            std::optional<Result<Receipt>> *results;
            std::exception_ptr *exceptions;
            ParallelCommitSystem *pcs;
            boost::fibers::future<void> *dummy_future;
            SuperblockLatch *latch;
        } const exec_ctx{
            .chain = chain,
            .blocks = blocks,
            .all_senders = all_senders,
            .all_authorities = all_authorities,
            .nodes = nodes,
            .block_state = block_state,
            .block_hash_buffer = block_hash_buffer,
            .block_metrics = block_metrics,
            .all_call_tracers = all_call_tracers,
            .all_state_tracers = all_state_tracers,
            .chain_ctx = chain_ctx,
            .exec_recorder = exec_recorder,
            .trace_transfers = trace_transfers,
            .results = results.get(),
            .exceptions = exceptions.data(),
            .pcs = &pcs,
            .dummy_future = &dummy_ready_future,
            .latch = &completion_latch};

        uint64_t const prio_off =
            (pipeline_dag && !cold_targets.empty()) ? 1u : 0u;
        auto const submit_node = [&](uint32_t const g) {
            auto task = [ctx = &exec_ctx, g]() {
                std::exception_ptr current_exception = nullptr;
                auto const desc = ctx->nodes[g];
                try {
                    if (desc.is_epilogue) {
                        ctx->pcs->wait_for_commit_ready(g);
                        if (ctx->pcs->must_sync_fee_recipient(g)) {
                            ctx->block_state.flush_fee_entries_up_to(g);
                        }
                        auto const &blk = ctx->blocks[desc.subblock];
                        State state{
                            ctx->block_state,
                            Incarnation{
                                blk.header.number, Incarnation::LAST_TX}};
                        if constexpr (traits::eip_4895_active()) {
                            process_withdrawal(state, blk.withdrawals);
                        }
                        apply_block_reward<traits>(state, blk);
                        state.destruct_touched_dead();
                        MONAD_ASSERT_THROW(
                            ctx->block_state.can_merge(state),
                            "superblock epilogue block state cannot be merged");
                        ctx->block_state.merge(state);
                        ctx->pcs->check_and_demote_guards_after_merge(
                            g, state, ctx->block_state);
                        if (ctx->pcs->must_sync_fee_recipient(g)) {
                            ctx->block_state.mark_fee_flushed_through(g + 1u);
                        }
                    }
                    else {
                        auto const &blk = ctx->blocks[desc.subblock];
                        auto const &tx = blk.transactions[desc.local_tx];
                        auto const &sender =
                            ctx->all_senders[desc.subblock][desc.local_tx];
                        if (!ctx->pcs->is_exec_ready(g)) {
                            (void)ctx->block_state.read_account(sender);
                            if (tx.to.has_value()) {
                                (void)ctx->block_state.read_account(*tx.to);
                            }
                            for (auto const &ae : tx.access_list) {
                                auto const acct =
                                    ctx->block_state.read_account(ae.a);
                                if (acct.has_value()) {
                                    for (auto const &k : ae.keys) {
                                        (void)ctx->block_state.read_storage(
                                            ae.a, acct->incarnation, k);
                                    }
                                }
                            }
                            ctx->pcs->wait_for_exec_ready(g);
                        }
                        ctx->results[g] = dispatch_transaction<traits>(
                            ctx->chain,
                            g,
                            tx,
                            sender,
                            ctx->all_authorities[desc.subblock][desc.local_tx],
                            blk.header,
                            ctx->block_hash_buffer,
                            ctx->block_state,
                            ctx->block_metrics,
                            *ctx->dummy_future,
                            *ctx->all_call_tracers[desc.subblock]
                                                  [desc.local_tx],
                            *ctx->all_state_tracers[desc.subblock]
                                                   [desc.local_tx],
                            ctx->chain_ctx,
                            ctx->exec_recorder,
                            ctx->trace_transfers);
                    }
                }
                catch (...) {
                    current_exception = std::current_exception();
                }

                if (MONAD_UNLIKELY(current_exception)) {
                    ctx->pcs->wait_for_commit_ready(g);
                    ctx->exceptions[g] = current_exception;
                }
                else if (
                    !ctx->pcs->serial_fallback_active() &&
                    !ctx->block_state.fee_recipient_immortal_eoa() &&
                    ctx->pcs->must_sync_fee_recipient(g)) {
                    for (Address const &r :
                         ctx->block_state.multi_fee_recipients()) {
                        if (MONAD_UNLIKELY(
                                is_dead(ctx->block_state.read_account(r)))) {
                            ctx->pcs->activate_serial_fallback(g + 1u);
                            break;
                        }
                    }
                }
                ctx->pcs->on_tx_committed(g);
                ctx->latch->count_down();
            };
            static_assert(sizeof(task) <= 2 * sizeof(void *));
            uint64_t const prio =
                pipeline_dag ? (static_cast<uint64_t>(g) + prio_off)
                             : pcs.submit_priority(g);
            priority_pool.submit(prio, std::move(task));
        };

        // FiberGroup::channel_ has bounded capacity (1024). In pipeline_dag
        // mode, worker fibers wait on dag_ready until finish_deferred_init(),
        // so cap pre-DAG submissions below channel capacity to avoid deadlock.
        uint32_t const initial_batch =
            pipeline_dag
                ? std::min<uint32_t>(
                      static_cast<uint32_t>(total_nodes),
                      std::min<uint32_t>(priority_pool.num_fibers(), 512u))
                : static_cast<uint32_t>(total_nodes);
        for (uint32_t g = 0; g < initial_batch; ++g) {
            submit_node(g);
        }

        if (pipeline_dag) {
            try {
                if (!cold_targets.empty()) {
                    pipeline_prewarm_latch.wait();
                }
                compute_footprints_onto_views();
                std::span<TxFootprintView const> live_views{};
                StaticFootprintStats *live_stats = nullptr;
                if (pcfg.static_summaries != nullptr &&
                    pcfg.static_stats != nullptr && pcfg.verify_live_state) {
                    pcfg.static_stats->verified_blocks.fetch_add(
                        num_subblocks, std::memory_order_relaxed);
                    pcfg.static_stats->verified_txs.fetch_add(
                        total_txs, std::memory_order_relaxed);
                    live_views = std::span<TxFootprintView const>{
                        footprint_views.data(), total_nodes};
                    live_stats = pcfg.static_stats;
                }

                auto const dag_begin = std::chrono::steady_clock::now();
                pcs.finish_deferred_init(
                    std::span<TxFootprintView const>{
                        footprint_views.data(), total_nodes},
                    all_fee_recipients.front(),
                    block_state.fee_recipient_initially_dead(),
                    block_state.fee_recipient_immortal_eoa(),
                    prestate_guards,
                    enable_dyn_promo,
                    live_views,
                    live_stats,
                    all_fee_recipients);
                dag_ns = static_cast<uint64_t>(
                    std::chrono::duration_cast<std::chrono::nanoseconds>(
                        std::chrono::steady_clock::now() - dag_begin)
                        .count());
            }
            catch (...) {
                pipeline_prewarm_latch.wait();
                pcs.abort_deferred_init();
                for (uint32_t g = initial_batch; g < total_nodes; ++g) {
                    completion_latch.count_down();
                }
                completion_latch.wait();
                throw;
            }
            for (uint32_t g = initial_batch; g < total_nodes; ++g) {
                submit_node(g);
            }
        }

        completion_latch.wait();
        block_metrics.tx_exec_time =
            std::chrono::duration_cast<std::chrono::microseconds>(
                std::chrono::steady_clock::now() - tx_exec_begin);

        for (size_t g = 0; g < total_nodes; ++g) {
            if (MONAD_UNLIKELY(exceptions[g] != nullptr)) {
                std::rethrow_exception(exceptions[g]);
            }
        }

        block_state.flush_fee_entries_up_to(total_nodes);

        pcfg.blocks_executed.fetch_add(
            num_subblocks, std::memory_order_relaxed);
        pcfg.txs_executed.fetch_add(total_txs, std::memory_order_relaxed);
        pcfg.txs_immediately_unblocked.fetch_add(
            pcs.immediately_unblocked(), std::memory_order_relaxed);
        pcfg.txs_exec_immediately_unblocked.fetch_add(
            pcs.exec_immediately_unblocked(), std::memory_order_relaxed);
        pcfg.total_dag_edges.fetch_add(
            pcs.total_edges(), std::memory_order_relaxed);
        pcfg.total_exec_dag_edges.fetch_add(
            pcs.total_exec_edges(), std::memory_order_relaxed);
        pcfg.fee_sync_txs.fetch_add(
            pcs.fee_sync_txs(), std::memory_order_relaxed);
        pcfg.promoted_inf_txs.fetch_add(
            pcs.promoted_inf_txs(), std::memory_order_relaxed);
        pcfg.demoted_txs.fetch_add(
            pcs.demoted_txs(), std::memory_order_relaxed);
        pcfg.dag_build_ns.fetch_add(dag_ns, std::memory_order_relaxed);
        if (pcs.serial_fallback_active()) {
            pcfg.serial_fallback_blocks.fetch_add(
                1u, std::memory_order_relaxed);
        }
    }
    else {
        std::shared_ptr<boost::fibers::promise<void>[]> promises{
            new boost::fibers::promise<void>[total_nodes + 1]};
        std::shared_ptr<boost::fibers::future<void>[]> futures{
            new boost::fibers::future<void>[total_nodes + 1]};
        for (size_t g = 0; g <= total_nodes; ++g) {
            futures[g] = promises[g].get_future();
        }
        promises[0].set_value();

        auto const tx_exec_begin = std::chrono::steady_clock::now();
        for (uint32_t g = 0; g < total_nodes; ++g) {
            auto const desc = nodes[g];
            if (desc.is_epilogue) {
                priority_pool.submit(
                    g,
                    [g = g,
                     j = desc.subblock,
                     blocks = blocks,
                     &block_state,
                     &block_hash_buffer,
                     &chain,
                     &system_call_state_tracer,
                     &chain_ctx,
                     promises = promises,
                     futures = futures] {
                        std::exception_ptr current_exception = nullptr;
                        try {
                            futures[g].get();
                            auto const &blk = blocks[j];
                            State state{
                                block_state,
                                Incarnation{
                                    blk.header.number, Incarnation::LAST_TX}};
                            if constexpr (traits::eip_4895_active()) {
                                process_withdrawal(state, blk.withdrawals);
                            }
                            apply_block_reward<traits>(state, blk);
                            if constexpr (traits::mip_11_active()) {
                                staking::distribute_priority_fees(state);
                            }
                            state.destruct_touched_dead();
                            MONAD_ASSERT_THROW(
                                block_state.can_merge(state),
                                "superblock epilogue block state cannot be "
                                "merged");
                            block_state.merge(state);
                            (void)chain;
                            (void)block_hash_buffer;
                            (void)system_call_state_tracer;
                            (void)chain_ctx;
                        }
                        catch (...) {
                            current_exception = std::current_exception();
                        }
                        if (MONAD_UNLIKELY(current_exception)) {
                            promises[g + 1].set_exception(current_exception);
                        }
                        else {
                            promises[g + 1].set_value();
                        }
                    });
            }
            else {
                auto const j = desc.subblock;
                auto const local_i = desc.local_tx;
                priority_pool.submit(
                    g,
                    [&chain = chain,
                     g = g,
                     local_i = local_i,
                     results = results,
                     promises = promises,
                     futures = futures,
                     &transaction = blocks[j].transactions[local_i],
                     &sender = all_senders[j][local_i],
                     &authorities = all_authorities[j][local_i],
                     &header = blocks[j].header,
                     &block_hash_buffer = block_hash_buffer,
                     &block_state,
                     &block_metrics,
                     &call_tracer = *all_call_tracers[j][local_i],
                     &state_tracer = *all_state_tracers[j][local_i],
                     &chain_ctx = chain_ctx,
                     exec_recorder = exec_recorder,
                     trace_transfers = trace_transfers] {
                        std::exception_ptr current_exception = nullptr;
                        try {
                            results[g] = dispatch_transaction<traits>(
                                chain,
                                local_i,
                                transaction,
                                sender,
                                authorities,
                                header,
                                block_hash_buffer,
                                block_state,
                                block_metrics,
                                futures[g],
                                call_tracer,
                                state_tracer,
                                chain_ctx,
                                exec_recorder,
                                trace_transfers);
                        }
                        catch (...) {
                            current_exception = std::current_exception();
                        }

                        if (MONAD_UNLIKELY(current_exception)) {
                            futures[g].wait();
                            promises[g + 1].set_exception(current_exception);
                        }
                        else {
                            promises[g + 1].set_value();
                        }
                    });
            }
        }

        futures[total_nodes].get();
        block_metrics.tx_exec_time =
            std::chrono::duration_cast<std::chrono::microseconds>(
                std::chrono::steady_clock::now() - tx_exec_begin);
    }

    std::vector<Receipt> all_receipts;
    all_receipts.reserve(total_txs);
    size_t g = 0;
    for (size_t j = 0; j < num_subblocks; ++j) {
        uint64_t cumulative_gas_used = 0;
        size_t const n = blocks[j].transactions.size();
        for (size_t i = 0; i < n; ++i, ++g) {
            MONAD_ASSERT_THROW(
                results[g].has_value(), "missing superblock transaction result");
            if (MONAD_UNLIKELY(results[g].value().has_error())) {
                LOG_ERROR(
                    "superblock subblock {} tx {} validation failed: {}",
                    blocks[j].header.number,
                    i,
                    results[g].value().assume_error().message().c_str());
            }
            BOOST_OUTCOME_TRY(auto retval, std::move(results[g].value()));
            cumulative_gas_used += retval.gas_used;
            retval.gas_used = cumulative_gas_used;
            all_receipts.push_back(std::move(retval));
        }
        ++g; // skip epilogue node
        MONAD_ASSERT_PRINTF(
            cumulative_gas_used == blocks[j].header.gas_used,
            "Superblock sub-block %lu gas_used mismatch: expected %lu, got %lu",
            blocks[j].header.number,
            blocks[j].header.gas_used,
            cumulative_gas_used);
    }

    return all_receipts;
}

// Explicit instantiations using EXPLICIT_TRAITS macro
EXPLICIT_TRAITS(execute_block_transactions);
EXPLICIT_TRAITS(execute_block);
EXPLICIT_TRAITS(execute_superblock);

MONAD_NAMESPACE_END
