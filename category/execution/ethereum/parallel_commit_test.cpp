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
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/chain/chain.hpp>
#include <category/execution/ethereum/chain/ethereum_mainnet.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/receipt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/units.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/db/test/commit_simple.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/execute_block.hpp>
#include <category/execution/ethereum/metrics/block_metrics.hpp>
#include <category/execution/ethereum/parallel_commit_system.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/trace/call_frame.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/state_tracer.hpp>
#include <category/execution/monad/chain/monad_mainnet.hpp>
#include <category/vm/code.hpp>
#include <category/vm/vm.hpp>
#include <monad/test/traits_test.hpp>

#include <test_resource_data.h>

#include <gtest/gtest.h>

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <optional>
#include <unistd.h>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::test;

namespace
{
    using monad::literals::operator""_bytes;

    // SLOAD(0) -> MSTORE(0) -> RETURN(0, 32)
    auto const ORACLE_CODE = 0x60005460005260206000f3_bytes;
    auto const ORACLE_CODE_HASH = to_bytes(keccak256(ORACLE_CODE));
    auto const ORACLE_ICODE = vm::make_shared_intercode(ORACLE_CODE);

    // SLOAD(0) -> PUSH1 1 -> ADD -> SSTORE(0) -> STOP
    auto const COUNTER_CODE = 0x60005460010160005500_bytes;
    auto const COUNTER_CODE_HASH = to_bytes(keccak256(COUNTER_CODE));
    auto const COUNTER_ICODE = vm::make_shared_intercode(COUNTER_CODE);

    // CALLDATALOAD(0) -> DUP1 -> SLOAD -> PUSH1 1 -> ADD -> SWAP1 -> SSTORE -> STOP
    // Mutates storage[calldata[0..32]] without changing contract Account header!
    auto const SLOT_MAP_CODE = 0x6000358054600101905500_bytes;
    auto const SLOT_MAP_CODE_HASH = to_bytes(keccak256(SLOT_MAP_CODE));
    auto const SLOT_MAP_ICODE = vm::make_shared_intercode(SLOT_MAP_CODE);

    // COINBASE -> BALANCE -> PUSH1 0 -> SSTORE -> STOP
    auto const COINBASE_READER_CODE = 0x413160005500_bytes;
    auto const COINBASE_READER_CODE_HASH =
        to_bytes(keccak256(COINBASE_READER_CODE));
    auto const COINBASE_READER_ICODE =
        vm::make_shared_intercode(COINBASE_READER_CODE);

    // EIP-7002/7251 system contract stub (STOP) for Prague+ traits.
    auto const SYSTEM_STUB_CODE = 0x00_bytes;
    auto const SYSTEM_STUB_CODE_HASH = to_bytes(keccak256(SYSTEM_STUB_CODE));
    auto const SYSTEM_STUB_ICODE = vm::make_shared_intercode(SYSTEM_STUB_CODE);

    constexpr auto WITHDRAWAL_REQUEST_ADDRESS =
        0x00000961ef480eb55e80d19ad83579a64c007002_address;
    constexpr auto CONSOLIDATION_REQUEST_ADDRESS =
        0x0000bbddc7ce488642fb579f8b00f3a590007251_address;
    constexpr auto EMPTY_REQUESTS_HASH =
        0xe3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855_bytes32;

    constexpr Address make_addr(uint64_t const tag) noexcept
    {
        Address a{};
        for (size_t k = 0; k < 8; ++k) {
            a.bytes[19 - k] = static_cast<uint8_t>((tag >> (k * 8)) & 0xffu);
        }
        a.bytes[0] = 0xab;
        return a;
    }

    constexpr bytes32_t make_slot(uint64_t const tag) noexcept
    {
        bytes32_t s{};
        for (size_t k = 0; k < 8; ++k) {
            s.bytes[31 - k] = static_cast<uint8_t>((tag >> (k * 8)) & 0xffu);
        }
        return s;
    }
} // namespace

TEST(ParallelCommitSystemTest, DisjointSlotsSameContractHaveZeroEdges)
{
    constexpr Address usdc = make_addr(0x9000);
    uint64_t const usdc_acct = hash_account_key(usdc);

    std::vector<TxFootprint> fps(4);
    for (uint32_t i = 0; i < 4; ++i) {
        fps[i].infinite = false;
        fps[i].touches_fee_recipient = false;
        // All 4 txs read USDC's Account header, but mutate disjoint storage slots!
        fps[i].reads = {usdc_acct};
        fps[i].writes = {
            hash_account_key(make_addr(0x100 + i)),
            hash_slot_key(usdc, make_slot(0x500 + i))};
    }

    ParallelCommitSystem pcs{4, fps};
    EXPECT_EQ(pcs.immediately_unblocked(), 4u);
    EXPECT_EQ(pcs.total_edges(), 0u);
    EXPECT_EQ(pcs.fee_sync_txs(), 0u);
    for (uint32_t i = 0; i < 4; ++i) {
        EXPECT_TRUE(pcs.is_ready(i));
        pcs.wait_for_commit_ready(i);
    }
}

TEST(ParallelCommitSystemTest, RawWarWawAndExecGate)
{
    uint64_t const shared = hash_slot_key(make_addr(0xdead), make_slot(1));
    std::vector<TxFootprint> fps(5);
    for (auto &fp : fps) {
        fp.infinite = false;
    }
    fps[0].writes = {hash_account_key(make_addr(10))};
    fps[1].writes = {hash_account_key(make_addr(1)), shared};
    fps[2].reads = {shared};
    fps[2].writes = {hash_account_key(make_addr(2))};
    fps[3].reads = {shared};
    fps[3].writes = {hash_account_key(make_addr(3))};
    fps[4].writes = {hash_account_key(make_addr(4)), shared};

    ParallelCommitSystem pcs{5, fps, Address{}, /*enable_exec_gate=*/true};
    EXPECT_EQ(pcs.immediately_unblocked(), 2u); // tx0 and tx1

    EXPECT_TRUE(pcs.is_ready(0));
    EXPECT_TRUE(pcs.is_ready(1));
    EXPECT_FALSE(pcs.is_ready(2));
    EXPECT_FALSE(pcs.is_ready(3));
    EXPECT_FALSE(pcs.is_ready(4));

    pcs.on_tx_committed(1);
    EXPECT_TRUE(pcs.is_ready(2));
    EXPECT_TRUE(pcs.is_ready(3));
    EXPECT_FALSE(pcs.is_ready(4));
    EXPECT_TRUE(pcs.is_exec_ready(2));
    EXPECT_TRUE(pcs.is_exec_ready(3));
    // WAR is NOT a retry hazard: once tx1 committed, tx4 (WAW on shared) is
    // ALREADY exec-ready even before readers tx2/tx3 commit!
    EXPECT_TRUE(pcs.is_exec_ready(4));

    pcs.on_tx_committed(2);
    EXPECT_FALSE(pcs.is_ready(4));

    pcs.on_tx_committed(3);
    EXPECT_TRUE(pcs.is_ready(4));
    pcs.wait_for_commit_ready(4);
}

TEST(ParallelCommitSystemTest, WethStyleMetaVsBalanceDecoupling)
{
    constexpr Address weth = make_addr(0xc02aaa);
    std::vector<TxFootprint> fps(4);
    for (auto &fp : fps) {
        fp.infinite = false;
    }
    // tx0: WETH.deposit() -> reads META(weth), writes BAL_RELAXED(weth) + slot0
    fps[0].reads = {hash_account_key(weth)};
    fps[0].writes = {
        hash_account_key(make_addr(1)),
        hash_acct_bal_relaxed_key(weth),
        hash_slot_key(weth, make_slot(10))};
    // tx1: WETH.transferFrom() -> reads META(weth) ONLY, writes slot1
    fps[1].reads = {hash_account_key(weth)};
    fps[1].writes = {
        hash_account_key(make_addr(2)), hash_slot_key(weth, make_slot(20))};
    // tx2: WETH.withdraw() -> reads META(weth), writes BAL_RELAXED(weth) + slot2
    fps[2].reads = {hash_account_key(weth)};
    fps[2].writes = {
        hash_account_key(make_addr(3)),
        hash_acct_bal_relaxed_key(weth),
        hash_slot_key(weth, make_slot(30))};
    // tx3: BALANCE(weth) reader -> reads META(weth) + BAL_EXACT(weth)
    fps[3].reads = {hash_account_key(weth), hash_acct_bal_exact_key(weth)};
    fps[3].writes = {hash_account_key(make_addr(4))};

    ParallelCommitSystem pcs{4, fps, Address{}, /*enable_exec_gate=*/true};
    // tx0 and tx1 are BOTH immediately unblocked at commit!
    EXPECT_TRUE(pcs.is_ready(0));
    EXPECT_TRUE(pcs.is_ready(1));
    // tx2 serializes commit behind tx0 (WAW on BAL), NOT behind tx1!
    EXPECT_FALSE(pcs.is_ready(2));
    // AND under --exec-gate, tx0, tx1, AND tx2 are ALL exec-ready at t=0
    // (relaxed balance updates don't block execution!), while tx3 (exact
    // BALANCE reader) waits for tx2!
    EXPECT_TRUE(pcs.is_exec_ready(0));
    EXPECT_TRUE(pcs.is_exec_ready(1));
    EXPECT_TRUE(pcs.is_exec_ready(2));
    EXPECT_FALSE(pcs.is_exec_ready(3));

    pcs.on_tx_committed(0);
    EXPECT_TRUE(pcs.is_ready(2)); // unblocked without waiting for tx1!
}

TEST(ParallelCommitSystemTest, LargeBlockAndFeeBarriers)
{
    constexpr Address fee_sink = make_addr(0xbebe);
    constexpr uint32_t N = 2500;
    std::vector<TxFootprint> fps(N);
    for (uint32_t i = 0; i < N; ++i) {
        fps[i].infinite = (i == 1200);
        fps[i].touches_fee_recipient = (i == 500);
        fps[i].writes = {hash_account_key(make_addr(0x10000 + i))};
    }
    // Relaxed MEV bribe at tx 600 after sync_fee barrier at tx 500: must depend on 500!
    fps[600].writes.push_back(hash_acct_bal_relaxed_key(fee_sink));

    ParallelCommitSystem pcs{N, fps, fee_sink};
    EXPECT_EQ(pcs.fee_sync_txs(), 2u);
    EXPECT_TRUE(pcs.must_sync_fee_recipient(500));
    EXPECT_TRUE(pcs.must_sync_fee_recipient(1200));
    EXPECT_FALSE(pcs.must_sync_fee_recipient(501));
    EXPECT_TRUE(pcs.is_ready(501));
    EXPECT_FALSE(pcs.is_ready(600));
    EXPECT_FALSE(pcs.is_ready(1201));
}

TEST(ParallelCommitSystemTest, FootprintSerializationRoundTrip)
{
    auto const tmp_path = std::filesystem::temp_directory_path() /
                          ("monad_fp_test_" + std::to_string(::getpid()) +
                           ".bin");
    {
        IdealFootprintWriter writer{tmp_path};
        writer.begin_block(100, 0);
        writer.finish_block();

        writer.begin_block(101, 2);
        writer.record_tx(
            0,
            TxFootprint{
                .infinite = false,
                .touches_fee_recipient = true,
                .reads = {hash_account_key(make_addr(1)), hash_slot_key(make_addr(2), make_slot(7))},
                .writes = {hash_account_key(make_addr(3))}});
        writer.record_tx(1, TxFootprint{.infinite = true});
        writer.finish_block();
        writer.flush_header();
    }

    {
        IdealFootprintReader reader{tmp_path};
        EXPECT_EQ(reader.start_block(), 100u);
        EXPECT_EQ(reader.num_blocks(), 2u);

        std::vector<TxFootprint> out;
        ASSERT_TRUE(reader.load_block(100, 0, out));
        EXPECT_TRUE(out.empty());

        ASSERT_TRUE(reader.load_block(101, 2, out));
        ASSERT_EQ(out.size(), 2u);
        EXPECT_FALSE(out[0].infinite);
        EXPECT_TRUE(out[0].touches_fee_recipient);
        ASSERT_EQ(out[0].reads.size(), 2u);
        EXPECT_EQ(out[0].reads[0], hash_account_key(make_addr(1)));
        EXPECT_EQ(out[0].reads[1], hash_slot_key(make_addr(2), make_slot(7)));
        ASSERT_EQ(out[0].writes.size(), 1u);
        EXPECT_EQ(out[0].writes[0], hash_account_key(make_addr(3)));

        EXPECT_TRUE(out[1].infinite);
        EXPECT_FALSE(reader.load_block(102, 0, out));
    }

    std::filesystem::remove(tmp_path);
}

TYPED_TEST(TraitsTest, DifferentialParallelCommitBlockExecution)
{
    using Trait = typename TestFixture::Trait;

    static constexpr Address beneficiary = make_addr(0xbebe);
    static constexpr Address oracle_addr = make_addr(0xc001);
    static constexpr Address counter_addr = make_addr(0xc002);
    static constexpr Address cb_reader1 = make_addr(0xc003);
    static constexpr Address cb_reader2 = make_addr(0xc004);
    static constexpr Address slot_map_addr = make_addr(0xc005);

    constexpr size_t NUM_TXS = 32;

    auto const init_db = [&](TrieDb &tdb) {
        StateDeltas deltas{
            {oracle_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = ORACLE_CODE_HASH}},
                 .storage =
                     {{bytes32_t{}, {bytes32_t{}, bytes32_t{0x42}}}}}},
            {counter_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = COUNTER_CODE_HASH}},
                 .storage =
                     {{bytes32_t{}, {bytes32_t{}, bytes32_t{0x01}}}}}},
            {slot_map_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = SLOT_MAP_CODE_HASH}}}},
            {cb_reader1,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = COINBASE_READER_CODE_HASH}}}},
            {cb_reader2,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = COINBASE_READER_CODE_HASH}}}},
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1_ether, .code_hash = NULL_HASH}}}},
            {WITHDRAWAL_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH}}}},
            {CONSOLIDATION_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH}}}}};

        for (size_t i = 0; i < NUM_TXS; ++i) {
            deltas.emplace(
                make_addr(0x5000 + i),
                StateDelta{
                    .account = {
                        std::nullopt,
                        Account{
                            .balance = 100_ether,
                            .code_hash = NULL_HASH,
                            .nonce = 0}}});
        }

        commit_sequential(
            tdb,
            std::move(deltas),
            Code{
                {ORACLE_CODE_HASH, ORACLE_ICODE},
                {COUNTER_CODE_HASH, COUNTER_ICODE},
                {SLOT_MAP_CODE_HASH, SLOT_MAP_ICODE},
                {COINBASE_READER_CODE_HASH, COINBASE_READER_ICODE},
                {SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE}},
            BlockHeader{.number = 0});
    };

    static constexpr uint64_t BASE_FEE = 100'000'000'000ULL; // 100 gwei
    Block block{};
    block.header.number = constants::EARLIEST_SUPPORTED_ETH_BLOCK_NUMBER;
    block.header.beneficiary = beneficiary;
    block.header.gas_limit = 30'000'000;
    if constexpr (Trait::eip_1559_header_active()) {
        block.header.base_fee_per_gas = BASE_FEE;
    }
    if constexpr (Trait::eip_4895_active()) {
        block.withdrawals = std::vector<Withdrawal>{};
    }
    if constexpr (Trait::eip_4844_header_active()) {
        block.header.blob_gas_used = 0;
        block.header.excess_blob_gas = 0;
    }
    if constexpr (Trait::eip_4788_active()) {
        block.header.parent_beacon_block_root = bytes32_t{};
    }
    if constexpr (Trait::eip_7685_active()) {
        block.header.requests_hash = EMPTY_REQUESTS_HASH;
    }
    if constexpr (Trait::eip_7928_active()) {
        block.header.block_access_list_hash = bytes32_t{};
    }
    if constexpr (Trait::eip_7843_active()) {
        block.header.block_access_list_hash = bytes32_t{};
        block.header.slot_number = 0;
    }

    std::vector<Address> senders(NUM_TXS);
    std::vector<std::vector<std::optional<Address>>> const authorities(NUM_TXS);
    block.transactions.resize(NUM_TXS);

    for (size_t i = 0; i < NUM_TXS; ++i) {
        senders[i] = make_addr(0x5000 + i);
        Transaction tx{
            .sc = {.signature = {.r = 1, .s = 2 + i}},
            .nonce = 0,
            .max_fee_per_gas =
                (i % 5 == 0) ? BASE_FEE : (BASE_FEE + 1'000 + i),
            .gas_limit = 100'000,
            .value = 0,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = (i % 5 == 0) ? 0u : (500u + (i % 7)),
        };

        if (i == 6) {
            tx.to = cb_reader1;
        }
        else if (i == 12 || i == 15) {
            // Direct MEV bribes to beneficiary mid-block (deferred without barrier!)
            tx.to = beneficiary;
            tx.value = 777'777 + i;
        }
        else if (i == 22) {
            // Reads COINBASE balance after two relaxed MEV bribes + fees!
            tx.to = cb_reader2;
        }
        else if (i % 4 == 1) {
            tx.to = oracle_addr;
        }
        else if (i % 4 == 2) {
            tx.to = counter_addr;
        }
        else if (i % 4 == 3) {
            // Disjoint storage-slot writes on the SAME contract (SLOT_MAP),
            // with alternating WETH-style ETH deposits (i % 8 == 3)!
            tx.to = slot_map_addr;
            tx.value = (i % 8 == 3) ? (500u + i) : 0u;
            bytes32_t const s = make_slot(0x900 + i);
            tx.data = byte_string{s.bytes, s.bytes + 32};
        }
        else {
            tx.to = make_addr(0x7000 + i);
            tx.value = 1'000 + i;
        }
        block.transactions[i] = std::move(tx);
    }

    auto const run_once =
        [&](TrieDb &tdb, fiber::PriorityPool &pool, uint32_t &out_retries) {
            BlockHashBufferFinalized block_hash_buffer;
            block_hash_buffer.set(
                block.header.number - 1, block.header.parent_hash);
            vm::VM vm;
            BlockState bs{tdb, vm};
            BlockMetrics metrics;

            std::vector<std::vector<CallFrame>> call_frames(NUM_TXS);
            std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
            std::vector<std::unique_ptr<trace::StateTracer>> state_tracers;
            trace::StateTracer system_call_state_tracer{std::monostate{}};
            for (size_t i = 0; i < NUM_TXS; ++i) {
                call_tracers.emplace_back(std::make_unique<NoopCallTracer>());
                state_tracers.emplace_back(
                    std::make_unique<trace::StateTracer>(std::monostate{}));
            }

            auto const senders_and_authorities =
                combine_senders_and_authorities(senders, authorities);
            ChainContext<Trait> const chain_ctx = [&] {
                auto const empty = ChainContext<Trait>::debug_empty();
                if constexpr (is_monad_trait_v<Trait>) {
                    return ChainContext<Trait>{
                        .grandparent_senders_and_authorities =
                            empty.grandparent_senders_and_authorities,
                        .parent_senders_and_authorities =
                            empty.parent_senders_and_authorities,
                        .senders_and_authorities = senders_and_authorities,
                        .senders = senders,
                        .authorities = authorities};
                }
                else {
                    return empty;
                }
            }();

            auto const receipts_res = [&] {
                if constexpr (is_monad_trait_v<Trait>) {
                    MonadMainnet const chain{};
                    return execute_block<Trait>(
                        chain,
                        block,
                        senders,
                        authorities,
                        bs,
                        block_hash_buffer,
                        pool.fiber_group(),
                        metrics,
                        call_tracers,
                        state_tracers,
                        system_call_state_tracer,
                        chain_ctx,
                        /*exec_recorder=*/nullptr);
                }
                else {
                    EthereumMainnet const chain{};
                    return execute_block<Trait>(
                        chain,
                        block,
                        senders,
                        authorities,
                        bs,
                        block_hash_buffer,
                        pool.fiber_group(),
                        metrics,
                        call_tracers,
                        state_tracers,
                        system_call_state_tracer,
                        chain_ctx,
                        /*exec_recorder=*/nullptr);
                }
            }();
            MONAD_ASSERT(!receipts_res.has_error());
            out_retries = metrics.num_retries;

            bytes32_t const block_id{1};
            auto [state, code, _] = std::move(bs).release();
            commit_simple(
                tdb,
                *state,
                code,
                block_id,
                BlockHeader{.number = 1},
                receipts_res.value(),
                call_frames,
                senders,
                block.transactions);
            tdb.finalize(1, block_id);
            tdb.set_block_and_prefix(1);
            return receipts_res.value();
        };

    auto const fp_path = std::filesystem::temp_directory_path() /
                         ("monad_diff_fp_" + std::to_string(::getpid()) +
                          ".bin");

    mpt::Db raw_seq{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_seq{raw_seq};
    init_db(tdb_seq);

    uint32_t seq_retries = 0;
    std::vector<Receipt> seq_receipts;
    {
        IdealFootprintWriter writer{fp_path};
        ScopedParallelCommitConfig const guard{
            /*enabled=*/false, /*reader=*/nullptr, &writer};
        fiber::PriorityPool pool{4, 32};
        seq_receipts = run_once(tdb_seq, pool, seq_retries);
        writer.flush_header();
    }

    IdealFootprintReader reader{fp_path};
    {
        std::vector<TxFootprint> fps;
        ASSERT_TRUE(reader.load_block(
            block.header.number, static_cast<uint32_t>(NUM_TXS), fps));
        // Disjoint slot-map tx (i == 3): slot_map_addr Account header is read-only,
        // only its specific slot is written!
        uint64_t const sm_acct = hash_account_key(slot_map_addr);
        uint64_t const sm_slot3 = hash_slot_key(slot_map_addr, make_slot(0x903));
        EXPECT_NE(
            std::find(fps[3].reads.begin(), fps[3].reads.end(), sm_acct),
            fps[3].reads.end());
        EXPECT_EQ(
            std::find(fps[3].writes.begin(), fps[3].writes.end(), sm_acct),
            fps[3].writes.end());
        EXPECT_NE(
            std::find(fps[3].writes.begin(), fps[3].writes.end(), sm_slot3),
            fps[3].writes.end());

        if constexpr (!Trait::mip_11_active()) {
            // COINBASE.balance readers MUST sync fee recipient:
            EXPECT_TRUE(fps[6].touches_fee_recipient);
            EXPECT_TRUE(fps[22].touches_fee_recipient);
            EXPECT_FALSE(fps[0].touches_fee_recipient);
            if constexpr (!is_monad_trait_v<Trait>) {
                // Direct ETH bribes to live beneficiary on Ethereum MUST NOT
                // trigger a prefix barrier!
                EXPECT_FALSE(fps[12].touches_fee_recipient);
                EXPECT_FALSE(fps[15].touches_fee_recipient);
            }
        }
    }

    // 1. Parallel commit WITHOUT exec_gate (even on tight 4-fiber pool < 32 txs!)
    {
        mpt::Db raw_par{std::make_unique<InMemoryMachine>()};
        TrieDb tdb_par{raw_par};
        init_db(tdb_par);
        uint32_t par_retries = 0;
        ScopedParallelCommitConfig const guard{
            /*enabled=*/true, &reader, nullptr, {}, /*exec_gate=*/false};
        fiber::PriorityPool pool{4, 8};
        auto const par_receipts = run_once(tdb_par, pool, par_retries);
        ASSERT_EQ(par_receipts.size(), seq_receipts.size());
        for (size_t i = 0; i < NUM_TXS; ++i) {
            EXPECT_EQ(par_receipts[i].status, seq_receipts[i].status);
            EXPECT_EQ(par_receipts[i].gas_used, seq_receipts[i].gas_used);
        }
        EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    }

    // 2. Parallel commit WITH exec_gate = true (verifies zero retries on counter!)
    {
        mpt::Db raw_par_gate{std::make_unique<InMemoryMachine>()};
        TrieDb tdb_par_gate{raw_par_gate};
        init_db(tdb_par_gate);
        uint32_t gate_retries = 0;
        ScopedParallelCommitConfig const guard{
            /*enabled=*/true, &reader, nullptr, {}, /*exec_gate=*/true};
        fiber::PriorityPool pool{4, 32};
        auto const par_receipts = run_once(tdb_par_gate, pool, gate_retries);
        EXPECT_EQ(tdb_par_gate.state_root(), tdb_seq.state_root());
        EXPECT_EQ(gate_retries, 0u);
    }

    std::filesystem::remove(fp_path);
}

TYPED_TEST(TraitsTest, EmptyDeadBeneficiaryZeroRewardDifferential)
{
    using Trait = typename TestFixture::Trait;

    static constexpr Address beneficiary = make_addr(0xdeadbebe);
    constexpr size_t NUM_TXS = 4;

    auto const init_db = [&](TrieDb &tdb) {
        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = NULL_HASH,
                          .nonce = 0}}}},
            {WITHDRAWAL_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH}}}},
            {CONSOLIDATION_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH}}}}};
        for (size_t i = 0; i < NUM_TXS; ++i) {
            deltas.emplace(
                make_addr(0x8000 + i),
                StateDelta{
                    .account = {
                        std::nullopt,
                        Account{.balance = 10_ether, .code_hash = NULL_HASH}}});
        }
        commit_sequential(
            tdb,
            std::move(deltas),
            Code{{SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE}},
            BlockHeader{.number = 0});
    };

    static constexpr uint64_t BASE_FEE = 100'000'000'000ULL; // 100 gwei
    Block block{};
    block.header.number = constants::EARLIEST_SUPPORTED_ETH_BLOCK_NUMBER;
    block.header.beneficiary = beneficiary;
    block.header.gas_limit = 10'000'000;
    if constexpr (Trait::eip_1559_header_active()) {
        block.header.base_fee_per_gas = BASE_FEE;
    }
    if constexpr (Trait::eip_4895_active()) {
        block.withdrawals = std::vector<Withdrawal>{};
    }
    if constexpr (Trait::eip_4844_header_active()) {
        block.header.blob_gas_used = 0;
        block.header.excess_blob_gas = 0;
    }
    if constexpr (Trait::eip_4788_active()) {
        block.header.parent_beacon_block_root = bytes32_t{};
    }
    if constexpr (Trait::eip_7685_active()) {
        block.header.requests_hash = EMPTY_REQUESTS_HASH;
    }
    if constexpr (Trait::eip_7928_active()) {
        block.header.block_access_list_hash = bytes32_t{};
    }
    if constexpr (Trait::eip_7843_active()) {
        block.header.block_access_list_hash = bytes32_t{};
        block.header.slot_number = 0;
    }

    std::vector<Address> senders(NUM_TXS);
    std::vector<std::vector<std::optional<Address>>> const authorities(NUM_TXS);
    block.transactions.resize(NUM_TXS);
    for (size_t i = 0; i < NUM_TXS; ++i) {
        senders[i] = make_addr(0x8000 + i);
        block.transactions[i] = Transaction{
            .sc = {.signature = {.r = 1, .s = 2}},
            .nonce = 0,
            .max_fee_per_gas = Trait::eip_1559_header_active() ? BASE_FEE : 0u,
            .gas_limit = 50'000,
            .value = 100,
            .to = make_addr(0x9000 + i),
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 0,
        };
    }

    auto const exec = [&](TrieDb &tdb) {
        BlockHashBufferFinalized block_hash_buffer;
        block_hash_buffer.set(
            block.header.number - 1, block.header.parent_hash);
        vm::VM vm;
        BlockState bs{tdb, vm};
        BlockMetrics metrics;
        fiber::PriorityPool pool{4, 16};
        std::vector<std::vector<CallFrame>> call_frames(NUM_TXS);
        std::vector<std::unique_ptr<CallTracerBase>> call_tracers;
        std::vector<std::unique_ptr<trace::StateTracer>> state_tracers;
        trace::StateTracer system_call_state_tracer{std::monostate{}};
        for (size_t i = 0; i < NUM_TXS; ++i) {
            call_tracers.emplace_back(std::make_unique<NoopCallTracer>());
            state_tracers.emplace_back(
                std::make_unique<trace::StateTracer>(std::monostate{}));
        }
        auto const senders_and_authorities =
            combine_senders_and_authorities(senders, authorities);
        ChainContext<Trait> const chain_ctx = [&] {
            auto const empty = ChainContext<Trait>::debug_empty();
            if constexpr (is_monad_trait_v<Trait>) {
                return ChainContext<Trait>{
                    .grandparent_senders_and_authorities =
                        empty.grandparent_senders_and_authorities,
                    .parent_senders_and_authorities =
                        empty.parent_senders_and_authorities,
                    .senders_and_authorities = senders_and_authorities,
                    .senders = senders,
                    .authorities = authorities};
            }
            else {
                return empty;
            }
        }();

        auto const res = [&] {
            if constexpr (is_monad_trait_v<Trait>) {
                MonadMainnet const chain{};
                return execute_block<Trait>(
                    chain,
                    block,
                    senders,
                    authorities,
                    bs,
                    block_hash_buffer,
                    pool.fiber_group(),
                    metrics,
                    call_tracers,
                    state_tracers,
                    system_call_state_tracer,
                    chain_ctx,
                    nullptr);
            }
            else {
                EthereumMainnet const chain{};
                return execute_block<Trait>(
                    chain,
                    block,
                    senders,
                    authorities,
                    bs,
                    block_hash_buffer,
                    pool.fiber_group(),
                    metrics,
                    call_tracers,
                    state_tracers,
                    system_call_state_tracer,
                    chain_ctx,
                    nullptr);
            }
        }();
        MONAD_ASSERT(!res.has_error());
        bytes32_t const block_id{1};
        auto [state, code, _] = std::move(bs).release();
        commit_simple(
            tdb,
            *state,
            code,
            block_id,
            BlockHeader{.number = 1},
            res.value(),
            call_frames,
            senders,
            block.transactions);
        tdb.finalize(1, block_id);
        tdb.set_block_and_prefix(1);
    };

    mpt::Db raw_seq{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_seq{raw_seq};
    init_db(tdb_seq);
    exec(tdb_seq);

    mpt::Db raw_par{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_par{raw_par};
    init_db(tdb_par);
    {
        auto const provider = [&](BlockHeader const &,
                                  std::span<Transaction const> const txs,
                                  std::span<Address const> const sdrs,
                                  std::span<std::vector<
                                      std::optional<Address>> const>) {
            std::vector<TxFootprint> fps(txs.size());
            for (size_t i = 0; i < txs.size(); ++i) {
                fps[i].infinite = false;
                fps[i].touches_fee_recipient = false;
                fps[i].writes = {
                    hash_account_key(sdrs[i]), hash_account_key(*txs[i].to)};
            }
            return fps;
        };
        ScopedParallelCommitConfig const guard{
            /*enabled=*/true, nullptr, nullptr, provider};
        exec(tdb_par);
    }

    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
}
