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
#include <category/core/monad_exception.hpp>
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
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/state2/state_deltas.hpp>
#include <category/execution/ethereum/static_footprint_analyzer.hpp>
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

    // Regression for mainnet block 18,012,644: initially-dead beneficiary
    // receives non-zero priority fee in tx 0..1, then tx 2 sends ETH directly
    // to beneficiary (must NOT pay +25,000 GAS_NEW_ACCOUNT in parallel mode!).
    for (size_t i = 0; i < NUM_TXS; ++i) {
        block.transactions[i].max_fee_per_gas = BASE_FEE + 1'000'000'000ULL;
        block.transactions[i].max_priority_fee_per_gas = 1'000'000'000ULL;
    }
    block.transactions[2].to = beneficiary;
    block.transactions[2].value = 500;

    mpt::Db raw_seq2{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_seq2{raw_seq2};
    init_db(tdb_seq2);
    exec(tdb_seq2);

    mpt::Db raw_par2{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_par2{raw_par2};
    init_db(tdb_par2);
    {
        // Even if a pre-recorded footprint had touches_fee_recipient=false with
        // only reads={META(beneficiary)}, writes={BAL_RELAXED(beneficiary)},
        // ParallelCommitSystem upgrades it because beneficiary started dead!
        auto const provider2 = [&](BlockHeader const &,
                                   std::span<Transaction const> const txs,
                                   std::span<Address const> const sdrs,
                                   std::span<std::vector<
                                       std::optional<Address>> const>) {
            std::vector<TxFootprint> fps(txs.size());
            for (size_t i = 0; i < txs.size(); ++i) {
                fps[i].infinite = false;
                fps[i].touches_fee_recipient = false;
                fps[i].reads = {hash_account_key(*txs[i].to)};
                fps[i].writes = {
                    hash_account_key(sdrs[i]),
                    hash_acct_bal_relaxed_key(*txs[i].to)};
            }
            return fps;
        };
        ScopedParallelCommitConfig const guard{
            /*enabled=*/true, nullptr, nullptr, provider2};
        exec(tdb_par2);
    }
    EXPECT_EQ(tdb_par2.state_root(), tdb_seq2.state_root());
    EXPECT_EQ(tdb_par2.receipts_root(), tdb_seq2.receipts_root());
}

namespace
{
    // Minimal Solidity-0.8-style ERC-20 bytecode with 2 selectors:
    // - 0xa9059cbb: transfer(address to, uint256 amount)
    //     from_slot = keccak256(abi.encode(CALLER, 2))
    //     to_slot   = keccak256(abi.encode(CALLDATALOAD(4) & ((1<<160)-1), 2))
    //     SSTORE(from_slot, SLOAD(from_slot) - CALLDATALOAD(36))
    //     SSTORE(to_slot,   SLOAD(to_slot)   + CALLDATALOAD(36))
    // - 0x70a08231: balanceOf(address acct) -> SLOAD(keccak256(acct, 2))
    byte_string build_erc20_impl_bytecode()
    {
        byte_string c{};
        auto const push1 = [&](uint8_t v) {
            c.push_back(0x60);
            c.push_back(v);
        };
        auto const push4 = [&](uint32_t v) {
            c.push_back(0x63);
            c.push_back(static_cast<uint8_t>((v >> 24) & 0xff));
            c.push_back(static_cast<uint8_t>((v >> 16) & 0xff));
            c.push_back(static_cast<uint8_t>((v >> 8) & 0xff));
            c.push_back(static_cast<uint8_t>(v & 0xff));
        };
        auto const op = [&](uint8_t b) { c.push_back(b); };

        // selector = CALLDATALOAD(0) >> 224
        push1(0x00);
        op(0x35); // CALLDATALOAD
        push1(0xe0);
        op(0x1c); // SHR

        // DUP1; PUSH4 0xa9059cbb; EQ; PUSH1 transfer_dest; JUMPI
        op(0x80);
        push4(0xa9059cbbu);
        op(0x14);
        size_t const patch_transfer = c.size() + 1;
        push1(0x00);
        op(0x57);

        // PUSH4 0x70a08231; EQ; PUSH1 bal_dest; JUMPI; STOP
        push4(0x70a08231u);
        op(0x14);
        size_t const patch_bal = c.size() + 1;
        push1(0x00);
        op(0x57);
        op(0x00); // STOP

        // transfer_dest: JUMPDEST
        c[patch_transfer] = static_cast<uint8_t>(c.size());
        op(0x5b);
        // mem[0] = CALLER; mem[32] = 2; from_slot = SHA3(0, 64)
        op(0x33); // CALLER
        push1(0x00);
        op(0x52); // MSTORE(0, CALLER)
        push1(0x02);
        push1(0x20);
        op(0x52); // MSTORE(32, 2)
        push1(0x40);
        push1(0x00);
        op(0x20); // SHA3(0, 64) -> [from_slot]
        // SSTORE(from_slot, SLOAD(from_slot) - CALLDATALOAD(36))
        push1(0x24);
        op(0x35); // [from_slot, amt]
        op(0x81); // [from_slot, amt, from_slot]
        op(0x54); // [from_slot, amt, bal_from]
        op(0x03); // SUB: bal_from - amt (top=bal_from, second=amt -> a - b)
        op(0x90); // [new_bal, from_slot]
        op(0x55); // SSTORE(from_slot, new_bal)

        // to = (CALLDATALOAD(4) << 96) >> 96
        push1(0x04);
        op(0x35);
        push1(0x60);
        op(0x1b); // SHL 96
        push1(0x60);
        op(0x1c); // SHR 96
        push1(0x00);
        op(0x52); // MSTORE(0, to)
        push1(0x40);
        push1(0x00);
        op(0x20); // SHA3(0, 64) -> [to_slot]
        op(0x80); // [to_slot, to_slot]
        op(0x54); // [to_slot, bal_to]
        push1(0x24);
        op(0x35); // [to_slot, bal_to, amt]
        op(0x01); // ADD -> [to_slot, new_bal_to]
        op(0x90); // [new_bal_to, to_slot]
        op(0x55); // SSTORE(to_slot, new_bal_to)
        push1(0x01);
        push1(0x00);
        op(0x52);
        push1(0x20);
        push1(0x00);
        op(0xf3); // RETURN(0, 32)

        // bal_dest: JUMPDEST
        c[patch_bal] = static_cast<uint8_t>(c.size());
        op(0x5b);
        push1(0x04);
        op(0x35);
        push1(0x00);
        op(0x52);
        push1(0x02);
        push1(0x20);
        op(0x52);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x54); // SLOAD
        push1(0x00);
        op(0x52);
        push1(0x20);
        push1(0x00);
        op(0xf3);
        return c;
    }

    // EIP-1967-style Proxy with admin upgradeTo(address) (0x3659cfe6) +
    // fallback CALLDATACOPY(0, 0, CALLDATASIZE) -> DELEGATECALL(SLOAD(0x99), ...)
    byte_string build_proxy_bytecode()
    {
        byte_string c{};
        auto const push1 = [&](uint8_t v) {
            c.push_back(0x60);
            c.push_back(v);
        };
        auto const push4 = [&](uint32_t v) {
            c.push_back(0x63);
            c.push_back(static_cast<uint8_t>((v >> 24) & 0xff));
            c.push_back(static_cast<uint8_t>((v >> 16) & 0xff));
            c.push_back(static_cast<uint8_t>((v >> 8) & 0xff));
            c.push_back(static_cast<uint8_t>(v & 0xff));
        };
        auto const op = [&](uint8_t b) { c.push_back(b); };

        // if (CALLDATASIZE >= 4 && (CALLDATALOAD(0) >> 224) == 0x3659cfe6) jump upgrade
        push1(0x04);
        op(0x36); // CALLDATASIZE
        op(0x10); // LT(CALLDATASIZE, 4)
        size_t const patch_fb1 = c.size() + 1;
        push1(0x00);
        op(0x57);

        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        push4(0x3659cfe6u);
        op(0x14);
        size_t const patch_upg = c.size() + 1;
        push1(0x00);
        op(0x57);

        // fallback: JUMPDEST
        c[patch_fb1] = static_cast<uint8_t>(c.size());
        op(0x5b);
        op(0x36); // size = CALLDATASIZE
        push1(0x00); // src = 0
        push1(0x00); // dst = 0
        op(0x37); // CALLDATACOPY(0, 0, CALLDATASIZE)
        push1(0x00); // ret_len = 0
        push1(0x00); // ret_off = 0
        op(0x36); // in_len = CALLDATASIZE
        push1(0x00); // in_off = 0
        push1(0x99); // impl_slot = 0x99
        op(0x54); // SLOAD(0x99)
        op(0x5a); // GAS
        op(0xf4); // DELEGATECALL
        op(0x50); // POP
        op(0x00); // STOP

        // upgrade: JUMPDEST -> SSTORE(0x99, CALLDATALOAD(4)); STOP
        c[patch_upg] = static_cast<uint8_t>(c.size());
        op(0x5b);
        push1(0x04);
        op(0x35);
        push1(0x99);
        op(0x55); // SSTORE(0x99, new_impl)
        op(0x00);
        return c;
    }

    byte_string encode_erc20_transfer(Address const &to, uint64_t const amount)
    {
        byte_string d(68, 0);
        d[0] = 0xa9;
        d[1] = 0x05;
        d[2] = 0x9c;
        d[3] = 0xbb;
        std::memcpy(d.data() + 4 + 12, to.bytes, 20);
        auto const amt_be = store_be_as<bytes32_t>(uint256_t{amount});
        std::memcpy(d.data() + 36, amt_be.bytes, 32);
        return d;
    }
} // namespace

TEST(ParallelCommitSystemTest, StaticAnalyzerErc20ProxyAndFileRoundTrip)
{
    auto const impl_code = build_erc20_impl_bytecode();
    auto const impl_hash = to_bytes(keccak256(impl_code));
    auto const impl_icode = vm::make_shared_intercode(impl_code);

    auto const proxy_code = build_proxy_bytecode();
    auto const proxy_hash = to_bytes(keccak256(proxy_code));
    auto const proxy_icode = vm::make_shared_intercode(proxy_code);

    // Build & serialize StaticSummaryStore, then reload from disk:
    auto const sum_path =
        std::filesystem::temp_directory_path() /
        ("monad_static_sum_" + std::to_string(::getpid()) + ".bin");
    {
        StaticSummaryStore writer_store{};
        writer_store.insert_preloaded(
            analyze_contract_bytecode(impl_hash, impl_code));
        writer_store.insert_preloaded(
            analyze_contract_bytecode(proxy_hash, proxy_code));
        writer_store.save_to_file(sum_path);
    }
    StaticSummaryStore store{sum_path};
    std::filesystem::remove(sum_path);
    ASSERT_EQ(store.size(), 2u);

    constexpr Address proxy_addr = make_addr(0xa0b86991);
    constexpr Address impl_addr = make_addr(0x11112222);
    constexpr Address user_a = make_addr(0x101);
    constexpr Address user_b = make_addr(0x102);
    constexpr Address user_c = make_addr(0x103);
    constexpr Address user_d = make_addr(0x104);
    constexpr Address fee_sink = make_addr(0xfee);

    mpt::Db raw_db{std::make_unique<InMemoryMachine>()};
    TrieDb tdb{raw_db};
    {
        bytes32_t const impl_slot = store_be_as<bytes32_t>(uint256_t{0x99});
        bytes32_t const impl_val =
            store_be_as<bytes32_t>(vm::runtime::uint256_from_address(impl_addr));
        StateDeltas deltas{
            {proxy_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = proxy_hash,
                          .nonce = 1}},
                 .storage = {{impl_slot, {bytes32_t{}, impl_val}}}}},
            {impl_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = impl_hash, .nonce = 1}}}},
            {user_a,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 10_ether, .nonce = 5}}}},
            {user_c,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 10_ether, .nonce = 7}}}}};
        commit_sequential(
            tdb,
            std::move(deltas),
            Code{{impl_hash, impl_icode}, {proxy_hash, proxy_icode}},
            BlockHeader{.number = 0});
    }

    vm::VM vm;
    BlockState bs{tdb, vm};
    BlockHeader hdr{.number = 1, .gas_limit = 30'000'000, .beneficiary = fee_sink};
    BlockStaticEnv env{
        .chain_id = 1,
        .is_monad_chain = false,
        .eip_3651_active = true,
        .eip_7702_active = false,
        .eip_2935_active = false,
        .is_pure_precompile =
            &::monad::is_eth_precompile<EvmTraits<MONAD_ETH_SHANGHAI>>,
        .fee_recipient = fee_sink};

    // 4 txs:
    // tx0: user_a -> proxy.transfer(user_b, 100)
    // tx1: user_c -> proxy.transfer(user_d, 200)  [100% disjoint slots -> 0 edges with tx0!]
    // tx2: user_a -> proxy.upgradeTo(impl_addr)   [writes slot 0x99!]
    // tx3: user_c -> proxy.transfer(user_d, 50)   [slot 0x99 now dirty -> conservatively INF!]
    std::vector<Transaction> txs(4);
    std::vector<Address> senders = {user_a, user_c, user_a, user_c};
    std::vector<std::vector<std::optional<Address>>> auths(4);

    txs[0] = Transaction{.gas_limit = 100'000, .to = proxy_addr, .data = encode_erc20_transfer(user_b, 100)};
    txs[1] = Transaction{.gas_limit = 100'000, .to = proxy_addr, .data = encode_erc20_transfer(user_d, 200)};
    byte_string upg_data(36, 0);
    upg_data[0] = 0x36;
    upg_data[1] = 0x59;
    upg_data[2] = 0xcf;
    upg_data[3] = 0xe6;
    std::memcpy(upg_data.data() + 4 + 12, impl_addr.bytes, 20);
    txs[2] = Transaction{.gas_limit = 100'000, .to = proxy_addr, .data = upg_data};
    txs[3] = Transaction{.gas_limit = 100'000, .to = proxy_addr, .data = encode_erc20_transfer(user_d, 50)};

    std::vector<TxFootprint> fps;
    StaticFootprintStats stats{};
    instantiate_block_static_footprints(
        store, bs, hdr, env, txs, senders, auths, fps, &stats);

    ASSERT_EQ(fps.size(), 4u);
    EXPECT_FALSE(fps[0].infinite);
    EXPECT_FALSE(fps[1].infinite);
    EXPECT_FALSE(fps[2].infinite);
    // tx3 sees proxy implementation slot 0x99 dirtied by tx2 -> soundly INF!
    EXPECT_TRUE(fps[3].infinite);

    // Verify tx0 and tx1 have ZERO conflict edges between them!
    std::span<TxFootprint const> first_two{fps.data(), 2};
    ParallelCommitSystem pcs{2, first_two, fee_sink};
    EXPECT_EQ(pcs.immediately_unblocked(), 2u);
    EXPECT_EQ(pcs.total_edges(), 0u);
}

TYPED_TEST(TraitsTest, LiveStaticAnalysisParallelCommitAndSoundnessDifferential)
{
    using Trait = typename TestFixture::Trait;

    auto const erc20_impl_code = build_erc20_impl_bytecode();
    auto const erc20_impl_hash = to_bytes(keccak256(erc20_impl_code));
    auto const erc20_impl_icode = vm::make_shared_intercode(erc20_impl_code);

    auto const proxy_code = build_proxy_bytecode();
    auto const proxy_hash = to_bytes(keccak256(proxy_code));
    auto const proxy_icode = vm::make_shared_intercode(proxy_code);

    // Contract that invokes STATICCALL(0x01, ecrecover) + CALL(0x02, val=0, sha256)
    byte_string const precomp_caller_code = {
        0x60, 0x20, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x01,
        0x5a, 0xfa, 0x50, // STATICCALL(GAS, 0x01, 0, 0, 0, 32); POP
        0x60, 0x20, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00,
        0x60, 0x02, 0x5a, 0xf1, 0x50, // CALL(GAS, 0x02, 0, 0, 0, 0, 32); POP
        0x00};
    auto const precomp_caller_hash = to_bytes(keccak256(precomp_caller_code));
    auto const precomp_caller_icode =
        vm::make_shared_intercode(precomp_caller_code);

    static constexpr Address beneficiary = make_addr(0xbeefcafe);
    static constexpr Address oracle_addr = make_addr(0xaa01);
    static constexpr Address counter_addr = make_addr(0xbb02);
    static constexpr Address cb_reader_addr = make_addr(0xcc03);
    static constexpr Address slot_map_addr = make_addr(0xdd04);
    static constexpr Address usdc_proxy_addr = make_addr(0xee05);
    static constexpr Address usdc_impl_addr = make_addr(0xee06);
    static constexpr Address precomp_caller_addr = make_addr(0xff07);
    constexpr size_t NUM_TXS = 28;

    auto const balance_slot_for = [](Address const &who) {
        uint8_t buf[64]{};
        std::memcpy(buf + 12, who.bytes, 20);
        buf[63] = 2;
        return to_bytes(keccak256({buf, 64}));
    };

    auto const init_db = [&](TrieDb &tdb) {
        bytes32_t const impl_slot = store_be_as<bytes32_t>(uint256_t{0x99});
        bytes32_t const impl_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(usdc_impl_addr));

        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1_ether, .code_hash = NULL_HASH, .nonce = 1}}}},
            {oracle_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = ORACLE_CODE_HASH, .nonce = 1}},
                 .storage =
                     {{bytes32_t{},
                       {bytes32_t{},
                        0x000000000000000000000000000000000000000000000000000000000000002a_bytes32}}}}},
            {counter_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = COUNTER_CODE_HASH, .nonce = 1}}}},
            {cb_reader_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = COINBASE_READER_CODE_HASH,
                          .nonce = 1}}}},
            {slot_map_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = SLOT_MAP_CODE_HASH, .nonce = 1}}}},
            {usdc_impl_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = erc20_impl_hash, .nonce = 1}}}},
            {precomp_caller_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = precomp_caller_hash, .nonce = 1}}}},
            {Address{0x01},
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1, .code_hash = NULL_HASH, .nonce = 0}}}},
            {WITHDRAWAL_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH, .nonce = 1}}}},
            {CONSOLIDATION_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH, .nonce = 1}}}}};

        StorageDeltas proxy_storage{{impl_slot, {bytes32_t{}, impl_val}}};
        for (size_t i = 0; i < NUM_TXS; ++i) {
            Address const sdr = make_addr(0x5000 + i);
            deltas.emplace(
                sdr,
                StateDelta{
                    .account = {
                        std::nullopt,
                        Account{
                            .balance = 50_ether,
                            .code_hash = NULL_HASH,
                            .nonce = 1}}});
            proxy_storage.emplace(
                balance_slot_for(sdr),
                std::make_pair(
                    bytes32_t{}, store_be_as<bytes32_t>(uint256_t{1'000'000})));
        }
        deltas.emplace(
            usdc_proxy_addr,
            StateDelta{
                .account =
                    {std::nullopt,
                     Account{
                         .balance = 0, .code_hash = proxy_hash, .nonce = 1}},
                .storage = std::move(proxy_storage)});

        commit_sequential(
            tdb,
            std::move(deltas),
            Code{
                {ORACLE_CODE_HASH, ORACLE_ICODE},
                {COUNTER_CODE_HASH, COUNTER_ICODE},
                {COINBASE_READER_CODE_HASH, COINBASE_READER_ICODE},
                {SLOT_MAP_CODE_HASH, SLOT_MAP_ICODE},
                {erc20_impl_hash, erc20_impl_icode},
                {proxy_hash, proxy_icode},
                {precomp_caller_hash, precomp_caller_icode},
                {SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE}},
            BlockHeader{.number = 0});
    };

    static constexpr uint64_t BASE_FEE = 10'000'000'000ULL;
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
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE + 2'000'000'000ULL,
            .gas_limit = 150'000,
            .value = 0,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 1'000'000'000ULL * (1 + (i % 4)),
        };

        if (i % 7 == 0) {
            // EIP-1967 proxy ERC-20 transfer!
            tx.to = usdc_proxy_addr;
            tx.data = encode_erc20_transfer(make_addr(0x9500 + i), 100 + i);
        }
        else if (i % 7 == 1) {
            // Disjoint slot-map write with alternating WETH-style ETH value!
            tx.to = slot_map_addr;
            tx.value = (i % 2 == 1) ? uint256_t{5'000 + i} : uint256_t{0};
            auto const k = make_slot(0x700 + i);
            tx.data = byte_string{k.bytes, k.bytes + 32};
        }
        else if (i % 7 == 2) {
            // Shared counter slot RAW conflict!
            tx.to = counter_addr;
        }
        else if (i % 7 == 3) {
            // COINBASE.balance exact reader!
            tx.to = cb_reader_addr;
        }
        else if (i % 7 == 4) {
            // Direct ETH bribe to beneficiary!
            tx.to = beneficiary;
            tx.value = 10'000 + i;
        }
        else if (i % 7 == 5) {
            // Precompile caller: alive 0x01 STATICCALL + dead 0x02 zero-val CALL!
            tx.to = precomp_caller_addr;
        }
        else {
            // New dead EOA ETH transfer!
            tx.to = make_addr(0xd000 + i);
            tx.value = 1'000 + i;
        }
        block.transactions[i] = std::move(tx);
    }

    auto const run_block = [&](TrieDb &tdb) {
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
        MONAD_ASSERT(!receipts_res.has_error());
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

    auto const fp_path =
        std::filesystem::temp_directory_path() /
        ("monad_static_ideal_" + std::to_string(::getpid()) + ".bin");

    // 1. Sequential ground-truth run recording IdealFootprintWriter:
    mpt::Db raw_seq{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_seq{raw_seq};
    init_db(tdb_seq);
    std::vector<Receipt> seq_receipts;
    {
        IdealFootprintWriter writer{fp_path};
        ScopedParallelCommitConfig const guard{false, nullptr, &writer};
        seq_receipts = run_block(tdb_seq);
        writer.flush_header();
    }

    // 2. Build StaticSummaryStore from TrieDb::traverse_all_code!
    auto const sum_path =
        std::filesystem::temp_directory_path() /
        ("monad_static_all_" + std::to_string(::getpid()) + ".bin");
    ASSERT_GT(build_static_summary_file(sum_path, {}, &tdb_seq, 2), 0u);
    StaticSummaryStore store{sum_path};
    IdealFootprintReader ideal_reader{fp_path};

    // 3. Live parallel commit using StaticSummaryStore + soundness verifier!
    mpt::Db raw_par{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_par{raw_par};
    init_db(tdb_par);
    StaticFootprintStats stats{};
    {
        ScopedParallelCommitConfig const guard{
            /*enabled=*/true,
            /*reader=*/nullptr,
            /*writer=*/nullptr,
            /*provider=*/{},
            /*exec_gate=*/false,
            &store,
            &ideal_reader,
            &stats};
        try {
            auto const par_receipts = run_block(tdb_par);
            ASSERT_EQ(par_receipts.size(), seq_receipts.size());
            for (size_t i = 0; i < NUM_TXS; ++i) {
                EXPECT_EQ(par_receipts[i].status, seq_receipts[i].status);
                EXPECT_EQ(par_receipts[i].gas_used, seq_receipts[i].gas_used);
            }
        }
        catch (MonadException const &e) {
            FAIL() << "MonadException: " << e.message();
        }
    }

    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    EXPECT_EQ(stats.soundness_violations.load(), 0u);
    EXPECT_EQ(stats.predicted_txs.load(), NUM_TXS);

    std::filesystem::remove(fp_path);
    std::filesystem::remove(sum_path);
}

TYPED_TEST(
    TraitsTest, MidBlockInfiniteProxyUpgradeTriggersSerialFallbackSoundly)
{
    using Trait = typename TestFixture::Trait;

    auto const impl_v1_code = build_erc20_impl_bytecode();
    auto const impl_v1_hash = to_bytes(keccak256(impl_v1_code));
    auto const impl_v1_icode = vm::make_shared_intercode(impl_v1_code);

    // impl_v2: same transfer(to, amt) selector 0xa9059cbb, PLUS writes an extra
    // audit slot 0x7777 := 1 AND credits COINBASE with 0 (or touches slot 0x7777
    // which impl_v1 NEVER touched!). If tx 1..15 committed out-of-order using
    // impl_v1 footprints without serial fallback, they would race on slot 0x7777!
    byte_string impl_v2_code = impl_v1_code;
    {
        // Replace the RETURN(0, 32) at the end of transfer() with:
        // SSTORE(0x77, SLOAD(0x77) + 1); RETURN(0, 32)
        // Build clean impl_v2 directly:
        byte_string c{};
        auto const push1 = [&](uint8_t v) {
            c.push_back(0x60);
            c.push_back(v);
        };
        auto const op = [&](uint8_t b) { c.push_back(b); };
        // Increment shared slot 0x77: SSTORE(0x77, SLOAD(0x77) + 1)
        push1(0x77);
        op(0x54); // SLOAD(0x77)
        push1(0x01);
        op(0x01); // + 1
        push1(0x77);
        op(0x55); // SSTORE(0x77)
        // Also credit CALLDATALOAD(4) slot:
        push1(0x04);
        op(0x35);
        push1(0x60);
        op(0x1b);
        push1(0x60);
        op(0x1c);
        push1(0x00);
        op(0x52);
        push1(0x02);
        push1(0x20);
        op(0x52);
        push1(0x40);
        push1(0x00);
        op(0x20); // to_slot
        op(0x80);
        op(0x54);
        push1(0x24);
        op(0x35);
        op(0x01);
        op(0x90);
        op(0x55);
        op(0x00); // STOP
        impl_v2_code = std::move(c);
    }
    auto const impl_v2_hash = to_bytes(keccak256(impl_v2_code));
    auto const impl_v2_icode = vm::make_shared_intercode(impl_v2_code);

    auto const proxy_code = build_proxy_bytecode();
    auto const proxy_hash = to_bytes(keccak256(proxy_code));
    auto const proxy_icode = vm::make_shared_intercode(proxy_code);

    // Unanalyzable (infinite) upgrader contract: uses GAS-dependent target or
    // SLOAD-loaded target from uncached/dynamic slot + CREATE(0,0,0) so both
    // Stage 1 and Stage 2 mark tx 0 as `infinite = true`, then calls
    // proxy.upgradeTo(impl_v2)!
    static constexpr Address beneficiary = make_addr(0xbeef99);
    static constexpr Address proxy_addr = make_addr(0xee55);
    static constexpr Address impl_v1_addr = make_addr(0xee56);
    static constexpr Address impl_v2_addr = make_addr(0xee57);
    static constexpr Address upgrader_addr = make_addr(0xee58);

    byte_string upgrader_code{};
    {
        auto const push1 = [&](uint8_t v) {
            upgrader_code.push_back(0x60);
            upgrader_code.push_back(v);
        };
        auto const push20 = [&](Address const &a) {
            upgrader_code.push_back(0x73);
            upgrader_code.insert(upgrader_code.end(), a.bytes, a.bytes + 20);
        };
        auto const push4 = [&](uint32_t v) {
            upgrader_code.push_back(0x63);
            upgrader_code.push_back(static_cast<uint8_t>((v >> 24) & 0xff));
            upgrader_code.push_back(static_cast<uint8_t>((v >> 16) & 0xff));
            upgrader_code.push_back(static_cast<uint8_t>((v >> 8) & 0xff));
            upgrader_code.push_back(static_cast<uint8_t>(v & 0xff));
        };
        auto const op = [&](uint8_t b) { upgrader_code.push_back(b); };

        // Dummy CREATE(0, 0, 0); POP -> forces infinite = true in static engine!
        push1(0x00);
        push1(0x00);
        push1(0x00);
        op(0xf0); // CREATE
        op(0x50); // POP

        // mem[0..3] = 0x3659cfe6, mem[4..35] = impl_v2_addr
        push4(0x3659cfe6u);
        push1(0xe0);
        op(0x1b);
        push1(0x00);
        op(0x52);
        push20(impl_v2_addr);
        push1(0x04);
        op(0x52);

        // CALL(GAS, proxy_addr, 0, 0, 36, 0, 0); POP; STOP
        push1(0x00);
        push1(0x00);
        push1(0x24);
        push1(0x00);
        push1(0x00);
        push20(proxy_addr);
        op(0x5a);
        op(0xf1);
        op(0x50);
        op(0x00);
    }
    auto const upgrader_hash = to_bytes(keccak256(upgrader_code));
    auto const upgrader_icode = vm::make_shared_intercode(upgrader_code);

    constexpr size_t NUM_TXS = 14;
    auto const init_db = [&](TrieDb &tdb) {
        bytes32_t const impl_slot = store_be_as<bytes32_t>(uint256_t{0x99});
        bytes32_t const impl_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(impl_v1_addr));
        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1_ether, .code_hash = NULL_HASH, .nonce = 1}}}},
            {impl_v1_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = impl_v1_hash, .nonce = 1}}}},
            {impl_v2_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = impl_v2_hash, .nonce = 1}}}},
            {upgrader_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = upgrader_hash, .nonce = 1}}}},
            {proxy_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = proxy_hash, .nonce = 1}},
                 .storage = {{impl_slot, {bytes32_t{}, impl_val}}}}},
            {WITHDRAWAL_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH, .nonce = 1}}}},
            {CONSOLIDATION_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = SYSTEM_STUB_CODE_HASH, .nonce = 1}}}}};
        for (size_t i = 0; i < NUM_TXS; ++i) {
            deltas.emplace(
                make_addr(0x6100 + i),
                StateDelta{
                    .account = {
                        std::nullopt,
                        Account{
                            .balance = 50_ether,
                            .code_hash = NULL_HASH,
                            .nonce = 1}}});
        }
        commit_sequential(
            tdb,
            std::move(deltas),
            Code{
                {impl_v1_hash, impl_v1_icode},
                {impl_v2_hash, impl_v2_icode},
                {proxy_hash, proxy_icode},
                {upgrader_hash, upgrader_icode},
                {SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE}},
            BlockHeader{.number = 0});
    };

    static constexpr uint64_t BASE_FEE = 10'000'000'000ULL;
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
        senders[i] = make_addr(0x6100 + i);
        Transaction tx{
            .sc = {.signature = {.r = 1, .s = 2 + i}},
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE + 2'000'000'000ULL,
            .gas_limit = 200'000,
            .value = 0,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 1'000'000'000ULL,
        };
        if (i == 0) {
            tx.to = upgrader_addr;
        }
        else {
            tx.to = proxy_addr;
            tx.data = encode_erc20_transfer(make_addr(0x9800 + i), 50 + i);
        }
        block.transactions[i] = std::move(tx);
    }

    auto const run_block = [&](TrieDb &tdb) {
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
        MONAD_ASSERT(!receipts_res.has_error());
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

    auto const fp_path =
        std::filesystem::temp_directory_path() /
        ("monad_static_upg_ideal_" + std::to_string(::getpid()) + ".bin");
    mpt::Db raw_seq{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_seq{raw_seq};
    init_db(tdb_seq);
    std::vector<Receipt> seq_receipts;
    {
        IdealFootprintWriter writer{fp_path};
        ScopedParallelCommitConfig const guard{false, nullptr, &writer};
        seq_receipts = run_block(tdb_seq);
        writer.flush_header();
    }

    auto const sum_path =
        std::filesystem::temp_directory_path() /
        ("monad_static_upg_all_" + std::to_string(::getpid()) + ".bin");
    ASSERT_GT(build_static_summary_file(sum_path, {}, &tdb_seq, 2), 0u);
    StaticSummaryStore store{sum_path};
    IdealFootprintReader ideal_reader{fp_path};

    mpt::Db raw_par{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_par{raw_par};
    init_db(tdb_par);
    StaticFootprintStats stats{};
    auto &pcfg = parallel_commit_runtime_config();
    pcfg.reset_stats();
    {
        ScopedParallelCommitConfig const guard{
            /*enabled=*/true,
            /*reader=*/nullptr,
            /*writer=*/nullptr,
            /*provider=*/{},
            /*exec_gate=*/false,
            &store,
            &ideal_reader,
            &stats};
        auto const par_receipts = run_block(tdb_par);
        ASSERT_EQ(par_receipts.size(), seq_receipts.size());
        for (size_t i = 0; i < NUM_TXS; ++i) {
            EXPECT_EQ(par_receipts[i].status, seq_receipts[i].status);
            EXPECT_EQ(par_receipts[i].gas_used, seq_receipts[i].gas_used);
        }
    }

    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    EXPECT_EQ(stats.soundness_violations.load(), 0u);
    EXPECT_EQ(stats.predicted_txs.load(), NUM_TXS - 1u);
    EXPECT_EQ(pcfg.serial_fallback_blocks.load(), 1u);

    std::filesystem::remove(fp_path);
    std::filesystem::remove(sum_path);
}
