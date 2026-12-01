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
#include <mutex>
#include <optional>
#include <thread>
#include <unistd.h>
#include <variant>
#include <vector>

using namespace monad;
using namespace monad::test;

namespace
{
    using monad::literals::operator""_bytes;

    struct ConcurrentCachedDbProxy final : Db
    {
        TrieDb &inner;
        mutable std::mutex mtx{};

        explicit ConcurrentCachedDbProxy(TrieDb &db) noexcept
            : inner{db}
        {
        }

        bool is_page_encoded() const override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.is_page_encoded();
        }
        std::optional<Account> read_account(Address const &a) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.read_account(a);
        }
        bytes32_t read_storage(
            Address const &a, Incarnation inc, bytes32_t const &k) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.read_storage(a, inc, k);
        }
        storage_page_t read_storage_page(
            Address const &a, Incarnation inc, bytes32_t const &pk) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.read_storage_page(a, inc, pk);
        }
        vm::SharedIntercode read_code(bytes32_t const &ch) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.read_code(ch);
        }
        vm::SharedIntercode try_read_code_cached(bytes32_t const &ch) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.try_read_code_cached(ch);
        }
        bool try_read_account_cached(
            Address const &a, std::optional<Account> &out) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.try_read_account_cached(a, out);
        }
        bool try_read_storage_cached(
            Address const &a, Incarnation inc, bytes32_t const &k,
            bytes32_t &out) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.try_read_storage_cached(a, inc, k, out);
        }
        bool can_read_cached_concurrently() const noexcept override
        {
            return true;
        }
        BlockHeader read_eth_header() override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.read_eth_header();
        }
        bytes32_t state_root() override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.state_root();
        }
        bytes32_t receipts_root() override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.receipts_root();
        }
        bytes32_t transactions_root() override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.transactions_root();
        }
        std::optional<bytes32_t> withdrawals_root() override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.withdrawals_root();
        }
        void set_block_and_prefix(
            uint64_t bn, bytes32_t const &bid = bytes32_t{}) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            inner.set_block_and_prefix(bn, bid);
        }
        void finalize(uint64_t bn, bytes32_t const &bid) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            inner.finalize(bn, bid);
        }
        void update_verified_block(uint64_t bn) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            inner.update_verified_block(bn);
        }
        void update_voted_metadata(uint64_t bn, bytes32_t const &bid) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            inner.update_voted_metadata(bn, bid);
        }
        void
        update_proposed_metadata(uint64_t bn, bytes32_t const &bid) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            inner.update_proposed_metadata(bn, bid);
        }
        uint64_t get_block_number() const override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            return inner.get_block_number();
        }
        void commit(
            bytes32_t const &bid, CommitBuilder &b, BlockHeader const &h,
            StateDeltas const &sd,
            std::function<void(BlockHeader &)> fn) override
        {
            std::lock_guard<std::mutex> const lk{mtx};
            inner.commit(bid, b, h, sd, std::move(fn));
        }
    };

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
    EXPECT_EQ(pcfg.serial_fallback_blocks.load(), 0u);
    EXPECT_GE(pcfg.demoted_txs.load(), 1u);

    std::filesystem::remove(fp_path);
    std::filesystem::remove(sum_path);
}

TYPED_TEST(
    TraitsTest, StaticCallReadWriteSlotAndStage2IntraFrameSStoreSoundness)
{
    using Trait = typename TestFixture::Trait;

    Address const beneficiary = make_addr(0x7099);
    Address const proxy_addr = make_addr(0x7010);
    Address const impl_addr = make_addr(0x7011);
    Address const caller_contract_addr = make_addr(0x7012);
    Address const deposit_contract_addr = make_addr(0x7013);

    // 1. impl_addr: reads slot 0x05 and returns 1
    byte_string const impl_code{
        0x60, 0x05, 0x54, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00, 0xf3};
    auto const impl_hash = to_bytes(keccak256(impl_code));
    auto const impl_icode = vm::make_shared_intercode(impl_code);

    // 2. proxy_addr: unconditionally SLOADs admin_slot (0xaa), branches on
    // CALLER == admin: if admin, SSTOREs admin_slot (0xaa) from calldata(4)
    // (co-occurring read + write on slot 0xaa in Stage-1 summary!); else
    // SLOADs impl_slot (0xbb) and DELEGATECALLs impl_addr.
    byte_string proxy_code{};
    {
        auto op = [&](uint8_t b) { proxy_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0xaa);
        op(0x54); // SLOAD(0xaa)
        op(0x33); // CALLER
        op(0x14); // EQ
        size_t const jumpi_admin_pos = proxy_code.size();
        push1(0x00); // placeholder for admin JUMPDEST
        op(0x57);    // JUMPI

        // Fallback path: DELEGATECALL(GAS, SLOAD(0xbb), 0, 0, 0, 0)
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0xbb);
        op(0x54); // SLOAD(0xbb)
        op(0x5a); // GAS
        op(0xf4); // DELEGATECALL
        push1(0x20);
        push1(0x00);
        push1(0x00);
        op(0x3e); // RETURNDATACOPY
        push1(0x20);
        push1(0x00);
        op(0xf3); // RETURN

        proxy_code[jumpi_admin_pos + 1] =
            static_cast<uint8_t>(proxy_code.size());
        op(0x5b); // JUMPDEST (admin path)
        push1(0x04);
        op(0x35); // CALLDATALOAD(4)
        push1(0xaa);
        op(0x55); // SSTORE(0xaa, new_admin)
        op(0x00); // STOP
    }
    auto const proxy_hash = to_bytes(keccak256(proxy_code));
    auto const proxy_icode = vm::make_shared_intercode(proxy_code);

    // 3. caller_contract_addr: STATICCALLs proxy_addr with selector 0x8da5cb5b
    byte_string caller_code{};
    {
        auto op = [&](uint8_t b) { caller_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        op(0x63);
        op(0x8d);
        op(0xa5);
        op(0xcb);
        op(0x5b);
        push1(0x00);
        op(0x52); // MSTORE(0, 0x8da5cb5b)
        push1(0x20);
        push1(0x00);
        push1(0x04);
        push1(0x1c);
        op(0x73);
        caller_code.append(proxy_addr.bytes, 20);
        op(0x5a);
        op(0xfa); // STATICCALL
        op(0x50);
        push1(0x01);
        push1(0x01);
        op(0x55); // SSTORE(1, 1)
        op(0x00);
    }
    auto const caller_hash = to_bytes(keccak256(caller_code));
    auto const caller_icode = vm::make_shared_intercode(caller_code);

    // 4. deposit_contract_addr (Stage-2 intra-frame SSTORE -> SLOAD hazard):
    // Forces Stage-2 via calldata-dependent loop/branch, then branches on
    // SELFBALANCE: fallthrough writes SSTORE(slot 0, 1) and falls into join;
    // true-jump skips directly to join; join reads SLOAD(slot 0) and if != 0
    // reads SLOAD(slot 2) and writes SSTORE(slot 3, val).
    byte_string deposit_code{};
    {
        auto op = [&](uint8_t b) { deposit_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        // Dynamic CALLDATALOAD(CALLDATALOAD(4)) so Stage-1 marks needs_concrete_eval
        push1(0x04);
        op(0x35);
        op(0x35);
        op(0x50);

        // JUMPI(join_pc, LT(GAS, 100)): GAS is Unknown in Stage 2 (so JUMPI
        // enqueues join_pc on top of LIFO worklist!), while at runtime GAS > 100
        // so LT(GAS, 100) == 0 and execution falls through to SSTORE(slot 0, 1).
        push1(100);
        op(0x5a); // GAS
        op(0x10); // LT
        size_t const jumpi_join_pos = deposit_code.size();
        push1(0x00);
        op(0x57); // JUMPI -> pushed top of LIFO worklist!

        // Fallthrough: SSTORE(slot 0, 1)
        push1(0x01);
        push1(0x00);
        op(0x55);

        // Join JUMPDEST: SLOAD(slot 0); ISZERO; JUMPI(done_pc)
        deposit_code[jumpi_join_pos + 1] =
            static_cast<uint8_t>(deposit_code.size());
        op(0x5b); // JUMPDEST
        push1(0x00);
        op(0x54); // SLOAD(slot 0) — pre-block value is 0, but SSTORE above wrote 1!
        op(0x15); // ISZERO
        size_t const jumpi_done_pos = deposit_code.size();
        push1(0x00);
        op(0x57); // JUMPI

        // Conditional read of slot 2 + write of slot 3:
        push1(0x02);
        op(0x54); // SLOAD(slot 2) — MUST NOT BE MISSED!
        push1(0x03);
        op(0x55); // SSTORE(slot 3)

        deposit_code[jumpi_done_pos + 1] =
            static_cast<uint8_t>(deposit_code.size());
        op(0x5b);
        op(0x00);
    }
    auto const deposit_hash = to_bytes(keccak256(deposit_code));
    auto const deposit_icode = vm::make_shared_intercode(deposit_code);

    constexpr size_t NUM_TXS = 2;
    auto const init_db = [&](TrieDb &tdb) {
        bytes32_t const admin_slot = store_be_as<bytes32_t>(uint256_t{0xaa});
        bytes32_t const admin_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(make_addr(0x9999)));
        bytes32_t const impl_slot = store_be_as<bytes32_t>(uint256_t{0xbb});
        bytes32_t const impl_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(impl_addr));
        bytes32_t const slot2 = store_be_as<bytes32_t>(uint256_t{0x02});
        bytes32_t const slot2_val = store_be_as<bytes32_t>(uint256_t{0x42});

        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1_ether, .code_hash = NULL_HASH, .nonce = 1}}}},
            {impl_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = impl_hash, .nonce = 1}},
                 .storage =
                     {{store_be_as<bytes32_t>(uint256_t{0x05}),
                       {bytes32_t{}, store_be_as<bytes32_t>(uint256_t{7})}}}}},
            {proxy_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = proxy_hash, .nonce = 1}},
                 .storage =
                     {{admin_slot, {bytes32_t{}, admin_val}},
                      {impl_slot, {bytes32_t{}, impl_val}}}}},
            {caller_contract_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = caller_hash, .nonce = 1}}}},
            {deposit_contract_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = deposit_hash, .nonce = 1}},
                 .storage = {{slot2, {bytes32_t{}, slot2_val}}}}},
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
                make_addr(0x7100 + i),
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
                {impl_hash, impl_icode},
                {proxy_hash, proxy_icode},
                {caller_hash, caller_icode},
                {deposit_hash, deposit_icode},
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

    std::vector<Address> senders{make_addr(0x7100), make_addr(0x7101)};
    std::vector<std::vector<std::optional<Address>>> const authorities(NUM_TXS);
    block.transactions.resize(NUM_TXS);
    {
        Transaction tx0{
            .sc = {.signature = {.r = 1, .s = 10}},
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE + 2'000'000'000ULL,
            .gas_limit = 250'000,
            .value = 0,
            .to = caller_contract_addr,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 1'000'000'000ULL,
        };
        byte_string cd1(36, 0);
        cd1[0] = 0xd7;
        cd1[1] = 0xbb;
        cd1[2] = 0x99;
        cd1[3] = 0xba;
        cd1[35] = 0x04;
        Transaction tx1{
            .sc = {.signature = {.r = 1, .s = 11}},
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE + 2'000'000'000ULL,
            .gas_limit = 250'000,
            .value = 1000, // pushes SELFBALANCE >= 100 -> executes SSTORE(0,1) + SLOAD(2)!
            .to = deposit_contract_addr,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 1'000'000'000ULL,
        };
        tx1.data = std::move(cd1);
        block.transactions[0] = std::move(tx0);
        block.transactions[1] = std::move(tx1);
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
        ("monad_static_v34_ideal_" + std::to_string(::getpid()) + ".bin");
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
        ("monad_static_v34_sum_" + std::to_string(::getpid()) + ".bin");
    ASSERT_GT(build_static_summary_file(sum_path, {}, &tdb_seq, 2), 0u);
    StaticSummaryStore store{sum_path};
    IdealFootprintReader ideal_reader{fp_path};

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
        auto const par_receipts = run_block(tdb_par);
        ASSERT_EQ(par_receipts.size(), seq_receipts.size());
        for (size_t i = 0; i < NUM_TXS; ++i) {
            EXPECT_EQ(par_receipts[i].status, seq_receipts[i].status);
            EXPECT_EQ(par_receipts[i].gas_used, seq_receipts[i].gas_used);
        }
    }

    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    EXPECT_EQ(stats.soundness_violations.load(), 0u);
    EXPECT_EQ(stats.predicted_txs.load(), 2u);

    std::filesystem::remove(fp_path);
    std::filesystem::remove(sum_path);
}

TYPED_TEST(
    TraitsTest, Phase1VariantAVsVariantBRouterSelectAndMulticallDifferential)
{
    using Trait = typename TestFixture::Trait;

    Address const beneficiary = make_addr(0x8099);
    Address const token_a_addr = make_addr(0x8010);
    Address const token_b_addr = make_addr(0x8020);
    Address const fee_owner_addr = make_addr(0x8030);
    Address const router_addr = make_addr(0x8040);

    // 1. USDT-like token (token_a_addr & token_b_addr):
    // Selector 0xa9059cbb: FIRST writes SSTORE(keccak256(CALLER, 2), 1) and
    // SSTORE(keccak256(to, 2), 1), THEN SLOADs Const(0) (`owner`) and writes
    // SSTORE(keccak256(owner, 2), 1), returning 32-byte `true`!
    byte_string usdt_code{};
    {
        auto op = [&](uint8_t b) { usdt_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        auto push4 = [&](uint32_t v) {
            op(0x63);
            op(static_cast<uint8_t>((v >> 24) & 0xff));
            op(static_cast<uint8_t>((v >> 16) & 0xff));
            op(static_cast<uint8_t>((v >> 8) & 0xff));
            op(static_cast<uint8_t>(v & 0xff));
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        push4(0xa9059cbbu);
        op(0x14);
        size_t const j_ok = usdt_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd); // REVERT

        usdt_code[j_ok + 1] = static_cast<uint8_t>(usdt_code.size());
        op(0x5b); // JUMPDEST
        // SSTORE(keccak256(CALLER, 2), 7)
        op(0x33);
        push1(0x00);
        op(0x52);
        push1(0x02);
        push1(0x20);
        op(0x52);
        push1(0x07);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x55);
        // SSTORE(keccak256(to, 2), 8)
        push1(0x04);
        op(0x35);
        push1(0x00);
        op(0x52);
        push1(0x08);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x55);
        // SLOAD(Const(0)) AFTER keccak SSTOREs -> SSTORE(keccak256(owner, 2), 9)
        push1(0x00);
        op(0x54);
        push1(0x00);
        op(0x52);
        push1(0x09);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x55);
        // Return 32-byte 1
        push1(0x01);
        push1(0x00);
        op(0x52);
        push1(0x20);
        push1(0x00);
        op(0xf3);
    }
    auto const usdt_hash = to_bytes(keccak256(usdt_code));
    auto const usdt_icode = vm::make_shared_intercode(usdt_code);

    // 2. Router + Multicall contract:
    // - Selector 0x38ed1739(amountIn, amountOutMin, address[] path, to, deadline):
    //   Reads path offset at cd[68], length at cd[4 + rel_off], loops over
    //   elements, sorts (path[0], path[1]) via LT diamond -> t0, t1, calls
    //   t0.transfer(to, 1), bumps mem[0x40] by aligned RETURNDATASIZE, then
    //   allocates from mem[0x40] (`sym_rel_mem`) to call t1.transfer(to, 1)!
    // - Selector 0xac9650d8 `multicall(bytes[])`:
    //   Loops i = 0 .. K-1 executing DELEGATECALL(GAS, ADDRESS, slice, len, 0, 0).
    byte_string router_code{};
    {
        auto op = [&](uint8_t b) { router_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        auto push2 = [&](uint16_t v) {
            op(0x61);
            op(static_cast<uint8_t>((v >> 8) & 0xff));
            op(static_cast<uint8_t>(v & 0xff));
        };
        auto patch2 = [&](size_t pos, size_t target) {
            router_code[pos + 1] = static_cast<uint8_t>((target >> 8) & 0xff);
            router_code[pos + 2] = static_cast<uint8_t>(target & 0xff);
        };
        auto push4 = [&](uint32_t v) {
            op(0x63);
            op(static_cast<uint8_t>((v >> 24) & 0xff));
            op(static_cast<uint8_t>((v >> 16) & 0xff));
            op(static_cast<uint8_t>((v >> 8) & 0xff));
            op(static_cast<uint8_t>(v & 0xff));
        };

        // MSTORE(0x40, 0x80)
        push1(0x80);
        push1(0x40);
        op(0x52);

        // Selector load: SHR(224, CALLDATALOAD(0))
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        op(0x80); // DUP1
        push4(0x38ed1739u);
        op(0x14);
        size_t const j_swap = router_code.size();
        push2(0);
        op(0x57);

        push4(0xac9650d8u);
        op(0x14);
        size_t const j_multi = router_code.size();
        push2(0);
        op(0x57);

        push1(0x00);
        push1(0x00);
        op(0xfd);

        // --- swap(amountIn, amountOutMin, path, to, deadline) ---
        patch2(j_swap, router_code.size());
        op(0x5b); // JUMPDEST
        op(0x50); // pop selector
        // Read all 5 static head words so tuple head size (160) is observed:
        push1(0x04);
        op(0x35);
        op(0x50);
        push1(0x24);
        op(0x35);
        op(0x50);
        push1(0x64);
        op(0x35); // `to` on stack!
        push1(0x84);
        op(0x35);
        op(0x50);

        // base = 4 + CALLDATALOAD(68); len = CALLDATALOAD(base)
        push1(0x44);
        op(0x35);
        push1(0x04);
        op(0x01); // stack: [to, arr_base]
        op(0x80);
        op(0x35); // stack: [to, arr_base, len]

        // Copy loop: i = 0; while (i < len) { mem[0x80 + 32*i] = cd[arr_base + 32 + 32*i]; ++i; }
        push1(0x00); // stack: [to, arr_base, len, i]
        size_t const loop_hdr = router_code.size();
        op(0x5b);
        op(0x81); // DUP2 (len)
        op(0x81); // DUP2 (i)
        op(0x10); // LT(i, len)
        op(0x15); // ISZERO
        size_t const j_loop_exit = router_code.size();
        push2(0);
        op(0x57);

        // offset = i * 32
        op(0x80);
        push1(0x05);
        op(0x1b); // i << 5
        // val = cd[arr_base + 32 + (i<<5)]
        op(0x80);
        op(0x84); // DUP5 (arr_base)
        push1(0x20);
        op(0x01);
        op(0x01);
        op(0x35); // stack: [to, arr_base, len, i, off, elem]
        op(0x90); // SWAP1 -> [..., elem, off]
        push1(0x80);
        op(0x01); // 0x80 + off
        op(0x52); // MSTORE(0x80 + off, elem)

        push1(0x01);
        op(0x01); // i + 1
        push2(static_cast<uint16_t>(loop_hdr));
        op(0x56); // JUMP

        patch2(j_loop_exit, router_code.size());
        op(0x5b);
        op(0x50); // pop i
        op(0x50); // pop len
        op(0x50); // pop arr_base -> stack: [to]
        push2(0x0100);
        push1(0x40);
        op(0x52); // mem[0x40] = 0x100

        // Load a = mem[0x80], b = mem[0xa0], sort via LT(a, b) diamond:
        push1(0x80);
        op(0x51); // a
        push1(0xa0);
        op(0x51); // b -> stack: [to, a, b]
        op(0x80); // DUP1 (b)
        op(0x82); // DUP3 (a)
        op(0x10); // LT(a, b)
        size_t const j_sorted = router_code.size();
        push2(0);
        op(0x57);
        // False arm (a >= b): swap so stack becomes [to, b, a]
        op(0x90); // SWAP1
        patch2(j_sorted, router_code.size());
        op(0x5b); // Join! Stack: [to, t0, t1]

        // Call 1: t0.transfer(to, 1) at mem[0x100..0x144], then bump mem[0x40] by RETURNDATASIZE!
        push4(0xa9059cbbu);
        push1(0xe0);
        op(0x1b);
        push2(0x0100);
        op(0x52);
        op(0x82); // DUP3 (to)
        push2(0x0104);
        op(0x52);
        push1(0x01);
        push2(0x0124);
        op(0x52);
        push1(0x00);
        push1(0x00);
        push1(0x44);
        push2(0x0100);
        push1(0x00);
        op(0x86); // DUP7 (t0)
        op(0x5a);
        op(0xf1); // CALL
        op(0x50); // pop success

        // Copy RETURNDATACOPY(0x0160, 0, RETURNDATASIZE) and MSTORE(0x40, 0x0160 + ((rds + 31) & ~31))!
        op(0x3d); // RETURNDATASIZE
        push1(0x00);
        push2(0x0160);
        op(0x3e); // RETURNDATACOPY
        push1(0x1f);
        op(0x19); // ~31
        op(0x3d); // RETURNDATASIZE
        push1(0x1f);
        op(0x01);
        op(0x16); // (rds + 31) & ~31
        push2(0x0160);
        op(0x01);
        push1(0x40);
        op(0x52); // mem[0x40] = sym_base!

        // Call 2: allocate at ptr = MLOAD(0x40) (`sym_rel_mem`) and call t1.transfer(to, 2)!
        push1(0x40);
        op(0x51); // ptr -> stack: [to, t0, t1, ptr]
        push4(0xa9059cbbu);
        push1(0xe0);
        op(0x1b);
        op(0x81); // DUP2 (ptr)
        op(0x52); // MSTORE(ptr, 0xa9059cbb...)
        op(0x83); // DUP4 (to)
        op(0x81); // DUP2 (ptr)
        push1(0x04);
        op(0x01);
        op(0x52); // MSTORE(ptr + 4, to)
        push1(0x02);
        op(0x81); // DUP2 (ptr)
        push1(0x24);
        op(0x01);
        op(0x52); // MSTORE(ptr + 36, 2)
        push1(0x00);
        push1(0x00);
        push1(0x44);
        op(0x83); // DUP4 (ptr)
        push1(0x00);
        op(0x86); // DUP7 (t1)
        op(0x5a);
        op(0xf1); // CALL
        op(0x50);
        op(0x00); // STOP

        // --- multicall(bytes[] data) (0xac9650d8) ---
        patch2(j_multi, router_code.size());
        op(0x5b);
        // arr_base = 4 + cd[4]; cnt = cd[arr_base]; elem_heads = arr_base + 32
        push1(0x04);
        op(0x35);
        push1(0x04);
        op(0x01); // arr_base
        op(0x80);
        op(0x35); // cnt
        op(0x90);
        push1(0x20);
        op(0x01); // stack: [cnt, elem_heads]
        push1(0x00); // i = 0 -> stack: [cnt, elem_heads, i]

        size_t const mc_hdr = router_code.size();
        op(0x5b);
        op(0x82); // DUP3 (cnt)
        op(0x81); // DUP2 (i)
        op(0x10); // LT(i, cnt)
        op(0x15);
        size_t const j_mc_done = router_code.size();
        push2(0);
        op(0x57);

        // e_off = elem_heads + cd[elem_heads + 32*i]
        op(0x80);
        push1(0x05);
        op(0x1b);
        op(0x82); // elem_heads
        op(0x01);
        op(0x35); // rel_i
        op(0x82); // elem_heads
        op(0x01); // e_off -> stack: [cnt, elem_heads, i, e_off]
        op(0x80);
        op(0x35); // slen -> stack: [cnt, elem_heads, i, e_off, slen]
        // CALLDATACOPY(0x80, e_off + 32, slen)
        op(0x80); // slen
        op(0x82); // e_off
        push1(0x20);
        op(0x01); // e_off + 32
        push1(0x80);
        op(0x37); // CALLDATACOPY
        // DELEGATECALL(GAS, ADDRESS, 0x80, slen, 0, 0)
        push1(0x00);
        push1(0x00);
        op(0x82); // slen
        push1(0x80);
        op(0x30); // ADDRESS
        op(0x5a);
        op(0xf4); // DELEGATECALL
        op(0x50); // pop success
        op(0x50); // pop slen
        op(0x50); // pop e_off

        push1(0x01);
        op(0x01); // i + 1
        push2(static_cast<uint16_t>(mc_hdr));
        op(0x56);

        patch2(j_mc_done, router_code.size());
        op(0x5b);
        op(0x00); // STOP
    }
    auto const router_hash = to_bytes(keccak256(router_code));
    auto const router_icode = vm::make_shared_intercode(router_code);

    constexpr size_t NUM_TXS = 3;
    auto const init_db = [&](TrieDb &tdb) {
        bytes32_t const owner_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(fee_owner_addr));
        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1_ether, .code_hash = NULL_HASH, .nonce = 1}}}},
            {token_a_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = usdt_hash, .nonce = 1}},
                 .storage = {{bytes32_t{}, {bytes32_t{}, owner_val}}}}},
            {token_b_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = usdt_hash, .nonce = 1}},
                 .storage = {{bytes32_t{}, {bytes32_t{}, owner_val}}}}},
            {router_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = router_hash, .nonce = 1}}}},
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
                make_addr(0x8100 + i),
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
                {usdt_hash, usdt_icode},
                {router_hash, router_icode},
                {SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE}},
            BlockHeader{.number = 0});
    };

    auto const build_swap_calldata = [&](Address const &p0,
                                         Address const &p1,
                                         Address const &recip) {
        byte_string cd(4 + 256, 0);
        cd[0] = 0x38;
        cd[1] = 0xed;
        cd[2] = 0x17;
        cd[3] = 0x39;
        cd[4 + 31] = 10;              // amountIn
        cd[36 + 31] = 1;              // amountOutMin
        cd[68 + 31] = 160;            // path rel_off = 160
        std::memcpy(cd.data() + 100 + 12, recip.bytes, 20);
        cd[132 + 31] = 99;            // deadline
        cd[164 + 31] = 2;             // path.length = 2
        std::memcpy(cd.data() + 196 + 12, p0.bytes, 20);
        std::memcpy(cd.data() + 228 + 12, p1.bytes, 20);
        return cd;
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

    std::vector<Address> senders{
        make_addr(0x8100), make_addr(0x8101), make_addr(0x8102)};
    std::vector<std::vector<std::optional<Address>>> const authorities(NUM_TXS);
    block.transactions.resize(NUM_TXS);
    {
        // tx0: direct USDT-like transfer
        Transaction tx0{
            .sc = {.signature = {.r = 1, .s = 20}},
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE + 2'000'000'000ULL,
            .gas_limit = 250'000,
            .value = 0,
            .to = token_a_addr,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 1'000'000'000ULL,
        };
        tx0.data = encode_erc20_transfer(make_addr(0x8900), 50);

        // tx1: router swap with unsorted [token_b, token_a] -> exercises LT Select!
        Transaction tx1 = tx0;
        tx1.sc.signature.s = 21;
        tx1.to = router_addr;
        tx1.data = build_swap_calldata(token_b_addr, token_a_addr, make_addr(0x8901));

        // tx2: router.multicall([swap(a, b, r1), swap(b, a, r2)])!
        byte_string const sub0 =
            build_swap_calldata(token_a_addr, token_b_addr, make_addr(0x8902));
        byte_string const sub1 =
            build_swap_calldata(token_b_addr, token_a_addr, make_addr(0x8903));
        // sub0/sub1 are 260 bytes -> padded to 288 bytes each
        byte_string mc(4 + 32 + 32 + 64 + (32 + 288) * 2, 0);
        mc[0] = 0xac;
        mc[1] = 0x96;
        mc[2] = 0x50;
        mc[3] = 0xd8;
        mc[4 + 31] = 32;   // head_off = 32
        mc[36 + 31] = 2;   // K = 2
        mc[68 + 31] = 64;  // elem0 rel = 64 (offset 132)
        uint16_t const rel1 = 64 + 32 + 288; // 384
        mc[100 + 30] = static_cast<uint8_t>((rel1 >> 8) & 0xff);
        mc[100 + 31] = static_cast<uint8_t>(rel1 & 0xff);
        mc[132 + 30] = static_cast<uint8_t>((sub0.size() >> 8) & 0xff);
        mc[132 + 31] = static_cast<uint8_t>(sub0.size() & 0xff);
        std::memcpy(mc.data() + 164, sub0.data(), sub0.size());
        size_t const e1_off = 68 + rel1;
        mc[e1_off + 30] = static_cast<uint8_t>((sub1.size() >> 8) & 0xff);
        mc[e1_off + 31] = static_cast<uint8_t>(sub1.size() & 0xff);
        std::memcpy(mc.data() + e1_off + 32, sub1.data(), sub1.size());

        Transaction tx2 = tx0;
        tx2.sc.signature.s = 22;
        tx2.gas_limit = 500'000;
        tx2.to = router_addr;
        tx2.data = std::move(mc);

        block.transactions[0] = std::move(tx0);
        block.transactions[1] = std::move(tx1);
        block.transactions[2] = std::move(tx2);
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
        ("monad_static_v4ab_ideal_" + std::to_string(::getpid()) + ".bin");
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
    for (auto const &r : seq_receipts) {
        ASSERT_EQ(r.status, 1u);
    }

    // Variant A (Phase1Base): predicts USDT-like tx0, marks router/multicall inf
    {
        auto const sum_a =
            std::filesystem::temp_directory_path() /
            ("monad_static_v4a_sum_" + std::to_string(::getpid()) + ".bin");
        ASSERT_GT(
            build_static_summary_file(
                sum_a, {}, &tdb_seq, 2, StaticAnalysisMode::Phase1Base),
            0u);
        StaticSummaryStore store_a{sum_a};
        EXPECT_EQ(store_a.mode(), StaticAnalysisMode::Phase1Base);
        IdealFootprintReader ideal_a{fp_path};

        mpt::Db raw_a{std::make_unique<InMemoryMachine>()};
        TrieDb tdb_a{raw_a};
        init_db(tdb_a);
        StaticFootprintStats stats_a{};
        {
            ScopedParallelCommitConfig const guard{
                true, nullptr, nullptr, {}, false, &store_a, &ideal_a, &stats_a};
            auto const rec_a = run_block(tdb_a);
            ASSERT_EQ(rec_a.size(), seq_receipts.size());
        }
        EXPECT_EQ(tdb_a.state_root(), tdb_seq.state_root());
        EXPECT_EQ(stats_a.soundness_violations.load(), 0u);
        EXPECT_EQ(stats_a.predicted_txs.load(), 1u);
        EXPECT_EQ(stats_a.router_spec_txs.load(), 0u);
        std::filesystem::remove(sum_a);
    }

    // Variant B (Phase1Routers): predicts ALL 3 txs finitely with 0 violations!
    {
        auto const sum_b =
            std::filesystem::temp_directory_path() /
            ("monad_static_v4b_sum_" + std::to_string(::getpid()) + ".bin");
        ASSERT_GT(
            build_static_summary_file(
                sum_b, {}, &tdb_seq, 2, StaticAnalysisMode::Phase1Routers),
            0u);
        StaticSummaryStore store_b{sum_b};
        EXPECT_EQ(store_b.mode(), StaticAnalysisMode::Phase1Routers);
        IdealFootprintReader ideal_b{fp_path};

        mpt::Db raw_b{std::make_unique<InMemoryMachine>()};
        TrieDb tdb_b{raw_b};
        init_db(tdb_b);
        StaticFootprintStats stats_b{};
        {
            ScopedParallelCommitConfig const guard{
                true, nullptr, nullptr, {}, false, &store_b, &ideal_b, &stats_b};
            auto const rec_b = run_block(tdb_b);
            ASSERT_EQ(rec_b.size(), seq_receipts.size());
        }
        EXPECT_EQ(tdb_b.state_root(), tdb_seq.state_root());
        EXPECT_EQ(stats_b.soundness_violations.load(), 0u);
        EXPECT_EQ(stats_b.predicted_txs.load(), 3u);
        EXPECT_EQ(stats_b.router_spec_txs.load(), 2u);
        std::filesystem::remove(sum_b);
    }

    std::filesystem::remove(fp_path);
}

TEST(ParallelCommitSystem, WildcardStorageGadgetExactConflictMatrix)
{
    Address const addr_a = make_addr(0xa100);
    Address const addr_b = make_addr(0xb200);
    Address const fee_sink = make_addr(0xfee0);
    bytes32_t const s1 = store_be_as<bytes32_t>(uint256_t{1});
    bytes32_t const s2 = store_be_as<bytes32_t>(uint256_t{2});

    auto const mk_read_slot = [](Address const &a, bytes32_t const &s) {
        TxFootprint fp{.infinite = false};
        fp.reads.push_back(hash_slot_key(a, s));
        fp.reads.push_back(hash_storage_wildcard_write_key(a));
        return fp;
    };
    auto const mk_write_slot = [](Address const &a, bytes32_t const &s) {
        TxFootprint fp{.infinite = false};
        fp.writes.push_back(hash_slot_key(a, s));
        fp.reads.push_back(hash_storage_wildcard_write_key(a));
        fp.reads.push_back(hash_storage_wildcard_read_key(a));
        return fp;
    };
    auto const mk_read_all = [](Address const &a) {
        TxFootprint fp{.infinite = false, .has_wildcard_storage = true};
        fp.writes.push_back(hash_storage_wildcard_read_key(a));
        fp.reads.push_back(hash_storage_wildcard_write_key(a));
        return fp;
    };
    auto const mk_write_all = [](Address const &a) {
        TxFootprint fp{.infinite = false, .has_wildcard_storage = true};
        fp.writes.push_back(hash_storage_wildcard_write_key(a));
        fp.writes.push_back(hash_storage_wildcard_read_key(a));
        return fp;
    };

    auto const count_edges = [&](TxFootprint const &f0, TxFootprint const &f1) {
        std::array<TxFootprint, 2> const fps{f0, f1};
        ParallelCommitSystem const pcs{2u, fps, fee_sink};
        return pcs.total_edges();
    };

    // Distinct exact slot writes on the SAME contract MUST NOT conflict!
    EXPECT_EQ(count_edges(mk_write_slot(addr_a, s1), mk_write_slot(addr_a, s2)), 0u);
    // Same exact slot write conflicts:
    EXPECT_EQ(count_edges(mk_write_slot(addr_a, s1), mk_write_slot(addr_a, s1)), 1u);
    // ReadSlot vs ReadAllStorage on same contract MUST NOT conflict:
    EXPECT_EQ(count_edges(mk_read_slot(addr_a, s1), mk_read_all(addr_a)), 0u);
    EXPECT_EQ(count_edges(mk_read_all(addr_a), mk_read_slot(addr_a, s1)), 0u);
    // WriteSlot vs ReadAllStorage (both orders) MUST conflict:
    EXPECT_EQ(count_edges(mk_write_slot(addr_a, s1), mk_read_all(addr_a)), 1u);
    EXPECT_EQ(count_edges(mk_read_all(addr_a), mk_write_slot(addr_a, s1)), 1u);
    // ReadSlot / WriteSlot vs WriteAllStorage (both orders) MUST conflict:
    EXPECT_EQ(count_edges(mk_read_slot(addr_a, s1), mk_write_all(addr_a)), 1u);
    EXPECT_EQ(count_edges(mk_write_all(addr_a), mk_read_slot(addr_a, s1)), 1u);
    EXPECT_EQ(count_edges(mk_write_slot(addr_a, s1), mk_write_all(addr_a)), 1u);
    EXPECT_EQ(count_edges(mk_write_all(addr_a), mk_write_slot(addr_a, s1)), 1u);
    // WriteAllStorage vs ReadAllStorage / WriteAllStorage MUST conflict:
    EXPECT_EQ(count_edges(mk_read_all(addr_a), mk_write_all(addr_a)), 1u);
    EXPECT_EQ(count_edges(mk_write_all(addr_a), mk_read_all(addr_a)), 1u);
    EXPECT_EQ(count_edges(mk_write_all(addr_a), mk_write_all(addr_a)), 1u);
    // WriteAllStorage(A) vs WriteSlot(B, s1) or WriteAllStorage(B) MUST NOT conflict:
    EXPECT_EQ(count_edges(mk_write_all(addr_a), mk_write_slot(addr_b, s1)), 0u);
    EXPECT_EQ(count_edges(mk_write_all(addr_a), mk_write_all(addr_b)), 0u);
}

TYPED_TEST(
    TraitsTest,
    StaticFootprintWildcardSelfContainedAndLoopPool)
{
    using Trait = typename TestFixture::Trait;

    Address const beneficiary = make_addr(0x9001);
    Address const token_addr = make_addr(0x9010);
    Address const loop_impl_addr = make_addr(0x9020);
    Address const loop_proxy_addr = make_addr(0x9021);
    Address const pool_addr = make_addr(0x9030);

    // 1. Standard ERC20-like contract (`transfer(address,uint256)` 0xa9059cbb)
    byte_string token_code{};
    {
        auto op = [&](uint8_t b) { token_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        auto push4 = [&](uint32_t v) {
            op(0x63);
            op(static_cast<uint8_t>((v >> 24) & 0xff));
            op(static_cast<uint8_t>((v >> 16) & 0xff));
            op(static_cast<uint8_t>((v >> 8) & 0xff));
            op(static_cast<uint8_t>(v & 0xff));
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        push4(0xa9059cbbu);
        op(0x14);
        size_t const j_ok = token_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);
        token_code[j_ok + 1] = static_cast<uint8_t>(token_code.size());
        op(0x5b);
        // SSTORE(keccak256(CALLER, 2), 11)
        op(0x33);
        push1(0x00);
        op(0x52);
        push1(0x02);
        push1(0x20);
        op(0x52);
        push1(0x0b);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x55);
        // SSTORE(keccak256(to, 2), CALLDATALOAD(0x24))
        push1(0x04);
        op(0x35);
        push1(0x00);
        op(0x52);
        push1(0x24);
        op(0x35);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x55);
        push1(0x01);
        push1(0x00);
        op(0x52);
        push1(0x20);
        push1(0x00);
        op(0xf3);
    }
    auto const token_hash = to_bytes(keccak256(token_code));
    auto const token_icode = vm::make_shared_intercode(token_code);

    // 2. Self-contained dynamic jump + dynamic SSTORE loop implementation:
    // Uses a runtime-computed JUMP target (`GAS & 0` + target) so Stage1Builder
    // marks the selector `is_infinite = true`, while whole-contract IR scan
    // proves `is_self_contained = true`! Also reads SELFBALANCE and writes `n`
    // dynamic slots `keccak256(i, 5)`.
    byte_string loop_impl_code{};
    {
        auto op = [&](uint8_t b) { loop_impl_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        // Dynamic JUMP to body (`(GAS & 0) + target_pc`):
        op(0x5a); // GAS (Unknown in Stage1Builder -> dynamic JUMP!)
        push1(0x00);
        op(0x16); // AND -> 0 at runtime, Unknown in Stage1Builder
        size_t const j_body = loop_impl_code.size();
        push1(0x00);
        op(0x01); // ADD
        op(0x56); // JUMP

        loop_impl_code[j_body + 1] = static_cast<uint8_t>(loop_impl_code.size());
        op(0x5b); // JUMPDEST
        op(0x47); // SELFBALANCE
        op(0x50); // POP
        push1(0x04);
        op(0x35); // n = CALLDATALOAD(4)
        push1(0x00); // i = 0 -> stack: [n, i]
        size_t const hdr = loop_impl_code.size();
        op(0x5b); // JUMPDEST
        op(0x81); // DUP2 (n)
        op(0x81); // DUP2 (i)
        op(0x10); // LT(i, n)
        op(0x15); // ISZERO
        size_t const j_exit = loop_impl_code.size();
        push1(0x00);
        op(0x57); // JUMPI exit
        op(0x80); // DUP1 (i)
        push1(0x00);
        op(0x52);
        push1(0x05);
        push1(0x20);
        op(0x52);
        push1(0x2a); // val = 42
        push1(0x40);
        push1(0x00);
        op(0x20); // keccak256(i, 5)
        op(0x55); // SSTORE
        push1(0x01);
        op(0x01); // i + 1
        push1(static_cast<uint8_t>(hdr));
        op(0x56); // JUMP hdr
        loop_impl_code[j_exit + 1] = static_cast<uint8_t>(loop_impl_code.size());
        op(0x5b);
        op(0x00); // STOP
    }
    auto const loop_impl_hash = to_bytes(keccak256(loop_impl_code));
    auto const loop_impl_icode = vm::make_shared_intercode(loop_impl_code);

    // 3. EIP-1967 Proxy forwarding all calldata via DELEGATECALL to slot 0x3608...
    bytes32_t const eip1967_slot = store_be_as<bytes32_t>(uint256_t{7});
    byte_string proxy_code{};
    {
        auto op = [&](uint8_t b) { proxy_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        // CALLDATACOPY(0, 0, CALLDATASIZE)
        op(0x36);
        push1(0x00);
        push1(0x00);
        op(0x37);
        // DELEGATECALL(GAS, SLOAD(7), 0, CALLDATASIZE, 0, 0)
        push1(0x00);
        push1(0x00);
        op(0x36);
        push1(0x00);
        push1(0x07);
        op(0x54);
        op(0x5a);
        op(0xf4);
        op(0x50);
        op(0x00);
    }
    auto const proxy_hash = to_bytes(keccak256(proxy_code));
    auto const proxy_icode = vm::make_shared_intercode(proxy_code);

    // 4. UniswapV3-style pool contract (`swap(uint256 ticks, address to)` 0x128acb08):
    // - Initializes mem[0x40] = 0x80
    // - Runs dynamic tick loop allocating memory from mem[0x40] AND writing
    //   struct-mapping slots `keccak256(i, 9) + 1` (exercises mem[0x40] OpaqueSym
    //   loop widening + struct-offset non-aliasing + writes_all_self_storage!)
    // - After the loop, loads `token0 = SLOAD(0)` (not poisoned!) and allocates
    //   calldata at `ptr = MLOAD(0x40)` to call `token0.transfer(to, 5)`!
    byte_string pool_code{};
    {
        auto op = [&](uint8_t b) { pool_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        auto push2 = [&](uint16_t v) {
            op(0x61);
            op(static_cast<uint8_t>((v >> 8) & 0xff));
            op(static_cast<uint8_t>(v & 0xff));
        };
        auto patch2 = [&](size_t pos, size_t target) {
            pool_code[pos + 1] = static_cast<uint8_t>((target >> 8) & 0xff);
            pool_code[pos + 2] = static_cast<uint8_t>(target & 0xff);
        };
        auto push4 = [&](uint32_t v) {
            op(0x63);
            op(static_cast<uint8_t>((v >> 24) & 0xff));
            op(static_cast<uint8_t>((v >> 16) & 0xff));
            op(static_cast<uint8_t>((v >> 8) & 0xff));
            op(static_cast<uint8_t>(v & 0xff));
        };

        push1(0x80);
        push1(0x40);
        op(0x52); // mem[0x40] = 0x80

        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        push4(0x128acb08u);
        op(0x14);
        size_t const j_ok = pool_code.size();
        push2(0);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        patch2(j_ok, pool_code.size());
        op(0x5b);
        push1(0x04);
        op(0x35); // ticks = cd[4]
        push1(0x00); // i = 0 -> stack: [ticks, i]

        size_t const loop_hdr = pool_code.size();
        op(0x5b);
        op(0x81); // ticks
        op(0x81); // i
        op(0x10); // LT(i, ticks)
        op(0x15);
        size_t const j_done = pool_code.size();
        push2(0);
        op(0x57);

        // Allocate 32 bytes from mem[0x40] inside the loop!
        push1(0x40);
        op(0x51); // fmp
        op(0x81); // i
        op(0x81); // fmp
        op(0x52); // MSTORE(fmp, i)
        push1(0x20);
        op(0x01); // fmp + 32
        push1(0x40);
        op(0x52); // mem[0x40] = fmp + 32

        // Struct-mapping SSTORE: SSTORE(keccak256(i, 9) + 1, 77)
        op(0x80); // i
        push1(0x00);
        op(0x52);
        push1(0x09);
        push1(0x20);
        op(0x52);
        push1(0x4d); // val = 77
        push1(0x40);
        push1(0x00);
        op(0x20); // keccak256(i, 9)
        push1(0x01);
        op(0x01); // + 1 (struct field offset!)
        op(0x55); // SSTORE

        push1(0x01);
        op(0x01); // i + 1
        push2(static_cast<uint16_t>(loop_hdr));
        op(0x56);

        patch2(j_done, pool_code.size());
        op(0x5b);
        op(0x50); // pop i
        op(0x50); // pop ticks

        // Post-loop: allocate calldata at ptr = MLOAD(0x40) (`sym_rel_mem`) and
        // call SLOAD(0).transfer(cd[0x24], 5)!
        push1(0x40);
        op(0x51); // ptr
        push4(0xa9059cbbu);
        push1(0xe0);
        op(0x1b);
        op(0x81); // ptr
        op(0x52);
        push1(0x24);
        op(0x35); // to = cd[0x24]
        op(0x81); // ptr
        push1(0x04);
        op(0x01);
        op(0x52); // MSTORE(ptr + 4, to)
        push1(0x05);
        op(0x81); // ptr
        push1(0x24);
        op(0x01);
        op(0x52); // MSTORE(ptr + 36, 5)

        push1(0x00);
        push1(0x00);
        push1(0x44);
        op(0x83); // ptr
        push1(0x00); // val = 0
        push1(0x00);
        op(0x54); // SLOAD(0) == token_addr!
        op(0x5a);
        op(0xf1); // CALL
        op(0x50);
        op(0x00);
    }
    auto const pool_hash = to_bytes(keccak256(pool_code));
    auto const pool_icode = vm::make_shared_intercode(pool_code);

    constexpr size_t NUM_TXS = 4;
    auto const init_db = [&](TrieDb &tdb) {
        bytes32_t const impl_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(loop_impl_addr));
        bytes32_t const tok_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(token_addr));
        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1_ether, .code_hash = NULL_HASH, .nonce = 1}}}},
            {token_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = token_hash, .nonce = 1}}}},
            {loop_impl_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = loop_impl_hash, .nonce = 1}}}},
            {loop_proxy_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 3_ether, .code_hash = proxy_hash, .nonce = 1}},
                 .storage = {{eip1967_slot, {bytes32_t{}, impl_val}}}}},
            {pool_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = pool_hash, .nonce = 1}},
                 .storage = {{bytes32_t{}, {bytes32_t{}, tok_val}}}}},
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
                make_addr(0x9100 + i),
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
                {token_hash, token_icode},
                {loop_impl_hash, loop_impl_icode},
                {proxy_hash, proxy_icode},
                {pool_hash, pool_icode},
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

    std::vector<Address> senders{
        make_addr(0x9100),
        make_addr(0x9101),
        make_addr(0x9102),
        make_addr(0x9103)};
    std::vector<std::vector<std::optional<Address>>> const authorities(NUM_TXS);
    block.transactions.resize(NUM_TXS);
    {
        Transaction tx0{
            .sc = {.signature = {.r = 1, .s = 30}},
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE + 2'000'000'000ULL,
            .gas_limit = 350'000,
            .value = 0,
            .to = token_addr,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 1'000'000'000ULL,
        };
        tx0.data = encode_erc20_transfer(make_addr(0x9900), 10);

        // tx1: pool.swap(ticks=4, to=0x9901) -> wildcard on pool + exact on token!
        Transaction tx1 = tx0;
        tx1.sc.signature.s = 31;
        tx1.to = pool_addr;
        byte_string cd1(68, 0);
        cd1[0] = 0x12;
        cd1[1] = 0x8a;
        cd1[2] = 0xcb;
        cd1[3] = 0x08;
        cd1[4 + 31] = 4; // ticks = 4
        Address const r1 = make_addr(0x9901);
        std::memcpy(cd1.data() + 36 + 12, r1.bytes, 20);
        tx1.data = std::move(cd1);

        // tx2: proxy -> loop_impl(n = 3) -> rescued by is_self_contained!
        Transaction tx2 = tx0;
        tx2.sc.signature.s = 32;
        tx2.to = loop_proxy_addr;
        byte_string cd2(36, 0);
        cd2[0] = 0xde;
        cd2[1] = 0xad;
        cd2[2] = 0xbe;
        cd2[3] = 0xef;
        cd2[4 + 31] = 3;
        tx2.data = std::move(cd2);

        // tx3: token.transfer(0x9902, 20) -> zero conflict with tx2 AND tx1!
        Transaction tx3 = tx0;
        tx3.sc.signature.s = 33;
        tx3.to = token_addr;
        tx3.data = encode_erc20_transfer(make_addr(0x9902), 20);

        block.transactions[0] = std::move(tx0);
        block.transactions[1] = std::move(tx1);
        block.transactions[2] = std::move(tx2);
        block.transactions[3] = std::move(tx3);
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
        ("monad_static_v5_ideal_" + std::to_string(::getpid()) + ".bin");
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
    for (auto const &r : seq_receipts) {
        ASSERT_EQ(r.status, 1u);
    }

    auto const sum_path =
        std::filesystem::temp_directory_path() /
        ("monad_static_v5_sum_" + std::to_string(::getpid()) + ".bin");
    ASSERT_GT(
        build_static_summary_file(
            sum_path, {}, &tdb_seq, 2, StaticAnalysisMode::Phase1Routers),
        0u);
    StaticSummaryStore store{sum_path};
    auto const *const impl_cs = store.find(loop_impl_hash);
    ASSERT_NE(impl_cs, nullptr);
    EXPECT_TRUE(impl_cs->is_self_contained);
    EXPECT_TRUE(impl_cs->contract_has_sstore);
    EXPECT_TRUE(impl_cs->contract_has_selfbalance);

    IdealFootprintReader ideal{fp_path};
    mpt::Db raw_par{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_par{raw_par};
    init_db(tdb_par);
    StaticFootprintStats stats{};
    parallel_commit_runtime_config().reset_stats();
    {
        ScopedParallelCommitConfig const guard{
            true,
            nullptr,
            nullptr,
            {},
            false,
            &store,
            &ideal,
            &stats,
            /*verify_live_state=*/true};
        auto const par_receipts = run_block(tdb_par);
        ASSERT_EQ(par_receipts.size(), seq_receipts.size());
    }
    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    EXPECT_EQ(stats.soundness_violations.load(), 0u);
    EXPECT_EQ(stats.predicted_txs.load(), 4u);
    EXPECT_EQ(stats.wildcard_txs.load(), 2u);
    EXPECT_EQ(stats.analysis_inf_txs.load(), 0u);
    // All 4 txs touch disjoint accounts/slots (token exact slots for tx0/tx1/tx3
    // with distinct senders/recipients, wildcard on pool for tx1, wildcard on
    // proxy for tx2) -> 0 DAG conflict edges, all 4 immediately unblocked!
    EXPECT_EQ(
        parallel_commit_runtime_config().txs_immediately_unblocked.load(),
        4u);

    std::filesystem::remove(sum_path);
    std::filesystem::remove(fp_path);
}

TYPED_TEST(
    TraitsTest,
    DynamicSpeculativePromotionMixedInfiniteAndWildcardDifferential)
{
    using Trait = typename TestFixture::Trait;
    Address const beneficiary = make_addr(0x9888);
    Address const token_addr = make_addr(0x9801);
    Address const counter_a_addr = make_addr(0x9802);
    Address const loop_self_addr = make_addr(0x9803);
    Address const dyn_router_addr = make_addr(0x9804);

    // Simple exact-slot ERC20-like contract: SSTORE(cd[4], cd[36]); STOP
    byte_string const token_code = {
        0x60, 0x24, 0x35, 0x60, 0x04, 0x35, 0x55, 0x00};
    auto const token_hash = to_bytes(keccak256(token_code));
    auto const token_icode = vm::make_shared_intercode(token_code);

    // counter_a: SSTORE(0, SLOAD(0) + 1); STOP
    byte_string const counter_code = {
        0x60, 0x00, 0x54, 0x60, 0x01, 0x01, 0x60, 0x00, 0x55, 0x00};
    auto const counter_hash = to_bytes(keccak256(counter_code));
    auto const counter_icode = vm::make_shared_intercode(counter_code);

    // loop_self (is_self_contained wildcard storage contract):
    // loops i = 1 .. cd[4] doing SSTORE(i, SLOAD(i) + 10); STOP
    byte_string loop_self_code;
    {
        auto op = [&](uint8_t b) { loop_self_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        auto push2_placeholder = [&]() -> size_t {
            op(0x61);
            size_t const p = loop_self_code.size();
            op(0);
            op(0);
            return p;
        };
        auto patch2 = [&](size_t pos, size_t dst) {
            loop_self_code[pos] = static_cast<uint8_t>((dst >> 8) & 0xffu);
            loop_self_code[pos + 1] = static_cast<uint8_t>(dst & 0xffu);
        };

        push1(0x04);
        op(0x35); // n = cd[4]
        push1(0x01); // i = 1
        size_t const loop_hdr = loop_self_code.size();
        op(0x5b); // JUMPDEST
        op(0x81); // n
        op(0x81); // i
        op(0x11); // i > n
        size_t const j_done = push2_placeholder();
        op(0x57); // JUMPI
        op(0x80); // i
        op(0x54); // SLOAD(i)
        push1(0x0a);
        op(0x01); // + 10
        op(0x81); // i
        op(0x55); // SSTORE(i, SLOAD(i) + 10)
        push1(0x01);
        op(0x01); // i + 1
        size_t const j_back = push2_placeholder();
        op(0x56);
        patch2(j_back, loop_hdr);
        patch2(j_done, loop_self_code.size());
        op(0x5b);
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const loop_self_hash = to_bytes(keccak256(loop_self_code));
    auto const loop_self_icode = vm::make_shared_intercode(loop_self_code);

    // dyn_router: statically infinite (loops n = cd[4] times calling target =
    // cd[36] with 36-byte calldata arg = cd[68], exercising call_site_visits >= 4!)
    byte_string dyn_router_code;
    {
        auto op = [&](uint8_t b) { dyn_router_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        auto push2_placeholder = [&]() -> size_t {
            op(0x61);
            size_t const p = dyn_router_code.size();
            op(0);
            op(0);
            return p;
        };
        auto patch2 = [&](size_t pos, size_t dst) {
            dyn_router_code[pos] = static_cast<uint8_t>((dst >> 8) & 0xffu);
            dyn_router_code[pos + 1] = static_cast<uint8_t>(dst & 0xffu);
        };

        // MSTORE(0x00, 0) (4-byte selector), MSTORE(0x04, cd[68])
        push1(0x00);
        push1(0x00);
        op(0x52);
        push1(0x44);
        op(0x35);
        push1(0x04);
        op(0x52);

        push1(0x04);
        op(0x35); // n = cd[4]
        push1(0x00); // i = 0
        size_t const loop_hdr = dyn_router_code.size();
        op(0x5b);
        op(0x81); // n
        op(0x81); // i
        op(0x10); // i < n
        op(0x15); // !(i < n)
        size_t const j_done = push2_placeholder();
        op(0x57);

        push1(0x00); // retSize
        push1(0x00); // retOffset
        push1(0x24); // argsSize = 36
        push1(0x00); // argsOffset = 0
        push1(0x00); // value = 0
        push1(0x24);
        op(0x35); // cd[36]
        op(0x5a); // GAS (runtime > 0 -> ISZERO == 0, keeps target unanalyzable statically)
        op(0x15); // ISZERO
        op(0x17); // OR -> target = cd[36]
        op(0x5a); // GAS
        op(0xf1); // CALL
        op(0x50); // pop success

        push1(0x01);
        op(0x01);
        size_t const j_back = push2_placeholder();
        op(0x56);
        patch2(j_back, loop_hdr);
        patch2(j_done, dyn_router_code.size());
        op(0x5b);
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const dyn_router_hash = to_bytes(keccak256(dyn_router_code));
    auto const dyn_router_icode = vm::make_shared_intercode(dyn_router_code);

    constexpr size_t NUM_TXS = 6;
    auto const init_db = [&](TrieDb &tdb) {
        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1_ether, .code_hash = NULL_HASH, .nonce = 1}}}},
            {token_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = token_hash, .nonce = 1}}}},
            {counter_a_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = counter_hash, .nonce = 1}}}},
            {loop_self_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = loop_self_hash, .nonce = 1}}}},
            {dyn_router_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = dyn_router_hash, .nonce = 1}}}},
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
                make_addr(0x9200 + i),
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
                {token_hash, token_icode},
                {counter_hash, counter_icode},
                {loop_self_hash, loop_self_icode},
                {dyn_router_hash, dyn_router_icode},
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

    std::vector<Address> senders;
    for (size_t i = 0; i < NUM_TXS; ++i) {
        senders.push_back(make_addr(0x9200 + i));
    }
    std::vector<std::vector<std::optional<Address>>> const authorities(NUM_TXS);
    block.transactions.resize(NUM_TXS);
    {
        auto const make_router_cd =
            [](uint8_t const n, Address const &target, uint8_t const arg) {
                byte_string cd(100, 0);
                cd[0] = 0x11;
                cd[1] = 0x22;
                cd[2] = 0x33;
                cd[3] = 0x44;
                cd[4 + 31] = n;
                std::memcpy(cd.data() + 36 + 12, target.bytes, 20);
                cd[68 + 31] = arg;
                return cd;
            };

        Transaction base_tx{
            .sc = {.signature = {.r = 1, .s = 40}},
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE + 2'000'000'000ULL,
            .gas_limit = 450'000,
            .value = 0,
            .to = token_addr,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 1'000'000'000ULL,
        };

        // tx0: CREATE (infinite static footprint -> speculatively promoted!)
        Transaction tx0 = base_tx;
        tx0.to = std::nullopt;
        // initcode: SSTORE(0, 42); MSTORE8(0, 0x00); RETURN(0, 1)
        tx0.data = {
            0x60, 0x2a, 0x60, 0x00, 0x55, 0x60, 0x00,
            0x60, 0x00, 0x53, 0x60, 0x01, 0x60, 0x00, 0xf3};

        // tx1: StaticFinite ERC-20 transfer
        Transaction tx1 = base_tx;
        tx1.sc.signature.s = 41;
        tx1.data = encode_erc20_transfer(make_addr(0x9910), 10);

        // tx2: infinite dyn_router -> counter_a (n=5, disjoint -> promoted!)
        Transaction tx2 = base_tx;
        tx2.sc.signature.s = 42;
        tx2.to = dyn_router_addr;
        tx2.data = make_router_cd(5, counter_a_addr, 0);

        // tx3: StaticFinite wildcard storage on loop_self_addr (n=3)
        Transaction tx3 = base_tx;
        tx3.sc.signature.s = 43;
        tx3.to = loop_self_addr;
        byte_string cd3(36, 0);
        cd3[0] = 0xaa;
        cd3[1] = 0xbb;
        cd3[2] = 0xcc;
        cd3[3] = 0xdd;
        cd3[4 + 31] = 3;
        tx3.data = std::move(cd3);

        // tx4: infinite dyn_router -> loop_self_addr (n=5, arg=2 -> CONFLICTS
        // with tx3's wildcard storage on loop_self_addr!)
        Transaction tx4 = base_tx;
        tx4.sc.signature.s = 44;
        tx4.to = dyn_router_addr;
        tx4.data = make_router_cd(5, loop_self_addr, 2);

        // tx5: StaticFinite ERC-20 transfer (disjoint from tx0..tx4)
        Transaction tx5 = base_tx;
        tx5.sc.signature.s = 45;
        tx5.data = encode_erc20_transfer(make_addr(0x9911), 15);

        block.transactions[0] = std::move(tx0);
        block.transactions[1] = std::move(tx1);
        block.transactions[2] = std::move(tx2);
        block.transactions[3] = std::move(tx3);
        block.transactions[4] = std::move(tx4);
        block.transactions[5] = std::move(tx5);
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
        ("monad_static_v51_ideal_" + std::to_string(::getpid()) + ".bin");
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
    for (auto const &r : seq_receipts) {
        ASSERT_EQ(r.status, 1u);
    }

    auto const sum_path =
        std::filesystem::temp_directory_path() /
        ("monad_static_v51_sum_" + std::to_string(::getpid()) + ".bin");
    ASSERT_GT(
        build_static_summary_file(
            sum_path, {}, &tdb_seq, 2, StaticAnalysisMode::Phase1Routers),
        0u);
    StaticSummaryStore store{sum_path};

    IdealFootprintReader ideal{fp_path};
    mpt::Db raw_par{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_par{raw_par};
    init_db(tdb_par);
    StaticFootprintStats stats{};
    parallel_commit_runtime_config().reset_stats();
    {
        ScopedParallelCommitConfig const guard{
            true,
            nullptr,
            nullptr,
            {},
            false,
            &store,
            &ideal,
            &stats,
            /*verify_live_state=*/true,
            /*dynamic_promotion=*/true};
        auto const par_receipts = run_block(tdb_par);
        ASSERT_EQ(par_receipts.size(), seq_receipts.size());
        for (size_t i = 0; i < NUM_TXS; ++i) {
            EXPECT_EQ(par_receipts[i].status, seq_receipts[i].status);
            EXPECT_EQ(par_receipts[i].gas_used, seq_receipts[i].gas_used);
        }
    }
    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    EXPECT_EQ(stats.soundness_violations.load(), 0u);
    EXPECT_EQ(stats.predicted_txs.load(), 3u); // tx1, tx3, tx5
    EXPECT_EQ(stats.wildcard_txs.load(), 1u); // tx3
    // tx0 (CREATE) and tx2 (disjoint dyn_router -> counter_a) must promote!
    EXPECT_GE(
        parallel_commit_runtime_config().promoted_inf_txs.load(),
        2u);
    EXPECT_LE(
        parallel_commit_runtime_config().promoted_inf_txs.load(),
        3u);

    std::filesystem::remove(sum_path);
    std::filesystem::remove(fp_path);
}

TYPED_TEST(
    TraitsTest, StaticV52DiamondZeroSelEmptyCallAndConcreteRouterDifferential)
{
    using Trait = typename TestFixture::Trait;

    Address const beneficiary = make_addr(0xa099);
    Address const zero_sel_addr = make_addr(0xa010);
    Address const facet_addr = make_addr(0xa011);
    Address const diamond_addr = make_addr(0xa012);
    Address const weth_addr = make_addr(0xa013);
    Address const safe_caller_addr = make_addr(0xa014);
    Address const nft_mint_addr = make_addr(0xa015);
    Address const pair_safe_addr = make_addr(0xa016);
    Address const token_addr = make_addr(0xa017);
    Address const zrx_proxy_addr = make_addr(0xa018);
    Address const zrx_facet_addr = make_addr(0xa019);

    // 1. zero_sel_addr: Seaport-style ISZERO(SHR(0xe0, CALLDATALOAD(0))) -> SSTORE(cd[4], cd[36]);
    // any non-zero selector reverts!
    byte_string zero_sel_code{};
    {
        auto op = [&](uint8_t b) { zero_sel_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x00);
        op(0x35); // CALLDATALOAD(0)
        push1(0xe0);
        op(0x1c); // SHR(0xe0, cd[0])
        op(0x15); // ISZERO -> selector 0x00000000!
        size_t const j_ok = zero_sel_code.size();
        push1(0x00);
        op(0x57); // JUMPI
        push1(0x00);
        push1(0x00);
        op(0xfd); // REVERT

        zero_sel_code[j_ok + 1] = static_cast<uint8_t>(zero_sel_code.size());
        op(0x5b); // JUMPDEST
        push1(0x24);
        op(0x35); // val = cd[36]
        push1(0x04);
        op(0x35); // slot = cd[4]
        op(0x55); // SSTORE(cd[4], cd[36])
        op(0x00);
    }
    auto const zero_sel_hash = to_bytes(keccak256(zero_sel_code));
    auto const zero_sel_icode = vm::make_shared_intercode(zero_sel_code);

    // 2. facet_addr + diamond_addr (ZeroEx-style symbolic CALLDATACOPY + trailing pad):
    // facet_addr: selector 0xabcdef01 -> SSTORE(keccak256(cd[4], 5), cd[36])
    byte_string facet_code{};
    {
        auto op = [&](uint8_t b) { facet_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        op(0x63);
        op(0xab);
        op(0xcd);
        op(0xef);
        op(0x01);
        op(0x14);
        size_t const j_ok = facet_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        facet_code[j_ok + 1] = static_cast<uint8_t>(facet_code.size());
        op(0x5b);
        push1(0x04);
        op(0x35);
        push1(0x00);
        op(0x52);
        push1(0x05);
        push1(0x20);
        op(0x52);
        push1(0x24);
        op(0x35);
        push1(0x40);
        push1(0x00);
        op(0x20); // keccak256(0, 64)
        op(0x55);
        op(0x00);
    }
    auto const facet_hash = to_bytes(keccak256(facet_code));
    auto const facet_icode = vm::make_shared_intercode(facet_code);

    // diamond_addr: ptr = 0x80 + ((CALLDATASIZE + 31) / 32) * 32 + 32;
    // CALLDATACOPY(ptr, 0, CALLDATASIZE); MSTORE(ptr + CALLDATASIZE, 0);
    // DELEGATECALL(GAS, SLOAD(0x10), ptr, (ptr + CALLDATASIZE) - ptr, 0, 0)
    byte_string diamond_code{};
    {
        auto op = [&](uint8_t b) { diamond_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x20);
        push1(0x1f);
        op(0x36); // CALLDATASIZE
        op(0x01); // cds + 31
        op(0x04); // (cds + 31) / 32
        push1(0x20);
        op(0x02); // * 32
        push1(0xa0);
        op(0x01); // ptr = 0xa0 + ((cds + 31) / 32) * 32 (on stack: [ptr])

        // CALLDATACOPY(ptr, 0, CALLDATASIZE)
        op(0x36); // len = cds
        push1(0x00); // src = 0
        op(0x82); // DUP3 = ptr
        op(0x37); // CALLDATACOPY

        // MSTORE(ptr + CALLDATASIZE, 0) (trailing zero-pad!)
        push1(0x00); // val = 0
        op(0x36); // cds
        op(0x82); // ptr
        op(0x01); // ptr + cds
        op(0x52); // MSTORE

        // DELEGATECALL(GAS, SLOAD(0x10), ptr, (ptr + CALLDATASIZE) - ptr, 0, 0)
        push1(0x00); // retSize
        push1(0x00); // retOff
        op(0x82); // DUP3 = ptr (b in Sub(a, b))
        op(0x36); // cds
        op(0x84); // DUP5 = ptr
        op(0x01); // ptr + cds (a in Sub(a, b))
        op(0x03); // (ptr + cds) - ptr
        op(0x83); // DUP4 = ptr
        push1(0x10);
        op(0x54); // SLOAD(0x10) -> facet_addr
        op(0x5a); // GAS
        op(0xf4); // DELEGATECALL
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const diamond_hash = to_bytes(keccak256(diamond_code));
    auto const diamond_icode = vm::make_shared_intercode(diamond_code);

    // 3. weth_addr: empty calldata (receive()) writes SSTORE(keccak256(CALLER, 9), CALLVALUE)
    byte_string weth_code{};
    {
        auto op = [&](uint8_t b) { weth_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        op(0x33); // CALLER
        push1(0x00);
        op(0x52);
        push1(0x09);
        push1(0x20);
        op(0x52);
        op(0x34); // CALLVALUE
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x55);
        op(0x00);
    }
    auto const weth_hash = to_bytes(keccak256(weth_code));
    auto const weth_icode = vm::make_shared_intercode(weth_code);

    // token_addr: selector 0xa9059cbb -> SSTORE(keccak256(cd[4], 3), cd[36]); returns 32-byte 1;
    // unmatched selector executes dynamic BALANCE(SHA3(0, 64)) so callers MUST statically prove
    // sub_selector == 0xa9059cbb (no is_self_contained shortcut)!
    byte_string token_code{};
    {
        auto op = [&](uint8_t b) { token_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        op(0x63);
        op(0xa9);
        op(0x05);
        op(0x9c);
        op(0xbb);
        op(0x14);
        size_t const j_ok = token_code.size();
        push1(0x00);
        op(0x57);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x31); // BALANCE(SHA3(0, 64)) -> infinite if selector is unknown!
        op(0x50);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        token_code[j_ok + 1] = static_cast<uint8_t>(token_code.size());
        op(0x5b);
        push1(0x04);
        op(0x35);
        push1(0x00);
        op(0x52);
        push1(0x03);
        push1(0x20);
        op(0x52);
        push1(0x24);
        op(0x35);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x55);
        push1(0x01);
        push1(0x00);
        op(0x52);
        push1(0x20);
        push1(0x00);
        op(0xf3);
    }
    auto const token_hash = to_bytes(keccak256(token_code));
    auto const token_icode = vm::make_shared_intercode(token_code);

    // 4. safe_caller_addr: exercises BOTH (a) empty-input CALL(weth, val, MLOAD(0x40), 0, 0, 0)
    // AND (b) two symbolic memory arenas (ptr1 = 0x80 + (rds1 & ~31), ptr2 = ptr1 + 128 + (rds2 & ~31))!
    byte_string safe_caller_code{};
    {
        auto op = [&](uint8_t b) { safe_caller_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        // Init mem[0x40] = 0x80
        push1(0x80);
        push1(0x40);
        op(0x52);

        // Call 1: WETH deposit via empty-input CALL(GAS, weth_addr, CALLVALUE, MLOAD(0x40), 0, 0, 0)
        push1(0x00);
        push1(0x00);
        push1(0x00); // argsSize = 0!
        push1(0x40);
        op(0x51); // argsOffset = MLOAD(0x40)
        op(0x34); // value = CALLVALUE
        op(0x73);
        safe_caller_code.append(weth_addr.bytes, 20);
        op(0x5a);
        op(0xf1); // CALL
        op(0x50);

        // ptr1 = 0x80 + ((RETURNDATASIZE + 31) & ~31) -> symbolic base 1!
        push1(0x1f);
        op(0x3d); // RETURNDATASIZE (OpaqueSym 1)
        op(0x01);
        push1(0x1f);
        op(0x19); // ~31
        op(0x16); // & ~31
        push1(0x80);
        op(0x01); // stack: [ptr1]

        // Encode transfer(cd[4], cd[36]) at ptr1:
        // MSTORE(ptr1, 0xa9059cbb << 224); MSTORE(ptr1 + 4, cd[4]); MSTORE(ptr1 + 36, cd[36])
        op(0x63);
        op(0xa9);
        op(0x05);
        op(0x9c);
        op(0xbb);
        push1(0xe0);
        op(0x1b); // 0xa9059cbb << 224
        op(0x81); // ptr1
        op(0x52);

        push1(0x04);
        op(0x35);
        push1(0x04);
        op(0x82);
        op(0x01); // ptr1 + 4
        op(0x52);

        push1(0x24);
        op(0x35);
        push1(0x24);
        op(0x82);
        op(0x01); // ptr1 + 36
        op(0x52);

        // STATICCALL(weth_addr, 0, 0, 0, 0) to get a fresh RETURNDATASIZE (OpaqueSym 2),
        // then allocate ptr2 = ptr1 + 128 + ((rds2 + 31) & ~31) (symbolic base 2!) and
        // write error string at ptr2 BEFORE calling token_addr with ptr1!
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        op(0x73);
        safe_caller_code.append(weth_addr.bytes, 20);
        op(0x5a);
        op(0xfa); // STATICCALL
        op(0x50);

        push1(0x1f);
        op(0x3d); // rds2
        op(0x01);
        push1(0x1f);
        op(0x19);
        op(0x16);
        push1(0x80); // + 128
        op(0x01);
        op(0x81); // + ptr1
        op(0x01); // ptr2 = ptr1 + 128 + aligned(rds2); stack: [ptr1, ptr2]
        push1(0x1d);
        op(0x81); // ptr2
        op(0x52); // MSTORE(ptr2, 29) -> uses Arena 2 WITHOUT wiping Arena 1 (ptr1)!
        op(0x50); // pop ptr2 -> stack: [ptr1]

        // Now CALL(GAS, token_addr, 0, ptr1, 68, 0, 32):
        push1(0x20);
        push1(0x00);
        push1(0x44); // 68
        op(0x83); // DUP4 = ptr1
        push1(0x00);
        op(0x73);
        safe_caller_code.append(token_addr.bytes, 20);
        op(0x5a);
        op(0xf1);
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const safe_caller_hash = to_bytes(keccak256(safe_caller_code));
    auto const safe_caller_icode = vm::make_shared_intercode(safe_caller_code);

    // 5. nft_mint_addr: ERC721A-style _safeMint loop: loops i = 0 .. cd[4]-1 (6 times),
    // writes SSTORE(100 + i, CALLER) and calls CALLER with 4-byte callback!
    byte_string nft_mint_code{};
    {
        auto op = [&](uint8_t b) { nft_mint_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x04);
        op(0x35); // qty = cd[4]
        push1(0x00); // i = 0
        size_t const loop_pc = nft_mint_code.size();
        op(0x5b); // JUMPDEST
        op(0x81); // qty
        op(0x81); // i
        op(0x10); // i < qty
        op(0x15); // !(i < qty)
        size_t const j_done = nft_mint_code.size();
        push1(0x00);
        op(0x57);

        // SSTORE(100 + i, CALLER)
        op(0x33);
        push1(100);
        op(0x82);
        op(0x01);
        op(0x55);

        // CALL(GAS, CALLER, 0, 0, 0, 0, 0)
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        op(0x33); // CALLER (EOA!)
        op(0x5a);
        op(0xf1);
        op(0x50);

        push1(0x01);
        op(0x01); // ++i
        push1(static_cast<uint8_t>(loop_pc));
        op(0x56);

        nft_mint_code[j_done + 1] = static_cast<uint8_t>(nft_mint_code.size());
        op(0x5b);
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const nft_mint_hash = to_bytes(keccak256(nft_mint_code));
    auto const nft_mint_icode = vm::make_shared_intercode(nft_mint_code);

    // 6. pair_safe_addr: Solidity 0.5 UniswapV2Pair._safeTransfer pattern:
    // Writes (to, val) at ptr+0x24, ptr+0x44 inside a symbolic SymRelArena,
    // merges selector 0xa9059cbb into ptr+0x20 via bitwise OR over MLOAD(ptr+0x20),
    // copies 68 bytes to ptr+0x80 with a 4-byte partial-word tail merge over
    // uninitialized arena bytes MLOAD(ptr+0xc0), and CALLs token_addr!
    byte_string pair_safe_code{};
    {
        auto op = [&](uint8_t b) { pair_safe_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        op(0x63);
        op(0x02);
        op(0x2c);
        op(0x0d);
        op(0x9f);
        op(0x14);
        size_t const j_entry = pair_safe_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        pair_safe_code[j_entry + 1] =
            static_cast<uint8_t>(pair_safe_code.size());
        op(0x5b);

        // STATICCALL(GAS, weth_addr, 0, 0, 0, 0) so ptr = 0x80 + aligned(rds)
        // lives in SymRelArena with initially INVALID cells!
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        op(0x73);
        pair_safe_code.append(weth_addr.bytes, 20);
        op(0x5a);
        op(0xfa);
        op(0x50);

        push1(0x1f);
        op(0x3d);
        op(0x01);
        push1(0x1f);
        op(0x19);
        op(0x16);
        push1(0x80);
        op(0x01); // stack: [ptr]

        // MSTORE(ptr + 0x24, cd[4]); MSTORE(ptr + 0x44, cd[36])
        push1(0x04);
        op(0x35);
        push1(0x24);
        op(0x82);
        op(0x01);
        op(0x52);

        push1(0x24);
        op(0x35);
        push1(0x44);
        op(0x82);
        op(0x01);
        op(0x52);

        // MSTORE(ptr + 0x20, OR(0xa9059cbb << 224, AND(~top4, MLOAD(ptr + 0x20))))
        push1(0x20);
        op(0x81);
        op(0x01);
        op(0x51);
        op(0x63);
        op(0xff);
        op(0xff);
        op(0xff);
        op(0xff);
        push1(0xe0);
        op(0x1b);
        op(0x19);
        op(0x16);
        op(0x63);
        op(0xa9);
        op(0x05);
        op(0x9c);
        op(0xbb);
        push1(0xe0);
        op(0x1b);
        op(0x17);
        push1(0x20);
        op(0x82);
        op(0x01);
        op(0x52);

        // Copy 64 bytes: MSTORE(ptr+0x80, MLOAD(ptr+0x20)), MSTORE(ptr+0xa0, MLOAD(ptr+0x40))
        push1(0x20);
        op(0x81);
        op(0x01);
        op(0x51);
        push1(0x80);
        op(0x82);
        op(0x01);
        op(0x52);

        push1(0x40);
        op(0x81);
        op(0x01);
        op(0x51);
        push1(0xa0);
        op(0x82);
        op(0x01);
        op(0x52);

        // Tail 4-byte merge at ptr+0xc0 over uninitialized SymRelArena bytes:
        push1(0x60);
        op(0x81);
        op(0x01);
        op(0x51);
        op(0x63);
        op(0xff);
        op(0xff);
        op(0xff);
        op(0xff);
        push1(0xe0);
        op(0x1b);
        op(0x16);
        push1(0xc0);
        op(0x82);
        op(0x01);
        op(0x51);
        op(0x63);
        op(0xff);
        op(0xff);
        op(0xff);
        op(0xff);
        push1(0xe0);
        op(0x1b);
        op(0x19);
        op(0x16);
        op(0x17);
        push1(0xc0);
        op(0x82);
        op(0x01);
        op(0x52);

        // CALL(GAS, token_addr, 0, ptr + 0x80, 68, 0, 32)
        push1(0x20);
        push1(0x00);
        push1(0x44);
        push1(0x80);
        op(0x84);
        op(0x01);
        push1(0x00);
        op(0x73);
        pair_safe_code.append(token_addr.bytes, 20);
        op(0x5a);
        op(0xf1);
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const pair_safe_hash = to_bytes(keccak256(pair_safe_code));
    auto const pair_safe_icode = vm::make_shared_intercode(pair_safe_code);

    // 7. zrx_proxy_addr + zrx_facet_addr:
    // zrx_proxy_addr: ZeroEx 0xdef1c0de msg.data copy (CALLDATACOPY(0xa0, 0, cds)
    // + MSTORE(0xa0 + cds, 0)) followed by MLOAD(0xa0) & top4 -> keccak256(sel, 0x100)
    // Diamond facet lookup + DELEGATECALL!
    // zrx_facet_addr: solc 0.8 `GT(cd[68], 0xffffffffffffffff); ISZERO; JUMPI`
    // uint64-guarded dynamic allocation into mem[0x40], followed by token transfer!
    byte_string zrx_proxy_code{};
    {
        auto op = [&](uint8_t b) { zrx_proxy_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        op(0x36); // cds
        push1(0x00);
        push1(0xa0);
        op(0x37); // CALLDATACOPY(0xa0, 0, cds)

        push1(0x00);
        op(0x36);
        push1(0xa0);
        op(0x01);
        op(0x52); // MSTORE(0xa0 + cds, 0)

        push1(0xa0);
        op(0x51); // MLOAD(0xa0)
        op(0x63);
        op(0xff);
        op(0xff);
        op(0xff);
        op(0xff);
        push1(0xe0);
        op(0x1b);
        op(0x16); // sel_masked = MLOAD(0xa0) & (0xffffffff << 224)
        push1(0x00);
        op(0x52);
        op(0x61);
        op(0x01);
        op(0x00); // 0x100
        push1(0x20);
        op(0x52);
        push1(0x40);
        push1(0x00);
        op(0x20);
        op(0x54); // impl = SLOAD(keccak256(sel_masked, 0x100))

        push1(0x00);
        push1(0x00);
        op(0x36);
        push1(0xa0);
        op(0x84); // DUP5 = impl
        op(0x5a);
        op(0xf4); // DELEGATECALL
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const zrx_proxy_hash = to_bytes(keccak256(zrx_proxy_code));
    auto const zrx_proxy_icode = vm::make_shared_intercode(zrx_proxy_code);

    byte_string zrx_facet_code{};
    {
        auto op = [&](uint8_t b) { zrx_facet_code.push_back(b); };
        auto push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        op(0x63);
        op(0xab);
        op(0xcd);
        op(0xef);
        op(0x01);
        op(0x14);
        size_t const j_ok = zrx_facet_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        zrx_facet_code[j_ok + 1] =
            static_cast<uint8_t>(zrx_facet_code.size());
        op(0x5b);
        push1(0x80);
        push1(0x40);
        op(0x52);

        push1(0x44);
        op(0x35); // len = cd[68]; stack: [len]
        op(0x67);
        for (int k = 0; k < 8; ++k) {
            op(0xff);
        } // 0xffffffffffffffff
        op(0x81); // DUP2 = len (on top -> GT(len, 0xffffffffffffffff))
        op(0x11); // GT
        op(0x15); // ISZERO
        size_t const j_u64 = zrx_facet_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        zrx_facet_code[j_u64 + 1] =
            static_cast<uint8_t>(zrx_facet_code.size());
        op(0x5b); // stack: [len] (refined to <= 0xffffffffffffffff!)
        push1(0x1f);
        op(0x81);
        op(0x01);
        push1(0x1f);
        op(0x19);
        op(0x16);
        push1(0xa0);
        op(0x01); // new_fmp = 0xa0 + ((len + 31) & ~31); stack: [len, new_fmp]
        op(0x80);
        push1(0x40);
        op(0x52); // MSTORE(0x40, new_fmp)
        op(0x81);
        push1(0x80);
        op(0x52); // MSTORE(0x80, len)

        // Encode transfer(cd[4], cd[36]) at new_fmp:
        op(0x63);
        op(0xa9);
        op(0x05);
        op(0x9c);
        op(0xbb);
        push1(0xe0);
        op(0x1b);
        op(0x81);
        op(0x52);

        push1(0x04);
        op(0x35);
        push1(0x04);
        op(0x82);
        op(0x01);
        op(0x52);

        push1(0x24);
        op(0x35);
        push1(0x24);
        op(0x82);
        op(0x01);
        op(0x52);

        push1(0x20);
        push1(0x00);
        push1(0x44);
        op(0x83); // DUP4 = new_fmp
        push1(0x00);
        op(0x73);
        zrx_facet_code.append(token_addr.bytes, 20);
        op(0x5a);
        op(0xf1);
        op(0x50);
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const zrx_facet_hash = to_bytes(keccak256(zrx_facet_code));
    auto const zrx_facet_icode = vm::make_shared_intercode(zrx_facet_code);

    // 9. Tether-style guarded dead subcall (`if (SLOAD(9) & 0xff != 0) CALL(0)`):
    Address const tether_guard_addr = make_addr(0xb998);
    byte_string tether_guard_code{};
    {
        auto const op = [&](uint8_t b) { tether_guard_code.push_back(b); };
        auto const push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        op(0x63);
        tether_guard_code.push_back(0xa9);
        tether_guard_code.push_back(0x05);
        tether_guard_code.push_back(0x9c);
        tether_guard_code.push_back(0xbb);
        op(0x14);
        size_t const j_tether_entry = tether_guard_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        tether_guard_code[j_tether_entry + 1] =
            static_cast<uint8_t>(tether_guard_code.size());
        op(0x5b);
        push1(0x09);
        op(0x54); // SLOAD(9)
        op(0x80); // DUP1
        push1(0xff);
        op(0x16); // SLOAD(9) & 0xff
        op(0x15); // ISZERO -> 1 when not deprecated
        size_t const j_tether_norm = tether_guard_code.size();
        push1(0x00);
        op(0x57); // JUMPI normal

        // Dead deprecated branch: CALL((SLOAD(9) >> 8) & addr_mask) = 0x0 (cold!)
        push1(0x08);
        op(0x1c); // SHR 8 -> upgradedAddress
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        op(0x85); // DUP6 = upgradedAddress
        op(0x5a);
        op(0xf1); // CALL
        op(0x50);
        op(0x50);
        op(0x00);

        tether_guard_code[j_tether_norm + 1] =
            static_cast<uint8_t>(tether_guard_code.size());
        op(0x5b); // normal transfer
        op(0x50); // pop SLOAD(9)
        push1(0x24);
        op(0x35);
        push1(0x04);
        op(0x35);
        op(0x55); // SSTORE(cd[4], cd[36])
        op(0x00);
    }
    auto const tether_guard_hash = to_bytes(keccak256(tether_guard_code));
    auto const tether_guard_icode = vm::make_shared_intercode(tether_guard_code);

    // 10. Tax-token guarded poison abort (`if (CALLER != SLOAD(5)) { CALL(weth); CALL(SLOAD(6)); }`):
    Address const tax_token_addr = make_addr(0xb999);
    byte_string tax_token_code{};
    {
        auto const op = [&](uint8_t b) { tax_token_code.push_back(b); };
        auto const push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        op(0x63);
        tax_token_code.push_back(0xa9);
        tax_token_code.push_back(0x05);
        tax_token_code.push_back(0x9c);
        tax_token_code.push_back(0xbb);
        op(0x14);
        size_t const j_tax_entry = tax_token_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        tax_token_code[j_tax_entry + 1] =
            static_cast<uint8_t>(tax_token_code.size());
        op(0x5b);
        push1(0x05);
        op(0x54); // SLOAD(5) = pair
        op(0x33); // CALLER
        op(0x14); // CALLER == pair
        size_t const j_tax_norm = tax_token_code.size();
        push1(0x00);
        op(0x57); // JUMPI normal

        // Tax-swap branch: CALL(weth_addr) then CALL(SLOAD(6)) (post-CALL SLOAD!)
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        op(0x73);
        tax_token_code.append(weth_addr.bytes, 20);
        op(0x5a);
        op(0xf1);
        op(0x50);

        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x00);
        push1(0x06);
        op(0x54); // SLOAD(6) after non-static CALL -> STATIC_EXPR_INVALID in Stage 1!
        op(0x5a);
        op(0xf1);
        op(0x50);

        tax_token_code[j_tax_norm + 1] =
            static_cast<uint8_t>(tax_token_code.size());
        op(0x5b); // normal path
        push1(0x24);
        op(0x35);
        push1(0x04);
        op(0x35);
        op(0x55);
        op(0x00);
    }
    auto const tax_token_hash = to_bytes(keccak256(tax_token_code));
    auto const tax_token_icode = vm::make_shared_intercode(tax_token_code);

    // 11. MetaMask/Safe dynamic calldata slice forwarder:
    // selector 0x5f575529(uint256 src_off, uint256 slice_len, ...):
    // CALLDATACOPY(0xa0, cd[4], cd[36]); MSTORE(0xa0 + cd[36], 0);
    // MSTORE(0xa0 + ((cd[36] + 31) & ~31), 0xaa); CALL(token_addr, 0xa0, cd[36])
    Address const slice_fwd_addr = make_addr(0xb99a);
    byte_string slice_fwd_code{};
    {
        auto const op = [&](uint8_t b) { slice_fwd_code.push_back(b); };
        auto const push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        op(0x63);
        slice_fwd_code.push_back(0x5f);
        slice_fwd_code.push_back(0x57);
        slice_fwd_code.push_back(0x55);
        slice_fwd_code.push_back(0x29);
        op(0x14);
        size_t const j_slice_entry = slice_fwd_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        slice_fwd_code[j_slice_entry + 1] =
            static_cast<uint8_t>(slice_fwd_code.size());
        op(0x5b);
        push1(0x24);
        op(0x35); // [len]
        push1(0x04);
        op(0x35); // [len, src]
        op(0x81); // [len, src, len]
        op(0x81); // [len, src, len, src]
        push1(0xa0);
        op(0x37); // CALLDATACOPY(0xa0, src, len) -> [len, src]
        op(0x50); // pop src -> [len]

        // Trailing zero pad: MSTORE(0xa0 + len, 0)
        push1(0x00); // [len, 0]
        op(0x81); // DUP2 = len -> [len, 0, len]
        push1(0xa0);
        op(0x01); // 0xa0 + len
        op(0x52); // MSTORE -> [len]

        // Bump-allocated scratch write past aligned end: MSTORE(0xa0 + ((len + 31) & ~31), 0xaa)
        push1(0xaa); // [len, 0xaa]
        push1(0x1f);
        op(0x19); // [len, 0xaa, ~31]
        push1(0x1f); // [len, 0xaa, ~31, 31]
        op(0x83); // DUP4 = len -> [len, 0xaa, ~31, 31, len]
        op(0x01); // len + 31
        op(0x16); // (len + 31) & ~31
        push1(0xa0);
        op(0x01); // 0xa0 + aligned_len
        op(0x52); // MSTORE -> [len]

        // CALL(gas, token_addr, 0, 0xa0, len, 0, 0)
        push1(0x00);
        push1(0x00); // [len, 0, 0]
        op(0x82); // DUP3 = len -> [len, 0, 0, len]
        push1(0xa0);
        push1(0x00);
        op(0x73);
        slice_fwd_code.append(token_addr.bytes, 20);
        op(0x5a);
        op(0xf1);
        op(0x50);
        op(0x50);
        op(0x00);
    }
    auto const slice_fwd_hash = to_bytes(keccak256(slice_fwd_code));
    auto const slice_fwd_icode = vm::make_shared_intercode(slice_fwd_code);

    // Contract I: Out-of-RPO indirect-JUMP subroutine diamond merge:
    // Fast-path `ADDRESS == CALLER` jumps directly to `call_blk` (lower RPO
    // rank, executes first with `guard_expr = (ADDRESS == CALLER)`), while
    // `ADDRESS != CALLER` calls a pure-revert-guarded admin check subroutine
    // that returns via indirect `JUMP` to `call_blk` with identical stack/mem!
    Address const diamond_requeue_addr = make_addr(0xb99d);
    byte_string diamond_requeue_code;
    {
        auto const op = [&](uint8_t b) { diamond_requeue_code.push_back(b); };
        auto const push1 = [&](uint8_t v) {
            op(0x60);
            op(v);
        };
        auto const push4 = [&](uint32_t v) {
            op(0x63);
            op(static_cast<uint8_t>((v >> 24) & 0xff));
            op(static_cast<uint8_t>((v >> 16) & 0xff));
            op(static_cast<uint8_t>((v >> 8) & 0xff));
            op(static_cast<uint8_t>(v & 0xff));
        };
        push1(0x00);
        op(0x35);
        push1(0xe0);
        op(0x1c);
        push4(0x44556677u);
        op(0x14);
        size_t const j_entry = diamond_requeue_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        diamond_requeue_code[j_entry + 1] =
            static_cast<uint8_t>(diamond_requeue_code.size());
        op(0x5b);
        op(0x33);
        op(0x30);
        op(0x14); // ADDRESS == CALLER
        size_t const j_fast_call = diamond_requeue_code.size();
        push1(0x00);
        op(0x57);

        // Slow path: push return pc (`call_blk`), push subroutine pc (`sub_blk`), JUMP
        size_t const p_ret_pc = diamond_requeue_code.size();
        push1(0x00);
        size_t const p_sub_pc = diamond_requeue_code.size();
        push1(0x00);
        op(0x56);

        // `call_blk`: placed BEFORE `sub_blk` in bytecode & static CFG!
        uint8_t const call_blk_pc =
            static_cast<uint8_t>(diamond_requeue_code.size());
        diamond_requeue_code[j_fast_call + 1] = call_blk_pc;
        diamond_requeue_code[p_ret_pc + 1] = call_blk_pc;
        op(0x5b);
        // MSTORE(0x00, 0xa9059cbb << 224)
        push4(0xa9059cbbu);
        push1(0xe0);
        op(0x1b);
        push1(0x00);
        op(0x52);
        // MSTORE(0x04, 0x99), MSTORE(0x24, 0x77)
        push1(0x99);
        push1(0x04);
        op(0x52);
        push1(0x77);
        push1(0x24);
        op(0x52);
        // CALL(gas, token_addr, 0, 0, 68, 0, 0)
        push1(0x00);
        push1(0x00);
        push1(0x44);
        push1(0x00);
        push1(0x00);
        op(0x73);
        diamond_requeue_code.append(token_addr.bytes, 20);
        op(0x5a);
        op(0xf1);
        op(0x50);
        op(0x00);

        // `sub_blk`: checks CALLER == make_addr(0xa20a), else pure REVERT; returns via indirect JUMP
        diamond_requeue_code[p_sub_pc + 1] =
            static_cast<uint8_t>(diamond_requeue_code.size());
        op(0x5b);
        Address const admin_sender = make_addr(0xa20a);
        op(0x73);
        diamond_requeue_code.append(admin_sender.bytes, 20);
        op(0x33);
        op(0x14);
        size_t const j_sub_ok = diamond_requeue_code.size();
        push1(0x00);
        op(0x57);
        push1(0x00);
        push1(0x00);
        op(0xfd);

        diamond_requeue_code[j_sub_ok + 1] =
            static_cast<uint8_t>(diamond_requeue_code.size());
        op(0x5b);
        op(0x56); // indirect JUMP popping `call_blk_pc`!
    }
    auto const diamond_requeue_hash = to_bytes(keccak256(diamond_requeue_code));
    auto const diamond_requeue_icode =
        vm::make_shared_intercode(diamond_requeue_code);

    constexpr size_t NUM_TXS = 11;
    auto const init_db = [&](TrieDb &tdb) {
        bytes32_t const facet_slot = store_be_as<bytes32_t>(uint256_t{0x10});
        bytes32_t const facet_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(facet_addr));
        uint8_t zrx_key_buf[64]{};
        zrx_key_buf[0] = 0xab;
        zrx_key_buf[1] = 0xcd;
        zrx_key_buf[2] = 0xef;
        zrx_key_buf[3] = 0x01;
        zrx_key_buf[62] = 0x01; // 0x100 at bytes 32..63
        bytes32_t const zrx_slot = to_bytes(keccak256({zrx_key_buf, 64}));
        bytes32_t const zrx_facet_val = store_be_as<bytes32_t>(
            vm::runtime::uint256_from_address(zrx_facet_addr));
        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 1_ether, .code_hash = NULL_HASH, .nonce = 1}}}},
            {zero_sel_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = zero_sel_hash, .nonce = 1}}}},
            {facet_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = facet_hash, .nonce = 1}}}},
            {diamond_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = diamond_hash, .nonce = 1}},
                 .storage = {{facet_slot, {bytes32_t{}, facet_val}}}}},
            {weth_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 10_ether, .code_hash = weth_hash, .nonce = 1}}}},
            {token_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = token_hash, .nonce = 1}}}},
            {safe_caller_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 5_ether, .code_hash = safe_caller_hash, .nonce = 1}}}},
            {nft_mint_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = nft_mint_hash, .nonce = 1}}}},
            {pair_safe_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = pair_safe_hash, .nonce = 1}}}},
            {zrx_proxy_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = zrx_proxy_hash, .nonce = 1}},
                 .storage = {{zrx_slot, {bytes32_t{}, zrx_facet_val}}}}},
            {zrx_facet_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = zrx_facet_hash, .nonce = 1}}}},
            {tether_guard_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = tether_guard_hash, .nonce = 1}},
                 .storage =
                     {{store_be_as<bytes32_t>(uint256_t{9}),
                       {bytes32_t{}, bytes32_t{}}}}}},
            {tax_token_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = tax_token_hash, .nonce = 1}},
                 .storage =
                     {{store_be_as<bytes32_t>(uint256_t{5}),
                       {bytes32_t{},
                        store_be_as<bytes32_t>(
                            vm::runtime::uint256_from_address(
                                make_addr(0xa207)))}},
                      {store_be_as<bytes32_t>(uint256_t{6}),
                       {bytes32_t{},
                        store_be_as<bytes32_t>(
                            vm::runtime::uint256_from_address(weth_addr))}}}}},
            {slice_fwd_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = slice_fwd_hash, .nonce = 1}}}},
            {diamond_requeue_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{.balance = 0, .code_hash = diamond_requeue_hash, .nonce = 1}}}},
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
                make_addr(0xa200 + i),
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
                {zero_sel_hash, zero_sel_icode},
                {facet_hash, facet_icode},
                {diamond_hash, diamond_icode},
                {weth_hash, weth_icode},
                {token_hash, token_icode},
                {safe_caller_hash, safe_caller_icode},
                {nft_mint_hash, nft_mint_icode},
                {pair_safe_hash, pair_safe_icode},
                {zrx_proxy_hash, zrx_proxy_icode},
                {zrx_facet_hash, zrx_facet_icode},
                {tether_guard_hash, tether_guard_icode},
                {tax_token_hash, tax_token_icode},
                {slice_fwd_hash, slice_fwd_icode},
                {diamond_requeue_hash, diamond_requeue_icode},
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

    std::vector<Address> senders;
    for (size_t i = 0; i < NUM_TXS; ++i) {
        senders.push_back(make_addr(0xa200 + i));
    }
    std::vector<std::vector<std::optional<Address>>> const authorities(NUM_TXS);
    block.transactions.resize(NUM_TXS);
    {
        Transaction base_tx{
            .sc = {.signature = {.r = 1, .s = 60}},
            .nonce = 1,
            .max_fee_per_gas = BASE_FEE + 2'000'000'000ULL,
            .gas_limit = 2'000'000,
            .value = 0,
            .to = zero_sel_addr,
            .type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                    : TransactionType::legacy,
            .max_priority_fee_per_gas = 1'000'000'000ULL,
        };

        // tx0: 0x00000000 vanity selector
        Transaction tx0 = base_tx;
        byte_string cd0(68, 0);
        cd0[4 + 31] = 0x07;
        cd0[36 + 31] = 0x42;
        tx0.data = std::move(cd0);

        // tx1: symbolic-mem[0x40] Diamond Proxy -> facet 0xabcdef01
        Transaction tx1 = base_tx;
        tx1.sc.signature.s = 61;
        tx1.to = diamond_addr;
        byte_string cd1(68, 0);
        cd1[0] = 0xab;
        cd1[1] = 0xcd;
        cd1[2] = 0xef;
        cd1[3] = 0x01;
        cd1[4 + 31] = 0x11;
        cd1[36 + 31] = 0x99;
        tx1.data = std::move(cd1);

        // tx2: empty-input CALL to WETH + two-arena SafeERC20 transfer
        Transaction tx2 = base_tx;
        tx2.sc.signature.s = 62;
        tx2.to = safe_caller_addr;
        tx2.value = 1000;
        byte_string cd2(68, 0);
        cd2[0] = 0xde;
        cd2[1] = 0xad;
        cd2[2] = 0xbe;
        cd2[3] = 0xef;
        cd2[4 + 31] = 0x22;
        cd2[36 + 31] = 0x55;
        tx2.data = std::move(cd2);

        // tx3: ERC721A _safeMint loop (6 iterations calling CALLER EOA)
        Transaction tx3 = base_tx;
        tx3.sc.signature.s = 63;
        tx3.to = nft_mint_addr;
        byte_string cd3(36, 0);
        cd3[0] = 0x40;
        cd3[1] = 0xc1;
        cd3[2] = 0x0f;
        cd3[3] = 0x19;
        cd3[4 + 31] = 6;
        tx3.data = std::move(cd3);

        // tx4: UniswapV2Pair._safeTransfer bitwise-OR selector + SymRelArena tail merge
        Transaction tx4 = base_tx;
        tx4.sc.signature.s = 64;
        tx4.to = pair_safe_addr;
        byte_string cd4(68, 0);
        cd4[0] = 0x02;
        cd4[1] = 0x2c;
        cd4[2] = 0x0d;
        cd4[3] = 0x9f;
        cd4[4 + 31] = 0x31;
        cd4[36 + 31] = 0x77;
        tx4.data = std::move(cd4);

        // tx5: ZeroEx msg.data Diamond proxy -> solc 0.8 uint64-guarded facet -> token
        Transaction tx5 = base_tx;
        tx5.sc.signature.s = 65;
        tx5.to = zrx_proxy_addr;
        byte_string cd5(100, 0);
        cd5[0] = 0xab;
        cd5[1] = 0xcd;
        cd5[2] = 0xef;
        cd5[3] = 0x01;
        cd5[4 + 31] = 0x41;
        cd5[36 + 31] = 0x88;
        cd5[68 + 31] = 19; // string len = 19 <= 2^64 - 1
        tx5.data = std::move(cd5);

        block.transactions[0] = std::move(tx0);
        block.transactions[1] = std::move(tx1);
        block.transactions[2] = std::move(tx2);
        block.transactions[3] = std::move(tx3);
        block.transactions[4] = std::move(tx4);
        block.transactions[5] = std::move(tx5);

        // tx6: Tether-style guarded dead CALL(0x0) skipped when SLOAD(9) == 0
        Transaction tx6 = base_tx;
        tx6.sc.signature.s = 66;
        tx6.to = tether_guard_addr;
        byte_string cd6(68, 0);
        cd6[0] = 0xa9;
        cd6[1] = 0x05;
        cd6[2] = 0x9c;
        cd6[3] = 0xbb;
        cd6[4 + 31] = 0x51;
        cd6[36 + 31] = 0x12;
        tx6.data = std::move(cd6);

        // tx7: Tax-token buy (sender == pair == SLOAD(5)): skips poison abort!
        Transaction tx7 = base_tx;
        tx7.sc.signature.s = 67;
        tx7.to = tax_token_addr;
        byte_string cd7(68, 0);
        cd7[0] = 0xa9;
        cd7[1] = 0x05;
        cd7[2] = 0x9c;
        cd7[3] = 0xbb;
        cd7[4 + 31] = 0x52;
        cd7[36 + 31] = 0x34;
        tx7.data = std::move(cd7);

        // tx8: Tax-token sell (sender != pair): triggers guarded poison abort -> infinite!
        Transaction tx8 = base_tx;
        tx8.sc.signature.s = 68;
        tx8.to = tax_token_addr;
        byte_string cd8(68, 0);
        cd8[0] = 0xa9;
        cd8[1] = 0x05;
        cd8[2] = 0x9c;
        cd8[3] = 0xbb;
        cd8[4 + 31] = 0x53;
        cd8[36 + 31] = 0x56;
        tx8.data = std::move(cd8);

        // tx9: MetaMask/Safe dynamic calldata slice forwarder -> token.transfer(0x61, 0x78)
        Transaction tx9 = base_tx;
        tx9.sc.signature.s = 69;
        tx9.to = slice_fwd_addr;
        byte_string cd9(68 + 68, 0);
        cd9[0] = 0x5f;
        cd9[1] = 0x57;
        cd9[2] = 0x55;
        cd9[3] = 0x29;
        cd9[4 + 31] = 68; // src_off = 68
        cd9[36 + 31] = 68; // slice_len = 68
        // Inner slice at offset 68: 0xa9059cbb(0x61, 0x78)
        cd9[68 + 0] = 0xa9;
        cd9[68 + 1] = 0x05;
        cd9[68 + 2] = 0x9c;
        cd9[68 + 3] = 0xbb;
        cd9[68 + 4 + 31] = 0x61;
        cd9[68 + 36 + 31] = 0x78;
        tx9.data = std::move(cd9);

        // tx10: diamond_requeue_addr 0x44556677 -> indirect-JUMP subroutine diamond merge
        Transaction tx10 = base_tx;
        tx10.sc.signature.s = 70;
        tx10.to = diamond_requeue_addr;
        tx10.data = {0x44, 0x55, 0x66, 0x77};

        block.transactions[6] = std::move(tx6);
        block.transactions[7] = std::move(tx7);
        block.transactions[8] = std::move(tx8);
        block.transactions[9] = std::move(tx9);
        block.transactions[10] = std::move(tx10);
    }

    auto const run_block = [&](TrieDb &tdb, bool const pipelined = false) {
        BlockHashBufferFinalized block_hash_buffer;
        block_hash_buffer.set(
            block.header.number - 1, block.header.parent_hash);
        vm::VM vm;
        ConcurrentCachedDbProxy proxy_db{tdb};
        Db &active_db = pipelined ? static_cast<Db &>(proxy_db)
                                  : static_cast<Db &>(tdb);
        BlockState bs{active_db, vm};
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
        ("monad_static_v52_ideal_" + std::to_string(::getpid()) + ".bin");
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
    for (auto const &r : seq_receipts) {
        ASSERT_EQ(r.status, 1u);
    }

    auto const sum_path =
        std::filesystem::temp_directory_path() /
        ("monad_static_v52_sum_" + std::to_string(::getpid()) + ".bin");
    ASSERT_GT(
        build_static_summary_file(
            sum_path, {}, &tdb_seq, 2, StaticAnalysisMode::Phase1Routers),
        0u);
    StaticSummaryStore store{sum_path};

    IdealFootprintReader ideal{fp_path};
    mpt::Db raw_par{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_par{raw_par};
    init_db(tdb_par);
    StaticFootprintStats stats{};
    parallel_commit_runtime_config().reset_stats();
    {
        ScopedParallelCommitConfig const guard{
            true,
            nullptr,
            nullptr,
            {},
            false,
            &store,
            &ideal,
            &stats,
            /*verify_live_state=*/true,
            /*dynamic_promotion=*/false};
        auto const par_receipts = run_block(tdb_par);
        ASSERT_EQ(par_receipts.size(), seq_receipts.size());
        for (size_t i = 0; i < NUM_TXS; ++i) {
            EXPECT_EQ(par_receipts[i].status, seq_receipts[i].status);
            EXPECT_EQ(par_receipts[i].gas_used, seq_receipts[i].gas_used);
        }
    }
    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    EXPECT_EQ(stats.soundness_violations.load(), 0u);
    EXPECT_EQ(stats.predicted_txs.load(), 10u);
    EXPECT_EQ(stats.analysis_inf_txs.load(), 1u);

    mpt::Db raw_pipe{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_pipe{raw_pipe};
    init_db(tdb_pipe);
    StaticFootprintStats pipe_stats{};
    parallel_commit_runtime_config().reset_stats();
    {
        ScopedParallelCommitConfig const guard{
            true,
            nullptr,
            nullptr,
            {},
            false,
            &store,
            &ideal,
            &pipe_stats,
            /*verify_live_state=*/true,
            /*dynamic_promotion=*/false};
        auto const pipe_receipts = run_block(tdb_pipe, /*pipelined=*/true);
        ASSERT_EQ(pipe_receipts.size(), seq_receipts.size());
        for (size_t i = 0; i < NUM_TXS; ++i) {
            EXPECT_EQ(pipe_receipts[i].status, seq_receipts[i].status);
            EXPECT_EQ(pipe_receipts[i].gas_used, seq_receipts[i].gas_used);
        }
    }
    EXPECT_EQ(tdb_pipe.state_root(), tdb_seq.state_root());
    EXPECT_EQ(pipe_stats.soundness_violations.load(), 0u);
    EXPECT_EQ(pipe_stats.predicted_txs.load(), 10u);
    EXPECT_EQ(pipe_stats.analysis_inf_txs.load(), 1u);

    std::filesystem::remove(sum_path);
    std::filesystem::remove(fp_path);
}

TEST(ParallelCommitSystem, DeferredDagInitConcurrentFibersAndAbortFallback)
{
    constexpr uint32_t N = 48;
    fiber::PriorityPool pool{4, 32};

    {
        ParallelCommitSystem pcs{
            N, ParallelCommitSystem::DeferDagInitTag{}, true};
        EXPECT_FALSE(pcs.is_dag_ready());

        std::array<std::atomic<uint32_t>, 4> chain_last{};
        for (auto &a : chain_last) {
            a.store(0u, std::memory_order_relaxed);
        }
        std::atomic<uint32_t> order_violations{0};
        std::atomic<uint32_t> done_count{0};
        boost::fibers::promise<void> all_done;
        auto all_done_fut = all_done.get_future();

        for (uint32_t i = 0; i < N; ++i) {
            pool.fiber_group().submit(
                i, [&, i]() {
                    pcs.wait_for_commit_ready(i);
                    uint32_t const c = i % 4u;
                    uint32_t const prev =
                        chain_last[c].exchange(i + 1u, std::memory_order_acq_rel);
                    if (i >= 4u && prev != (i - 4u + 1u)) {
                        order_violations.fetch_add(1u, std::memory_order_relaxed);
                    }
                    pcs.on_tx_committed(i);
                    if (done_count.fetch_add(1u, std::memory_order_acq_rel) +
                            1u ==
                        N) {
                        all_done.set_value();
                    }
                });
        }

        std::this_thread::sleep_for(std::chrono::milliseconds(5));

        std::vector<TxFootprint> fps(N);
        std::vector<TxFootprintView> views(N);
        for (uint32_t i = 0; i < N; ++i) {
            Address a{};
            a.bytes[19] = static_cast<uint8_t>(10u + (i % 4u));
            fps[i].infinite = false;
            fps[i].writes.push_back(hash_account_key(a));
            views[i] = TxFootprintView{
                .infinite = false,
                .touches_fee_recipient = false,
                .reads = fps[i].reads,
                .writes = fps[i].writes};
        }

        pcs.finish_deferred_init(views, Address{}, false, true, {}, false);
        EXPECT_TRUE(pcs.is_dag_ready());
        all_done_fut.wait();
        EXPECT_EQ(order_violations.load(), 0u);
    }

    {
        constexpr uint32_t M = 24;
        ParallelCommitSystem pcs{
            M, ParallelCommitSystem::DeferDagInitTag{}, true};
        std::atomic<uint32_t> next_expected{0};
        std::atomic<uint32_t> bad_serial{0};
        std::atomic<uint32_t> done_count{0};
        boost::fibers::promise<void> all_done;
        auto all_done_fut = all_done.get_future();

        for (uint32_t i = 0; i < M; ++i) {
            pool.fiber_group().submit(
                i, [&, i]() {
                    pcs.wait_for_commit_ready(i);
                    uint32_t const exp = next_expected.fetch_add(
                        1u, std::memory_order_acq_rel);
                    if (exp != i) {
                        bad_serial.fetch_add(1u, std::memory_order_relaxed);
                    }
                    pcs.on_tx_committed(i);
                    if (done_count.fetch_add(1u, std::memory_order_acq_rel) +
                            1u ==
                        M) {
                        all_done.set_value();
                    }
                });
        }

        std::this_thread::sleep_for(std::chrono::milliseconds(5));
        pcs.abort_deferred_init();
        all_done_fut.wait();
        EXPECT_TRUE(pcs.serial_fallback_active());
        EXPECT_EQ(bad_serial.load(), 0u);
    }
}

TYPED_TEST(
    TraitsTest,
    StaticV7CommandVmRouterLockedByTickLoopAndCallbackDifferential)
{
    using Trait = typename TestFixture::Trait;
    if constexpr (!Trait::eip_1559_header_active()) {
        GTEST_SKIP();
    }

    static constexpr Address beneficiary = make_addr(0x9b00);
    static constexpr Address token_addr = make_addr(0x9b01);
    static constexpr Address pool_addr = make_addr(0x9b02);
    static constexpr Address router_addr = make_addr(0x9b03);

    auto const token_code = build_erc20_impl_bytecode();
    auto const token_hash = to_bytes(keccak256(token_code));
    auto const token_icode = vm::make_shared_intercode(token_code);

    struct MiniAsm
    {
        byte_string c{};
        std::vector<std::pair<size_t, size_t>> fixups{};
        std::vector<size_t> labels{};

        size_t new_label()
        {
            labels.push_back(SIZE_MAX);
            return labels.size() - 1u;
        }
        void bind(size_t const lbl)
        {
            labels[lbl] = c.size();
            c.push_back(0x5b); // JUMPDEST
        }
        void op(uint8_t const b)
        {
            c.push_back(b);
        }
        void push1(uint8_t const v)
        {
            c.push_back(0x60);
            c.push_back(v);
        }
        void push2_label(size_t const lbl)
        {
            c.push_back(0x61); // PUSH2
            fixups.emplace_back(c.size(), lbl);
            c.push_back(0x00);
            c.push_back(0x00);
        }
        void push4(uint32_t const v)
        {
            c.push_back(0x63);
            c.push_back(static_cast<uint8_t>((v >> 24) & 0xff));
            c.push_back(static_cast<uint8_t>((v >> 16) & 0xff));
            c.push_back(static_cast<uint8_t>((v >> 8) & 0xff));
            c.push_back(static_cast<uint8_t>(v & 0xff));
        }
        void push20(Address const &a)
        {
            c.push_back(0x73);
            c.insert(c.end(), a.bytes, a.bytes + 20);
        }
        byte_string finish()
        {
            for (auto const &[pos, lbl] : fixups) {
                MONAD_ASSERT(labels[lbl] != SIZE_MAX);
                size_t const pc = labels[lbl];
                c[pos] = static_cast<uint8_t>((pc >> 8) & 0xff);
                c[pos + 1u] = static_cast<uint8_t>(pc & 0xff);
            }
            return std::move(c);
        }
    };

    // Pool contract:
    //  1) Dynamic storage loop bounded by SLOAD(0):
    //     i = SLOAD(0);
    //     while (i > 0) {
    //       slot = keccak256(i, 1);
    //       SSTORE(slot, SLOAD(slot) + 1);
    //       i -= 1;
    //     }
    //  2) CALL token.transfer(CALLDATALOAD(4), 7)
    //  3) Callback: CALL caller(0xfa461e33)
    byte_string const pool_code = [&] {
        MiniAsm a{};
        size_t const lbl_loop = a.new_label();
        size_t const lbl_done = a.new_label();
        a.push1(0x00);
        a.op(0x54); // SLOAD(0) -> i
        a.bind(lbl_loop);
        a.op(0x80); // DUP1 (i)
        a.op(0x15); // ISZERO
        a.push2_label(lbl_done);
        a.op(0x57); // JUMPI done
        // mem[0] = i, mem[32] = 1 -> slot = keccak256(0, 64)
        a.op(0x80);
        a.push1(0x00);
        a.op(0x52);
        a.push1(0x01);
        a.push1(0x20);
        a.op(0x52);
        a.push1(0x40);
        a.push1(0x00);
        a.op(0x20); // SHA3 -> slot
        a.op(0x80); // DUP1
        a.op(0x54); // SLOAD(slot)
        a.push1(0x01);
        a.op(0x01); // + 1
        a.op(0x90); // SWAP1 (slot, val)
        a.op(0x55); // SSTORE
        a.push1(0x01);
        a.op(0x90); // SWAP1 -> (i, 1)
        a.op(0x03); // SUB -> i - 1
        a.push2_label(lbl_loop);
        a.op(0x56); // JUMP loop

        a.bind(lbl_done);
        a.op(0x50); // POP i
        // Build token.transfer(calldataload(4), 7) in mem[0..67]
        a.push4(0xa9059cbbu);
        a.push1(0xe0);
        a.op(0x1b);
        a.push1(0x00);
        a.op(0x52);
        a.push1(0x04);
        a.op(0x35); // recipient
        a.push1(0x04);
        a.op(0x52);
        a.push1(0x07);
        a.push1(0x24);
        a.op(0x52);
        // CALL(GAS, token_addr, 0, 0, 68, 0, 0); POP
        a.push1(0x00);
        a.push1(0x00);
        a.push1(0x44);
        a.push1(0x00);
        a.push1(0x00);
        a.push20(token_addr);
        a.op(0x5a);
        a.op(0xf1);
        a.op(0x50);

        // Callback to CALLER with selector 0xfa461e33
        a.push4(0xfa461e33u);
        a.push1(0xe0);
        a.op(0x1b);
        a.push1(0x00);
        a.op(0x52);
        a.push1(0x00);
        a.push1(0x00);
        a.push1(0x04);
        a.push1(0x00);
        a.push1(0x00);
        a.op(0x33); // CALLER
        a.op(0x5a);
        a.op(0xf1);
        a.op(0x50);
        a.op(0x00); // STOP
        return a.finish();
    }();
    auto const pool_hash = to_bytes(keccak256(pool_code));
    auto const pool_icode = vm::make_shared_intercode(pool_code);

    // UniversalRouter-style contract:
    //  - selector 0xfa461e33 (callback): reads SLOAD(0) (lockedBy forwarded
    //    downward across Pool!) and calls token.transfer(lockedBy, 3)
    //  - selector 0x3593564c (execute):
    //      SSTORE(0, CALLER)   // lockedBy = msg.sender
    //      cmd = byte(0, calldataload(4))
    //      if cmd == 0x01: CALL pool(0x128acb08, calldataload(36))
    //      if cmd == 0x02: CALL token.transfer(SLOAD(0), 5)
    //      SSTORE(0, 1)        // unlock
    byte_string const router_code = [&] {
        MiniAsm a{};
        size_t const lbl_cb = a.new_label();
        size_t const lbl_exec = a.new_label();
        size_t const lbl_cmd2 = a.new_label();
        size_t const lbl_unlock = a.new_label();

        // sel = calldataload(0) >> 224
        a.push1(0x00);
        a.op(0x35);
        a.push1(0xe0);
        a.op(0x1c);
        a.op(0x80);
        a.push4(0xfa461e33u);
        a.op(0x14);
        a.push2_label(lbl_cb);
        a.op(0x57);
        a.push4(0x3593564cu);
        a.op(0x14);
        a.push2_label(lbl_exec);
        a.op(0x57);
        a.push1(0x00);
        a.push1(0x00);
        a.op(0xfd); // REVERT

        // Callback: SLOAD(1).transfer(SLOAD(0), 3)
        a.bind(lbl_cb);
        a.op(0x50); // pop sel
        a.push4(0xa9059cbbu);
        a.push1(0xe0);
        a.op(0x1b);
        a.push1(0x00);
        a.op(0x52);
        a.push1(0x00);
        a.op(0x54); // SLOAD(0) = lockedBy!
        a.push1(0x04);
        a.op(0x52);
        a.push1(0x03);
        a.push1(0x24);
        a.op(0x52);
        a.push1(0x00);
        a.push1(0x00);
        a.push1(0x44);
        a.push1(0x00);
        a.push1(0x00);
        a.push1(0x01);
        a.op(0x54); // SLOAD(1) = dynamic token_addr forwarded from parent!
        a.op(0x5a);
        a.op(0xf1);
        a.op(0x50);
        a.op(0x00);

        // Execute: SSTORE(0, CALLER); SSTORE(1, token_addr)
        a.bind(lbl_exec);
        a.op(0x33); // CALLER
        a.push1(0x00);
        a.op(0x55); // SSTORE(0, CALLER)
        a.push20(token_addr);
        a.push1(0x01);
        a.op(0x55); // SSTORE(1, token_addr)

        // cmd = byte(0, calldataload(4))
        a.push1(0x04);
        a.op(0x35);
        a.push1(0x00);
        a.op(0x1a); // BYTE(0, word)
        a.op(0x80);
        a.push1(0x02);
        a.op(0x14);
        a.push2_label(lbl_cmd2);
        a.op(0x57);

        // cmd == 0x01: CALL pool(0x128acb08, calldataload(36))
        a.op(0x50);
        a.push4(0x128acb08u);
        a.push1(0xe0);
        a.op(0x1b);
        a.push1(0x00);
        a.op(0x52);
        a.push1(0x24);
        a.op(0x35);
        a.push1(0x04);
        a.op(0x52);
        a.push1(0x00);
        a.push1(0x00);
        a.push1(0x24);
        a.push1(0x00);
        a.push1(0x00);
        a.push20(pool_addr);
        a.op(0x5a);
        a.op(0xf1);
        a.op(0x50);
        a.push2_label(lbl_unlock);
        a.op(0x56);

        // cmd == 0x02: CALL SLOAD(1).transfer(SLOAD(0), 5)
        a.bind(lbl_cmd2);
        a.op(0x50);
        a.push4(0xa9059cbbu);
        a.push1(0xe0);
        a.op(0x1b);
        a.push1(0x00);
        a.op(0x52);
        a.push1(0x00);
        a.op(0x54); // SLOAD(0) = lockedBy!
        a.push1(0x04);
        a.op(0x52);
        a.push1(0x05);
        a.push1(0x24);
        a.op(0x52);
        a.push1(0x00);
        a.push1(0x00);
        a.push1(0x44);
        a.push1(0x00);
        a.push1(0x00);
        a.push1(0x01);
        a.op(0x54); // SLOAD(1) = dynamic token_addr forwarded intra-frame!
        a.op(0x5a);
        a.op(0xf1);
        a.op(0x50);

        a.bind(lbl_unlock);
        a.push1(0x01);
        a.push1(0x00);
        a.op(0x55); // SSTORE(0, 1)
        a.push1(0x01);
        a.push1(0x01);
        a.op(0x55); // SSTORE(1, 1)
        a.op(0x00);
        return a.finish();
    }();
    auto const router_hash = to_bytes(keccak256(router_code));
    auto const router_icode = vm::make_shared_intercode(router_code);

    constexpr size_t NUM_TXS = 6;
    auto const init_db = [&](TrieDb &tdb) {
        auto const bal_slot = [](Address const &who) {
            uint8_t buf[64]{};
            std::memcpy(buf + 12, who.bytes, 20);
            buf[63] = 2u;
            return to_bytes(keccak256({buf, 64}));
        };
        bytes32_t const big_bal = store_be_as<bytes32_t>(uint256_t{1000000});
        bytes32_t const tick_cnt = store_be_as<bytes32_t>(uint256_t{3});
        bytes32_t const unlocked = store_be_as<bytes32_t>(uint256_t{1});
        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 1_ether,
                          .code_hash = NULL_HASH,
                          .nonce = 1}}}},
            {token_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = token_hash, .nonce = 1}},
                 .storage =
                     {{bal_slot(pool_addr), {bytes32_t{}, big_bal}},
                      {bal_slot(router_addr), {bytes32_t{}, big_bal}}}}},
            {pool_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = pool_hash, .nonce = 1}},
                 .storage = {{bytes32_t{}, {bytes32_t{}, tick_cnt}}}}},
            {router_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = router_hash, .nonce = 1}},
                 .storage =
                     {{bytes32_t{}, {bytes32_t{}, unlocked}},
                      {store_be_as<bytes32_t>(uint256_t{1}),
                       {bytes32_t{}, unlocked}}}}},
            {WITHDRAWAL_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = SYSTEM_STUB_CODE_HASH,
                          .nonce = 1}}}},
            {CONSOLIDATION_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = SYSTEM_STUB_CODE_HASH,
                          .nonce = 1}}}}};
        for (size_t i = 0; i < NUM_TXS; ++i) {
            Address const s = make_addr(0x9c00 + i);
            deltas.emplace(
                s,
                StateDelta{
                    .account = {
                        std::nullopt,
                        Account{
                            .balance = 100_ether,
                            .code_hash = NULL_HASH,
                            .nonce = 0}}});
        }
        Code code{};
        code.emplace(token_hash, token_icode);
        code.emplace(pool_hash, pool_icode);
        code.emplace(router_hash, router_icode);
        code.emplace(SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE);
        commit_sequential(
            tdb,
            std::move(deltas),
            std::move(code),
            BlockHeader{.number = 0});
    };

    static constexpr uint64_t BASE_FEE = 100'000'000'000ULL;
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
    std::vector<std::vector<std::optional<Address>>> authorities(NUM_TXS);
    for (size_t i = 0; i < NUM_TXS; ++i) {
        senders[i] = make_addr(0x9c00 + i);
        Transaction tx{};
        tx.sc = {.signature = {.r = 1, .s = 2 + i}};
        tx.type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                  : TransactionType::legacy;
        tx.nonce = 0;
        tx.max_fee_per_gas = BASE_FEE + 1'000 + i;
        tx.max_priority_fee_per_gas = 500;
        tx.gas_limit = 500'000;
        tx.to = router_addr;
        // Alternate cmd=0x01 (tick-loop pool + callback using lockedBy) and
        // cmd=0x02 (direct token.transfer using lockedBy)
        byte_string cd(68, 0u);
        cd[0] = 0x35;
        cd[1] = 0x93;
        cd[2] = 0x56;
        cd[3] = 0x4c;
        cd[4] = (i % 2 == 0) ? 0x01 : 0x02;
        Address const recip = make_addr(0x9d00 + i);
        std::memcpy(cd.data() + 36 + 12, recip.bytes, 20);
        tx.data = std::move(cd);
        block.transactions.push_back(std::move(tx));
    }

    auto const run_block = [&](TrieDb &tdb) {
        BlockHashBufferFinalized block_hash_buffer{};
        block_hash_buffer.set(
            block.header.number - 1, block.header.parent_hash);
        vm::VM vm;
        BlockState bs{tdb, vm};
        // Pre-warm accounts & code into DbCache/VM (simulating steady-state)
        for (Address const &a :
             {beneficiary, token_addr, pool_addr, router_addr}) {
            auto const ac = bs.read_account(a);
            if (ac.has_value() && ac->code_hash != NULL_HASH) {
                (void)bs.read_code(ac->code_hash);
            }
        }
        (void)bs.read_storage(pool_addr, Incarnation{0, 0}, bytes32_t{});
        (void)bs.read_storage(router_addr, Incarnation{0, 0}, bytes32_t{});
        (void)bs.read_storage(
            router_addr, Incarnation{0, 0}, store_be_as<bytes32_t>(uint256_t{1}));
        for (size_t i = 0; i < NUM_TXS; ++i) {
            (void)bs.read_account(senders[i]);
            (void)bs.read_account(make_addr(0x9d00 + i));
        }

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

    mpt::Db raw_seq{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_seq{raw_seq};
    init_db(tdb_seq);
    std::vector<Receipt> seq_receipts;
    {
        ScopedParallelCommitConfig const guard{false, nullptr, nullptr};
        seq_receipts = run_block(tdb_seq);
    }

    auto const sum_path =
        std::filesystem::temp_directory_path() /
        ("monad_v7_router_cb_" + std::to_string(::getpid()) + ".bin");
    ASSERT_GT(
        build_static_summary_file(
            sum_path, {}, &tdb_seq, 2, StaticAnalysisMode::V7),
        0u);
    StaticSummaryStore store{sum_path};
    ASSERT_TRUE(store.abstract_pe_enabled());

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
            /*verify_ideal_reader=*/nullptr,
            &stats,
            /*verify_live_state=*/true};
        auto const par_receipts = run_block(tdb_par);
        ASSERT_EQ(par_receipts.size(), seq_receipts.size());
        for (size_t i = 0; i < NUM_TXS; ++i) {
            EXPECT_EQ(par_receipts[i].status, 1u);
            EXPECT_EQ(par_receipts[i].status, seq_receipts[i].status);
            EXPECT_EQ(par_receipts[i].gas_used, seq_receipts[i].gas_used);
        }
    }

    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    EXPECT_EQ(stats.soundness_violations.load(), 0u);
    EXPECT_EQ(stats.predicted_txs.load(), NUM_TXS);
    EXPECT_GE(stats.pe_txs.load(), 2u);
    EXPECT_GE(stats.wildcard_txs.load(), 1u);
    std::filesystem::remove(sum_path);
}

TYPED_TEST(
    TraitsTest, StaticV7DiamondProxyAndStaticCallReturnCaptureDifferential)
{
    using Trait = typename TestFixture::Trait;
    if constexpr (!Trait::eip_1559_header_active()) {
        GTEST_SKIP();
    }

    static constexpr Address beneficiary = make_addr(0x9e00);
    static constexpr Address factory_addr = make_addr(0x9e01);
    static constexpr Address diamond_addr = make_addr(0x9e02);
    static constexpr Address facet_addr = make_addr(0x9e03);
    static constexpr Address agg_addr = make_addr(0x9e04);

    // Facet: SSTORE(keccak256(CALLER, 0x20), SLOAD(...) + 1); STOP
    byte_string const facet_code = [&] {
        byte_string c{};
        auto const op = [&](uint8_t b) { c.push_back(b); };
        auto const p1 = [&](uint8_t v) {
            c.push_back(0x60);
            c.push_back(v);
        };
        op(0x33); // CALLER
        p1(0x00);
        op(0x52);
        p1(0x20);
        p1(0x20);
        op(0x52);
        p1(0x40);
        p1(0x00);
        op(0x20); // slot
        op(0x80);
        op(0x54);
        p1(0x01);
        op(0x01);
        op(0x90);
        op(0x55);
        op(0x00);
        return c;
    }();
    auto const facet_hash = to_bytes(keccak256(facet_code));
    auto const facet_icode = vm::make_shared_intercode(facet_code);

    // Diamond proxy: facet = SLOAD(keccak256(selector, 0x10)); DELEGATECALL(facet)
    byte_string const diamond_code = [&] {
        byte_string c{};
        auto const op = [&](uint8_t b) { c.push_back(b); };
        auto const p1 = [&](uint8_t v) {
            c.push_back(0x60);
            c.push_back(v);
        };
        p1(0x00);
        op(0x35);
        p1(0xe0);
        op(0x1c); // selector
        p1(0x00);
        op(0x52);
        p1(0x10);
        p1(0x20);
        op(0x52);
        p1(0x40);
        p1(0x00);
        op(0x20); // keccak256(selector, 0x10)
        op(0x54); // facet
        op(0x36); // CALLDATASIZE
        p1(0x00);
        p1(0x00);
        op(0x37); // CALLDATACOPY(0, 0, cds)
        p1(0x00); // ret_len
        p1(0x00); // ret_off
        op(0x36); // in_len
        p1(0x00); // in_off
        // stack: [facet, 0, 0, cds, 0] -> need [gas, facet, in_off, in_len, ret_off, ret_len]
        // Compute facet = SLOAD(keccak256(selector, 0x10)) BEFORE copying
        // calldata into memory (matching EIP-2535 Diamond.sol so MSTORE cannot
        // overlap forwarded calldata).
        c.clear();
        p1(0x00);
        op(0x35);
        p1(0xe0);
        op(0x1c);
        p1(0x00);
        op(0x52);
        p1(0x10);
        p1(0x20);
        op(0x52);
        p1(0x40);
        p1(0x00);
        op(0x20);
        op(0x54); // [facet]
        op(0x36);
        p1(0x00);
        p1(0x00);
        op(0x37); // CALLDATACOPY(0, 0, cds)
        p1(0x00); // ret_len
        p1(0x00); // ret_off
        op(0x36); // in_len
        p1(0x00); // in_off
        op(0x84); // DUP5 -> facet
        op(0x5a); // GAS
        op(0xf4); // DELEGATECALL
        op(0x50); // pop ok
        op(0x50); // pop facet
        op(0x00);
        return c;
    }();
    auto const diamond_hash = to_bytes(keccak256(diamond_code));
    auto const diamond_icode = vm::make_shared_intercode(diamond_code);

    // Factory: returns SLOAD(keccak256(calldataload(4), 0x05)) as 32-byte word
    byte_string const factory_code = [&] {
        byte_string c{};
        auto const op = [&](uint8_t b) { c.push_back(b); };
        auto const p1 = [&](uint8_t v) {
            c.push_back(0x60);
            c.push_back(v);
        };
        p1(0x04);
        op(0x35); // key
        p1(0x00);
        op(0x52);
        p1(0x05);
        p1(0x20);
        op(0x52);
        p1(0x40);
        p1(0x00);
        op(0x20);
        op(0x54); // target addr
        p1(0x00);
        op(0x52);
        p1(0x20);
        p1(0x00);
        op(0xf3); // RETURN(0, 32)
        return c;
    }();
    auto const factory_hash = to_bytes(keccak256(factory_code));
    auto const factory_icode = vm::make_shared_intercode(factory_code);

    // Aggregator: calls Factory via STATICCALL with ret_len=0 + RETURNDATACOPY
    // (Solidity 0.8 pattern!) to fetch DiamondProxy address, then calls Diamond!
    byte_string const agg_code = [&] {
        byte_string c{};
        auto const op = [&](uint8_t b) { c.push_back(b); };
        auto const p1 = [&](uint8_t v) {
            c.push_back(0x60);
            c.push_back(v);
        };
        auto const p4 = [&](uint32_t v) {
            c.push_back(0x63);
            c.push_back(static_cast<uint8_t>((v >> 24) & 0xff));
            c.push_back(static_cast<uint8_t>((v >> 16) & 0xff));
            c.push_back(static_cast<uint8_t>((v >> 8) & 0xff));
            c.push_back(static_cast<uint8_t>(v & 0xff));
        };
        auto const p20 = [&](Address const &a) {
            c.push_back(0x73);
            c.insert(c.end(), a.bytes, a.bytes + 20);
        };
        // Copy calldata[0..35] into mem[0..35]
        p1(0x24);
        p1(0x00);
        p1(0x00);
        op(0x37);
        // STATICCALL(GAS, factory, 0, 36, 0, 0) (ret_len = 0!)
        p1(0x00);
        p1(0x00);
        p1(0x24);
        p1(0x00);
        p20(factory_addr);
        op(0x5a);
        op(0xfa);
        op(0x50); // pop ok
        // RETURNDATACOPY(0x80, 0, RETURNDATASIZE)
        op(0x3d); // RETURNDATASIZE
        p1(0x00);
        p1(0x80);
        op(0x3e); // RETURNDATACOPY
        // target = MLOAD(0x80); CALL(GAS, target, 0, 0, 4, 0, 0) with sel 0xdeadbeef
        p4(0xdeadbeefu);
        p1(0xe0);
        op(0x1b);
        p1(0x00);
        op(0x52);
        p1(0x00);
        p1(0x00);
        p1(0x04);
        p1(0x00);
        p1(0x00);
        p1(0x80);
        op(0x51); // MLOAD(0x80) -> diamond_addr
        op(0x5a);
        op(0xf1);
        op(0x50);
        op(0x00);
        return c;
    }();
    auto const agg_hash = to_bytes(keccak256(agg_code));
    auto const agg_icode = vm::make_shared_intercode(agg_code);

    auto const map_slot = [](uint256_t const &k, uint8_t const base) {
        uint8_t buf[64]{};
        auto const kb = store_be_as<bytes32_t>(k);
        std::memcpy(buf, kb.bytes, 32);
        buf[63] = base;
        return to_bytes(keccak256({buf, 64}));
    };
    bytes32_t const factory_slot = map_slot(uint256_t{42u}, 0x05u);
    bytes32_t const diamond_slot = map_slot(uint256_t{0xdeadbeefu}, 0x10u);

    constexpr size_t NUM_TXS = 4;
    auto const init_db = [&](TrieDb &tdb) {
        StateDeltas deltas{
            {beneficiary,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 1_ether,
                          .code_hash = NULL_HASH,
                          .nonce = 1}}}},
            {facet_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = facet_hash, .nonce = 1}}}},
            {diamond_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = diamond_hash,
                          .nonce = 1}},
                 .storage =
                     {{diamond_slot,
                       {bytes32_t{},
                        store_be_as<bytes32_t>(
                            vm::runtime::uint256_from_address(facet_addr))}}}}},
            {factory_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = factory_hash,
                          .nonce = 1}},
                 .storage =
                     {{factory_slot,
                       {bytes32_t{},
                        store_be_as<bytes32_t>(
                            vm::runtime::uint256_from_address(diamond_addr))}}}}},
            {agg_addr,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0, .code_hash = agg_hash, .nonce = 1}}}},
            {WITHDRAWAL_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = SYSTEM_STUB_CODE_HASH,
                          .nonce = 1}}}},
            {CONSOLIDATION_REQUEST_ADDRESS,
             StateDelta{
                 .account =
                     {std::nullopt,
                      Account{
                          .balance = 0,
                          .code_hash = SYSTEM_STUB_CODE_HASH,
                          .nonce = 1}}}}};
        for (size_t i = 0; i < NUM_TXS; ++i) {
            Address const s = make_addr(0x9f00 + i);
            deltas.emplace(
                s,
                StateDelta{
                    .account = {
                        std::nullopt,
                        Account{
                            .balance = 100_ether,
                            .code_hash = NULL_HASH,
                            .nonce = 0}}});
        }
        Code code{};
        code.emplace(facet_hash, facet_icode);
        code.emplace(diamond_hash, diamond_icode);
        code.emplace(factory_hash, factory_icode);
        code.emplace(agg_hash, agg_icode);
        code.emplace(SYSTEM_STUB_CODE_HASH, SYSTEM_STUB_ICODE);
        commit_sequential(
            tdb,
            std::move(deltas),
            std::move(code),
            BlockHeader{.number = 0});
    };

    static constexpr uint64_t BASE_FEE = 100'000'000'000ULL;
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
    std::vector<std::vector<std::optional<Address>>> authorities(NUM_TXS);
    for (size_t i = 0; i < NUM_TXS; ++i) {
        senders[i] = make_addr(0x9f00 + i);
        Transaction tx{};
        tx.sc = {.signature = {.r = 1, .s = 2 + i}};
        tx.type = Trait::eip_1559_header_active() ? TransactionType::eip1559
                                                  : TransactionType::legacy;
        tx.nonce = 0;
        tx.max_fee_per_gas = BASE_FEE + 1'000 + i;
        tx.max_priority_fee_per_gas = 500;
        tx.gas_limit = 300'000;
        tx.to = agg_addr;
        byte_string cd(36, 0u);
        cd[0] = 0x11;
        cd[1] = 0x22;
        cd[2] = 0x33;
        cd[3] = 0x44;
        cd[35] = 42u;
        tx.data = std::move(cd);
        block.transactions.push_back(std::move(tx));
    }

    auto const run_block = [&](TrieDb &tdb) {
        BlockHashBufferFinalized block_hash_buffer{};
        block_hash_buffer.set(
            block.header.number - 1, block.header.parent_hash);
        vm::VM vm;
        BlockState bs{tdb, vm};
        for (Address const &a :
             {beneficiary, facet_addr, diamond_addr, factory_addr, agg_addr}) {
            auto const ac = bs.read_account(a);
            if (ac.has_value() && ac->code_hash != NULL_HASH) {
                (void)bs.read_code(ac->code_hash);
            }
        }
        (void)bs.read_storage(factory_addr, Incarnation{0, 0}, factory_slot);
        (void)bs.read_storage(diamond_addr, Incarnation{0, 0}, diamond_slot);
        for (size_t i = 0; i < NUM_TXS; ++i) {
            (void)bs.read_account(senders[i]);
        }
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

    mpt::Db raw_seq{std::make_unique<InMemoryMachine>()};
    TrieDb tdb_seq{raw_seq};
    init_db(tdb_seq);
    std::vector<Receipt> seq_receipts;
    {
        ScopedParallelCommitConfig const guard{false, nullptr, nullptr};
        seq_receipts = run_block(tdb_seq);
    }

    auto const sum_path =
        std::filesystem::temp_directory_path() /
        ("monad_v7_diamond_" + std::to_string(::getpid()) + ".bin");
    ASSERT_GT(
        build_static_summary_file(
            sum_path, {}, &tdb_seq, 2, StaticAnalysisMode::V7),
        0u);
    StaticSummaryStore store{sum_path};
    ASSERT_TRUE(store.abstract_pe_enabled());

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
            /*verify_ideal_reader=*/nullptr,
            &stats,
            /*verify_live_state=*/true};
        auto const par_receipts = run_block(tdb_par);
        ASSERT_EQ(par_receipts.size(), seq_receipts.size());
        for (size_t i = 0; i < NUM_TXS; ++i) {
            EXPECT_EQ(par_receipts[i].status, 1u);
            EXPECT_EQ(par_receipts[i].status, seq_receipts[i].status);
            EXPECT_EQ(par_receipts[i].gas_used, seq_receipts[i].gas_used);
        }
    }

    EXPECT_EQ(tdb_par.state_root(), tdb_seq.state_root());
    EXPECT_EQ(stats.soundness_violations.load(), 0u);
    EXPECT_EQ(stats.predicted_txs.load(), NUM_TXS);
    EXPECT_GE(stats.pe_txs.load(), 2u);
    std::filesystem::remove(sum_path);
}
