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
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/execution/ethereum/parallel_commit_system.hpp>

#include <ankerl/unordered_dense.h>

#include <atomic>
#include <condition_variable>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <span>
#include <string>
#include <thread>
#include <utility>
#include <vector>

MONAD_NAMESPACE_BEGIN

class BlockState;
class TrieDb;
struct BlockHeader;
struct Transaction;

enum class StaticAnalysisMode : uint8_t
{
    Phase1Base = 0,
    Phase1Routers = 1,
    V7 = 2,
};

struct PeCodeArtifact;

inline constexpr uint16_t STATIC_EXPR_INVALID = 0xFFFFu;

enum class StaticExprOp : uint8_t
{
    Const = 0,
    SelfAddress = 1,
    Caller = 2,
    Origin = 3,
    CallValue = 4,
    CallDataSize = 5,
    Coinbase = 6,
    Timestamp = 7,
    Number = 8,
    PrevRandao = 9,
    GasLimit = 10,
    ChainId = 11,
    BaseFee = 12,
    CodeSize = 13,
    CallDataLoad = 14,
    SLoad = 15,
    Keccak256 = 16,
    IsZero = 17,
    Not = 18,
    Clz = 19,
    Add = 20,
    Sub = 21,
    Mul = 22,
    Div = 23,
    SDiv = 24,
    Mod = 25,
    SMod = 26,
    Exp = 27,
    SignExtend = 28,
    Lt = 29,
    Gt = 30,
    SLt = 31,
    SGt = 32,
    Eq = 33,
    And = 34,
    Or = 35,
    XOr = 36,
    Byte = 37,
    Shl = 38,
    Shr = 39,
    Sar = 40,
    AddMod = 41,
    MulMod = 42,
    Select = 43,
    OpaqueSym = 44,
};

struct StaticExprNode
{
    StaticExprOp op{StaticExprOp::Const};
    uint8_t pad{0};
    uint16_t a{STATIC_EXPR_INVALID};
    uint16_t b{STATIC_EXPR_INVALID};
    uint16_t c{STATIC_EXPR_INVALID};
    uint256_t imm{0};

    bool operator==(StaticExprNode const &) const = default;
};

struct StaticKeccakSlice
{
    uint16_t expr{STATIC_EXPR_INVALID};
    uint8_t byte_off{0};
    uint8_t byte_len{0};

    bool operator==(StaticKeccakSlice const &) const = default;
};

enum class StaticAcctEffectKind : uint8_t
{
    MetaRead = 0,
    ExactBalanceRead = 1,
    BlockHashRead = 2,
};

struct StaticAcctEffect
{
    uint16_t addr_expr{STATIC_EXPR_INVALID};
    uint16_t extra_expr{STATIC_EXPR_INVALID};
    StaticAcctEffectKind kind{StaticAcctEffectKind::MetaRead};

    bool operator==(StaticAcctEffect const &) const = default;
};

struct StaticSlotEffect
{
    uint16_t slot_expr{STATIC_EXPR_INVALID};
    bool is_read{false};
    bool is_write{false};

    bool operator==(StaticSlotEffect const &) const = default;
};
static_assert(sizeof(StaticSlotEffect) == 4);

enum class StaticSubCallKind : uint8_t
{
    Call = 0,
    StaticCall = 1,
    DelegateCall = 2,
};

struct StaticSubCallEffect
{
    StaticSubCallKind kind{StaticSubCallKind::Call};
    bool forwards_parent_calldata{false};
    bool has_known_selector{false};
    bool has_known_input_size{false};
    bool repeated_in_loop{false};
    uint8_t pad{0};
    uint16_t forward_src_offset{0};
    uint16_t forward_len_expr{STATIC_EXPR_INVALID};
    uint16_t guard_expr{STATIC_EXPR_INVALID};
    uint16_t target_expr{STATIC_EXPR_INVALID};
    uint16_t value_expr{STATIC_EXPR_INVALID};
    uint16_t arg_words_start{0};
    uint16_t arg_words_count{0};
    uint32_t sub_selector{0};
    uint32_t known_input_size{0};

    bool operator==(StaticSubCallEffect const &) const = default;
};
static_assert(sizeof(StaticSubCallEffect) == 28);

struct StaticCalldataSpec
{
    uint32_t exact_cd_size{0};
    uint16_t head_off{0};
    uint16_t rel_off{0};
    uint16_t elem_len{0};
    uint16_t pad{0};
    uint32_t summary_idx{0};
};
static_assert(sizeof(StaticCalldataSpec) == 16);

struct StaticSelectorSummary
{
    bool is_infinite{true};
    bool reads_all_self_storage{false};
    bool writes_all_self_storage{false};
    int8_t self_multicall_arg_idx{-1};
    uint16_t spec_count{0};
    uint32_t spec_start{0};
    std::vector<StaticExprNode> exprs{};
    std::vector<StaticKeccakSlice> keccak_slices{};
    std::vector<StaticAcctEffect> acct_effects{};
    std::vector<StaticSlotEffect> slot_effects{};
    std::vector<StaticSubCallEffect> subcalls{};
    std::vector<uint16_t> subcall_arg_words{};

    bool operator==(StaticSelectorSummary const &) const = default;
};

struct StaticSelectorMapEntry
{
    uint32_t selector{0};
    uint32_t summary_idx{0};
};

struct StaticContractSummary
{
    bytes32_t code_hash{};
    uint32_t code_size{0};
    bool can_be_destroyed{false};
    bool is_trivial_empty{false};
    bool is_self_contained{false};
    bool contract_has_sload{false};
    bool contract_has_sstore{false};
    bool contract_has_selfbalance{false};
    uint32_t empty_calldata_idx{0};
    uint32_t unmatched_selector_idx{0};
    std::vector<StaticSelectorMapEntry> selectors{};
    std::vector<StaticSelectorSummary> summaries{};
    std::vector<StaticCalldataSpec> calldata_specs{};

    [[nodiscard]] uint32_t
    lookup_calldata_idx(std::span<uint8_t const> calldata) const noexcept;

    [[nodiscard]] uint32_t
    lookup_selector_idx(uint32_t selector) const noexcept;

    [[nodiscard]] StaticSelectorSummary const &
    lookup_calldata(std::span<uint8_t const> calldata) const noexcept;

    [[nodiscard]] StaticSelectorSummary const &
    lookup_selector(uint32_t selector) const noexcept;
};

[[nodiscard]] StaticContractSummary analyze_contract_bytecode(
    bytes32_t const &code_hash, std::span<uint8_t const> bytecode,
    StaticAnalysisMode mode = StaticAnalysisMode::Phase1Routers);

struct Bytes32Hash
{
    using is_avalanching = void;
    [[nodiscard]] uint64_t operator()(bytes32_t const &h) const noexcept
    {
        uint64_t w = 0;
        std::memcpy(&w, h.bytes, sizeof(w));
        return fp_mix64(w);
    }
};

class StaticSummaryStore final
{
    StaticAnalysisMode mode_{StaticAnalysisMode::Phase1Routers};
    uint64_t store_id_{0};
    ankerl::unordered_dense::map<bytes32_t, uint32_t, Bytes32Hash>
        preloaded_index_{};
    std::vector<StaticContractSummary> preloaded_summaries_{};

    uint8_t const *mmap_base_{nullptr};
    size_t mmap_size_{0};
    ankerl::unordered_dense::map<bytes32_t, size_t, Bytes32Hash>
        mmap_offsets_{};

    mutable std::shared_mutex dynamic_mutex_{};
    mutable ankerl::unordered_dense::map<
        bytes32_t, std::shared_ptr<StaticContractSummary const>, Bytes32Hash>
        dynamic_cache_{};

    mutable std::shared_mutex pe_ir_mutex_{};
    mutable ankerl::unordered_dense::map<
        bytes32_t, std::shared_ptr<PeCodeArtifact const>, Bytes32Hash>
        pe_ir_cache_{};

    mutable std::mutex async_mutex_{};
    mutable std::condition_variable async_cv_{};
    mutable std::vector<std::pair<bytes32_t, std::vector<uint8_t>>>
        async_queue_{};
    mutable ankerl::unordered_dense::map<bytes32_t, uint8_t, Bytes32Hash>
        async_seen_{};
    mutable ankerl::unordered_dense::set<bytes32_t, Bytes32Hash>
        async_queued_{};
    mutable bool async_stop_{false};
    std::vector<std::thread> async_workers_{};

    void start_async_workers(unsigned num_workers = 1);
    void stop_async_workers() noexcept;

public:
    explicit StaticSummaryStore(
        StaticAnalysisMode mode = StaticAnalysisMode::Phase1Routers) noexcept;
    explicit StaticSummaryStore(std::filesystem::path const &path);
    ~StaticSummaryStore();

    StaticSummaryStore(StaticSummaryStore const &) = delete;
    StaticSummaryStore &operator=(StaticSummaryStore const &) = delete;

    [[nodiscard]] StaticAnalysisMode mode() const noexcept
    {
        return mode_;
    }

    void set_mode(StaticAnalysisMode const mode) noexcept
    {
        mode_ = mode;
    }

    [[nodiscard]] bool abstract_pe_enabled() const noexcept
    {
        return mode_ == StaticAnalysisMode::V7;
    }

    [[nodiscard]] uint64_t store_id() const noexcept
    {
        return store_id_;
    }

    [[nodiscard]] std::shared_ptr<PeCodeArtifact const>
    find_pe_artifact(bytes32_t const &code_hash) const;

    [[nodiscard]] std::shared_ptr<PeCodeArtifact const>
    find_or_build_pe_artifact(
        bytes32_t const &code_hash, std::span<uint8_t const> bytecode) const;

    [[nodiscard]] bool has_async_workers() const noexcept
    {
        return !async_workers_.empty();
    }

    void enqueue_async_analyze(
        bytes32_t const &code_hash, std::span<uint8_t const> bytecode) const;

    void insert_preloaded(StaticContractSummary &&summary);
    void save_to_file(std::filesystem::path const &path) const;
    void load_from_file(std::filesystem::path const &path);

    [[nodiscard]] size_t size() const noexcept
    {
        return preloaded_summaries_.size() + mmap_offsets_.size();
    }

    [[nodiscard]] StaticContractSummary const *
    find(bytes32_t const &code_hash) const noexcept;

    [[nodiscard]] StaticContractSummary const *find_or_analyze(
        bytes32_t const &code_hash,
        std::span<uint8_t const> bytecode) const;
};

// Parallel offline builder: reads optional snapshot `code` file and/or
// traverses `CODE_NIBBLE` in `triedb`, analyzes all unique bytecodes across
// `num_threads`, and writes a binary StaticSummaryStore file.
size_t build_static_summary_file(
    std::filesystem::path const &out_path,
    std::filesystem::path const &snapshot_code_path, TrieDb *triedb,
    unsigned num_threads,
    StaticAnalysisMode mode = StaticAnalysisMode::Phase1Routers);

struct StaticFootprintStats
{
    std::atomic<uint64_t> total_txs{0};
    std::atomic<uint64_t> predicted_txs{0};
    std::atomic<uint64_t> eoa_txs{0};
    std::atomic<uint64_t> template_txs{0};
    std::atomic<uint64_t> router_spec_txs{0};
    std::atomic<uint64_t> pe_txs{0};
    std::atomic<uint64_t> wildcard_txs{0};
    std::atomic<uint64_t> cache_miss_inf_txs{0};
    std::atomic<uint64_t> analysis_inf_txs{0};
    std::atomic<uint64_t> analyze_ns{0};
    std::atomic<uint64_t> verified_blocks{0};
    std::atomic<uint64_t> verified_txs{0};
    std::atomic<uint64_t> soundness_violations{0};

    void reset() noexcept
    {
        total_txs.store(0, std::memory_order_relaxed);
        predicted_txs.store(0, std::memory_order_relaxed);
        eoa_txs.store(0, std::memory_order_relaxed);
        template_txs.store(0, std::memory_order_relaxed);
        router_spec_txs.store(0, std::memory_order_relaxed);
        pe_txs.store(0, std::memory_order_relaxed);
        wildcard_txs.store(0, std::memory_order_relaxed);
        cache_miss_inf_txs.store(0, std::memory_order_relaxed);
        analysis_inf_txs.store(0, std::memory_order_relaxed);
        analyze_ns.store(0, std::memory_order_relaxed);
        verified_blocks.store(0, std::memory_order_relaxed);
        verified_txs.store(0, std::memory_order_relaxed);
        soundness_violations.store(0, std::memory_order_relaxed);
    }

    [[nodiscard]] std::string format() const;
};

struct BlockStaticEnv
{
    uint256_t chain_id{1};
    bool is_monad_chain{false};
    bool eip_3651_active{true};
    bool eip_6780_active{false};
    bool eip_7702_active{false};
    bool eip_8246_active{false};
    bool eip_2935_active{false};
    bool (*is_pure_precompile)(Address const &){nullptr};
    Address fee_recipient{};
    std::span<Address const> extra_fee_recipients{};

    [[nodiscard]] bool is_fee_recipient(Address const &addr) const noexcept
    {
        if (addr == fee_recipient) {
            return true;
        }
        for (Address const &r : extra_fee_recipients) {
            if (addr == r) {
                return true;
            }
        }
        return false;
    }
};

struct Withdrawal;

struct SuperblockSubBlockInput
{
    BlockHeader const *header{nullptr};
    BlockStaticEnv env{};
    std::span<Transaction const> transactions{};
    std::span<Address const> senders{};
    std::span<std::vector<std::optional<Address>> const> authorities{};
    std::span<Withdrawal const> withdrawals{};
    bool epilogue_is_barrier{false};
};

void instantiate_block_static_footprints(
    StaticSummaryStore const &store, BlockState const &block_state,
    BlockHeader const &header, BlockStaticEnv const &env,
    std::span<Transaction const> transactions,
    std::span<Address const> senders,
    std::span<std::vector<std::optional<Address>> const> authorities,
    std::vector<TxFootprint> &out_footprints,
    StaticFootprintStats *stats = nullptr,
    std::vector<PrestateGuard> *out_guards = nullptr);

void instantiate_superblock_static_footprints(
    StaticSummaryStore const &store, BlockState const &block_state,
    std::span<SuperblockSubBlockInput const> subblocks,
    std::span<Address const> all_fee_recipients,
    std::vector<TxFootprint> &out_footprints,
    StaticFootprintStats *stats = nullptr,
    std::vector<PrestateGuard> *out_guards = nullptr);

// Verifies 100% soundness of static_fps against recorded ideal_views:
// Returns 0 if every non-infinite static footprint over-approximates its
// ground-truth ideal reads/writes/fee_recipient flags; otherwise logs details
// and returns the number of violating transactions.
uint64_t verify_static_footprints_against_ideal(
    uint64_t block_number, std::span<Transaction const> transactions,
    std::span<TxFootprint const> static_fps,
    std::span<TxFootprintView const> ideal_views,
    std::span<PrestateGuard const> guards = {});

MONAD_NAMESPACE_END
