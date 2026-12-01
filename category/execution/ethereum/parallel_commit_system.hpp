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
#include <category/execution/ethereum/types/incarnation.hpp>

#include <ankerl/unordered_dense.h>

#include <boost/fiber/condition_variable.hpp>
#include <boost/fiber/mutex.hpp>

#include <array>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <cstring>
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
class BlockState;
class State;
class StaticSummaryStore;
struct StaticFootprintStats;

inline constexpr uint64_t FP_KEY_TAG_SLOT = 0ULL << 62;
inline constexpr uint64_t FP_KEY_TAG_ACCT = 1ULL << 62;
inline constexpr uint64_t FP_KEY_TAG_ACCT_BAL_RELAXED = 2ULL << 62;
inline constexpr uint64_t FP_KEY_TAG_ACCT_BAL_EXACT = 3ULL << 62;
inline constexpr uint64_t FP_KEY_TAG_MASK = 3ULL << 62;
inline constexpr uint64_t FP_KEY_PAYLOAD_MASK = (1ULL << 62) - 1ULL;

[[nodiscard]] constexpr uint64_t fp_mix64(uint64_t z) noexcept
{
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

[[nodiscard]] inline uint64_t
fp_hash_bytes(uint64_t seed, uint8_t const *const data, size_t const len) noexcept
{
    uint64_t h = seed;
    size_t off = 0;
    while (off + 8 <= len) {
        uint64_t word = 0;
        std::memcpy(&word, data + off, 8);
        h = fp_mix64(h ^ word);
        off += 8;
    }
    if (off < len) {
        uint64_t tail = 0;
        std::memcpy(&tail, data + off, len - off);
        h = fp_mix64(h ^ tail);
    }
    return h;
}

// Account metadata key (existence / is_dead, nonce, code_hash, incarnation)
[[nodiscard]] inline uint64_t hash_account_key(Address const &addr) noexcept
{
    return FP_KEY_TAG_ACCT |
           (fp_hash_bytes(0x517cc1b727220a95ULL, addr.bytes, sizeof(addr.bytes)) &
            FP_KEY_PAYLOAD_MASK);
}

[[nodiscard]] inline uint64_t
hash_slot_key(Address const &addr, bytes32_t const &slot) noexcept
{
    uint64_t const h =
        fp_hash_bytes(0x9e3779b97f4a7c15ULL, addr.bytes, sizeof(addr.bytes));
    return FP_KEY_TAG_SLOT |
           (fp_hash_bytes(h, slot.bytes, sizeof(slot.bytes)) &
            FP_KEY_PAYLOAD_MASK);
}

// Relaxed vs exact Account::balance keys share the same 62-bit payload so they
// canonicalize to a single commit-DAG key while distinguishing hard RAW retry
// hazards under --exec-gate.
[[nodiscard]] inline uint64_t
hash_acct_bal_relaxed_key(Address const &addr) noexcept
{
    return FP_KEY_TAG_ACCT_BAL_RELAXED |
           (fp_hash_bytes(0x2545f4914f6cdd1dULL, addr.bytes, sizeof(addr.bytes)) &
            FP_KEY_PAYLOAD_MASK);
}

[[nodiscard]] inline uint64_t
hash_acct_bal_exact_key(Address const &addr) noexcept
{
    return FP_KEY_TAG_ACCT_BAL_EXACT |
           (fp_hash_bytes(0x2545f4914f6cdd1dULL, addr.bytes, sizeof(addr.bytes)) &
            FP_KEY_PAYLOAD_MASK);
}

// Per-contract wildcard storage conflict gadget:
// - ReadSlot(addr, s):     reads {SLOT(addr, s), wildcard_write(addr)}
// - WriteSlot(addr, s):    writes {SLOT(addr, s)},
//                          reads {wildcard_write(addr), wildcard_read(addr)}
// - ReadAllStorage(addr):  writes {wildcard_read(addr)},
//                          reads {wildcard_write(addr)}
// - WriteAllStorage(addr): writes {wildcard_write(addr), wildcard_read(addr)}
[[nodiscard]] inline uint64_t
hash_storage_wildcard_write_key(Address const &addr) noexcept
{
    return FP_KEY_TAG_ACCT |
           (fp_hash_bytes(0x94d049bb133111ebULL, addr.bytes, sizeof(addr.bytes)) &
            FP_KEY_PAYLOAD_MASK);
}

[[nodiscard]] inline uint64_t
hash_storage_wildcard_read_key(Address const &addr) noexcept
{
    return FP_KEY_TAG_ACCT |
           (fp_hash_bytes(0xbf58476d1ce4e5b9ULL, addr.bytes, sizeof(addr.bytes)) &
            FP_KEY_PAYLOAD_MASK);
}

[[nodiscard]] constexpr uint64_t canonical_commit_key(uint64_t const key) noexcept
{
    return (key & (1ULL << 63)) ? (key & ~(1ULL << 62)) : key;
}

[[nodiscard]] constexpr bool is_hard_retry_key(uint64_t const key) noexcept
{
    return (key & FP_KEY_TAG_MASK) != FP_KEY_TAG_ACCT_BAL_RELAXED;
}

[[nodiscard]] constexpr bool is_account_conflict_key(uint64_t const key) noexcept
{
    return (key & FP_KEY_TAG_MASK) == FP_KEY_TAG_ACCT;
}

struct TxFootprint
{
    bool infinite{true};
    bool touches_fee_recipient{false};
    bool has_wildcard_storage{false};
    // 64-bit conflict keys only read at commit (R_i \ W_i)
    std::vector<uint64_t> reads{};
    // 64-bit conflict keys mutated at commit (W_i), implicitly also read
    std::vector<uint64_t> writes{};
};

struct TxFootprintView
{
    bool infinite{true};
    bool touches_fee_recipient{false};
    std::span<uint64_t const> reads{};
    std::span<uint64_t const> writes{};
};

enum class PrestateGuardKind : uint8_t
{
    AccountDead = 0,
    AccountSameCodeAndIncarnation = 1,
    SlotUnchanged = 2,
};

struct PrestateGuard
{
    Address addr{};
    PrestateGuardKind kind{PrestateGuardKind::AccountDead};
    uint32_t max_tx_idx{0};
    Incarnation expected_incarnation{0, 0};
    bytes32_t expected_hash_or_val{};
    bytes32_t slot{};
    std::vector<uint32_t> dependent_txs{};
};

struct FeeSinkDeferralInfo
{
    bool can_defer{true};
    bool modified_before_fee{false};
};

[[nodiscard]] FeeSinkDeferralInfo evaluate_fee_sink_before_reward(
    State const &state, Address const &fee_sink,
    bool had_fee_sink_before_fee,
    bool fee_sink_initially_dead = false) noexcept;

TxFootprint extract_tx_footprint(
    State const &state, Address const &sender, Address const &fee_recipient,
    FeeSinkDeferralInfo fee_info, bool had_fee_recipient_before_fee,
    bool merged);

class ParallelCommitSystem final
{
    static constexpr uint32_t WAIT_BIT = 0x8000'0000u;
    static constexpr uint32_t COUNT_MASK = ~WAIT_BIT;

    struct FiberWaitSlot
    {
        boost::fibers::mutex mtx{};
        boost::fibers::condition_variable cv{};
    };

    enum class DynTxState : uint8_t
    {
        StaticFinite = 0,
        UnresolvedInf = 1,
        SpecReady = 2,
        CheckingMerge = 3,
        MustRetryFrontier = 4,
        CommittingStatic = 5,
        CommittingPromoted = 6,
        Committed = 7,
    };

    struct CompactFootprint
    {
        std::array<uint64_t, 4> r_bloom{};
        std::array<uint64_t, 4> w_bloom{};
        std::vector<uint64_t> reads_sorted{};
        std::vector<uint64_t> writes_sorted{};
    };

    uint32_t txn_count_{0};
    bool enable_exec_gate_{false};
    bool dynamic_mode_{false};
    bool fee_recipient_immortal_eoa_{true};
    uint32_t immediately_unblocked_{0};
    uint32_t exec_immediately_unblocked_{0};
    std::atomic<uint32_t> fee_sync_txs_{0};
    std::atomic<uint32_t> promoted_inf_txs_{0};
    uint64_t total_edges_{0};
    uint64_t total_exec_edges_{0};

    std::unique_ptr<std::atomic<uint32_t>[]> pending_deps_{};
    std::unique_ptr<FiberWaitSlot[]> commit_waiters_{};
    std::unique_ptr<uint32_t[]> dependents_offset_{};
    std::unique_ptr<uint32_t[]> dependents_data_{};

    std::unique_ptr<std::atomic<uint32_t>[]> pending_exec_deps_{};
    std::unique_ptr<FiberWaitSlot[]> exec_waiters_{};
    std::unique_ptr<uint32_t[]> exec_dependents_offset_{};
    std::unique_ptr<uint32_t[]> exec_dependents_data_{};
    std::unique_ptr<uint64_t[]> submit_priorities_{};

    std::unique_ptr<uint8_t[]> must_sync_fee_recipient_{};
    std::unique_ptr<uint8_t[]> is_infinite_tx_{};
    std::vector<PrestateGuard> prestate_guards_{};
    std::atomic<bool> serial_fallback_{false};
    std::atomic<uint32_t> serial_cursor_{UINT32_MAX};
    FiberWaitSlot serial_waiter_{};
    std::atomic<uint32_t> dag_ready_state_{0u};
    FiberWaitSlot dag_ready_waiter_{};
    std::span<TxFootprintView const> live_verify_views_{};
    StaticFootprintStats *live_verify_stats_{nullptr};

    // Dynamic speculative promotion & per-tx PrestateGuard demotion state:
    struct BarrierWaitNode
    {
        uint32_t tx{0};
        bool woken{false};
        boost::fibers::condition_variable cv{};
    };

    mutable boost::fibers::mutex dyn_mtx_{};
    std::unique_ptr<boost::fibers::condition_variable[]> dyn_cvs_{};
    std::unique_ptr<DynTxState[]> dyn_state_{};
    std::unique_ptr<uint8_t[]> dyn_waiting_{};
    std::unique_ptr<uint8_t[]> dyn_promoted_{};
    std::unique_ptr<uint8_t[]> dyn_demoted_{};
    std::vector<uint8_t> guard_tripped_{};
    ankerl::unordered_dense::map<Address, std::vector<uint32_t>>
        guard_by_addr_{};
    std::vector<CompactFootprint> dyn_fps_{};
    std::atomic<uint32_t> dyn_committed_prefix_{0};

    // Static-DAG per-tx PrestateGuard demotion (lock-free fast path when
    // next_demoted_barrier_ == UINT32_MAX):
    std::atomic<bool> has_any_demoted_{false};
    std::atomic<uint32_t> next_demoted_barrier_{UINT32_MAX};
    std::atomic<uint32_t> demoted_txs_{0};
    mutable boost::fibers::mutex demote_mtx_{};
    uint32_t static_committed_prefix_{0};
    std::vector<uint8_t> static_committed_{};
    std::vector<uint32_t> demoted_barriers_{};
    std::vector<BarrierWaitNode *> barrier_waiters_{};

    [[nodiscard]] bool can_lock_or_commit_locked(uint32_t i) const noexcept;
    void wake_eligible_locked() noexcept;
    void demote_guard_locked(uint32_t guard_idx, uint32_t committed_tx) noexcept;
    void wait_for_demoted_barrier(uint32_t i) noexcept;

    void init_from_views(
        std::span<TxFootprintView const> footprints,
        Address const &fee_recipient, bool strict_account_exec_gate,
        bool fee_recipient_initially_dead, bool fee_recipient_immortal_eoa,
        bool enable_dynamic_promotion,
        std::span<Address const> extra_fee_recipients = {});

public:
    struct DeferDagInitTag
    {
    };

    ParallelCommitSystem(
        uint32_t txn_count, DeferDagInitTag,
        bool fee_recipient_immortal_eoa = true);

    ParallelCommitSystem(
        uint32_t txn_count, std::span<TxFootprintView const> footprints,
        Address const &fee_recipient = Address{},
        bool enable_exec_gate = false,
        bool strict_account_exec_gate = false,
        bool fee_recipient_initially_dead = false,
        bool fee_recipient_immortal_eoa = true,
        std::span<PrestateGuard const> prestate_guards = {},
        bool enable_dynamic_promotion = false,
        std::span<Address const> extra_fee_recipients = {});

    ParallelCommitSystem(
        uint32_t txn_count, std::span<TxFootprint const> footprints,
        Address const &fee_recipient = Address{},
        bool enable_exec_gate = false,
        bool strict_account_exec_gate = false,
        bool fee_recipient_initially_dead = false,
        bool fee_recipient_immortal_eoa = true,
        std::span<PrestateGuard const> prestate_guards = {},
        bool enable_dynamic_promotion = false,
        std::span<Address const> extra_fee_recipients = {});

    ParallelCommitSystem(ParallelCommitSystem const &) = delete;
    ParallelCommitSystem &operator=(ParallelCommitSystem const &) = delete;

    [[nodiscard]] bool is_dag_ready() const noexcept
    {
        return (dag_ready_state_.load(std::memory_order_acquire) & COUNT_MASK) ==
               0u;
    }

    void wait_for_dag_ready() noexcept;

    void finish_deferred_init(
        std::span<TxFootprintView const> footprints,
        Address const &fee_recipient,
        bool fee_recipient_initially_dead,
        bool fee_recipient_immortal_eoa,
        std::span<PrestateGuard const> prestate_guards,
        bool enable_dynamic_promotion,
        std::span<TxFootprintView const> live_verify_views = {},
        StaticFootprintStats *live_verify_stats = nullptr,
        std::span<Address const> extra_fee_recipients = {});

    void abort_deferred_init() noexcept;

    [[nodiscard]] bool dynamic_mode() const noexcept
    {
        return dynamic_mode_;
    }

    [[nodiscard]] bool was_promoted(uint32_t const i) const noexcept
    {
        return dyn_promoted_ != nullptr &&
               std::atomic_ref<uint8_t const>(dyn_promoted_[i])
                       .load(std::memory_order_acquire) != 0u;
    }

    [[nodiscard]] bool was_demoted(uint32_t const i) const noexcept
    {
        return dyn_demoted_ != nullptr &&
               std::atomic_ref<uint8_t const>(dyn_demoted_[i])
                       .load(std::memory_order_acquire) != 0u;
    }

    void demote_violated_guards_dynamic(
        uint32_t committed_tx, BlockState const &block_state) noexcept;

    void check_and_demote_guards_after_merge(
        uint32_t committed_tx, State const &state,
        BlockState const &block_state) noexcept;

    [[nodiscard]] bool resolve_and_wait_infinite(
        uint32_t i, BlockState const &block_state, State &state,
        Address const &sender, Address const &fee_sink, bool exec_succeeded);

    [[nodiscard]] bool is_ready(uint32_t const i) const noexcept
    {
        if (dynamic_mode_) {
            return dyn_committed_prefix_.load(std::memory_order_acquire) == i;
        }
        if (MONAD_UNLIKELY(
                next_demoted_barrier_.load(std::memory_order_acquire) <= i)) {
            return false;
        }
        if (serial_fallback_.load(std::memory_order_acquire)) {
            uint32_t const cur = serial_cursor_.load(std::memory_order_acquire);
            if (cur != i) {
                return cur > i;
            }
        }
        return (pending_deps_[i].load(std::memory_order_acquire) & COUNT_MASK) ==
               0u;
    }

    void wait_for_commit_ready(uint32_t i) noexcept;

    [[nodiscard]] bool is_infinite_tx(uint32_t const i) const noexcept
    {
        return is_infinite_tx_[i] != 0;
    }

    [[nodiscard]] bool serial_fallback_active() const noexcept
    {
        return serial_fallback_.load(std::memory_order_acquire);
    }

    [[nodiscard]] std::span<PrestateGuard const>
    prestate_guards() const noexcept
    {
        return prestate_guards_;
    }

    void activate_serial_fallback(uint32_t next_tx) noexcept;

    void enable_live_verification(
        std::span<TxFootprintView const> views,
        StaticFootprintStats *stats) noexcept
    {
        live_verify_views_ = views;
        live_verify_stats_ = stats;
    }

    [[nodiscard]] bool live_verify_enabled() const noexcept
    {
        return !live_verify_views_.empty() && live_verify_stats_ != nullptr;
    }

    void verify_committed_tx_state(
        uint64_t block_number, uint32_t tx_index, Transaction const &tx,
        State const &state, Address const &fee_recipient,
        FeeSinkDeferralInfo fee_info, bool had_fee_recipient_before_fee,
        bool merged) const;

    [[nodiscard]] bool exec_gate_enabled() const noexcept
    {
        return enable_exec_gate_;
    }

    [[nodiscard]] bool is_exec_ready(uint32_t const i) const noexcept
    {
        return !enable_exec_gate_ ||
               (pending_exec_deps_[i].load(std::memory_order_acquire) &
                COUNT_MASK) == 0u;
    }

    void wait_for_exec_ready(uint32_t i) noexcept;

    [[nodiscard]] uint64_t submit_priority(uint32_t const i) const noexcept
    {
        return submit_priorities_ ? submit_priorities_[i]
                                  : static_cast<uint64_t>(i);
    }

    [[nodiscard]] bool must_sync_fee_recipient(uint32_t const i) const noexcept
    {
        return std::atomic_ref<uint8_t const>(must_sync_fee_recipient_[i])
                       .load(std::memory_order_acquire) != 0u ||
               serial_fallback_.load(std::memory_order_acquire);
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

    [[nodiscard]] uint32_t exec_immediately_unblocked() const noexcept
    {
        return exec_immediately_unblocked_;
    }

    [[nodiscard]] uint32_t fee_sync_txs() const noexcept
    {
        return fee_sync_txs_.load(std::memory_order_relaxed);
    }

    [[nodiscard]] uint32_t promoted_inf_txs() const noexcept
    {
        return promoted_inf_txs_.load(std::memory_order_relaxed);
    }

    [[nodiscard]] uint32_t demoted_txs() const noexcept
    {
        return demoted_txs_.load(std::memory_order_relaxed);
    }

    [[nodiscard]] uint64_t total_edges() const noexcept
    {
        return total_edges_;
    }

    [[nodiscard]] uint64_t total_exec_edges() const noexcept
    {
        return total_exec_edges_;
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

    // Zero-copy view directly into mmap'd footprint file
    bool load_block_views(
        uint64_t block_number, uint32_t expected_txn_count,
        std::vector<TxFootprintView> &out) const;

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
    bool exec_gate{false};
    IdealFootprintReader const *footprint_reader{nullptr};
    IdealFootprintWriter *footprint_writer{nullptr};
    CustomFootprintProvider custom_provider{};
    StaticSummaryStore const *static_summaries{nullptr};
    IdealFootprintReader const *verify_ideal_reader{nullptr};
    StaticFootprintStats *static_stats{nullptr};
    bool verify_live_state{false};
    bool dynamic_promotion{false};

    std::atomic<uint64_t> blocks_executed{0};
    std::atomic<uint64_t> txs_executed{0};
    std::atomic<uint64_t> txs_immediately_unblocked{0};
    std::atomic<uint64_t> txs_exec_immediately_unblocked{0};
    std::atomic<uint64_t> total_dag_edges{0};
    std::atomic<uint64_t> total_exec_dag_edges{0};
    std::atomic<uint64_t> fee_sync_txs{0};
    std::atomic<uint64_t> promoted_inf_txs{0};
    std::atomic<uint64_t> demoted_txs{0};
    std::atomic<uint64_t> dag_build_ns{0};
    std::atomic<uint64_t> serial_fallback_blocks{0};

    void reset_stats() noexcept
    {
        blocks_executed.store(0, std::memory_order_relaxed);
        txs_executed.store(0, std::memory_order_relaxed);
        txs_immediately_unblocked.store(0, std::memory_order_relaxed);
        txs_exec_immediately_unblocked.store(0, std::memory_order_relaxed);
        total_dag_edges.store(0, std::memory_order_relaxed);
        total_exec_dag_edges.store(0, std::memory_order_relaxed);
        fee_sync_txs.store(0, std::memory_order_relaxed);
        promoted_inf_txs.store(0, std::memory_order_relaxed);
        demoted_txs.store(0, std::memory_order_relaxed);
        dag_build_ns.store(0, std::memory_order_relaxed);
        serial_fallback_blocks.store(0, std::memory_order_relaxed);
    }

    [[nodiscard]] std::string format_stats() const;
};

ParallelCommitRuntimeConfig &parallel_commit_runtime_config() noexcept;

class ScopedParallelCommitConfig final
{
    bool prev_enabled_;
    bool prev_exec_gate_;
    IdealFootprintReader const *prev_reader_;
    IdealFootprintWriter *prev_writer_;
    CustomFootprintProvider prev_provider_;
    StaticSummaryStore const *prev_static_summaries_;
    IdealFootprintReader const *prev_verify_ideal_reader_;
    StaticFootprintStats *prev_static_stats_;
    bool prev_verify_live_state_;
    bool prev_dynamic_promotion_;

public:
    ScopedParallelCommitConfig(
        bool enabled, IdealFootprintReader const *reader = nullptr,
        IdealFootprintWriter *writer = nullptr,
        CustomFootprintProvider provider = {}, bool exec_gate = false,
        StaticSummaryStore const *static_summaries = nullptr,
        IdealFootprintReader const *verify_ideal_reader = nullptr,
        StaticFootprintStats *static_stats = nullptr,
        bool verify_live_state = false,
        bool dynamic_promotion = false);
    ~ScopedParallelCommitConfig();

    ScopedParallelCommitConfig(ScopedParallelCommitConfig const &) = delete;
    ScopedParallelCommitConfig &
    operator=(ScopedParallelCommitConfig const &) = delete;
};

MONAD_NAMESPACE_END
