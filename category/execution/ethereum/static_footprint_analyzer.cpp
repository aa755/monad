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

#include <category/execution/ethereum/static_footprint_analyzer.hpp>

#include <category/core/address.hpp>
#include <category/core/assert.h>
#include <category/core/byte_string.hpp>
#include <category/core/bytes.hpp>
#include <category/core/config.hpp>
#include <category/core/int.hpp>
#include <category/core/keccak.hpp>
#include <category/core/likely.h>
#include <category/core/log.hpp>
#include <category/core/monad_exception.hpp>
#include <category/core/runtime/uint256.hpp>
#include <category/core/runtime/unaligned.hpp>
#include <category/execution/ethereum/block_hash_history.hpp>
#include <category/execution/ethereum/core/account.hpp>
#include <category/execution/ethereum/core/block.hpp>
#include <category/execution/ethereum/core/fmt/address_fmt.hpp>
#include <category/execution/ethereum/core/transaction.hpp>
#include <category/execution/ethereum/core/withdrawal.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/monad/staking/util/constants.hpp>
#include <category/execution/monad/system_sender.hpp>
#include <category/vm/compiler/ir/basic_blocks.hpp>
#include <category/vm/compiler/ir/instruction.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/interpreter/intercode.hpp>
#include <category/vm/runtime/types.hpp>

#include <quill/std/FilesystemPath.h>

#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <format>
#include <fstream>
#include <mutex>
#include <queue>
#include <stdexcept>
#include <sys/mman.h>
#include <sys/stat.h>
#include <system_error>
#include <thread>
#include <unistd.h>
#include <utility>
#include <variant>
#include <vector>

MONAD_NAMESPACE_BEGIN

namespace
{
    using vm::compiler::Instruction;
    using vm::compiler::OpCode;
    using vm::compiler::basic_blocks::BasicBlocksIR;
    using vm::compiler::basic_blocks::Terminator;

    using BoundInt = unsigned __int128;
    constexpr BoundInt BOUND_INF = ~BoundInt{0};
    constexpr BoundInt BOUND_SAFE_MAX = (BoundInt{1} << 96) - 1u;
    constexpr BoundInt WIDENED_FMP_HI = BoundInt{1} << 84;

    constexpr char SUMMARY_FILE_MAGIC[8] = {
        'M', 'S', 'U', 'M', '_', 'V', '0', '8'};

    struct SummaryIndexEntry
    {
        bytes32_t code_hash{};
        uint64_t offset{0};
    };
    static_assert(sizeof(SummaryIndexEntry) == 40);

    [[nodiscard]] uint64_t next_summary_store_id() noexcept
    {
        static std::atomic<uint64_t> next_id{1};
        return next_id.fetch_add(1u, std::memory_order_relaxed);
    }

    constexpr size_t STAGE1_BASE_MEM_BYTES = 512;
    constexpr size_t STAGE1_ROUTER_MEM_BYTES = 1536;
    constexpr size_t STAGE1_ROUTER_SPEC_MEM_BYTES = 3072;
    constexpr size_t SYM_REL_MEM_BYTES = 1536;
    constexpr size_t MAX_SELECTORS_PER_CONTRACT = 192;
    constexpr size_t MAX_STAGE1_BASE_STATES = 384;
    constexpr size_t MAX_STAGE1_ROUTER_STATES = 1024;
    constexpr size_t MAX_STAGE1_BASE_STEPS = 800;
    constexpr size_t MAX_STAGE1_ROUTER_STEPS = 2200;
    constexpr size_t MAX_STAGE1_EXPRS = 4096;
    constexpr uint32_t MAX_SUBCALL_DEPTH = 10;
    constexpr uint32_t MAX_SUBCALLS_PER_TX = 64;
    constexpr size_t MAX_KECCAK_LEN = 192;

    [[nodiscard]] constexpr Address u256_to_address(uint256_t const &v) noexcept
    {
        return vm::runtime::address_from_uint256(v);
    }

    [[nodiscard]] constexpr uint256_t
    address_to_u256(Address const &addr) noexcept
    {
        return vm::runtime::uint256_from_address(addr);
    }

    [[nodiscard]] uint256_t eval_binary_u256(
        StaticExprOp const op, uint256_t const &a, uint256_t const &b) noexcept
    {
        switch (op) {
        case StaticExprOp::Add:
            return a + b;
        case StaticExprOp::Sub:
            return a - b;
        case StaticExprOp::Mul:
            return a * b;
        case StaticExprOp::Div:
            return b == 0 ? uint256_t{0} : (a / b);
        case StaticExprOp::SDiv:
            return b == 0 ? uint256_t{0} : sdivrem(a, b).quot;
        case StaticExprOp::Mod:
            return b == 0 ? uint256_t{0} : (a % b);
        case StaticExprOp::SMod:
            return b == 0 ? uint256_t{0} : sdivrem(a, b).rem;
        case StaticExprOp::Exp:
            return exp(a, b);
        case StaticExprOp::SignExtend:
            return signextend(a, b);
        case StaticExprOp::Lt:
            return uint256_t{a < b ? 1u : 0u};
        case StaticExprOp::Gt:
            return uint256_t{a > b ? 1u : 0u};
        case StaticExprOp::SLt:
            return uint256_t{slt(a, b) ? 1u : 0u};
        case StaticExprOp::SGt:
            return uint256_t{slt(b, a) ? 1u : 0u};
        case StaticExprOp::Eq:
            return uint256_t{a == b ? 1u : 0u};
        case StaticExprOp::And:
            return a & b;
        case StaticExprOp::Or:
            return a | b;
        case StaticExprOp::XOr:
            return a ^ b;
        case StaticExprOp::Byte:
            return byte(a, b);
        case StaticExprOp::Shl:
            return b << a;
        case StaticExprOp::Shr:
            return b >> a;
        case StaticExprOp::Sar:
            return sar(a, b);
        default:
            MONAD_ABORT("unexpected binary StaticExprOp");
        }
    }

    [[nodiscard]] uint256_t eval_unary_u256(
        StaticExprOp const op, uint256_t const &a) noexcept
    {
        switch (op) {
        case StaticExprOp::IsZero:
            return uint256_t{a == 0 ? 1u : 0u};
        case StaticExprOp::Not:
            return ~a;
        case StaticExprOp::Clz:
            return countl_zero(a);
        default:
            MONAD_ABORT("unexpected unary StaticExprOp");
        }
    }

    [[nodiscard]] uint256_t load_calldata_word(
        std::span<uint8_t const> const data, uint64_t const offset) noexcept
    {
        if (offset >= data.size()) {
            return uint256_t{0};
        }
        uint8_t buf[32]{};
        size_t const avail = std::min<size_t>(32u, data.size() - offset);
        std::memcpy(buf, data.data() + offset, avail);
        return load_be<uint256_t>(buf);
    }

    // =========================================================================
    // Stage 1: Offline Bytecode -> StaticContractSummary Analyzer
    // =========================================================================

    enum class AnalyzeModeKind : uint8_t
    {
        DiscoverSelectors = 0,
        EmptyCalldata = 1,
        KnownSelector = 2,
        UnmatchedSelector = 3,
    };

    struct SymByte
    {
        uint16_t expr{STATIC_EXPR_INVALID};
        uint8_t byte_idx{0};

        constexpr bool operator==(SymByte const &o) const noexcept
        {
            return expr == o.expr &&
                   (expr == STATIC_EXPR_INVALID || byte_idx == o.byte_idx);
        }
    };

    struct PathLit
    {
        uint16_t expr{STATIC_EXPR_INVALID};
        bool is_zero{false};

        constexpr bool operator==(PathLit const &) const noexcept = default;
    };

    struct CallDataSpecConfig
    {
        bool active{false};
        bool has_fixed_raw{false};
        uint32_t exact_cd_size{0};
        uint16_t head_off{0};
        uint16_t rel_off{0};
        uint16_t elem_len{0};
        std::span<uint8_t const> fixed_raw{};
    };

    [[nodiscard]] std::vector<uint32_t>
    compute_rpo_ranks(BasicBlocksIR const &ir, size_t const code_size)
    {
        size_t const n = ir.blocks().size();
        std::vector<uint32_t> ranks(n, 0u);
        if (n == 0) {
            return ranks;
        }
        std::vector<uint8_t> state(n, 0u); // 0=unvisited, 1=active, 2=done
        std::vector<uint32_t> post_order{};
        post_order.reserve(n);

        struct Frame
        {
            uint32_t bid;
            uint8_t step;
        };
        std::vector<Frame> stk{};
        stk.reserve(64);

        auto const static_jump_target = [&](uint32_t const bid) -> int64_t {
            auto const &blk = ir.blocks()[bid];
            if ((blk.terminator != Terminator::Jump &&
                 blk.terminator != Terminator::JumpI) ||
                blk.instrs.empty()) {
                return -1;
            }
            auto const &last = blk.instrs.back();
            if (last.opcode() != OpCode::Push) {
                return -1;
            }
            auto const &imm = last.immediate_value();
            if (imm > code_size) {
                return -1;
            }
            auto const jit = ir.jump_dests().find(
                static_cast<vm::compiler::byte_offset>(
                    static_cast<uint64_t>(imm)));
            if (jit == ir.jump_dests().end() || jit->second >= n) {
                return -1;
            }
            return static_cast<int64_t>(jit->second);
        };

        for (uint32_t root = 0; root < n; ++root) {
            if (state[root] != 0u) {
                continue;
            }
            stk.push_back(Frame{root, 0u});
            state[root] = 1u;
            while (!stk.empty()) {
                auto &f = stk.back();
                auto const &blk = ir.blocks()[f.bid];
                if (f.step == 0u) {
                    f.step = 1u;
                    if ((blk.terminator == Terminator::FallThrough ||
                         blk.terminator == Terminator::JumpI) &&
                        static_cast<size_t>(blk.fallthrough_dest) < n) {
                        uint32_t const nxt =
                            static_cast<uint32_t>(blk.fallthrough_dest);
                        if (state[nxt] == 0u) {
                            state[nxt] = 1u;
                            stk.push_back(Frame{nxt, 0u});
                            continue;
                        }
                    }
                }
                if (f.step == 1u) {
                    f.step = 2u;
                    int64_t const jt = static_jump_target(f.bid);
                    if (jt >= 0 && state[static_cast<size_t>(jt)] == 0u) {
                        auto const nxt = static_cast<uint32_t>(jt);
                        state[nxt] = 1u;
                        stk.push_back(Frame{nxt, 0u});
                        continue;
                    }
                }
                state[f.bid] = 2u;
                post_order.push_back(f.bid);
                stk.pop_back();
            }
        }

        uint32_t const total = static_cast<uint32_t>(post_order.size());
        for (uint32_t idx = 0; idx < total; ++idx) {
            ranks[post_order[total - 1u - idx]] = idx;
        }
        return ranks;
    }

    std::vector<uint8_t>
    compute_pure_revert_blocks(BasicBlocksIR const &ir, size_t const code_size)
    {
        size_t const n = ir.blocks().size();
        std::vector<uint8_t> pure_rev(n, 0u);
        if (n == 0) {
            return pure_rev;
        }

        std::vector<uint8_t> local_safe(n, 1u);
        std::vector<int32_t> jump_succ(n, -1);
        std::vector<int64_t> mini_stk{};
        mini_stk.reserve(48);

        for (size_t b = 0; b < n; ++b) {
            auto const &blk = ir.blocks()[b];
            mini_stk.assign(32, -1);
            for (Instruction const &ins : blk.instrs) {
                switch (ins.opcode()) {
                case OpCode::SLoad:
                case OpCode::SStore:
                case OpCode::TLoad:
                case OpCode::TStore:
                case OpCode::Balance:
                case OpCode::SelfBalance:
                case OpCode::ExtCodeSize:
                case OpCode::ExtCodeCopy:
                case OpCode::ExtCodeHash:
                case OpCode::BlockHash:
                case OpCode::Call:
                case OpCode::CallCode:
                case OpCode::DelegateCall:
                case OpCode::StaticCall:
                case OpCode::Create:
                case OpCode::Create2:
                case OpCode::CallDataLoad:
                    local_safe[b] = 0u;
                    break;
                case OpCode::Push: {
                    auto const &imm = ins.immediate_value();
                    mini_stk.push_back(
                        (imm <= code_size) ? static_cast<int64_t>(imm) : -1);
                    break;
                }
                case OpCode::Pop:
                    if (!mini_stk.empty()) {
                        mini_stk.pop_back();
                    }
                    break;
                case OpCode::Dup:
                case OpCode::DupN: {
                    uint8_t const idx = ins.index();
                    mini_stk.push_back(
                        (mini_stk.size() >= idx)
                            ? mini_stk[mini_stk.size() - idx]
                            : -1);
                    break;
                }
                case OpCode::Swap:
                case OpCode::SwapN: {
                    uint8_t const idx = ins.index();
                    if (mini_stk.size() > idx) {
                        std::swap(
                            mini_stk.back(),
                            mini_stk[mini_stk.size() - 1u - idx]);
                    }
                    break;
                }
                case OpCode::Exchange: {
                    auto const [ni, mi] = ins.exchange_indices();
                    if (mini_stk.size() > std::max(ni, mi)) {
                        std::swap(
                            mini_stk[mini_stk.size() - 1u - ni],
                            mini_stk[mini_stk.size() - 1u - mi]);
                    }
                    break;
                }
                case OpCode::MStore:
                case OpCode::MStore8:
                case OpCode::MCopy:
                case OpCode::CallDataCopy:
                case OpCode::CodeCopy:
                case OpCode::ReturnDataCopy:
                case OpCode::Log: {
                    for (uint8_t k = 0;
                         k < ins.stack_args() && !mini_stk.empty();
                         ++k) {
                        mini_stk.pop_back();
                    }
                    break;
                }
                default: {
                    for (uint8_t k = 0;
                         k < ins.stack_args() && !mini_stk.empty();
                         ++k) {
                        mini_stk.pop_back();
                    }
                    mini_stk.push_back(-1);
                    break;
                }
                }
                if (!local_safe[b]) {
                    break;
                }
            }
            if (!local_safe[b]) {
                continue;
            }
            if ((blk.terminator == Terminator::Jump ||
                 blk.terminator == Terminator::JumpI) &&
                !mini_stk.empty() && mini_stk.back() >= 0) {
                auto const jit = ir.jump_dests().find(
                    static_cast<vm::compiler::byte_offset>(
                        static_cast<uint64_t>(mini_stk.back())));
                if (jit != ir.jump_dests().end() && jit->second < n) {
                    jump_succ[b] = static_cast<int32_t>(jit->second);
                }
            }
        }

        bool changed = false;
        for (size_t b = 0; b < n; ++b) {
            if (!local_safe[b]) {
                continue;
            }
            auto const term = ir.blocks()[b].terminator;
            if (term == Terminator::Revert ||
                term == Terminator::InvalidInstruction) {
                pure_rev[b] = 1u;
                changed = true;
            }
        }
        while (changed) {
            changed = false;
            for (size_t b = 0; b < n; ++b) {
                if (pure_rev[b] || !local_safe[b]) {
                    continue;
                }
                auto const &blk = ir.blocks()[b];
                if (blk.terminator == Terminator::FallThrough &&
                    blk.fallthrough_dest < n &&
                    pure_rev[blk.fallthrough_dest]) {
                    pure_rev[b] = 1u;
                    changed = true;
                }
                else if (
                    blk.terminator == Terminator::Jump && jump_succ[b] >= 0 &&
                    pure_rev[static_cast<size_t>(jump_succ[b])]) {
                    pure_rev[b] = 1u;
                    changed = true;
                }
                else if (
                    blk.terminator == Terminator::JumpI && jump_succ[b] >= 0 &&
                    blk.fallthrough_dest < n &&
                    pure_rev[blk.fallthrough_dest] &&
                    pure_rev[static_cast<size_t>(jump_succ[b])]) {
                    pure_rev[b] = 1u;
                    changed = true;
                }
            }
        }
        return pure_rev;
    }
} // namespace

struct PeCodeArtifact
{
    std::vector<uint8_t> bytecode;
    vm::compiler::basic_blocks::BasicBlocksIR ir;
    std::vector<uint32_t> rpo_ranks;
    std::vector<uint8_t> pure_revert_blks;
    std::vector<uint32_t> pc_to_bid;
    static constexpr uint32_t INVALID_BID = UINT32_MAX;

    explicit PeCodeArtifact(std::span<uint8_t const> const bc)
        : bytecode(bc.begin(), bc.end())
        , ir(vm::compiler::basic_blocks::BasicBlocksIR::unsafe_from<
             EvmTraits<MONAD_ETH_PRAGUE>>(bytecode))
        , rpo_ranks(compute_rpo_ranks(ir, bytecode.size()))
        , pure_revert_blks(compute_pure_revert_blocks(ir, bytecode.size()))
        , pc_to_bid(bytecode.size() + 1u, INVALID_BID)
    {
        for (auto const &[pc, bid] : ir.jump_dests()) {
            size_t const off = static_cast<size_t>(pc);
            if (off < pc_to_bid.size()) {
                pc_to_bid[off] = static_cast<uint32_t>(bid);
            }
        }
    }

    [[nodiscard]] uint32_t lookup_jumpdest(uint64_t const pc) const noexcept
    {
        return (pc < pc_to_bid.size()) ? pc_to_bid[static_cast<size_t>(pc)]
                                       : INVALID_BID;
    }
};

namespace
{
    struct SymRelArena
    {
        uint16_t base_expr{STATIC_EXPR_INVALID};
        std::vector<SymByte> cells{};

        bool operator==(SymRelArena const &) const noexcept = default;
    };

    struct Stage1State
    {
        std::vector<uint16_t> stack{};
        std::vector<SymByte> mem{};
        std::array<SymRelArena, 2> sym_arenas{};
        uint16_t last_rds_expr{STATIC_EXPR_INVALID};
        bool has_forwarded_calldata{false};
        bool saw_arbitrary_write_or_call{false};
        bool saw_keccak_sstore{false};
        bool saw_loop_join{false};
        uint64_t const_written_mask{0};
        uint16_t forward_dest_expr{STATIC_EXPR_INVALID};
        uint16_t forward_src_off{0};
        uint16_t forward_prefix_end{0};
        uint16_t forward_src_expr{STATIC_EXPR_INVALID};
        uint16_t forward_len_expr{STATIC_EXPR_INVALID};
        bool path_valid{true};
        uint8_t num_path_lits{0};
        std::array<PathLit, 16> path_lits{};
        std::array<uint8_t, 32> call_site_visits{};
    };

    void clear_forwarded_calldata(Stage1State &st) noexcept
    {
        st.has_forwarded_calldata = false;
        st.forward_dest_expr = STATIC_EXPR_INVALID;
        st.forward_src_off = 0;
        st.forward_prefix_end = 0;
        st.forward_src_expr = STATIC_EXPR_INVALID;
        st.forward_len_expr = STATIC_EXPR_INVALID;
    }

    struct Stage1Builder
    {
        BasicBlocksIR const &ir;
        std::span<uint8_t const> bytecode;
        AnalyzeModeKind mode;
        uint32_t target_selector{0};
        std::vector<uint32_t> const &all_known_selectors;
        std::vector<uint32_t> *out_discovered_selectors{nullptr};
        bool enable_router_templates{false};
        std::vector<uint32_t> const *rpo_ranks{nullptr};
        CallDataSpecConfig const *cd_spec{nullptr};
        std::vector<uint8_t> const *pure_revert_blks{nullptr};
        size_t mem_bytes{STAGE1_BASE_MEM_BYTES};

        StaticSelectorSummary sum{};
        std::vector<BoundInt> expr_lo{};
        std::vector<BoundInt> expr_hi{};
        uint32_t next_opaque_id{1};
        BoundInt pending_opaque_lo{0};
        BoundInt pending_opaque_hi{BOUND_INF};
        uint16_t zero_id{STATIC_EXPR_INVALID};
        uint16_t one_id{STATIC_EXPR_INVALID};
        uint16_t opaque_keccak_id{STATIC_EXPR_INVALID};
        uint16_t opaque_unknown_id{STATIC_EXPR_INVALID};
        std::vector<uint256_t> const_written_slots{};
        std::vector<uint32_t> all_call_pcs{};
        std::vector<uint16_t> dynamic_head_offsets{};
        uint16_t min_tuple_bytes{0};
        bool used_poison_abort{false};

        Stage1Builder(
            BasicBlocksIR const &ir_, std::span<uint8_t const> const bc,
            AnalyzeModeKind const m, uint32_t const sel,
            std::vector<uint32_t> const &known_sels,
            std::vector<uint32_t> *const disc = nullptr,
            bool const router_tmpls = false,
            std::vector<uint32_t> const *const rpo = nullptr,
            CallDataSpecConfig const *const spec = nullptr,
            std::vector<uint8_t> const *const pure_rev = nullptr)
            : ir{ir_}
            , bytecode{bc}
            , mode{m}
            , target_selector{sel}
            , all_known_selectors{known_sels}
            , out_discovered_selectors{disc}
            , enable_router_templates{router_tmpls}
            , rpo_ranks{rpo}
            , cd_spec{spec}
            , pure_revert_blks{pure_rev}
            , mem_bytes{
                  (spec != nullptr && spec->active)
                      ? STAGE1_ROUTER_SPEC_MEM_BYTES
                      : (router_tmpls ? STAGE1_ROUTER_MEM_BYTES
                                      : STAGE1_BASE_MEM_BYTES)}
        {
            sum.is_infinite = false;
            zero_id = make_const(0);
            one_id = make_const(1);
            pending_opaque_lo = 0;
            pending_opaque_hi = BOUND_INF;
            opaque_keccak_id = push_node(
                StaticExprNode{.op = StaticExprOp::OpaqueSym, .imm = 0});
            pending_opaque_lo = 0;
            pending_opaque_hi = BOUND_INF;
            opaque_unknown_id = push_node(
                StaticExprNode{.op = StaticExprOp::OpaqueSym, .imm = 0});
        }

        [[nodiscard]] bool is_const(uint16_t const id) const noexcept
        {
            return id != STATIC_EXPR_INVALID &&
                   sum.exprs[id].op == StaticExprOp::Const;
        }

        [[nodiscard]] uint256_t const &const_val(uint16_t const id) const noexcept
        {
            return sum.exprs[id].imm;
        }

        [[nodiscard]] bool is_const_u64(
            uint16_t const id, uint64_t &out) const noexcept
        {
            if (!is_const(id)) {
                return false;
            }
            auto const &v = sum.exprs[id].imm;
            if (v > std::numeric_limits<uint64_t>::max()) {
                return false;
            }
            out = static_cast<uint64_t>(v);
            return true;
        }

        [[nodiscard]] bool is_calldata_zero_load(uint16_t const id) const noexcept
        {
            if (id == STATIC_EXPR_INVALID) {
                return false;
            }
            auto const &e = sum.exprs[id];
            return e.op == StaticExprOp::CallDataLoad && is_const(e.a) &&
                   sum.exprs[e.a].imm == 0;
        }

        // Recognizes SHR(224, CALLDATALOAD(0)), DIV(CALLDATALOAD(0), 1<<224),
        // and AND(0xffffffff, <selector_expr>).
        [[nodiscard]] bool is_selector_expr(
            uint16_t const id, uint8_t const depth = 0) const noexcept
        {
            if (id == STATIC_EXPR_INVALID || depth > 4) {
                return false;
            }
            auto const &e = sum.exprs[id];
            if (e.op == StaticExprOp::Shr && is_const(e.a) &&
                sum.exprs[e.a].imm == 224 && is_calldata_zero_load(e.b)) {
                return true;
            }
            if (e.op == StaticExprOp::Div && is_calldata_zero_load(e.a) &&
                is_const(e.b) &&
                sum.exprs[e.b].imm == (uint256_t{1} << 224)) {
                return true;
            }
            if (e.op == StaticExprOp::And) {
                if (is_const(e.a) && sum.exprs[e.a].imm == 0xffffffffULL &&
                    is_selector_expr(e.b, depth + 1u)) {
                    return true;
                }
                if (is_const(e.b) && sum.exprs[e.b].imm == 0xffffffffULL &&
                    is_selector_expr(e.a, depth + 1u)) {
                    return true;
                }
            }
            return false;
        }

        [[nodiscard]] bool is_top4_masked_expr(uint16_t const x) const noexcept
        {
            if (x == STATIC_EXPR_INVALID) {
                return false;
            }
            auto const &xe = sum.exprs[x];
            uint256_t const top4 = uint256_t{0xffffffffULL} << 224;
            return xe.op == StaticExprOp::And &&
                   ((is_calldata_zero_load(xe.a) && is_const(xe.b) &&
                     const_val(xe.b) == top4) ||
                    (is_calldata_zero_load(xe.b) && is_const(xe.a) &&
                     const_val(xe.a) == top4));
        }

        [[nodiscard]] bool is_cds_minus_const(
            uint16_t const len_e, uint64_t const src) const noexcept
        {
            if (len_e == STATIC_EXPR_INVALID) {
                return false;
            }
            auto const &le = sum.exprs[len_e];
            if (src == 0u) {
                return le.op == StaticExprOp::CallDataSize;
            }
            if (le.op == StaticExprOp::Sub && le.a != STATIC_EXPR_INVALID &&
                sum.exprs[le.a].op == StaticExprOp::CallDataSize &&
                is_const(le.b) && const_val(le.b) == src) {
                return true;
            }
            uint256_t const neg_src = ~uint256_t{src - 1u};
            if (le.op == StaticExprOp::Add) {
                if (le.a != STATIC_EXPR_INVALID &&
                    sum.exprs[le.a].op == StaticExprOp::CallDataSize &&
                    is_const(le.b) && const_val(le.b) == neg_src) {
                    return true;
                }
                if (le.b != STATIC_EXPR_INVALID &&
                    sum.exprs[le.b].op == StaticExprOp::CallDataSize &&
                    is_const(le.a) && const_val(le.a) == neg_src) {
                    return true;
                }
            }
            return false;
        }

        // O(1) lookup via node.pad bits computed incrementally in push_node()!
        [[nodiscard]] bool depends_on_calldata(uint16_t const id) const noexcept
        {
            return id != STATIC_EXPR_INVALID && (sum.exprs[id].pad & 1u) != 0u;
        }

        [[nodiscard]] bool is_nondet_expr(uint16_t const id) const noexcept
        {
            return id != STATIC_EXPR_INVALID && (sum.exprs[id].pad & 2u) != 0u;
        }

        [[nodiscard]] bool is_keccak_slot_expr(uint16_t const id) const noexcept
        {
            if (id == STATIC_EXPR_INVALID) {
                return false;
            }
            if (id == opaque_keccak_id ||
                sum.exprs[id].op == StaticExprOp::Keccak256) {
                return true;
            }
            if (sum.exprs[id].op == StaticExprOp::Add) {
                uint16_t const a = sum.exprs[id].a;
                uint16_t const b = sum.exprs[id].b;
                uint64_t k = 0;
                if ((a == opaque_keccak_id ||
                     (a != STATIC_EXPR_INVALID &&
                      sum.exprs[a].op == StaticExprOp::Keccak256)) &&
                    is_const_u64(b, k) && k <= 0xffffULL) {
                    return true;
                }
                if ((b == opaque_keccak_id ||
                     (b != STATIC_EXPR_INVALID &&
                      sum.exprs[b].op == StaticExprOp::Keccak256)) &&
                    is_const_u64(a, k) && k <= 0xffffULL) {
                    return true;
                }
            }
            return false;
        }

        void record_discovered_selector(uint32_t const sel)
        {
            if (out_discovered_selectors == nullptr ||
                out_discovered_selectors->size() >=
                    MAX_SELECTORS_PER_CONTRACT) {
                return;
            }
            if (std::find(
                    out_discovered_selectors->begin(),
                    out_discovered_selectors->end(),
                    sel) == out_discovered_selectors->end()) {
                out_discovered_selectors->push_back(sel);
            }
        }

        uint16_t push_node(StaticExprNode node)
        {
            uint8_t cd_dep = 0u;
            uint8_t nd_dep = 0u;
            switch (node.op) {
            case StaticExprOp::CallDataLoad:
            case StaticExprOp::CallDataSize:
                cd_dep = 1u;
                break;
            case StaticExprOp::Keccak256:
                for (uint16_t k = 0; k < node.b; ++k) {
                    uint16_t const se = sum.keccak_slices[node.a + k].expr;
                    if (depends_on_calldata(se)) {
                        cd_dep = 1u;
                    }
                    if (is_nondet_expr(se)) {
                        nd_dep = 2u;
                    }
                }
                break;
            case StaticExprOp::OpaqueSym:
                cd_dep = 0u;
                nd_dep = (node.imm == 0) ? 2u : 0u;
                break;
            case StaticExprOp::Const:
            case StaticExprOp::SelfAddress:
            case StaticExprOp::Caller:
            case StaticExprOp::Origin:
            case StaticExprOp::CallValue:
            case StaticExprOp::Coinbase:
            case StaticExprOp::Timestamp:
            case StaticExprOp::Number:
            case StaticExprOp::PrevRandao:
            case StaticExprOp::GasLimit:
            case StaticExprOp::ChainId:
            case StaticExprOp::BaseFee:
            case StaticExprOp::CodeSize:
                cd_dep = 0u;
                break;
            default:
                cd_dep = (depends_on_calldata(node.a) ||
                          depends_on_calldata(node.b) ||
                          depends_on_calldata(node.c))
                             ? 1u
                             : 0u;
                nd_dep = (is_nondet_expr(node.a) || is_nondet_expr(node.b) ||
                          is_nondet_expr(node.c))
                             ? 2u
                             : 0u;
                break;
            }
            node.pad = static_cast<uint8_t>(cd_dep | nd_dep);

            // Deduplicate against recent + base pool entries (backwards so
            // byte-loop repeats hit in O(1) on the very first check!)
            if (node.op != StaticExprOp::OpaqueSym) {
                size_t const n_cur = sum.exprs.size();
                size_t const min_recent = (n_cur > 256u) ? (n_cur - 256u) : 0u;
                for (size_t idx = n_cur; idx > min_recent; --idx) {
                    size_t const i = idx - 1u;
                    auto const &ex = sum.exprs[i];
                    if (ex.op == node.op && ex.a == node.a && ex.b == node.b &&
                        ex.c == node.c && ex.imm == node.imm) {
                        return static_cast<uint16_t>(i);
                    }
                }
                size_t const base_lim = std::min<size_t>(min_recent, 64u);
                for (size_t i = 0; i < base_lim; ++i) {
                    auto const &ex = sum.exprs[i];
                    if (ex.op == node.op && ex.a == node.a && ex.b == node.b &&
                        ex.c == node.c && ex.imm == node.imm) {
                        return static_cast<uint16_t>(i);
                    }
                }
            }
            if (sum.exprs.size() >= MAX_STAGE1_EXPRS) {
                return STATIC_EXPR_INVALID;
            }

            BoundInt lo = 0;
            BoundInt hi = BOUND_INF;
            switch (node.op) {
            case StaticExprOp::Const:
                if (node.imm[2] == 0ULL && node.imm[3] == 0ULL) {
                    BoundInt const v =
                        (static_cast<BoundInt>(node.imm[1]) << 64) |
                        static_cast<BoundInt>(node.imm[0]);
                    if (v <= BOUND_SAFE_MAX) {
                        lo = hi = v;
                    }
                }
                break;
            case StaticExprOp::CallDataSize:
                lo = (mode == AnalyzeModeKind::KnownSelector ||
                      mode == AnalyzeModeKind::UnmatchedSelector)
                         ? BoundInt{4u}
                         : BoundInt{0u};
                hi = BoundInt{0x00ffffffULL};
                break;
            case StaticExprOp::OpaqueSym:
                lo = pending_opaque_lo;
                hi = pending_opaque_hi;
                break;
            case StaticExprOp::Add:
                if (node.a != STATIC_EXPR_INVALID &&
                    node.b != STATIC_EXPR_INVALID &&
                    expr_hi[node.a] <= BOUND_SAFE_MAX &&
                    expr_hi[node.b] <= BOUND_SAFE_MAX &&
                    expr_hi[node.a] + expr_hi[node.b] <= BOUND_SAFE_MAX) {
                    lo = expr_lo[node.a] + expr_lo[node.b];
                    hi = expr_hi[node.a] + expr_hi[node.b];
                }
                break;
            case StaticExprOp::Sub:
                if (node.a != STATIC_EXPR_INVALID &&
                    node.b != STATIC_EXPR_INVALID &&
                    expr_hi[node.a] <= BOUND_SAFE_MAX &&
                    expr_hi[node.b] <= expr_lo[node.a]) {
                    lo = expr_lo[node.a] - expr_hi[node.b];
                    hi = expr_hi[node.a] - expr_lo[node.b];
                }
                break;
            case StaticExprOp::Div: {
                uint64_t dv = 0;
                if (node.a != STATIC_EXPR_INVALID &&
                    is_const_u64(node.b, dv) && dv > 0ULL &&
                    expr_hi[node.a] <= BOUND_SAFE_MAX) {
                    lo = expr_lo[node.a] / dv;
                    hi = expr_hi[node.a] / dv;
                }
                break;
            }
            case StaticExprOp::Mul:
                if (node.a != STATIC_EXPR_INVALID &&
                    node.b != STATIC_EXPR_INVALID &&
                    expr_hi[node.a] <= BOUND_SAFE_MAX &&
                    expr_hi[node.b] <= BOUND_SAFE_MAX &&
                    (expr_hi[node.b] == 0u ||
                     expr_hi[node.a] <= BOUND_SAFE_MAX / expr_hi[node.b])) {
                    lo = expr_lo[node.a] * expr_lo[node.b];
                    hi = expr_hi[node.a] * expr_hi[node.b];
                }
                break;
            case StaticExprOp::Shl: {
                uint64_t sh = 0;
                if (is_const_u64(node.a, sh) && sh <= 32u &&
                    node.b != STATIC_EXPR_INVALID &&
                    expr_hi[node.b] <= (BOUND_SAFE_MAX >> sh)) {
                    lo = expr_lo[node.b] << sh;
                    hi = expr_hi[node.b] << sh;
                }
                break;
            }
            case StaticExprOp::Shr: {
                uint64_t sh = 0;
                if (is_const_u64(node.a, sh) &&
                    node.b != STATIC_EXPR_INVALID &&
                    expr_hi[node.b] <= BOUND_SAFE_MAX) {
                    lo = (sh >= 96u) ? BoundInt{0u} : (expr_lo[node.b] >> sh);
                    hi = (sh >= 96u) ? BoundInt{0u} : (expr_hi[node.b] >> sh);
                }
                break;
            }
            case StaticExprOp::And: {
                BoundInt const ha = (node.a != STATIC_EXPR_INVALID)
                                        ? expr_hi[node.a]
                                        : BOUND_INF;
                BoundInt const hb = (node.b != STATIC_EXPR_INVALID)
                                        ? expr_hi[node.b]
                                        : BOUND_INF;
                lo = 0;
                hi = std::min(ha, hb);
                auto const try_align_mask = [&](uint16_t const m_id,
                                                uint16_t const x_id) {
                    if (!is_const(m_id) || x_id == STATIC_EXPR_INVALID ||
                        expr_hi[x_id] > BOUND_SAFE_MAX) {
                        return;
                    }
                    uint256_t const inv = ~const_val(m_id);
                    if (inv <= 0xffffULL) {
                        BoundInt const low_m =
                            static_cast<BoundInt>(static_cast<uint64_t>(inv));
                        if ((low_m & (low_m + 1u)) == 0u) {
                            lo = expr_lo[x_id] & ~low_m;
                            hi = expr_hi[x_id] & ~low_m;
                        }
                    }
                };
                try_align_mask(node.a, node.b);
                try_align_mask(node.b, node.a);
                break;
            }
            case StaticExprOp::Or:
                if (node.a != STATIC_EXPR_INVALID &&
                    node.b != STATIC_EXPR_INVALID &&
                    expr_hi[node.a] <= (BOUND_SAFE_MAX >> 1) &&
                    expr_hi[node.b] <= (BOUND_SAFE_MAX >> 1)) {
                    lo = std::max(expr_lo[node.a], expr_lo[node.b]);
                    hi = expr_hi[node.a] + expr_hi[node.b];
                }
                break;
            case StaticExprOp::IsZero:
            case StaticExprOp::Lt:
            case StaticExprOp::Gt:
            case StaticExprOp::SLt:
            case StaticExprOp::SGt:
            case StaticExprOp::Eq:
                lo = 0;
                hi = 1;
                break;
            case StaticExprOp::Select:
                if (node.b != STATIC_EXPR_INVALID &&
                    node.c != STATIC_EXPR_INVALID &&
                    expr_hi[node.b] <= BOUND_SAFE_MAX &&
                    expr_hi[node.c] <= BOUND_SAFE_MAX) {
                    lo = std::min(expr_lo[node.b], expr_lo[node.c]);
                    hi = std::max(expr_hi[node.b], expr_hi[node.c]);
                }
                break;
            default:
                break;
            }

            auto const id = static_cast<uint16_t>(sum.exprs.size());
            sum.exprs.push_back(node);
            expr_lo.push_back(lo);
            expr_hi.push_back(hi);
            return id;
        }

        uint16_t make_opaque_sym(BoundInt const lo, BoundInt const hi)
        {
            pending_opaque_lo = lo;
            pending_opaque_hi = hi;
            return push_node(StaticExprNode{
                .op = StaticExprOp::OpaqueSym,
                .imm = uint256_t{next_opaque_id++}});
        }

        uint16_t make_const(uint256_t const &v)
        {
            return push_node(
                StaticExprNode{.op = StaticExprOp::Const, .imm = v});
        }

        uint16_t make_nullary(StaticExprOp const op)
        {
            if (op == StaticExprOp::CallDataSize) {
                if (mode == AnalyzeModeKind::EmptyCalldata) {
                    return zero_id;
                }
                if (cd_spec != nullptr && cd_spec->active) {
                    return make_const(uint256_t{cd_spec->exact_cd_size});
                }
            }
            if (op == StaticExprOp::CodeSize) {
                return make_const(uint256_t{bytecode.size()});
            }
            return push_node(StaticExprNode{.op = op});
        }

        // Exact 3-valued bit-vector domain: any bit set in `km` has proven
        // runtime value `(kv & (1 << bit))` across all inputs in `mode`.
        void try_eval_known_bits(
            uint16_t const eid, uint256_t &km, uint256_t &kv,
            uint8_t const depth = 0) const noexcept
        {
            km = 0;
            kv = 0;
            if (eid == STATIC_EXPR_INVALID || depth > 8u) {
                return;
            }
            auto const &ex = sum.exprs[eid];
            switch (ex.op) {
            case StaticExprOp::Const:
                km = ~uint256_t{0};
                kv = ex.imm;
                return;
            case StaticExprOp::SelfAddress:
            case StaticExprOp::Caller:
            case StaticExprOp::Origin:
            case StaticExprOp::Coinbase:
                km = ~((uint256_t{1} << 160) - 1u);
                kv = 0;
                return;
            case StaticExprOp::IsZero:
            case StaticExprOp::Lt:
            case StaticExprOp::Gt:
            case StaticExprOp::SLt:
            case StaticExprOp::SGt:
            case StaticExprOp::Eq:
                km = ~uint256_t{1};
                kv = 0;
                return;
            case StaticExprOp::CallDataLoad:
                if (mode == AnalyzeModeKind::KnownSelector &&
                    is_calldata_zero_load(eid)) {
                    km = uint256_t{0xffffffffULL} << 224;
                    kv = uint256_t{target_selector} << 224;
                }
                return;
            case StaticExprOp::Not: {
                uint256_t kma = 0, kva = 0;
                try_eval_known_bits(ex.a, kma, kva, depth + 1u);
                km = kma;
                kv = (~kva) & kma;
                return;
            }
            case StaticExprOp::And: {
                uint256_t kma = 0, kva = 0, kmb = 0, kvb = 0;
                try_eval_known_bits(ex.a, kma, kva, depth + 1u);
                try_eval_known_bits(ex.b, kmb, kvb, depth + 1u);
                uint256_t const o = kva & kvb;
                uint256_t const z = (kma & ~kva) | (kmb & ~kvb);
                km = o | z;
                kv = o;
                return;
            }
            case StaticExprOp::Or: {
                uint256_t kma = 0, kva = 0, kmb = 0, kvb = 0;
                try_eval_known_bits(ex.a, kma, kva, depth + 1u);
                try_eval_known_bits(ex.b, kmb, kvb, depth + 1u);
                uint256_t const o = kva | kvb;
                uint256_t const z = (kma & ~kva) & (kmb & ~kvb);
                km = o | z;
                kv = o;
                return;
            }
            case StaticExprOp::XOr: {
                uint256_t kma = 0, kva = 0, kmb = 0, kvb = 0;
                try_eval_known_bits(ex.a, kma, kva, depth + 1u);
                try_eval_known_bits(ex.b, kmb, kvb, depth + 1u);
                km = kma & kmb;
                kv = (kva ^ kvb) & km;
                return;
            }
            case StaticExprOp::Shl: {
                if (!is_const(ex.a)) {
                    return;
                }
                auto const &sh_u = const_val(ex.a);
                if (sh_u >= 256u) {
                    km = ~uint256_t{0};
                    kv = 0;
                    return;
                }
                unsigned const sh = static_cast<unsigned>(sh_u);
                if (sh == 0u) {
                    try_eval_known_bits(ex.b, km, kv, depth + 1u);
                    return;
                }
                uint256_t kmb = 0, kvb = 0;
                try_eval_known_bits(ex.b, kmb, kvb, depth + 1u);
                uint256_t const low_z = (uint256_t{1} << sh) - 1u;
                km = (kmb << sh) | low_z;
                kv = kvb << sh;
                return;
            }
            case StaticExprOp::Shr: {
                if (!is_const(ex.a)) {
                    return;
                }
                auto const &sh_u = const_val(ex.a);
                if (sh_u >= 256u) {
                    km = ~uint256_t{0};
                    kv = 0;
                    return;
                }
                unsigned const sh = static_cast<unsigned>(sh_u);
                if (sh == 0u) {
                    try_eval_known_bits(ex.b, km, kv, depth + 1u);
                    return;
                }
                uint256_t kmb = 0, kvb = 0;
                try_eval_known_bits(ex.b, kmb, kvb, depth + 1u);
                uint256_t const low_keep = (uint256_t{1} << (256u - sh)) - 1u;
                km = (kmb >> sh) | ~low_keep;
                kv = kvb >> sh;
                return;
            }
            case StaticExprOp::Select: {
                uint256_t kmb = 0, kvb = 0, kmc = 0, kvc = 0;
                try_eval_known_bits(ex.b, kmb, kvb, depth + 1u);
                try_eval_known_bits(ex.c, kmc, kvc, depth + 1u);
                km = kmb & kmc & ~(kvb ^ kvc);
                kv = kvb & km;
                return;
            }
            default:
                return;
            }
        }

        [[nodiscard]] bool try_eval_known_byte(
            uint16_t const eid, uint8_t const byte_idx,
            uint8_t &out_byte) const noexcept
        {
            if (eid == STATIC_EXPR_INVALID || byte_idx >= 32u) {
                return false;
            }
            if (is_const(eid)) {
                auto const wb = store_be_as<bytes32_t>(const_val(eid));
                out_byte = wb.bytes[byte_idx];
                return true;
            }
            uint256_t km = 0, kv = 0;
            try_eval_known_bits(eid, km, kv);
            unsigned const sh = 8u * (31u - byte_idx);
            uint256_t const bmask = uint256_t{0xffu} << sh;
            if ((km & bmask) != bmask) {
                return false;
            }
            out_byte = static_cast<uint8_t>((kv >> sh) & 0xffu);
            return true;
        }

        uint16_t make_calldataload(uint16_t const off_expr)
        {
            if (off_expr == STATIC_EXPR_INVALID) {
                return STATIC_EXPR_INVALID;
            }
            if (mode == AnalyzeModeKind::EmptyCalldata) {
                return zero_id;
            }
            if (cd_spec != nullptr && cd_spec->active) {
                uint64_t off = 0;
                if (is_const_u64(off_expr, off)) {
                    if (cd_spec->has_fixed_raw) {
                        return make_const(
                            load_calldata_word(cd_spec->fixed_raw, off));
                    }
                    if (off == cd_spec->head_off) {
                        return make_const(uint256_t{cd_spec->rel_off});
                    }
                    if (off == 4u + static_cast<uint64_t>(cd_spec->rel_off)) {
                        return make_const(uint256_t{cd_spec->elem_len});
                    }
                    if (off >= cd_spec->exact_cd_size) {
                        return zero_id;
                    }
                }
            }
            return push_node(StaticExprNode{
                .op = StaticExprOp::CallDataLoad, .a = off_expr});
        }

        uint16_t make_unary(StaticExprOp const op, uint16_t const a)
        {
            if (a == STATIC_EXPR_INVALID) {
                return STATIC_EXPR_INVALID;
            }
            if (is_const(a)) {
                return make_const(eval_unary_u256(op, const_val(a)));
            }
            if (a == opaque_unknown_id) {
                return opaque_unknown_id;
            }
            if (op == StaticExprOp::IsZero) {
                if (is_selector_expr(a) || is_top4_masked_expr(a)) {
                    if (mode == AnalyzeModeKind::DiscoverSelectors) {
                        record_discovered_selector(0u);
                    }
                    else if (
                        mode == AnalyzeModeKind::UnmatchedSelector &&
                        std::find(
                            all_known_selectors.begin(),
                            all_known_selectors.end(),
                            0u) != all_known_selectors.end()) {
                        return zero_id;
                    }
                }
                auto const &ae = sum.exprs[a];
                if (ae.op == StaticExprOp::IsZero &&
                    (ae.a != STATIC_EXPR_INVALID &&
                     (sum.exprs[ae.a].op == StaticExprOp::Eq ||
                      sum.exprs[ae.a].op == StaticExprOp::Lt ||
                      sum.exprs[ae.a].op == StaticExprOp::Gt ||
                      sum.exprs[ae.a].op == StaticExprOp::SLt ||
                      sum.exprs[ae.a].op == StaticExprOp::SGt ||
                      sum.exprs[ae.a].op == StaticExprOp::IsZero))) {
                    return ae.a;
                }
                // Sub(x, y) == 0  <=>  Eq(x, y); XOr(x, y) == 0  <=>  Eq(x, y)
                if (ae.op == StaticExprOp::Sub || ae.op == StaticExprOp::XOr) {
                    return make_binary(StaticExprOp::Eq, ae.a, ae.b);
                }
            }
            return push_node(StaticExprNode{.op = op, .a = a});
        }

        uint16_t make_binary(
            StaticExprOp const op, uint16_t const a, uint16_t const b)
        {
            if (a == STATIC_EXPR_INVALID || b == STATIC_EXPR_INVALID) {
                return STATIC_EXPR_INVALID;
            }
            if (is_const(a) && is_const(b)) {
                return make_const(
                    eval_binary_u256(op, const_val(a), const_val(b)));
            }

            // Selector extraction constant folding when KnownSelector is active!
            if (mode == AnalyzeModeKind::KnownSelector) {
                if (op == StaticExprOp::Shr && is_const(a) &&
                    const_val(a) == 224 && is_calldata_zero_load(b)) {
                    return make_const(uint256_t{target_selector});
                }
                if (op == StaticExprOp::Div && is_calldata_zero_load(a) &&
                    is_const(b) && const_val(b) == (uint256_t{1} << 224)) {
                    return make_const(uint256_t{target_selector});
                }
                uint256_t const top4_mask =
                    uint256_t{0xffffffffULL} << 224;
                if (op == StaticExprOp::And) {
                    if ((is_calldata_zero_load(a) && is_const(b) &&
                         const_val(b) == top4_mask) ||
                        (is_calldata_zero_load(b) && is_const(a) &&
                         const_val(a) == top4_mask)) {
                        return make_const(
                            uint256_t{target_selector} << 224);
                    }
                }
                // Under KnownSelector, CALLDATASIZE >= 4 -> LT(CALLDATASIZE, c)
                // is 0 for any c <= 4!
                if (op == StaticExprOp::Lt &&
                    sum.exprs[a].op == StaticExprOp::CallDataSize &&
                    is_const(b) && const_val(b) <= 4) {
                    return zero_id;
                }
                if (op == StaticExprOp::Gt && is_const(a) &&
                    const_val(a) < 4 &&
                    sum.exprs[b].op == StaticExprOp::CallDataSize) {
                    return zero_id;
                }
            }

            if (mode == AnalyzeModeKind::UnmatchedSelector) {
                if (op == StaticExprOp::Lt &&
                    sum.exprs[a].op == StaticExprOp::CallDataSize &&
                    is_const(b) && const_val(b) <= 4) {
                    return zero_id;
                }
                if (op == StaticExprOp::Gt && is_const(a) &&
                    const_val(a) < 4 &&
                    sum.exprs[b].op == StaticExprOp::CallDataSize) {
                    return zero_id;
                }
                if ((op == StaticExprOp::Lt && is_selector_expr(a) &&
                     is_const(b) && const_val(b) == 1) ||
                    (op == StaticExprOp::Gt && is_const(a) &&
                     const_val(a) == 1 && is_selector_expr(b))) {
                    if (std::find(
                            all_known_selectors.begin(),
                            all_known_selectors.end(),
                            0u) != all_known_selectors.end()) {
                        return zero_id;
                    }
                }
                // UnmatchedSelector: Eq(selector_expr, known_sel) == 0!
                if (op == StaticExprOp::Eq) {
                    if (is_selector_expr(a) && is_const(b) &&
                        const_val(b) <= 0xffffffffULL) {
                        auto const s = static_cast<uint32_t>(const_val(b));
                        if (std::find(
                                all_known_selectors.begin(),
                                all_known_selectors.end(),
                                s) != all_known_selectors.end()) {
                            return zero_id;
                        }
                    }
                    if (is_selector_expr(b) && is_const(a) &&
                        const_val(a) <= 0xffffffffULL) {
                        auto const s = static_cast<uint32_t>(const_val(a));
                        if (std::find(
                                all_known_selectors.begin(),
                                all_known_selectors.end(),
                                s) != all_known_selectors.end()) {
                            return zero_id;
                        }
                    }
                    uint256_t const low224_mask =
                        (uint256_t{1} << 224) - 1u;
                    auto const is_top4_masked = [&](uint16_t const x) {
                        auto const &xe = sum.exprs[x];
                        uint256_t const top4 =
                            uint256_t{0xffffffffULL} << 224;
                        return xe.op == StaticExprOp::And &&
                               ((is_calldata_zero_load(xe.a) &&
                                 is_const(xe.b) && const_val(xe.b) == top4) ||
                                (is_calldata_zero_load(xe.b) &&
                                 is_const(xe.a) && const_val(xe.a) == top4));
                    };
                    if (is_top4_masked(a) && is_const(b) &&
                        (const_val(b) & low224_mask) == 0) {
                        auto const s =
                            static_cast<uint32_t>(const_val(b) >> 224);
                        if (std::find(
                                all_known_selectors.begin(),
                                all_known_selectors.end(),
                                s) != all_known_selectors.end()) {
                            return zero_id;
                        }
                    }
                    if (is_top4_masked(b) && is_const(a) &&
                        (const_val(a) & low224_mask) == 0) {
                        auto const s =
                            static_cast<uint32_t>(const_val(a) >> 224);
                        if (std::find(
                                all_known_selectors.begin(),
                                all_known_selectors.end(),
                                s) != all_known_selectors.end()) {
                            return zero_id;
                        }
                    }
                }
            }

            if (mode == AnalyzeModeKind::DiscoverSelectors) {
                if ((op == StaticExprOp::Lt && is_selector_expr(a) &&
                     is_const(b) && const_val(b) == 1) ||
                    (op == StaticExprOp::Gt && is_const(a) &&
                     const_val(a) == 1 && is_selector_expr(b))) {
                    record_discovered_selector(0u);
                }
                if (op == StaticExprOp::Eq || op == StaticExprOp::Sub ||
                    op == StaticExprOp::XOr) {
                    if (is_selector_expr(a) && is_const(b) &&
                        const_val(b) <= 0xffffffffULL) {
                        record_discovered_selector(
                            static_cast<uint32_t>(const_val(b)));
                    }
                    else if (
                        is_selector_expr(b) && is_const(a) &&
                        const_val(a) <= 0xffffffffULL) {
                        record_discovered_selector(
                            static_cast<uint32_t>(const_val(a)));
                    }
                    // Left-aligned 4-byte mask comparison:
                    uint256_t const low224_mask =
                        (uint256_t{1} << 224) - 1u;
                    auto const is_top4_masked = [&](uint16_t const x) {
                        auto const &xe = sum.exprs[x];
                        uint256_t const top4 =
                            uint256_t{0xffffffffULL} << 224;
                        return xe.op == StaticExprOp::And &&
                               ((is_calldata_zero_load(xe.a) &&
                                 is_const(xe.b) && const_val(xe.b) == top4) ||
                                (is_calldata_zero_load(xe.b) &&
                                 is_const(xe.a) && const_val(xe.a) == top4));
                    };
                    if (is_top4_masked(a) && is_const(b) &&
                        (const_val(b) & low224_mask) == 0) {
                        record_discovered_selector(
                            static_cast<uint32_t>(const_val(b) >> 224));
                    }
                    else if (
                        is_top4_masked(b) && is_const(a) &&
                        (const_val(a) & low224_mask) == 0) {
                        record_discovered_selector(
                            static_cast<uint32_t>(const_val(a) >> 224));
                    }
                }
            }

            bool const det_ab = !is_nondet_expr(a) && !is_nondet_expr(b);

            // Algebraic identities common in Solidity ABI decoding & packing:
            if (op == StaticExprOp::Add) {
                if (a == zero_id) {
                    return b;
                }
                if (b == zero_id) {
                    return a;
                }
            }
            if (op == StaticExprOp::Mul) {
                if (a == zero_id || b == zero_id) {
                    return zero_id;
                }
                if (a == one_id) {
                    return b;
                }
                if (b == one_id) {
                    return a;
                }
            }
            if (op == StaticExprOp::Sub) {
                if (b == zero_id) {
                    return a;
                }
                if (det_ab && a == b) {
                    return zero_id;
                }
                if (det_ab && sum.exprs[a].op == StaticExprOp::Add) {
                    if (sum.exprs[a].a == b) {
                        return sum.exprs[a].b;
                    }
                    if (sum.exprs[a].b == b) {
                        return sum.exprs[a].a;
                    }
                    if (sum.exprs[b].op == StaticExprOp::Add &&
                        sum.exprs[a].a == sum.exprs[b].a &&
                        is_const(sum.exprs[a].b) && is_const(sum.exprs[b].b)) {
                        return make_const(
                            const_val(sum.exprs[a].b) -
                            const_val(sum.exprs[b].b));
                    }
                    // (x + k) - (x & c) == (x & ~c) + k
                    if (sum.exprs[b].op == StaticExprOp::And) {
                        uint16_t const xa = sum.exprs[a].a;
                        uint16_t const ka = sum.exprs[a].b;
                        if (sum.exprs[b].a == xa && is_const(sum.exprs[b].b)) {
                            return make_binary(
                                StaticExprOp::Add,
                                make_binary(
                                    StaticExprOp::And,
                                    make_const(~const_val(sum.exprs[b].b)),
                                    xa),
                                ka);
                        }
                        if (sum.exprs[b].b == xa && is_const(sum.exprs[b].a)) {
                            return make_binary(
                                StaticExprOp::Add,
                                make_binary(
                                    StaticExprOp::And,
                                    make_const(~const_val(sum.exprs[b].a)),
                                    xa),
                                ka);
                        }
                    }
                }
                // Bitwise identity (exact for all uint256): x - (x & c) == x & ~c
                if (det_ab && sum.exprs[b].op == StaticExprOp::And) {
                    if (sum.exprs[b].a == a && is_const(sum.exprs[b].b)) {
                        return make_binary(
                            StaticExprOp::And,
                            make_const(~const_val(sum.exprs[b].b)),
                            a);
                    }
                    if (sum.exprs[b].b == a && is_const(sum.exprs[b].a)) {
                        return make_binary(
                            StaticExprOp::And,
                            make_const(~const_val(sum.exprs[b].a)),
                            a);
                    }
                }
            }
            if (op == StaticExprOp::Or) {
                if (a == zero_id) {
                    return b;
                }
                if (b == zero_id) {
                    return a;
                }
                if (det_ab && a == b) {
                    return a;
                }
                if (det_ab && sum.exprs[a].op == StaticExprOp::And &&
                    sum.exprs[b].op == StaticExprOp::And) {
                    uint16_t xa = STATIC_EXPR_INVALID, xb = STATIC_EXPR_INVALID;
                    uint256_t ma = 0, mb = 0;
                    if (is_const(sum.exprs[a].a)) {
                        ma = const_val(sum.exprs[a].a);
                        xa = sum.exprs[a].b;
                    }
                    else if (is_const(sum.exprs[a].b)) {
                        ma = const_val(sum.exprs[a].b);
                        xa = sum.exprs[a].a;
                    }
                    if (is_const(sum.exprs[b].a)) {
                        mb = const_val(sum.exprs[b].a);
                        xb = sum.exprs[b].b;
                    }
                    else if (is_const(sum.exprs[b].b)) {
                        mb = const_val(sum.exprs[b].b);
                        xb = sum.exprs[b].a;
                    }
                    if (xa != STATIC_EXPR_INVALID && xa == xb) {
                        return make_binary(
                            StaticExprOp::And, make_const(ma | mb), xa);
                    }
                }
            }
            if (op == StaticExprOp::And) {
                if (a == zero_id || b == zero_id) {
                    return zero_id;
                }
                if (det_ab && a == b) {
                    return a;
                }
                if (is_const(a) && const_val(a) == ~uint256_t{0}) {
                    return b;
                }
                if (is_const(b) && const_val(b) == ~uint256_t{0}) {
                    return a;
                }
                uint256_t const low64{0xffffffffffffffffULL};
                if (is_const(a) && (const_val(a) & low64) == low64 &&
                    expr_hi[b] <= 0xffffffffffffffffULL) {
                    return b;
                }
                if (is_const(b) && (const_val(b) & low64) == low64 &&
                    expr_hi[a] <= 0xffffffffffffffffULL) {
                    return a;
                }
                auto const simplify_const_and =
                    [&](uint16_t const m_id, uint16_t const x_id) -> uint16_t {
                    uint256_t const &mask = const_val(m_id);
                    uint256_t km = 0, kv = 0;
                    try_eval_known_bits(x_id, km, kv);
                    if ((mask & ~km) == 0) {
                        return make_const(kv & mask);
                    }
                    auto const &xe = sum.exprs[x_id];
                    if (xe.op == StaticExprOp::And) {
                        if (is_const(xe.a)) {
                            return make_binary(
                                StaticExprOp::And,
                                make_const(mask & const_val(xe.a)),
                                xe.b);
                        }
                        if (is_const(xe.b)) {
                            return make_binary(
                                StaticExprOp::And,
                                make_const(mask & const_val(xe.b)),
                                xe.a);
                        }
                    }
                    if (xe.op == StaticExprOp::Or) {
                        uint256_t kmp = 0, kvp = 0, kmq = 0, kvq = 0;
                        try_eval_known_bits(xe.a, kmp, kvp);
                        if ((mask & ~kmp) == 0 && (kvp & mask) == 0) {
                            return make_binary(StaticExprOp::And, m_id, xe.b);
                        }
                        try_eval_known_bits(xe.b, kmq, kvq);
                        if ((mask & ~kmq) == 0 && (kvq & mask) == 0) {
                            return make_binary(StaticExprOp::And, m_id, xe.a);
                        }
                    }
                    return STATIC_EXPR_INVALID;
                };
                if (is_const(a)) {
                    if (uint16_t const s = simplify_const_and(a, b);
                        s != STATIC_EXPR_INVALID) {
                        return s;
                    }
                }
                if (is_const(b)) {
                    if (uint16_t const s = simplify_const_and(b, a);
                        s != STATIC_EXPR_INVALID) {
                        return s;
                    }
                }
            }
            if ((op == StaticExprOp::Shl || op == StaticExprOp::Shr) &&
                a == zero_id) {
                return b;
            }
            if ((op == StaticExprOp::Shl || op == StaticExprOp::Shr) &&
                b == zero_id) {
                return zero_id;
            }
            if (op == StaticExprOp::Shl && is_const(a)) {
                auto const &sh_u = const_val(a);
                if (sh_u >= 256u) {
                    return zero_id;
                }
                unsigned const sh = static_cast<unsigned>(sh_u);
                uint256_t const keep = (uint256_t{1} << (256u - sh)) - 1u;
                uint256_t km = 0, kv = 0;
                try_eval_known_bits(b, km, kv);
                if ((keep & ~km) == 0) {
                    return make_const(kv << sh);
                }
                if (sum.exprs[b].op == StaticExprOp::Shr &&
                    is_const(sum.exprs[b].a) &&
                    const_val(sum.exprs[b].a) == sh_u) {
                    uint256_t const top_m = ~((uint256_t{1} << sh) - 1u);
                    return make_binary(
                        StaticExprOp::And, make_const(top_m), sum.exprs[b].b);
                }
            }
            if (op == StaticExprOp::Shr && is_const(a)) {
                auto const &sh_u = const_val(a);
                if (sh_u >= 256u) {
                    return zero_id;
                }
                unsigned const sh = static_cast<unsigned>(sh_u);
                if (expr_hi[b] <= BOUND_SAFE_MAX &&
                    (sh >= 96u || (expr_hi[b] >> sh) == 0u)) {
                    return zero_id;
                }
                uint256_t const keep = ~((uint256_t{1} << sh) - 1u);
                uint256_t km = 0, kv = 0;
                try_eval_known_bits(b, km, kv);
                if ((keep & ~km) == 0) {
                    return make_const(kv >> sh);
                }
                auto const &be = sum.exprs[b];
                if (be.op == StaticExprOp::Shl && is_const(be.a) &&
                    const_val(be.a) == sh_u) {
                    uint256_t const low_m =
                        (uint256_t{1} << (256u - sh)) - 1u;
                    return make_binary(
                        StaticExprOp::And, make_const(low_m), be.b);
                }
                if (be.op == StaticExprOp::Or) {
                    uint256_t kmp = 0, kvp = 0, kmq = 0, kvq = 0;
                    try_eval_known_bits(be.a, kmp, kvp);
                    if ((keep & ~kmp) == 0 && (kvp & keep) == 0) {
                        return make_binary(StaticExprOp::Shr, a, be.b);
                    }
                    try_eval_known_bits(be.b, kmq, kvq);
                    if ((keep & ~kmq) == 0 && (kvq & keep) == 0) {
                        return make_binary(StaticExprOp::Shr, a, be.a);
                    }
                }
            }
            if (det_ab && op == StaticExprOp::Eq && a == b) {
                return one_id;
            }
            if ((a == opaque_unknown_id || b == opaque_unknown_id) &&
                op != StaticExprOp::And && op != StaticExprOp::Or &&
                op != StaticExprOp::XOr && op != StaticExprOp::Shl &&
                op != StaticExprOp::Shr) {
                return opaque_unknown_id;
            }

            if (enable_router_templates &&
                mode == AnalyzeModeKind::KnownSelector &&
                (cd_spec == nullptr || !cd_spec->active)) {
                auto const record_dyn_head = [&](uint16_t const c_id,
                                                 uint16_t x_id) {
                    uint64_t cv = 0, hoff = 0;
                    if (!is_const_u64(c_id, cv) || (cv != 4u && cv != 36u) ||
                        x_id == STATIC_EXPR_INVALID) {
                        return;
                    }
                    if (sum.exprs[x_id].op == StaticExprOp::And) {
                        auto const &an = sum.exprs[x_id];
                        if (is_const(an.a) && const_val(an.a) >= 0xffffffffULL) {
                            x_id = an.b;
                        }
                        else if (
                            is_const(an.b) && const_val(an.b) >= 0xffffffffULL) {
                            x_id = an.a;
                        }
                    }
                    if (x_id != STATIC_EXPR_INVALID &&
                        sum.exprs[x_id].op == StaticExprOp::CallDataLoad &&
                        is_const_u64(sum.exprs[x_id].a, hoff) && hoff >= 4u &&
                        hoff <= 260u && ((hoff - 4u) % 32u == 0u)) {
                        auto const h16 = static_cast<uint16_t>(hoff);
                        if (std::find(
                                dynamic_head_offsets.begin(),
                                dynamic_head_offsets.end(),
                                h16) == dynamic_head_offsets.end()) {
                            dynamic_head_offsets.push_back(h16);
                        }
                    }
                };
                if (op == StaticExprOp::Add) {
                    record_dyn_head(a, b);
                    record_dyn_head(b, a);
                }

                if (min_tuple_bytes == 0u) {
                    uint256_t const neg4 = ~uint256_t{3};
                    auto const is_cds_minus_4 = [&](uint16_t const x) {
                        if (x == STATIC_EXPR_INVALID) {
                            return false;
                        }
                        auto const &xe = sum.exprs[x];
                        if (xe.op == StaticExprOp::Sub &&
                            xe.a != STATIC_EXPR_INVALID &&
                            sum.exprs[xe.a].op == StaticExprOp::CallDataSize &&
                            is_const(xe.b) && const_val(xe.b) == 4u) {
                            return true;
                        }
                        if (xe.op == StaticExprOp::Add) {
                            if (xe.a != STATIC_EXPR_INVALID &&
                                sum.exprs[xe.a].op ==
                                    StaticExprOp::CallDataSize &&
                                is_const(xe.b) && const_val(xe.b) == neg4) {
                                return true;
                            }
                            if (xe.b != STATIC_EXPR_INVALID &&
                                sum.exprs[xe.b].op ==
                                    StaticExprOp::CallDataSize &&
                                is_const(xe.a) && const_val(xe.a) == neg4) {
                                return true;
                            }
                        }
                        return false;
                    };

                    uint64_t cv = 0;
                    if ((op == StaticExprOp::Lt || op == StaticExprOp::SLt) &&
                        is_cds_minus_4(a) && is_const_u64(b, cv) &&
                        cv >= 32u && cv <= 512u && (cv % 32u == 0u)) {
                        min_tuple_bytes = static_cast<uint16_t>(cv);
                    }
                    else if (
                        (op == StaticExprOp::Gt || op == StaticExprOp::SGt) &&
                        is_const_u64(a, cv) && is_cds_minus_4(b) &&
                        cv + 1u >= 32u && cv + 1u <= 512u &&
                        ((cv + 1u) % 32u == 0u)) {
                        min_tuple_bytes = static_cast<uint16_t>(cv + 1u);
                    }
                    else if (
                        op == StaticExprOp::Lt &&
                        sum.exprs[a].op == StaticExprOp::CallDataSize &&
                        is_const_u64(b, cv) && cv >= 36u && cv <= 516u &&
                        ((cv - 4u) % 32u == 0u)) {
                        min_tuple_bytes = static_cast<uint16_t>(cv - 4u);
                    }
                    else if (
                        op == StaticExprOp::Gt && is_const_u64(a, cv) &&
                        sum.exprs[b].op == StaticExprOp::CallDataSize &&
                        cv + 1u >= 36u && cv + 1u <= 516u &&
                        (((cv + 1u) - 4u) % 32u == 0u)) {
                        min_tuple_bytes = static_cast<uint16_t>((cv + 1u) - 4u);
                    }
                }
            }

            if (enable_router_templates && op == StaticExprOp::Add) {
                uint16_t lhs = a;
                uint16_t rhs = b;
                if (is_const(lhs) && !is_const(rhs)) {
                    std::swap(lhs, rhs);
                }
                if (!is_const(lhs) && is_const(rhs) &&
                    sum.exprs[lhs].op == StaticExprOp::Add) {
                    if (is_const(sum.exprs[lhs].b)) {
                        return make_binary(
                            StaticExprOp::Add,
                            sum.exprs[lhs].a,
                            make_const(
                                const_val(sum.exprs[lhs].b) + const_val(rhs)));
                    }
                    if (is_const(sum.exprs[lhs].a)) {
                        return make_binary(
                            StaticExprOp::Add,
                            sum.exprs[lhs].b,
                            make_const(
                                const_val(sum.exprs[lhs].a) + const_val(rhs)));
                    }
                }
                return push_node(
                    StaticExprNode{.op = op, .a = lhs, .b = rhs});
            }

            return push_node(StaticExprNode{.op = op, .a = a, .b = b});
        }

        uint16_t make_ternary(
            StaticExprOp const op, uint16_t const a, uint16_t const b,
            uint16_t const c)
        {
            if (a == STATIC_EXPR_INVALID || b == STATIC_EXPR_INVALID ||
                c == STATIC_EXPR_INVALID) {
                return STATIC_EXPR_INVALID;
            }
            if (op == StaticExprOp::Select) {
                if (b == c) {
                    return b;
                }
                if (is_const(a)) {
                    return const_val(a) != 0 ? b : c;
                }
            }
            if (is_const(a) && is_const(b) && is_const(c)) {
                auto const &va = const_val(a);
                auto const &vb = const_val(b);
                auto const &vc = const_val(c);
                if (op == StaticExprOp::AddMod) {
                    return make_const(
                        vc == 0 ? uint256_t{0} : addmod(va, vb, vc));
                }
                if (op == StaticExprOp::MulMod) {
                    return make_const(
                        vc == 0 ? uint256_t{0} : mulmod(va, vb, vc));
                }
                if (op == StaticExprOp::Select) {
                    return va != 0 ? b : c;
                }
            }
            return push_node(
                StaticExprNode{.op = op, .a = a, .b = b, .c = c});
        }

        [[nodiscard]] bool decompose_sym_ptr(
            uint16_t const off_e, uint16_t &base_out,
            uint64_t &rel_out) const noexcept
        {
            if (!enable_router_templates || off_e == STATIC_EXPR_INVALID ||
                is_const(off_e) || expr_hi[off_e] > BOUND_SAFE_MAX) {
                return false;
            }
            auto const &n = sum.exprs[off_e];
            if (n.op == StaticExprOp::Add) {
                uint64_t r = 0;
                if (is_const_u64(n.b, r) && !is_const(n.a) &&
                    r < SYM_REL_MEM_BYTES && expr_hi[n.a] <= BOUND_SAFE_MAX) {
                    base_out = n.a;
                    rel_out = r;
                    return true;
                }
                if (is_const_u64(n.a, r) && !is_const(n.b) &&
                    r < SYM_REL_MEM_BYTES && expr_hi[n.b] <= BOUND_SAFE_MAX) {
                    base_out = n.b;
                    rel_out = r;
                    return true;
                }
            }
            base_out = off_e;
            rel_out = 0;
            return true;
        }

        static void clear_sym_arenas(Stage1State &st) noexcept
        {
            for (auto &ar : st.sym_arenas) {
                ar.base_expr = STATIC_EXPR_INVALID;
                ar.cells.clear();
            }
        }

        [[nodiscard]] static SymRelArena const *
        find_sym_arena(Stage1State const &st, uint16_t const sym_b) noexcept
        {
            if (sym_b == STATIC_EXPR_INVALID) {
                return nullptr;
            }
            for (auto const &ar : st.sym_arenas) {
                if (ar.base_expr == sym_b && !ar.cells.empty()) {
                    return &ar;
                }
            }
            return nullptr;
        }

        [[nodiscard]] static SymRelArena *
        alloc_sym_arena(Stage1State &st, uint16_t const sym_b)
        {
            for (auto &ar : st.sym_arenas) {
                if (ar.base_expr == sym_b) {
                    if (ar.cells.size() != SYM_REL_MEM_BYTES) {
                        ar.cells.assign(SYM_REL_MEM_BYTES, SymByte{});
                    }
                    return &ar;
                }
            }
            for (auto &ar : st.sym_arenas) {
                if (ar.base_expr == STATIC_EXPR_INVALID) {
                    ar.base_expr = sym_b;
                    ar.cells.assign(SYM_REL_MEM_BYTES, SymByte{});
                    return &ar;
                }
            }
            // LRU evict slot 0, keep slot 1 as slot 0, allocate slot 1:
            st.sym_arenas[0] = std::move(st.sym_arenas[1]);
            st.sym_arenas[1].base_expr = sym_b;
            st.sym_arenas[1].cells.assign(SYM_REL_MEM_BYTES, SymByte{});
            return &st.sym_arenas[1];
        }

        // Checks if `a == b + delta_out` (with non-wrapping 96-bit bounds).
        [[nodiscard]] bool try_positive_add_delta(
            uint16_t const a, uint16_t const b, BoundInt &d_lo_out,
            BoundInt &d_hi_out, uint8_t const depth = 0) const noexcept
        {
            if (a == STATIC_EXPR_INVALID || b == STATIC_EXPR_INVALID ||
                is_nondet_expr(a) || is_nondet_expr(b) ||
                expr_hi[a] > BOUND_SAFE_MAX || expr_hi[b] > BOUND_SAFE_MAX) {
                return false;
            }
            if (a == b) {
                d_lo_out = d_hi_out = 0u;
                return true;
            }
            if (depth >= 3u || sum.exprs[a].op != StaticExprOp::Add) {
                return false;
            }
            uint16_t const lhs = sum.exprs[a].a;
            uint16_t const rhs = sum.exprs[a].b;
            if (lhs == STATIC_EXPR_INVALID || rhs == STATIC_EXPR_INVALID ||
                expr_hi[lhs] > BOUND_SAFE_MAX ||
                expr_hi[rhs] > BOUND_SAFE_MAX) {
                return false;
            }
            BoundInt sub_lo = 0, sub_hi = 0;
            if (try_positive_add_delta(lhs, b, sub_lo, sub_hi, depth + 1u)) {
                d_lo_out = sub_lo + expr_lo[rhs];
                d_hi_out = sub_hi + expr_hi[rhs];
                return true;
            }
            if (try_positive_add_delta(rhs, b, sub_lo, sub_hi, depth + 1u)) {
                d_lo_out = sub_lo + expr_lo[lhs];
                d_hi_out = sub_hi + expr_hi[lhs];
                return true;
            }
            return false;
        }

        void invalidate_other_arenas_for_sym_write(
            Stage1State &st, uint16_t const sym_b, uint64_t const sym_r,
            uint64_t const write_len,
            size_t const min_preserve_prefix = 0) const noexcept
        {
            if (write_len == 0u) {
                return;
            }
            BoundInt const w_lo = expr_lo[sym_b] + sym_r;
            BoundInt const w_hi_excl = expr_hi[sym_b] + sym_r + write_len;
            size_t const c_begin = std::max(
                min_preserve_prefix,
                static_cast<size_t>(std::min<BoundInt>(mem_bytes, w_lo)));
            size_t const c_end =
                static_cast<size_t>(std::min<BoundInt>(mem_bytes, w_hi_excl));
            for (size_t i = c_begin; i < c_end; ++i) {
                st.mem[i] = SymByte{};
            }
            if (c_begin < c_end && st.forward_prefix_end > c_begin) {
                st.forward_prefix_end = static_cast<uint16_t>(c_begin);
            }

            for (auto &ar : st.sym_arenas) {
                if (ar.base_expr == STATIC_EXPR_INVALID ||
                    ar.base_expr == sym_b || ar.cells.empty()) {
                    continue;
                }
                BoundInt d_lo = 0, d_hi = 0;
                if (try_positive_add_delta(sym_b, ar.base_expr, d_lo, d_hi)) {
                    // sym_b + sym_r = ar.base_expr + (d + sym_r)
                    BoundInt const rel_lo = d_lo + sym_r;
                    BoundInt const rel_hi_excl = d_hi + sym_r + write_len;
                    for (size_t r = 0; r < ar.cells.size(); ++r) {
                        if (r >= rel_lo && r < rel_hi_excl) {
                            ar.cells[r] = SymByte{};
                        }
                    }
                }
                else if (
                    try_positive_add_delta(ar.base_expr, sym_b, d_lo, d_hi)) {
                    // ar.base_expr + r = sym_b + (d + r)
                    for (size_t r = 0; r < ar.cells.size(); ++r) {
                        BoundInt const pos_lo = d_lo + r;
                        BoundInt const pos_hi = d_hi + r;
                        if (pos_lo < sym_r + write_len && pos_hi >= sym_r) {
                            ar.cells[r] = SymByte{};
                        }
                    }
                }
                else {
                    BoundInt const o_lo = expr_lo[ar.base_expr];
                    BoundInt const o_hi = expr_hi[ar.base_expr];
                    for (size_t r = 0; r < ar.cells.size(); ++r) {
                        if (o_lo + r < w_hi_excl &&
                            (o_hi > BOUND_SAFE_MAX || o_hi + r >= w_lo)) {
                            ar.cells[r] = SymByte{};
                        }
                    }
                }
            }
        }

        void invalidate_sym_arenas_for_const_write(
            Stage1State &st, uint64_t const off,
            uint64_t const len) const noexcept
        {
            if (len == 0) {
                return;
            }
            if (st.forward_prefix_end > off) {
                st.forward_prefix_end = static_cast<uint16_t>(off);
            }
            BoundInt const w_end =
                static_cast<BoundInt>(off) + static_cast<BoundInt>(len);
            for (auto &ar : st.sym_arenas) {
                if (ar.base_expr == STATIC_EXPR_INVALID || ar.cells.empty()) {
                    continue;
                }
                BoundInt const base_lo = expr_lo[ar.base_expr];
                BoundInt const base_hi = expr_hi[ar.base_expr];
                for (size_t r = 0; r < ar.cells.size(); ++r) {
                    if (base_lo + r < w_end &&
                        (base_hi > BOUND_SAFE_MAX || base_hi + r >= off)) {
                        ar.cells[r] = SymByte{};
                    }
                }
            }
        }

        // Checks if `off_e` is provably >= the end of the active forwarded
        // calldata buffer (`fwd_dst + (CALLDATASIZE - fwd_src)` or
        // `fwd_dst + fwd_len`), such as Solidity's trailing zero-pad or
        // subsequent bump-allocated scratch memory.
        [[nodiscard]] bool is_at_or_past_forwarded_end(
            Stage1State const &st, uint16_t const off_e) const noexcept
        {
            if (!st.has_forwarded_calldata || off_e == STATIC_EXPR_INVALID ||
                st.forward_dest_expr == STATIC_EXPR_INVALID ||
                is_nondet_expr(off_e) || expr_hi[off_e] > BOUND_SAFE_MAX) {
                return false;
            }
            uint16_t const d_e = st.forward_dest_expr;
            if (st.forward_len_expr != STATIC_EXPR_INVALID) {
                uint16_t const l_e = st.forward_len_expr;
                uint16_t const raw_l =
                    (sum.exprs[l_e].op == StaticExprOp::And &&
                     is_const(sum.exprs[l_e].a) &&
                     const_val(sum.exprs[l_e].a) == 0xffffffffULL)
                        ? sum.exprs[l_e].b
                        : l_e;
                auto const is_ge_len = [&](auto const &self,
                                           uint16_t const x,
                                           uint8_t const dep) noexcept -> bool {
                    if (x == STATIC_EXPR_INVALID || dep > 3u) {
                        return false;
                    }
                    if (x == l_e || x == raw_l) {
                        return true;
                    }
                    auto const &xn = sum.exprs[x];
                    uint64_t c = 0;
                    if (xn.op == StaticExprOp::Add) {
                        if (is_const_u64(xn.b, c) && c <= 4096u &&
                            self(self, xn.a, dep + 1u)) {
                            return true;
                        }
                        if (is_const_u64(xn.a, c) && c <= 4096u &&
                            self(self, xn.b, dep + 1u)) {
                            return true;
                        }
                    }
                    if (xn.op == StaticExprOp::And) {
                        auto const chk_align = [&](uint16_t const m_id,
                                                   uint16_t const u_id) {
                            if (!is_const(m_id) || u_id == STATIC_EXPR_INVALID ||
                                sum.exprs[u_id].op != StaticExprOp::Add) {
                                return false;
                            }
                            uint256_t const inv = ~const_val(m_id);
                            if (inv > 63u || (inv & (inv + 1u)) != 0u) {
                                return false;
                            }
                            uint64_t const low_m = static_cast<uint64_t>(inv);
                            uint64_t ac = 0;
                            auto const &un = sum.exprs[u_id];
                            if (is_const_u64(un.b, ac) && ac >= low_m &&
                                ac <= 4096u && self(self, un.a, dep + 1u)) {
                                return true;
                            }
                            if (is_const_u64(un.a, ac) && ac >= low_m &&
                                ac <= 4096u && self(self, un.b, dep + 1u)) {
                                return true;
                            }
                            return false;
                        };
                        if (chk_align(xn.a, xn.b) || chk_align(xn.b, xn.a)) {
                            return true;
                        }
                    }
                    return false;
                };

                if (sum.exprs[off_e].op == StaticExprOp::Add) {
                    uint16_t const oa = sum.exprs[off_e].a;
                    uint16_t const ob = sum.exprs[off_e].b;
                    if ((oa == d_e && is_ge_len(is_ge_len, ob, 0u)) ||
                        (ob == d_e && is_ge_len(is_ge_len, oa, 0u))) {
                        return true;
                    }
                }
                uint64_t d_const = 0;
                uint16_t d_b = STATIC_EXPR_INVALID, o_b = STATIC_EXPR_INVALID;
                uint64_t d_r = 0, o_r = 0;
                if (decompose_sym_ptr(off_e, o_b, o_r)) {
                    if (is_const_u64(d_e, d_const) && o_r >= d_const &&
                        o_r <= d_const + 1024u &&
                        is_ge_len(is_ge_len, o_b, 0u)) {
                        return true;
                    }
                    if (decompose_sym_ptr(d_e, d_b, d_r) && o_r >= d_r &&
                        o_r <= d_r + 1024u &&
                        sum.exprs[o_b].op == StaticExprOp::Add) {
                        uint16_t const ba = sum.exprs[o_b].a;
                        uint16_t const bb = sum.exprs[o_b].b;
                        if ((ba == d_b && is_ge_len(is_ge_len, bb, 0u)) ||
                            (bb == d_b && is_ge_len(is_ge_len, ba, 0u))) {
                            return true;
                        }
                    }
                }
                return false;
            }
            uint64_t const s = st.forward_src_off;
            uint64_t d_const = 0;
            if (is_const_u64(d_e, d_const) && d_const >= s) {
                // Target end is CALLDATASIZE + (d_const - s)
                uint64_t const min_k = d_const - s;
                auto const &oe = sum.exprs[off_e];
                uint64_t k = 0;
                if (min_k == 0 && oe.op == StaticExprOp::CallDataSize) {
                    return true;
                }
                if (oe.op == StaticExprOp::Add) {
                    if (oe.a != STATIC_EXPR_INVALID &&
                        sum.exprs[oe.a].op == StaticExprOp::CallDataSize &&
                        is_const_u64(oe.b, k) && k >= min_k &&
                        k <= min_k + 64u) {
                        return true;
                    }
                    if (oe.b != STATIC_EXPR_INVALID &&
                        sum.exprs[oe.b].op == StaticExprOp::CallDataSize &&
                        is_const_u64(oe.a, k) && k >= min_k &&
                        k <= min_k + 64u) {
                        return true;
                    }
                }
            }
            // Symbolic forward_dest_expr `D`: check `Add(D, CallDataSize - s)`
            // (optionally + const k <= 64).
            auto const matches_d_plus_rem = [&](uint16_t const x) noexcept {
                if (x == STATIC_EXPR_INVALID ||
                    sum.exprs[x].op != StaticExprOp::Add) {
                    return false;
                }
                uint16_t const xa = sum.exprs[x].a;
                uint16_t const xb = sum.exprs[x].b;
                return (xa == d_e && is_cds_minus_const(xb, s)) ||
                       (xb == d_e && is_cds_minus_const(xa, s));
            };
            if (matches_d_plus_rem(off_e)) {
                return true;
            }
            if (sum.exprs[off_e].op == StaticExprOp::Add) {
                uint64_t k = 0;
                if (matches_d_plus_rem(sum.exprs[off_e].a) &&
                    is_const_u64(sum.exprs[off_e].b, k) && k <= 64u) {
                    return true;
                }
                if (matches_d_plus_rem(sum.exprs[off_e].b) &&
                    is_const_u64(sum.exprs[off_e].a, k) && k <= 64u) {
                    return true;
                }
            }
            return false;
        }

        void wipe_mem(
            Stage1State &st, size_t const from = 0,
            bool const keep_forwarded = false) const noexcept
        {
            for (size_t i = from; i < mem_bytes; ++i) {
                st.mem[i] = SymByte{};
            }
            if (from == 0) {
                clear_sym_arenas(st);
            }
            else {
                for (auto &ar : st.sym_arenas) {
                    if (ar.base_expr == STATIC_EXPR_INVALID ||
                        ar.cells.empty()) {
                        continue;
                    }
                    BoundInt const base_hi = expr_hi[ar.base_expr];
                    for (size_t r = 0; r < ar.cells.size(); ++r) {
                        if (base_hi > BOUND_SAFE_MAX || base_hi + r >= from) {
                            ar.cells[r] = SymByte{};
                        }
                    }
                }
            }
            if (!keep_forwarded) {
                clear_forwarded_calldata(st);
            }
            else if (st.forward_prefix_end > from) {
                st.forward_prefix_end = static_cast<uint16_t>(from);
            }
        }

        void wipe_mem_from_expr(
            Stage1State &st, uint16_t const dst_e,
            bool const keep_forwarded = false,
            size_t const min_preserve_prefix = 0) const noexcept
        {
            if (enable_router_templates && dst_e != STATIC_EXPR_INVALID &&
                expr_hi[dst_e] <= BOUND_SAFE_MAX) {
                BoundInt const d_lo = expr_lo[dst_e];
                size_t const min_c = std::max(
                    min_preserve_prefix,
                    static_cast<size_t>(std::min<BoundInt>(mem_bytes, d_lo)));
                for (size_t i = min_c; i < mem_bytes; ++i) {
                    st.mem[i] = SymByte{};
                }
                uint16_t b = STATIC_EXPR_INVALID;
                uint64_t rel = 0;
                bool const dec = decompose_sym_ptr(dst_e, b, rel);
                for (auto &ar : st.sym_arenas) {
                    if (ar.base_expr == STATIC_EXPR_INVALID ||
                        ar.cells.empty()) {
                        continue;
                    }
                    if (dec && b == ar.base_expr) {
                        for (size_t r = static_cast<size_t>(rel);
                             r < ar.cells.size();
                             ++r) {
                            ar.cells[r] = SymByte{};
                        }
                    }
                    else {
                        BoundInt const base_hi = expr_hi[ar.base_expr];
                        for (size_t r = 0; r < ar.cells.size(); ++r) {
                            if (base_hi > BOUND_SAFE_MAX ||
                                base_hi + r >= d_lo) {
                                ar.cells[r] = SymByte{};
                            }
                        }
                    }
                }
                if (!keep_forwarded) {
                    clear_forwarded_calldata(st);
                }
                else if (st.forward_prefix_end > min_c) {
                    st.forward_prefix_end = static_cast<uint16_t>(min_c);
                }
                return;
            }
            wipe_mem(st, 0, /*keep_forwarded=*/false);
        }

        uint16_t load_word_from_cells(
            SymByte const *const cells, size_t const cap, uint64_t const off)
        {
            bool const allow_partial_unknown =
                enable_router_templates &&
                mode != AnalyzeModeKind::DiscoverSelectors;
            if (off + 32 > cap) {
                return allow_partial_unknown ? opaque_unknown_id
                                             : STATIC_EXPR_INVALID;
            }
            // Fast path: aligned 32-byte word or all-INVALID word
            uint16_t const first = cells[off].expr;
            bool any_valid = false;
            bool any_invalid = false;
            bool aligned = (first != STATIC_EXPR_INVALID);
            bool all_const = true;
            for (uint8_t b = 0; b < 32; ++b) {
                auto const cell = cells[off + b];
                if (cell.expr == STATIC_EXPR_INVALID) {
                    any_invalid = true;
                    aligned = false;
                    all_const = false;
                    if (!allow_partial_unknown) {
                        return STATIC_EXPR_INVALID;
                    }
                }
                else {
                    any_valid = true;
                    if (cell.expr != first || cell.byte_idx != b) {
                        aligned = false;
                    }
                    if (!is_const(cell.expr)) {
                        all_const = false;
                    }
                }
            }
            if (!any_valid) {
                return allow_partial_unknown ? opaque_unknown_id
                                             : STATIC_EXPR_INVALID;
            }
            if (aligned && !any_invalid) {
                return first;
            }
            if (all_const && !any_invalid) {
                uint8_t buf[32]{};
                for (uint8_t b = 0; b < 32; ++b) {
                    auto const cell = cells[off + b];
                    auto const wb =
                        store_be_as<bytes32_t>(const_val(cell.expr));
                    buf[b] = wb.bytes[cell.byte_idx];
                }
                return make_const(load_be<uint256_t>(buf));
            }
            // Reconstruct packed runs via shift + mask + OR
            uint16_t acc = zero_id;
            uint8_t pos = 0;
            while (pos < 32) {
                uint16_t const e = cells[off + pos].expr;
                if (e == STATIC_EXPR_INVALID) {
                    uint8_t len = 1;
                    while (pos + len < 32 &&
                           cells[off + pos + len].expr == STATIC_EXPR_INVALID) {
                        ++len;
                    }
                    uint32_t const shl_bits = 8u * (32u - pos - len);
                    uint16_t part = opaque_unknown_id;
                    if (len < 32) {
                        uint256_t const mask =
                            (uint256_t{1} << (8u * len)) - 1u;
                        part = make_binary(
                            StaticExprOp::And, make_const(mask), part);
                    }
                    if (shl_bits > 0) {
                        part = make_binary(
                            StaticExprOp::Shl, make_const(shl_bits), part);
                    }
                    acc = make_binary(StaticExprOp::Or, acc, part);
                    pos = static_cast<uint8_t>(pos + len);
                    continue;
                }
                uint8_t const b0 = cells[off + pos].byte_idx;
                uint8_t len = 1;
                while (pos + len < 32 &&
                       cells[off + pos + len].expr == e &&
                       cells[off + pos + len].byte_idx == b0 + len) {
                    ++len;
                }
                uint32_t const shr_bits = 8u * (32u - b0 - len);
                uint32_t const shl_bits = 8u * (32u - pos - len);
                uint16_t part = e;
                if (shr_bits > 0) {
                    part = make_binary(
                        StaticExprOp::Shr, make_const(shr_bits), part);
                }
                if (len < 32) {
                    uint256_t const mask =
                        (uint256_t{1} << (8u * len)) - 1u;
                    part =
                        make_binary(StaticExprOp::And, make_const(mask), part);
                }
                if (shl_bits > 0) {
                    part = make_binary(
                        StaticExprOp::Shl, make_const(shl_bits), part);
                }
                acc = make_binary(StaticExprOp::Or, acc, part);
                pos = static_cast<uint8_t>(pos + len);
            }
            return acc;
        }

        uint16_t load_mem_word(Stage1State const &st, uint64_t const off)
        {
            return load_word_from_cells(st.mem.data(), mem_bytes, off);
        }

        uint16_t make_keccak_from_cells(
            SymByte const *const cells, size_t const cap, uint64_t const off,
            uint64_t const len)
        {
            if (len == 0) {
                auto const h = keccak256({});
                return make_const(load_be<uint256_t>(h.bytes));
            }
            if (len > MAX_KECCAK_LEN || off + len > cap) {
                return opaque_keccak_id;
            }
            bool all_const = true;
            for (uint64_t i = 0; i < len; ++i) {
                if (cells[off + i].expr == STATIC_EXPR_INVALID ||
                    is_nondet_expr(cells[off + i].expr)) {
                    return opaque_keccak_id;
                }
                if (!is_const(cells[off + i].expr)) {
                    all_const = false;
                }
            }
            if (all_const) {
                std::array<uint8_t, MAX_KECCAK_LEN> buf{};
                for (uint64_t i = 0; i < len; ++i) {
                    auto const cell = cells[off + i];
                    auto const wb =
                        store_be_as<bytes32_t>(const_val(cell.expr));
                    buf[i] = wb.bytes[cell.byte_idx];
                }
                auto const h = keccak256({buf.data(), static_cast<size_t>(len)});
                return make_const(load_be<uint256_t>(h.bytes));
            }

            if (sum.keccak_slices.size() + len > 0xFFFFu) {
                return opaque_keccak_id;
            }
            auto const start = static_cast<uint16_t>(sum.keccak_slices.size());
            uint16_t count = 0;
            uint64_t pos = 0;
            while (pos < len) {
                uint16_t const e = cells[off + pos].expr;
                uint8_t const b0 = cells[off + pos].byte_idx;
                uint8_t run = 1;
                while (pos + run < len && b0 + run <= 32 &&
                       cells[off + pos + run].expr == e &&
                       cells[off + pos + run].byte_idx == b0 + run) {
                    ++run;
                }
                sum.keccak_slices.push_back(StaticKeccakSlice{
                    .expr = e, .byte_off = b0, .byte_len = run});
                ++count;
                pos += run;
            }
            return push_node(StaticExprNode{
                .op = StaticExprOp::Keccak256, .a = start, .b = count});
        }

        uint16_t make_keccak_from_mem(
            Stage1State const &st, uint64_t const off, uint64_t const len)
        {
            return make_keccak_from_cells(st.mem.data(), mem_bytes, off, len);
        }

        void add_acct_effect(
            uint16_t const addr_expr, StaticAcctEffectKind const kind,
            uint16_t const extra = STATIC_EXPR_INVALID)
        {
            for (auto const &ex : sum.acct_effects) {
                if (ex.addr_expr == addr_expr && ex.kind == kind &&
                    ex.extra_expr == extra) {
                    return;
                }
            }
            sum.acct_effects.push_back(StaticAcctEffect{
                .addr_expr = addr_expr, .extra_expr = extra, .kind = kind});
        }

        void add_slot_effect(uint16_t const slot_expr, bool const is_write)
        {
            for (auto &ex : sum.slot_effects) {
                if (ex.slot_expr == slot_expr) {
                    if (is_write) {
                        ex.is_write = true;
                    }
                    else {
                        ex.is_read = true;
                    }
                    return;
                }
            }
            sum.slot_effects.push_back(StaticSlotEffect{
                .slot_expr = slot_expr,
                .is_read = !is_write,
                .is_write = is_write});
        }

        uint64_t compute_return_pc_sig(Stage1State const &st) const noexcept
        {
            uint64_t h = 0x9e3779b97f4a7c15ULL ^ st.stack.size();
            uint32_t const max_found = enable_router_templates ? 64u : 4u;
            uint32_t found = 0;
            for (size_t idx = st.stack.size();
                 idx > 0 && found < max_found;
                 --idx) {
                uint16_t const eid = st.stack[idx - 1];
                uint64_t v = 0;
                if (is_const_u64(eid, v) && v <= bytecode.size() &&
                    ir.jump_dests().contains(
                        static_cast<vm::compiler::byte_offset>(v))) {
                    h = fp_mix64(h ^ ((idx << 32) | v));
                    ++found;
                }
            }
            return h;
        }

        uint16_t build_path_guard_expr(Stage1State const &st)
        {
            if (!enable_router_templates ||
                mode == AnalyzeModeKind::DiscoverSelectors || !st.path_valid ||
                st.num_path_lits == 0u) {
                return STATIC_EXPR_INVALID;
            }
            uint16_t guard = STATIC_EXPR_INVALID;
            for (uint8_t k = 0; k < st.num_path_lits; ++k) {
                auto const &lit = st.path_lits[k];
                if (lit.expr == STATIC_EXPR_INVALID ||
                    is_nondet_expr(lit.expr)) {
                    continue;
                }
                uint16_t b = STATIC_EXPR_INVALID;
                if (lit.is_zero) {
                    b = make_unary(StaticExprOp::IsZero, lit.expr);
                }
                else if (expr_hi[lit.expr] <= 1u) {
                    b = lit.expr;
                }
                else {
                    b = make_unary(
                        StaticExprOp::IsZero,
                        make_unary(StaticExprOp::IsZero, lit.expr));
                }
                if (b == STATIC_EXPR_INVALID || is_const(b)) {
                    if (b != STATIC_EXPR_INVALID && const_val(b) == 0u) {
                        return zero_id;
                    }
                    continue;
                }
                guard = (guard == STATIC_EXPR_INVALID)
                            ? b
                            : make_binary(StaticExprOp::And, guard, b);
            }
            return guard;
        }

        void abort_path_or_mark_infinite(Stage1State const &st, bool &aborted_block)
        {
            if (mode == AnalyzeModeKind::DiscoverSelectors) {
                return;
            }
            uint16_t const g = build_path_guard_expr(st);
            if (enable_router_templates && g != STATIC_EXPR_INVALID &&
                sum.subcalls.size() < 64u) {
                StaticSubCallEffect poison{};
                poison.kind = StaticSubCallKind::Call;
                poison.pad = 0xFFu;
                poison.guard_expr = g;
                poison.target_expr = STATIC_EXPR_INVALID;
                sum.subcalls.push_back(poison);
                used_poison_abort = true;
                aborted_block = true;
                return;
            }
            sum.is_infinite = true;
            aborted_block = true;
        }

        [[nodiscard]] static bool states_subsumed(
            Stage1State const &dst, Stage1State const &src) noexcept
        {
            if (dst.stack != src.stack || dst.mem != src.mem ||
                dst.last_rds_expr != src.last_rds_expr ||
                dst.sym_arenas != src.sym_arenas) {
                return false;
            }
            if (!dst.has_forwarded_calldata != !src.has_forwarded_calldata) {
                if (src.has_forwarded_calldata) {
                    return false;
                }
            }
            else if (
                dst.has_forwarded_calldata &&
                (dst.forward_dest_expr != src.forward_dest_expr ||
                 dst.forward_src_off != src.forward_src_off ||
                 dst.forward_prefix_end != src.forward_prefix_end ||
                 dst.forward_src_expr != src.forward_src_expr ||
                 dst.forward_len_expr != src.forward_len_expr)) {
                return false;
            }
            if (src.saw_arbitrary_write_or_call &&
                !dst.saw_arbitrary_write_or_call) {
                return false;
            }
            if (src.saw_keccak_sstore && !dst.saw_keccak_sstore) {
                return false;
            }
            if (src.saw_loop_join && !dst.saw_loop_join) {
                return false;
            }
            if ((src.const_written_mask & ~dst.const_written_mask) != 0ULL) {
                return false;
            }
            for (size_t c = 0; c < dst.call_site_visits.size(); ++c) {
                if (src.call_site_visits[c] > dst.call_site_visits[c]) {
                    return false;
                }
            }
            return true;
        }

        [[nodiscard]] static bool is_complementary_diamond(
            Stage1State const &dst, Stage1State const &src,
            uint8_t &out_diff_idx) noexcept
        {
            if (dst.stack.size() != src.stack.size() || !dst.path_valid ||
                !src.path_valid || dst.num_path_lits != src.num_path_lits ||
                dst.num_path_lits == 0u) {
                return false;
            }
            uint8_t diffs = 0u;
            uint8_t diff_idx = 0u;
            for (uint8_t k = 0; k < dst.num_path_lits; ++k) {
                if (!(dst.path_lits[k] == src.path_lits[k])) {
                    if (dst.path_lits[k].expr != src.path_lits[k].expr ||
                        dst.path_lits[k].is_zero == src.path_lits[k].is_zero) {
                        return false;
                    }
                    ++diffs;
                    diff_idx = k;
                    if (diffs > 1u) {
                        return false;
                    }
                }
            }
            if (diffs != 1u) {
                return false;
            }
            out_diff_idx = diff_idx;
            return true;
        }

        bool merge_diamond_into(
            Stage1State &dst, Stage1State const &src, uint8_t const diff_idx)
        {
            uint16_t const cond = dst.path_lits[diff_idx].expr;
            bool const dst_is_zero = dst.path_lits[diff_idx].is_zero;
            bool value_changed = false;

            for (size_t i = 0; i < dst.stack.size(); ++i) {
                if (dst.stack[i] != src.stack[i]) {
                    uint16_t merged = STATIC_EXPR_INVALID;
                    if (dst.stack[i] != STATIC_EXPR_INVALID &&
                        src.stack[i] != STATIC_EXPR_INVALID) {
                        uint16_t const v_nz =
                            dst_is_zero ? src.stack[i] : dst.stack[i];
                        uint16_t const v_z =
                            dst_is_zero ? dst.stack[i] : src.stack[i];
                        merged = make_ternary(
                            StaticExprOp::Select, cond, v_nz, v_z);
                    }
                    if (dst.stack[i] != merged) {
                        dst.stack[i] = merged;
                        value_changed = true;
                    }
                }
            }

            for (size_t i = 0; i < mem_bytes; ++i) {
                if (!(dst.mem[i] == src.mem[i])) {
                    SymByte merged{};
                    if (dst.mem[i].expr != STATIC_EXPR_INVALID &&
                        src.mem[i].expr != STATIC_EXPR_INVALID &&
                        dst.mem[i].byte_idx == src.mem[i].byte_idx) {
                        uint16_t const e_nz =
                            dst_is_zero ? src.mem[i].expr : dst.mem[i].expr;
                        uint16_t const e_z =
                            dst_is_zero ? dst.mem[i].expr : src.mem[i].expr;
                        uint16_t const sel_e = make_ternary(
                            StaticExprOp::Select, cond, e_nz, e_z);
                        if (sel_e != STATIC_EXPR_INVALID) {
                            merged = SymByte{
                                .expr = sel_e, .byte_idx = dst.mem[i].byte_idx};
                        }
                    }
                    if (!(dst.mem[i] == merged)) {
                        dst.mem[i] = merged;
                        value_changed = true;
                    }
                }
            }

            if (dst.last_rds_expr != src.last_rds_expr) {
                uint16_t merged_rds = STATIC_EXPR_INVALID;
                if (dst.last_rds_expr != STATIC_EXPR_INVALID &&
                    src.last_rds_expr != STATIC_EXPR_INVALID) {
                    uint16_t const r_nz =
                        dst_is_zero ? src.last_rds_expr : dst.last_rds_expr;
                    uint16_t const r_z =
                        dst_is_zero ? dst.last_rds_expr : src.last_rds_expr;
                    merged_rds =
                        make_ternary(StaticExprOp::Select, cond, r_nz, r_z);
                }
                if (dst.last_rds_expr != merged_rds) {
                    dst.last_rds_expr = merged_rds;
                    value_changed = true;
                }
            }

            for (auto &dar : dst.sym_arenas) {
                if (dar.base_expr == STATIC_EXPR_INVALID) {
                    continue;
                }
                SymRelArena const *sar = find_sym_arena(src, dar.base_expr);
                if (sar == nullptr || sar->cells.size() != dar.cells.size()) {
                    dar.base_expr = STATIC_EXPR_INVALID;
                    dar.cells.clear();
                    value_changed = true;
                }
                else {
                    for (size_t i = 0; i < dar.cells.size(); ++i) {
                        if (!(dar.cells[i] == sar->cells[i])) {
                            SymByte merged{};
                            if (dar.cells[i].expr != STATIC_EXPR_INVALID &&
                                sar->cells[i].expr != STATIC_EXPR_INVALID &&
                                dar.cells[i].byte_idx ==
                                    sar->cells[i].byte_idx) {
                                uint16_t const e_nz = dst_is_zero
                                                          ? sar->cells[i].expr
                                                          : dar.cells[i].expr;
                                uint16_t const e_z = dst_is_zero
                                                         ? dar.cells[i].expr
                                                         : sar->cells[i].expr;
                                uint16_t const sel_e = make_ternary(
                                    StaticExprOp::Select, cond, e_nz, e_z);
                                if (sel_e != STATIC_EXPR_INVALID) {
                                    merged = SymByte{
                                        .expr = sel_e,
                                        .byte_idx = dar.cells[i].byte_idx};
                                }
                            }
                            if (!(dar.cells[i] == merged)) {
                                dar.cells[i] = merged;
                                value_changed = true;
                            }
                        }
                    }
                }
            }

            if (dst.has_forwarded_calldata) {
                if (!src.has_forwarded_calldata ||
                    dst.forward_dest_expr != src.forward_dest_expr ||
                    dst.forward_src_off != src.forward_src_off ||
                    dst.forward_src_expr != src.forward_src_expr ||
                    dst.forward_len_expr != src.forward_len_expr) {
                    clear_forwarded_calldata(dst);
                    value_changed = true;
                }
                else if (dst.forward_prefix_end > src.forward_prefix_end) {
                    dst.forward_prefix_end = src.forward_prefix_end;
                    value_changed = true;
                }
            }
            if (!dst.saw_arbitrary_write_or_call &&
                src.saw_arbitrary_write_or_call) {
                dst.saw_arbitrary_write_or_call = true;
                value_changed = true;
            }
            if (!dst.saw_keccak_sstore && src.saw_keccak_sstore) {
                dst.saw_keccak_sstore = true;
                value_changed = true;
            }
            if (!dst.saw_loop_join && src.saw_loop_join) {
                dst.saw_loop_join = true;
                value_changed = true;
            }
            if ((src.const_written_mask & ~dst.const_written_mask) != 0ULL) {
                dst.const_written_mask |= src.const_written_mask;
                value_changed = true;
            }
            for (size_t c = 0; c < dst.call_site_visits.size(); ++c) {
                if (src.call_site_visits[c] > dst.call_site_visits[c]) {
                    dst.call_site_visits[c] = src.call_site_visits[c];
                    value_changed = true;
                }
            }

            for (uint8_t k = diff_idx; k + 1u < dst.num_path_lits; ++k) {
                dst.path_lits[k] = dst.path_lits[k + 1u];
            }
            --dst.num_path_lits;
            return value_changed;
        }

        bool join_into(Stage1State &dst, Stage1State const &src)
        {
            if (dst.stack.size() != src.stack.size()) {
                return false;
            }
            bool changed = false;
            if (!dst.saw_loop_join) {
                dst.saw_loop_join = true;
                changed = true;
            }
            for (size_t i = 0; i < dst.stack.size(); ++i) {
                if (dst.stack[i] != src.stack[i] &&
                    dst.stack[i] != STATIC_EXPR_INVALID) {
                    dst.stack[i] = STATIC_EXPR_INVALID;
                    changed = true;
                }
            }

            bool widened_fmp = false;
            size_t fmp_wipe_from = mem_bytes;
            if (enable_router_templates &&
                mode != AnalyzeModeKind::DiscoverSelectors &&
                mem_bytes >= 0x60u) {
                uint16_t const dst_fmp =
                    load_word_from_cells(dst.mem.data(), mem_bytes, 0x40u);
                uint16_t const src_fmp =
                    load_word_from_cells(src.mem.data(), mem_bytes, 0x40u);
                if (dst_fmp != STATIC_EXPR_INVALID &&
                    src_fmp != STATIC_EXPR_INVALID && dst_fmp != src_fmp &&
                    expr_lo[dst_fmp] >= 0x80u &&
                    expr_hi[dst_fmp] <= BOUND_SAFE_MAX &&
                    expr_lo[src_fmp] >= 0x80u &&
                    expr_hi[src_fmp] <= BOUND_SAFE_MAX) {
                    if (sum.exprs[dst_fmp].op == StaticExprOp::OpaqueSym &&
                        !is_nondet_expr(dst_fmp) &&
                        expr_hi[dst_fmp] >= WIDENED_FMP_HI &&
                        expr_lo[dst_fmp] <= expr_lo[src_fmp]) {
                        widened_fmp = true;
                        fmp_wipe_from = static_cast<size_t>(
                            std::min<BoundInt>(mem_bytes, expr_lo[dst_fmp]));
                    }
                    else {
                        BoundInt const min_lo =
                            std::min(expr_lo[dst_fmp], expr_lo[src_fmp]);
                        uint16_t const w_fmp =
                            make_opaque_sym(min_lo, WIDENED_FMP_HI);
                        if (w_fmp != STATIC_EXPR_INVALID) {
                            widened_fmp = true;
                            fmp_wipe_from = static_cast<size_t>(
                                std::min<BoundInt>(mem_bytes, min_lo));
                            for (uint8_t b = 0; b < 32u; ++b) {
                                SymByte const cell{.expr = w_fmp, .byte_idx = b};
                                if (!(dst.mem[0x40u + b] == cell)) {
                                    dst.mem[0x40u + b] = cell;
                                    changed = true;
                                }
                            }
                            if (dst.sym_arenas[0].base_expr != w_fmp ||
                                dst.sym_arenas[1].base_expr !=
                                    STATIC_EXPR_INVALID) {
                                dst.sym_arenas[0].base_expr = w_fmp;
                                dst.sym_arenas[0].cells.assign(
                                    SYM_REL_MEM_BYTES, SymByte{});
                                dst.sym_arenas[1].base_expr =
                                    STATIC_EXPR_INVALID;
                                dst.sym_arenas[1].cells.clear();
                                changed = true;
                            }
                        }
                    }
                }
            }

            for (size_t i = 0; i < mem_bytes; ++i) {
                if (widened_fmp && i >= 0x40u && i < 0x60u) {
                    continue;
                }
                if (widened_fmp && i >= fmp_wipe_from) {
                    if (dst.mem[i].expr != STATIC_EXPR_INVALID) {
                        dst.mem[i] = SymByte{};
                        changed = true;
                    }
                    continue;
                }
                if (!(dst.mem[i] == src.mem[i]) &&
                    dst.mem[i].expr != STATIC_EXPR_INVALID) {
                    dst.mem[i] = SymByte{};
                    changed = true;
                }
            }
            if (dst.last_rds_expr != src.last_rds_expr &&
                dst.last_rds_expr != STATIC_EXPR_INVALID) {
                dst.last_rds_expr = STATIC_EXPR_INVALID;
                changed = true;
            }
            if (widened_fmp) {
                for (auto &dar : dst.sym_arenas) {
                    for (size_t i = 0; i < dar.cells.size(); ++i) {
                        if (dar.cells[i].expr != STATIC_EXPR_INVALID) {
                            dar.cells[i] = SymByte{};
                            changed = true;
                        }
                    }
                }
            }
            else {
                for (auto &dar : dst.sym_arenas) {
                    if (dar.base_expr == STATIC_EXPR_INVALID) {
                        continue;
                    }
                    SymRelArena const *sar = find_sym_arena(src, dar.base_expr);
                    if (sar == nullptr ||
                        sar->cells.size() != dar.cells.size()) {
                        dar.base_expr = STATIC_EXPR_INVALID;
                        dar.cells.clear();
                        changed = true;
                    }
                    else {
                        for (size_t i = 0; i < dar.cells.size(); ++i) {
                            if (!(dar.cells[i] == sar->cells[i]) &&
                                dar.cells[i].expr != STATIC_EXPR_INVALID) {
                                dar.cells[i] = SymByte{};
                                changed = true;
                            }
                        }
                    }
                }
            }
            if (dst.has_forwarded_calldata) {
                if (!src.has_forwarded_calldata ||
                    dst.forward_dest_expr != src.forward_dest_expr ||
                    dst.forward_src_off != src.forward_src_off ||
                    dst.forward_src_expr != src.forward_src_expr ||
                    dst.forward_len_expr != src.forward_len_expr ||
                    (widened_fmp &&
                     (dst.forward_dest_expr == STATIC_EXPR_INVALID ||
                      expr_hi[dst.forward_dest_expr] > fmp_wipe_from))) {
                    clear_forwarded_calldata(dst);
                    changed = true;
                }
                else if (dst.forward_prefix_end > src.forward_prefix_end) {
                    dst.forward_prefix_end = src.forward_prefix_end;
                    changed = true;
                }
                else if (widened_fmp && dst.forward_prefix_end > fmp_wipe_from) {
                    dst.forward_prefix_end =
                        static_cast<uint16_t>(fmp_wipe_from);
                    changed = true;
                }
            }
            if (!dst.saw_arbitrary_write_or_call &&
                src.saw_arbitrary_write_or_call) {
                dst.saw_arbitrary_write_or_call = true;
                changed = true;
            }
            if (!dst.saw_keccak_sstore && src.saw_keccak_sstore) {
                dst.saw_keccak_sstore = true;
                changed = true;
            }
            if ((src.const_written_mask & ~dst.const_written_mask) != 0ULL) {
                dst.const_written_mask |= src.const_written_mask;
                changed = true;
            }
            for (size_t c = 0; c < dst.call_site_visits.size(); ++c) {
                if (src.call_site_visits[c] > dst.call_site_visits[c]) {
                    dst.call_site_visits[c] = src.call_site_visits[c];
                    changed = true;
                }
            }
            if (dst.path_valid && dst.num_path_lits > 0u) {
                changed = true;
            }
            dst.path_valid = false;
            dst.num_path_lits = 0u;
            return changed;
        }

        void run()
        {
            if (ir.blocks().empty()) {
                return;
            }

            size_t const max_states =
                enable_router_templates ? MAX_STAGE1_ROUTER_STATES
                                        : MAX_STAGE1_BASE_STATES;
            size_t const max_steps =
                enable_router_templates ? MAX_STAGE1_ROUTER_STEPS
                                        : MAX_STAGE1_BASE_STEPS;
            uint8_t const max_gen =
                (enable_router_templates &&
                 mode != AnalyzeModeKind::DiscoverSelectors)
                    ? ((cd_spec != nullptr && cd_spec->active) ? 12u : 6u)
                    : 1u;
            bool const use_rpo_pq =
                enable_router_templates && rpo_ranks != nullptr &&
                mode != AnalyzeModeKind::DiscoverSelectors;

            Stage1State init{};
            init.mem.assign(
                mem_bytes, SymByte{.expr = zero_id, .byte_idx = 31});
            init.last_rds_expr = zero_id;

            struct BaseKey
            {
                uint32_t block_id;
                uint64_t ret_sig;
                bool operator==(BaseKey const &) const noexcept = default;
            };
            struct BaseKeyHash
            {
                size_t operator()(BaseKey const &k) const noexcept
                {
                    return fp_mix64(
                        k.ret_sig ^ (static_cast<uint64_t>(k.block_id) << 32));
                }
            };

            struct StateKey
            {
                uint32_t block_id;
                uint64_t ret_sig;
                uint8_t gen{0};
                bool operator==(StateKey const &) const noexcept = default;
            };
            struct StateKeyHash
            {
                size_t operator()(StateKey const &k) const noexcept
                {
                    return fp_mix64(
                        k.ret_sig ^ (static_cast<uint64_t>(k.block_id) << 32) ^
                        (static_cast<uint64_t>(k.gen) * 0x9e3779b97f4a7c15ULL));
                }
            };

            struct PqItem
            {
                uint32_t rpo;
                uint32_t seq;
                StateKey key;
                bool operator>(PqItem const &o) const noexcept
                {
                    return rpo != o.rpo ? (rpo > o.rpo) : (seq > o.seq);
                }
            };

            ankerl::unordered_dense::map<StateKey, Stage1State, StateKeyHash>
                states{};
            ankerl::unordered_dense::map<BaseKey, uint8_t, BaseKeyHash>
                gen_counts{};
            std::vector<StateKey> worklist{};
            size_t worklist_head = 0;
            std::priority_queue<PqItem, std::vector<PqItem>, std::greater<PqItem>>
                rpo_pq{};
            uint32_t pq_seq = 0;
            ankerl::unordered_dense::set<StateKey, StateKeyHash> in_queue{};

            auto const push_queue = [&](StateKey const &key) {
                if (in_queue.contains(key)) {
                    return;
                }
                in_queue.insert(key);
                if (use_rpo_pq) {
                    rpo_pq.push(
                        PqItem{(*rpo_ranks)[key.block_id], pq_seq++, key});
                }
                else {
                    worklist.push_back(key);
                }
            };

            auto const queue_nonempty = [&]() noexcept {
                return use_rpo_pq ? !rpo_pq.empty()
                                  : (worklist_head < worklist.size());
            };

            auto const pop_queue = [&]() -> StateKey {
                StateKey k{};
                if (use_rpo_pq) {
                    k = rpo_pq.top().key;
                    rpo_pq.pop();
                }
                else if (mode == AnalyzeModeKind::DiscoverSelectors) {
                    k = worklist[worklist_head++];
                }
                else {
                    k = worklist.back();
                    worklist.pop_back();
                }
                in_queue.erase(k);
                return k;
            };

            uint32_t active_cur_bid = UINT32_MAX;
            auto const enqueue = [&](uint32_t const bid,
                                     Stage1State const &st) -> bool {
                if (bid >= ir.blocks().size()) {
                    sum.is_infinite = true;
                    return false;
                }
                uint64_t const rsig = compute_return_pc_sig(st);
                BaseKey const bkey{bid, rsig};
                uint8_t &cnt = gen_counts[bkey];

                for (uint8_t g = 0; g < cnt; ++g) {
                    StateKey const gk{bid, rsig, g};
                    auto &dst = states.at(gk);
                    if (dst_mismatch_stack(dst, st)) {
                        sum.is_infinite = true;
                        return false;
                    }
                    if (enable_router_templates &&
                        mode != AnalyzeModeKind::DiscoverSelectors) {
                        uint8_t diff_idx = 0;
                        if (is_complementary_diamond(dst, st, diff_idx)) {
                            bool const val_chg =
                                merge_diamond_into(dst, st, diff_idx);
                            if (val_chg || !in_queue.contains(gk)) {
                                push_queue(gk);
                            }
                            return true;
                        }
                    }
                    if (states_subsumed(dst, st)) {
                        if (!enable_router_templates || !dst.path_valid ||
                            dst.num_path_lits == 0u) {
                            return true;
                        }
                        if (!st.path_valid) {
                            dst.path_valid = false;
                            dst.num_path_lits = 0u;
                            if (!in_queue.contains(gk)) {
                                push_queue(gk);
                            }
                            return true;
                        }
                        uint8_t out_k = 0u;
                        for (uint8_t k = 0; k < dst.num_path_lits; ++k) {
                            for (uint8_t j = 0; j < st.num_path_lits; ++j) {
                                if (dst.path_lits[k] == st.path_lits[j]) {
                                    dst.path_lits[out_k++] = dst.path_lits[k];
                                    break;
                                }
                            }
                        }
                        if (out_k < dst.num_path_lits) {
                            dst.num_path_lits = out_k;
                            if (!in_queue.contains(gk)) {
                                push_queue(gk);
                            }
                        }
                        return true;
                    }
                }

                bool const is_back_edge =
                    use_rpo_pq && active_cur_bid < ir.blocks().size() &&
                    (*rpo_ranks)[bid] <= (*rpo_ranks)[active_cur_bid];
                uint8_t const eff_max_gen =
                    (is_back_edge && (cd_spec == nullptr || !cd_spec->active))
                        ? std::min<uint8_t>(max_gen, 2u)
                        : ((states.size() >= (max_states * 3u) / 4u &&
                            (cd_spec == nullptr || !cd_spec->active))
                               ? std::min<uint8_t>(max_gen, 1u)
                               : max_gen);

                if (cnt < eff_max_gen) {
                    if (states.size() >= max_states) {
                        sum.is_infinite = true;
                        return false;
                    }
                    StateKey const nk{bid, rsig, cnt++};
                    states.emplace(nk, st);
                    push_queue(nk);
                    return true;
                }

                StateKey const wk{bid, rsig, static_cast<uint8_t>(cnt - 1u)};
                auto &wdst = states.at(wk);
                if (dst_mismatch_stack(wdst, st)) {
                    sum.is_infinite = true;
                    return false;
                }
                if (join_into(wdst, st)) {
                    push_queue(wk);
                }
                return true;
            };

            (void)enqueue(0u, init);
            Stage1State st{};

            size_t steps = 0;
            while (queue_nonempty()) {
                if (sum.is_infinite && mode != AnalyzeModeKind::DiscoverSelectors) {
                    break;
                }
                if (++steps > max_steps) {
                    sum.is_infinite = true;
                    break;
                }

                StateKey const cur_key = pop_queue();
                uint32_t const cur_bid = cur_key.block_id;
                active_cur_bid = cur_bid;
                st = states.at(cur_key);
                auto const &blk = ir.blocks()[cur_bid];
                bool aborted_block = false;

                auto const pop1 = [&]() -> uint16_t {
                    if (st.stack.empty()) {
                        aborted_block = true;
                        return STATIC_EXPR_INVALID;
                    }
                    uint16_t const v = st.stack.back();
                    st.stack.pop_back();
                    return v;
                };

                for (Instruction const &ins : blk.instrs) {
                    if (aborted_block) {
                        break;
                    }
                    if (st.stack.size() < ins.stack_args()) {
                        // Stack underflow reverts the frame cleanly with 0
                        // further state effects!
                        aborted_block = true;
                        break;
                    }

                    switch (ins.opcode()) {
                    case OpCode::Push:
                        st.stack.push_back(make_const(ins.immediate_value()));
                        break;
                    case OpCode::Pop:
                        (void)pop1();
                        break;
                    case OpCode::Dup:
                    case OpCode::DupN: {
                        uint8_t const n = ins.index();
                        st.stack.push_back(st.stack[st.stack.size() - n]);
                        break;
                    }
                    case OpCode::Swap:
                    case OpCode::SwapN: {
                        uint8_t const n = ins.index();
                        std::swap(
                            st.stack.back(),
                            st.stack[st.stack.size() - 1u - n]);
                        break;
                    }
                    case OpCode::Exchange: {
                        auto const [n, m] = ins.exchange_indices();
                        std::swap(
                            st.stack[st.stack.size() - 1u - n],
                            st.stack[st.stack.size() - 1u - m]);
                        break;
                    }
                    case OpCode::Add: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Add, a, b));
                        break;
                    }
                    case OpCode::Mul: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Mul, a, b));
                        break;
                    }
                    case OpCode::Sub: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Sub, a, b));
                        break;
                    }
                    case OpCode::Div: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Div, a, b));
                        break;
                    }
                    case OpCode::SDiv: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::SDiv, a, b));
                        break;
                    }
                    case OpCode::Mod: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Mod, a, b));
                        break;
                    }
                    case OpCode::SMod: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::SMod, a, b));
                        break;
                    }
                    case OpCode::AddMod: {
                        auto const a = pop1(), b = pop1(), c = pop1();
                        st.stack.push_back(
                            make_ternary(StaticExprOp::AddMod, a, b, c));
                        break;
                    }
                    case OpCode::MulMod: {
                        auto const a = pop1(), b = pop1(), c = pop1();
                        st.stack.push_back(
                            make_ternary(StaticExprOp::MulMod, a, b, c));
                        break;
                    }
                    case OpCode::Exp: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Exp, a, b));
                        break;
                    }
                    case OpCode::SignExtend: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(
                            make_binary(StaticExprOp::SignExtend, a, b));
                        break;
                    }
                    case OpCode::Lt: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Lt, a, b));
                        break;
                    }
                    case OpCode::Gt: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Gt, a, b));
                        break;
                    }
                    case OpCode::SLt: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::SLt, a, b));
                        break;
                    }
                    case OpCode::SGt: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::SGt, a, b));
                        break;
                    }
                    case OpCode::Eq: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Eq, a, b));
                        break;
                    }
                    case OpCode::IsZero: {
                        auto const a = pop1();
                        st.stack.push_back(make_unary(StaticExprOp::IsZero, a));
                        break;
                    }
                    case OpCode::And: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::And, a, b));
                        break;
                    }
                    case OpCode::Or: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Or, a, b));
                        break;
                    }
                    case OpCode::XOr: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::XOr, a, b));
                        break;
                    }
                    case OpCode::Not: {
                        auto const a = pop1();
                        st.stack.push_back(make_unary(StaticExprOp::Not, a));
                        break;
                    }
                    case OpCode::Byte: {
                        auto const a = pop1(), b = pop1();
                        st.stack.push_back(make_binary(StaticExprOp::Byte, a, b));
                        break;
                    }
                    case OpCode::Shl: {
                        auto const shift = pop1(), val = pop1();
                        st.stack.push_back(
                            make_binary(StaticExprOp::Shl, shift, val));
                        break;
                    }
                    case OpCode::Shr: {
                        auto const shift = pop1(), val = pop1();
                        st.stack.push_back(
                            make_binary(StaticExprOp::Shr, shift, val));
                        break;
                    }
                    case OpCode::Sar: {
                        auto const shift = pop1(), val = pop1();
                        st.stack.push_back(
                            make_binary(StaticExprOp::Sar, shift, val));
                        break;
                    }
                    case OpCode::Clz: {
                        auto const a = pop1();
                        st.stack.push_back(make_unary(StaticExprOp::Clz, a));
                        break;
                    }
                    case OpCode::Sha3: {
                        auto const off_e = pop1(), len_e = pop1();
                        uint64_t off = 0, len = 0;
                        uint16_t sym_b = STATIC_EXPR_INVALID;
                        uint64_t sym_r = 0;
                        if (is_const_u64(off_e, off) &&
                            is_const_u64(len_e, len)) {
                            st.stack.push_back(
                                make_keccak_from_mem(st, off, len));
                        }
                        else if (
                            is_const_u64(len_e, len) &&
                            decompose_sym_ptr(off_e, sym_b, sym_r)) {
                            if (SymRelArena const *ar =
                                    find_sym_arena(st, sym_b);
                                ar != nullptr) {
                                st.stack.push_back(make_keccak_from_cells(
                                    ar->cells.data(),
                                    ar->cells.size(),
                                    sym_r,
                                    len));
                            }
                            else {
                                st.stack.push_back(
                                    len == 0u ? make_const(load_be<uint256_t>(
                                                    keccak256({}).bytes))
                                              : opaque_keccak_id);
                            }
                        }
                        else if (is_const_u64(len_e, len)) {
                            st.stack.push_back(
                                len == 0u
                                    ? make_const(
                                          load_be<uint256_t>(keccak256({}).bytes))
                                    : opaque_keccak_id);
                        }
                        else {
                            st.stack.push_back(STATIC_EXPR_INVALID);
                        }
                        break;
                    }
                    case OpCode::Address:
                        st.stack.push_back(make_nullary(StaticExprOp::SelfAddress));
                        break;
                    case OpCode::Origin:
                        st.stack.push_back(make_nullary(StaticExprOp::Origin));
                        break;
                    case OpCode::Caller:
                        st.stack.push_back(make_nullary(StaticExprOp::Caller));
                        break;
                    case OpCode::CallValue:
                        st.stack.push_back(make_nullary(StaticExprOp::CallValue));
                        break;
                    case OpCode::CallDataLoad: {
                        auto const off_e = pop1();
                        st.stack.push_back(make_calldataload(off_e));
                        break;
                    }
                    case OpCode::CallDataSize:
                        st.stack.push_back(make_nullary(StaticExprOp::CallDataSize));
                        break;
                    case OpCode::CodeSize:
                        st.stack.push_back(make_nullary(StaticExprOp::CodeSize));
                        break;
                    case OpCode::Coinbase:
                        st.stack.push_back(make_nullary(StaticExprOp::Coinbase));
                        break;
                    case OpCode::Timestamp:
                        st.stack.push_back(make_nullary(StaticExprOp::Timestamp));
                        break;
                    case OpCode::Number:
                        st.stack.push_back(make_nullary(StaticExprOp::Number));
                        break;
                    case OpCode::Difficulty:
                        st.stack.push_back(make_nullary(StaticExprOp::PrevRandao));
                        break;
                    case OpCode::GasLimit:
                        st.stack.push_back(make_nullary(StaticExprOp::GasLimit));
                        break;
                    case OpCode::ChainId:
                        st.stack.push_back(make_nullary(StaticExprOp::ChainId));
                        break;
                    case OpCode::BaseFee:
                        st.stack.push_back(make_nullary(StaticExprOp::BaseFee));
                        break;
                    case OpCode::Pc:
                        st.stack.push_back(make_const(uint256_t{ins.pc()}));
                        break;
                    case OpCode::ReturnDataSize:
                        if (enable_router_templates &&
                            mode != AnalyzeModeKind::DiscoverSelectors) {
                            st.stack.push_back(st.last_rds_expr);
                        }
                        else {
                            st.stack.push_back(STATIC_EXPR_INVALID);
                        }
                        break;
                    case OpCode::GasPrice:
                    case OpCode::MSize:
                    case OpCode::Gas:
                    case OpCode::BlobBaseFee:
                    case OpCode::SlotNum:
                        st.stack.push_back(STATIC_EXPR_INVALID);
                        break;
                    case OpCode::BlobHash:
                    case OpCode::TLoad:
                        (void)pop1();
                        st.stack.push_back(STATIC_EXPR_INVALID);
                        break;
                    case OpCode::TStore:
                        (void)pop1();
                        (void)pop1();
                        break;
                    case OpCode::Log: {
                        uint8_t const n = ins.stack_args();
                        for (uint8_t k = 0; k < n; ++k) {
                            (void)pop1();
                        }
                        break;
                    }
                    case OpCode::Balance: {
                        auto const addr_e = pop1();
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            if (addr_e == STATIC_EXPR_INVALID ||
                                is_nondet_expr(addr_e)) {
                                abort_path_or_mark_infinite(st, aborted_block);
                                break;
                            }
                            add_acct_effect(
                                addr_e, StaticAcctEffectKind::ExactBalanceRead);
                        }
                        st.stack.push_back(STATIC_EXPR_INVALID);
                        break;
                    }
                    case OpCode::SelfBalance: {
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            add_acct_effect(
                                make_nullary(StaticExprOp::SelfAddress),
                                StaticAcctEffectKind::ExactBalanceRead);
                        }
                        st.stack.push_back(STATIC_EXPR_INVALID);
                        break;
                    }
                    case OpCode::ExtCodeSize:
                    case OpCode::ExtCodeHash: {
                        auto const addr_e = pop1();
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            if (addr_e == STATIC_EXPR_INVALID ||
                                is_nondet_expr(addr_e)) {
                                abort_path_or_mark_infinite(st, aborted_block);
                                break;
                            }
                            add_acct_effect(
                                addr_e, StaticAcctEffectKind::MetaRead);
                        }
                        st.stack.push_back(STATIC_EXPR_INVALID);
                        break;
                    }
                    case OpCode::ExtCodeCopy: {
                        auto const addr_e = pop1();
                        auto const dst_e = pop1();
                        (void)pop1();
                        auto const len_e = pop1();
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            if (addr_e == STATIC_EXPR_INVALID ||
                                is_nondet_expr(addr_e)) {
                                abort_path_or_mark_infinite(st, aborted_block);
                                break;
                            }
                            add_acct_effect(
                                addr_e, StaticAcctEffectKind::MetaRead);
                        }
                        uint64_t dst = 0, len = 0;
                        if (is_const_u64(len_e, len) && len == 0) {
                            // no-op
                        }
                        else if (
                            is_const_u64(dst_e, dst) &&
                            is_const_u64(len_e, len)) {
                            for (uint64_t i = 0;
                                 i < len && dst + i < mem_bytes;
                                 ++i) {
                                st.mem[dst + i] = SymByte{};
                            }
                            invalidate_sym_arenas_for_const_write(st, dst, len);
                            if (st.has_forwarded_calldata &&
                                (st.forward_dest_expr == STATIC_EXPR_INVALID ||
                                 dst + len > expr_lo[st.forward_dest_expr])) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else {
                            wipe_mem_from_expr(st, dst_e);
                        }
                        break;
                    }
                    case OpCode::BlockHash: {
                        auto const bn_e = pop1();
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            add_acct_effect(
                                make_const(address_to_u256(BLOCK_HISTORY_ADDRESS)),
                                StaticAcctEffectKind::BlockHashRead,
                                bn_e);
                        }
                        st.stack.push_back(STATIC_EXPR_INVALID);
                        break;
                    }
                    case OpCode::MLoad: {
                        auto const off_e = pop1();
                        uint64_t off = 0;
                        uint16_t sym_b = STATIC_EXPR_INVALID;
                        uint64_t sym_r = 0;
                        if (is_const_u64(off_e, off)) {
                            st.stack.push_back(load_mem_word(st, off));
                        }
                        else if (decompose_sym_ptr(off_e, sym_b, sym_r)) {
                            if (SymRelArena const *ar =
                                    find_sym_arena(st, sym_b);
                                ar != nullptr) {
                                st.stack.push_back(load_word_from_cells(
                                    ar->cells.data(), ar->cells.size(), sym_r));
                            }
                            else {
                                st.stack.push_back(
                                    (enable_router_templates &&
                                     mode != AnalyzeModeKind::DiscoverSelectors)
                                        ? opaque_unknown_id
                                        : STATIC_EXPR_INVALID);
                            }
                        }
                        else {
                            st.stack.push_back(STATIC_EXPR_INVALID);
                        }
                        break;
                    }
                    case OpCode::MStore: {
                        auto const off_e = pop1(), val_e = pop1();
                        uint64_t off = 0;
                        uint16_t sym_b = STATIC_EXPR_INVALID;
                        uint64_t sym_r = 0;
                        if (is_const_u64(off_e, off) && off <= 1'048'576u) {
                            for (uint8_t b = 0; b < 32; ++b) {
                                if (off + b < mem_bytes) {
                                    st.mem[off + b] =
                                        (val_e == STATIC_EXPR_INVALID)
                                            ? SymByte{}
                                            : SymByte{
                                                  .expr = val_e, .byte_idx = b};
                                }
                            }
                            invalidate_sym_arenas_for_const_write(st, off, 32u);
                            if (st.has_forwarded_calldata &&
                                (st.forward_dest_expr == STATIC_EXPR_INVALID ||
                                 off + 32u > expr_lo[st.forward_dest_expr])) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else if (
                            decompose_sym_ptr(off_e, sym_b, sym_r) &&
                            sym_r + 32u <= SYM_REL_MEM_BYTES) {
                            bool const keep_fwd =
                                is_at_or_past_forwarded_end(st, off_e);
                            size_t const min_pres =
                                (keep_fwd && val_e == zero_id)
                                    ? static_cast<size_t>(st.forward_prefix_end)
                                    : 0u;
                            invalidate_other_arenas_for_sym_write(
                                st, sym_b, sym_r, 32u, min_pres);
                            SymRelArena *ar = alloc_sym_arena(st, sym_b);
                            for (uint8_t b = 0; b < 32; ++b) {
                                ar->cells[sym_r + b] =
                                    (val_e == STATIC_EXPR_INVALID)
                                        ? SymByte{}
                                        : SymByte{
                                              .expr = val_e, .byte_idx = b};
                            }
                            if (!keep_fwd) {
                                clear_forwarded_calldata(st);
                            }
                            else if (val_e != zero_id) {
                                st.forward_prefix_end = 0;
                            }
                        }
                        else {
                            bool const keep_fwd =
                                is_at_or_past_forwarded_end(st, off_e);
                            size_t const min_pres =
                                (keep_fwd && val_e == zero_id)
                                    ? static_cast<size_t>(st.forward_prefix_end)
                                    : 0u;
                            wipe_mem_from_expr(st, off_e, keep_fwd, min_pres);
                            if (val_e != zero_id) {
                                st.forward_prefix_end = 0;
                            }
                        }
                        break;
                    }
                    case OpCode::MStore8: {
                        auto const off_e = pop1(), val_e = pop1();
                        uint64_t off = 0;
                        uint16_t sym_b = STATIC_EXPR_INVALID;
                        uint64_t sym_r = 0;
                        if (is_const_u64(off_e, off) && off <= 1'048'576u) {
                            if (off < mem_bytes) {
                                st.mem[off] =
                                    (val_e == STATIC_EXPR_INVALID)
                                         ? SymByte{}
                                         : SymByte{
                                               .expr = val_e, .byte_idx = 31};
                            }
                            invalidate_sym_arenas_for_const_write(st, off, 1u);
                            if (st.has_forwarded_calldata &&
                                (st.forward_dest_expr == STATIC_EXPR_INVALID ||
                                 off + 1u > expr_lo[st.forward_dest_expr])) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else if (
                            decompose_sym_ptr(off_e, sym_b, sym_r) &&
                            sym_r < SYM_REL_MEM_BYTES) {
                            bool const keep_fwd =
                                is_at_or_past_forwarded_end(st, off_e);
                            size_t const min_pres =
                                (keep_fwd && val_e == zero_id)
                                    ? static_cast<size_t>(st.forward_prefix_end)
                                    : 0u;
                            invalidate_other_arenas_for_sym_write(
                                st, sym_b, sym_r, 1u, min_pres);
                            SymRelArena *ar = alloc_sym_arena(st, sym_b);
                            ar->cells[sym_r] =
                                (val_e == STATIC_EXPR_INVALID)
                                    ? SymByte{}
                                    : SymByte{.expr = val_e, .byte_idx = 31};
                            if (!keep_fwd) {
                                clear_forwarded_calldata(st);
                            }
                            else if (val_e != zero_id) {
                                st.forward_prefix_end = 0;
                            }
                        }
                        else {
                            bool const keep_fwd =
                                is_at_or_past_forwarded_end(st, off_e);
                            size_t const min_pres =
                                (keep_fwd && val_e == zero_id)
                                    ? static_cast<size_t>(st.forward_prefix_end)
                                    : 0u;
                            wipe_mem_from_expr(st, off_e, keep_fwd, min_pres);
                            if (val_e != zero_id) {
                                st.forward_prefix_end = 0;
                            }
                        }
                        break;
                    }
                    case OpCode::MCopy: {
                        auto const dst_e = pop1(), src_e = pop1(),
                                   len_e = pop1();
                        uint64_t dst = 0, src = 0, len = 0;
                        if (is_const_u64(len_e, len) && len == 0) {
                            // no-op
                        }
                        else if (
                            is_const_u64(dst_e, dst) &&
                            is_const_u64(src_e, src) &&
                            is_const_u64(len_e, len) && dst <= 1'048'576u &&
                            src <= 1'048'576u && len <= mem_bytes) {
                            std::vector<SymByte> tmp(len);
                            for (uint64_t i = 0; i < len; ++i) {
                                tmp[i] = (src + i < mem_bytes)
                                             ? st.mem[src + i]
                                             : SymByte{};
                            }
                            for (uint64_t i = 0;
                                 i < len && dst + i < mem_bytes;
                                 ++i) {
                                st.mem[dst + i] = tmp[i];
                            }
                            invalidate_sym_arenas_for_const_write(st, dst, len);
                            if (st.has_forwarded_calldata &&
                                (st.forward_dest_expr == STATIC_EXPR_INVALID ||
                                 dst + len > expr_lo[st.forward_dest_expr])) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else {
                            wipe_mem_from_expr(st, dst_e);
                        }
                        break;
                    }
                    case OpCode::CallDataCopy: {
                        auto const dst_e = pop1(), src_e = pop1(),
                                   len_e = pop1();
                        uint64_t dst = 0, src = 0, len = 0;
                        uint16_t sym_b = STATIC_EXPR_INVALID;
                        uint64_t sym_r = 0;
                        if (is_const_u64(len_e, len) && len == 0) {
                            // no-op
                        }
                        else if (
                            is_const_u64(dst_e, dst) &&
                            is_const_u64(src_e, src) &&
                            is_const_u64(len_e, len) && dst <= 1'048'576u &&
                            len <= mem_bytes) {
                            for (uint64_t i = 0;
                                 i < len && dst + i < mem_bytes;
                                 ++i) {
                                uint64_t const cd_pos = src + i;
                                uint64_t const word_off = cd_pos & ~31ULL;
                                uint8_t const b_idx =
                                    static_cast<uint8_t>(cd_pos & 31ULL);
                                uint16_t const w =
                                    make_calldataload(make_const(word_off));
                                st.mem[dst + i] =
                                    SymByte{.expr = w, .byte_idx = b_idx};
                            }
                            invalidate_sym_arenas_for_const_write(st, dst, len);
                            clear_forwarded_calldata(st);
                        }
                        else if (
                            is_const_u64(src_e, src) &&
                            is_const_u64(len_e, len) &&
                            decompose_sym_ptr(dst_e, sym_b, sym_r) &&
                            len <= SYM_REL_MEM_BYTES &&
                            sym_r + len <= SYM_REL_MEM_BYTES) {
                            invalidate_other_arenas_for_sym_write(
                                st, sym_b, sym_r, len);
                            SymRelArena *ar = alloc_sym_arena(st, sym_b);
                            for (uint64_t i = 0; i < len; ++i) {
                                uint64_t const cd_pos = src + i;
                                uint64_t const word_off = cd_pos & ~31ULL;
                                uint8_t const b_idx =
                                    static_cast<uint8_t>(cd_pos & 31ULL);
                                uint16_t const w =
                                    make_calldataload(make_const(word_off));
                                ar->cells[sym_r + i] =
                                    SymByte{.expr = w, .byte_idx = b_idx};
                            }
                            clear_forwarded_calldata(st);
                        }
                        else if (
                            is_const_u64(src_e, src) && src <= 256u &&
                            (src == 0u ||
                             ((mode == AnalyzeModeKind::KnownSelector ||
                               mode == AnalyzeModeKind::UnmatchedSelector) &&
                              src <= 4u) ||
                             (cd_spec != nullptr && cd_spec->active &&
                              cd_spec->exact_cd_size >= src)) &&
                            is_cds_minus_const(len_e, src) &&
                            ((is_const_u64(dst_e, dst) && dst <= 1024u) ||
                             (enable_router_templates &&
                              dst_e != STATIC_EXPR_INVALID &&
                              !is_nondet_expr(dst_e) &&
                              expr_hi[dst_e] <= BOUND_SAFE_MAX))) {
                            // Proxy / Diamond fallback CALLDATACOPY(dst_e, src,
                            // CALLDATASIZE - src) (constant or symbolic dst_e)!
                            uint16_t prefix_end = 0;
                            if (is_const_u64(dst_e, dst)) {
                                uint64_t zero_prefix = 0;
                                if (enable_router_templates &&
                                    mode !=
                                        AnalyzeModeKind::DiscoverSelectors &&
                                    dst < mem_bytes) {
                                    uint64_t const max_p = std::min<uint64_t>(
                                        256u, mem_bytes - dst);
                                    while (zero_prefix < max_p &&
                                           st.mem[dst + zero_prefix].expr ==
                                               zero_id) {
                                        ++zero_prefix;
                                    }
                                }
                                wipe_mem(st, static_cast<size_t>(dst));
                                for (uint64_t i = 0; i < zero_prefix; ++i) {
                                    uint64_t const cd_pos = src + i;
                                    uint64_t const word_off = cd_pos & ~31ULL;
                                    uint8_t const b_idx =
                                        static_cast<uint8_t>(cd_pos & 31ULL);
                                    uint16_t const w =
                                        make_calldataload(make_const(word_off));
                                    st.mem[dst + i] =
                                        SymByte{.expr = w, .byte_idx = b_idx};
                                }
                                prefix_end =
                                    static_cast<uint16_t>(dst + zero_prefix);
                            }
                            else {
                                wipe_mem_from_expr(st, dst_e);
                            }
                            clear_forwarded_calldata(st);
                            st.has_forwarded_calldata = true;
                            st.forward_dest_expr = dst_e;
                            st.forward_src_off = static_cast<uint16_t>(src);
                            st.forward_prefix_end = prefix_end;
                        }
                        else if (
                            enable_router_templates &&
                            mode != AnalyzeModeKind::DiscoverSelectors &&
                            dst_e != STATIC_EXPR_INVALID &&
                            !is_nondet_expr(dst_e) &&
                            expr_hi[dst_e] <= BOUND_SAFE_MAX &&
                            src_e != STATIC_EXPR_INVALID &&
                            !is_nondet_expr(src_e) &&
                            len_e != STATIC_EXPR_INVALID &&
                            !is_nondet_expr(len_e)) {
                            // Dynamic calldata slice CALLDATACOPY(dst_e, src_e, len_e):
                            // Surviving EVM memory-expansion gas proves len_e < 2^32.
                            wipe_mem_from_expr(st, dst_e);
                            uint16_t bounded_len = len_e;
                            if (expr_hi[len_e] > 0xffffffffULL) {
                                uint16_t const cl = make_binary(
                                    StaticExprOp::And,
                                    make_const(0xffffffffULL),
                                    len_e);
                                if (cl != STATIC_EXPR_INVALID) {
                                    bounded_len = cl;
                                    for (uint16_t &sv : st.stack) {
                                        if (sv == len_e) {
                                            sv = cl;
                                        }
                                    }
                                }
                            }
                            clear_forwarded_calldata(st);
                            st.has_forwarded_calldata = true;
                            st.forward_dest_expr = dst_e;
                            st.forward_src_expr = src_e;
                            st.forward_len_expr = bounded_len;
                        }
                        else {
                            wipe_mem_from_expr(st, dst_e);
                        }
                        break;
                    }
                    case OpCode::CodeCopy: {
                        auto const dst_e = pop1(), src_e = pop1(),
                                   len_e = pop1();
                        uint64_t dst = 0, src = 0, len = 0;
                        uint16_t sym_b = STATIC_EXPR_INVALID;
                        uint64_t sym_r = 0;
                        if (is_const_u64(len_e, len) && len == 0) {
                            // no-op
                        }
                        else if (
                            is_const_u64(dst_e, dst) &&
                            is_const_u64(src_e, src) &&
                            is_const_u64(len_e, len) && dst <= 1'048'576u &&
                            len <= mem_bytes) {
                            for (uint64_t i = 0;
                                 i < len && dst + i < mem_bytes;
                                 ++i) {
                                uint8_t const byte_v =
                                    (src + i < bytecode.size())
                                        ? bytecode[src + i]
                                        : uint8_t{0};
                                st.mem[dst + i] = SymByte{
                                    .expr = make_const(byte_v), .byte_idx = 31};
                            }
                            invalidate_sym_arenas_for_const_write(st, dst, len);
                            if (st.has_forwarded_calldata &&
                                (st.forward_dest_expr == STATIC_EXPR_INVALID ||
                                 dst + len > expr_lo[st.forward_dest_expr])) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else if (
                            is_const_u64(src_e, src) &&
                            is_const_u64(len_e, len) &&
                            decompose_sym_ptr(dst_e, sym_b, sym_r) &&
                            len <= SYM_REL_MEM_BYTES &&
                            sym_r + len <= SYM_REL_MEM_BYTES) {
                            bool const keep_fwd =
                                is_at_or_past_forwarded_end(st, dst_e);
                            invalidate_other_arenas_for_sym_write(
                                st, sym_b, sym_r, len);
                            SymRelArena *ar = alloc_sym_arena(st, sym_b);
                            for (uint64_t i = 0; i < len; ++i) {
                                uint8_t const byte_v =
                                    (src + i < bytecode.size())
                                        ? bytecode[src + i]
                                        : uint8_t{0};
                                ar->cells[sym_r + i] = SymByte{
                                    .expr = make_const(byte_v), .byte_idx = 31};
                            }
                            if (!keep_fwd) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else {
                            wipe_mem_from_expr(st, dst_e);
                        }
                        break;
                    }
                    case OpCode::ReturnDataCopy: {
                        auto const dst_e = pop1();
                        (void)pop1();
                        auto const len_e = pop1();
                        uint64_t dst = 0, len = 0;
                        if (is_const_u64(len_e, len) && len == 0) {
                            // no-op
                        }
                        else if (
                            is_const_u64(dst_e, dst) &&
                            is_const_u64(len_e, len) && dst <= 1'048'576u) {
                            for (uint64_t i = 0;
                                 i < len && dst + i < mem_bytes;
                                 ++i) {
                                st.mem[dst + i] = SymByte{};
                            }
                            invalidate_sym_arenas_for_const_write(st, dst, len);
                            if (st.has_forwarded_calldata &&
                                (st.forward_dest_expr == STATIC_EXPR_INVALID ||
                                 dst + len > expr_lo[st.forward_dest_expr])) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else {
                            bool const keep_fwd =
                                is_at_or_past_forwarded_end(st, dst_e);
                            wipe_mem_from_expr(st, dst_e, keep_fwd);
                        }
                        break;
                    }
                    case OpCode::SLoad: {
                        auto const slot_e = pop1();
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            if (slot_e == STATIC_EXPR_INVALID ||
                                is_nondet_expr(slot_e)) {
                                sum.reads_all_self_storage = true;
                                st.stack.push_back(STATIC_EXPR_INVALID);
                            }
                            else {
                                add_slot_effect(slot_e, /*is_write=*/false);
                                bool can_emit_pre_sload =
                                    !st.saw_arbitrary_write_or_call;
                                if (can_emit_pre_sload) {
                                    if (st.const_written_mask == 0ULL &&
                                        !st.saw_keccak_sstore) {
                                        can_emit_pre_sload = true;
                                    }
                                    else if (is_const(slot_e)) {
                                        auto const &cv = const_val(slot_e);
                                        if (st.saw_keccak_sstore &&
                                            cv > 0xffffffffULL) {
                                            can_emit_pre_sload = false;
                                        }
                                        else {
                                            for (size_t k = 0;
                                                 k < const_written_slots.size();
                                                 ++k) {
                                                if (((st.const_written_mask >>
                                                      k) &
                                                     1ULL) != 0ULL &&
                                                    const_written_slots[k] ==
                                                        cv) {
                                                    can_emit_pre_sload = false;
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                    else {
                                        can_emit_pre_sload = false;
                                    }
                                }
                                if (can_emit_pre_sload) {
                                    st.stack.push_back(push_node(StaticExprNode{
                                        .op = StaticExprOp::SLoad,
                                        .a = slot_e}));
                                }
                                else {
                                    st.stack.push_back(STATIC_EXPR_INVALID);
                                }
                            }
                        }
                        else {
                            st.stack.push_back(STATIC_EXPR_INVALID);
                        }
                        break;
                    }
                    case OpCode::SStore: {
                        auto const slot_e = pop1();
                        (void)pop1(); // val
                        if (is_const(slot_e)) {
                            auto const &cv = const_val(slot_e);
                            size_t found_k = SIZE_MAX;
                            for (size_t k = 0; k < const_written_slots.size();
                                 ++k) {
                                if (const_written_slots[k] == cv) {
                                    found_k = k;
                                    break;
                                }
                            }
                            if (found_k == SIZE_MAX &&
                                const_written_slots.size() < 64u) {
                                found_k = const_written_slots.size();
                                const_written_slots.push_back(cv);
                            }
                            if (found_k < 64u) {
                                st.const_written_mask |=
                                    (1ULL << static_cast<uint32_t>(found_k));
                            }
                            else {
                                st.saw_arbitrary_write_or_call = true;
                            }
                        }
                        else if (is_keccak_slot_expr(slot_e)) {
                            st.saw_keccak_sstore = true;
                        }
                        else {
                            st.saw_arbitrary_write_or_call = true;
                        }
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            if (slot_e == STATIC_EXPR_INVALID ||
                                is_nondet_expr(slot_e)) {
                                sum.writes_all_self_storage = true;
                            }
                            else {
                                add_slot_effect(slot_e, /*is_write=*/true);
                            }
                        }
                        break;
                    }
                    case OpCode::Create:
                    case OpCode::Create2:
                    case OpCode::CallCode: {
                        uint8_t const n = ins.stack_args();
                        for (uint8_t k = 0; k < n; ++k) {
                            (void)pop1();
                        }
                        st.saw_arbitrary_write_or_call = true;
                        abort_path_or_mark_infinite(st, aborted_block);
                        break;
                    }
                    case OpCode::Call:
                    case OpCode::StaticCall:
                    case OpCode::DelegateCall: {
                        (void)pop1(); // gas
                        auto const addr_e = pop1();
                        uint16_t const val_e =
                            (ins.opcode() == OpCode::Call) ? pop1() : zero_id;
                        auto const in_off_e = pop1();
                        auto const in_len_e = pop1();
                        auto const ret_off_e = pop1();
                        auto const ret_len_e = pop1();
                        if (ins.opcode() != OpCode::StaticCall) {
                            st.saw_arbitrary_write_or_call = true;
                        }

                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            size_t cs_idx = SIZE_MAX;
                            for (size_t k = 0; k < all_call_pcs.size(); ++k) {
                                if (all_call_pcs[k] == ins.pc()) {
                                    cs_idx = k;
                                    break;
                                }
                            }
                            if (cs_idx == SIZE_MAX &&
                                all_call_pcs.size() <
                                    st.call_site_visits.size()) {
                                cs_idx = all_call_pcs.size();
                                all_call_pcs.push_back(ins.pc());
                            }

                            uint8_t const prev_visits =
                                (cs_idx < st.call_site_visits.size())
                                    ? st.call_site_visits[cs_idx]
                                    : 255u;
                            bool const in_loop = prev_visits >= 4u;
                            if (cs_idx < st.call_site_visits.size() &&
                                st.call_site_visits[cs_idx] < 4u) {
                                ++st.call_site_visits[cs_idx];
                            }

                            StaticSubCallKind const sc_kind =
                                (ins.opcode() == OpCode::Call)
                                    ? StaticSubCallKind::Call
                                    : (ins.opcode() == OpCode::StaticCall
                                           ? StaticSubCallKind::StaticCall
                                           : StaticSubCallKind::DelegateCall);

                            if (cs_idx >= st.call_site_visits.size() ||
                                addr_e == STATIC_EXPR_INVALID ||
                                is_nondet_expr(addr_e) ||
                                (in_loop &&
                                 sc_kind == StaticSubCallKind::DelegateCall)) {
                                abort_path_or_mark_infinite(st, aborted_block);
                                break;
                            }
                            else if (in_loop) {
                                uint8_t const site_tag =
                                    static_cast<uint8_t>(cs_idx + 1u);
                                bool target_mismatch = false;
                                StaticSubCallEffect *existing_sc = nullptr;
                                for (auto &esc : sum.subcalls) {
                                    if (esc.pad == site_tag) {
                                        if (esc.target_expr != addr_e ||
                                            esc.kind != sc_kind) {
                                            target_mismatch = true;
                                            break;
                                        }
                                        if (existing_sc == nullptr ||
                                            esc.repeated_in_loop) {
                                            existing_sc = &esc;
                                        }
                                    }
                                }
                                if (target_mismatch) {
                                    abort_path_or_mark_infinite(
                                        st, aborted_block);
                                    break;
                                }
                                else if (existing_sc != nullptr) {
                                    uint64_t l_off = 0, l_len = 0;
                                    bool cur_has_sel = false;
                                    uint32_t cur_sel = 0u;
                                    if (is_const_u64(in_len_e, l_len) &&
                                        l_len >= 4u) {
                                        SymByte const *l_cells = nullptr;
                                        size_t l_cap = 0;
                                        uint64_t l_coff = 0;
                                        uint16_t l_sb = STATIC_EXPR_INVALID;
                                        uint64_t l_sr = 0;
                                        if (is_const_u64(in_off_e, l_off)) {
                                            l_cells = st.mem.data();
                                            l_cap = mem_bytes;
                                            l_coff = l_off;
                                        }
                                        else if (decompose_sym_ptr(
                                                     in_off_e, l_sb, l_sr)) {
                                            if (SymRelArena const *ar =
                                                    find_sym_arena(st, l_sb);
                                                ar != nullptr) {
                                                l_cells = ar->cells.data();
                                                l_cap = ar->cells.size();
                                                l_coff = l_sr;
                                            }
                                        }
                                        if (l_cells != nullptr &&
                                            l_coff + 4u <= l_cap) {
                                            bool sel_ok = true;
                                            uint8_t sbuf[4]{};
                                            for (uint8_t b = 0; b < 4u; ++b) {
                                                auto const c =
                                                    l_cells[l_coff + b];
                                                if (!try_eval_known_byte(
                                                        c.expr,
                                                        c.byte_idx,
                                                        sbuf[b])) {
                                                    sel_ok = false;
                                                    break;
                                                }
                                            }
                                            if (sel_ok) {
                                                cur_has_sel = true;
                                                cur_sel =
                                                    (static_cast<uint32_t>(
                                                         sbuf[0])
                                                     << 24) |
                                                    (static_cast<uint32_t>(
                                                         sbuf[1])
                                                     << 16) |
                                                    (static_cast<uint32_t>(
                                                         sbuf[2])
                                                     << 8) |
                                                    static_cast<uint32_t>(
                                                        sbuf[3]);
                                            }
                                        }
                                    }
                                    existing_sc->repeated_in_loop = true;
                                    existing_sc->forwards_parent_calldata =
                                        false;
                                    existing_sc->forward_len_expr =
                                        STATIC_EXPR_INVALID;
                                    existing_sc->guard_expr =
                                        STATIC_EXPR_INVALID;
                                    if (!(existing_sc->has_known_selector &&
                                          cur_has_sel &&
                                          existing_sc->sub_selector ==
                                              cur_sel)) {
                                        existing_sc->has_known_selector = false;
                                    }
                                    existing_sc->has_known_input_size = false;
                                    existing_sc->arg_words_count = 0;
                                    if (existing_sc->value_expr != val_e) {
                                        existing_sc->value_expr =
                                            STATIC_EXPR_INVALID;
                                    }
                                }
                                else {
                                    StaticSubCallEffect sc{};
                                    sc.kind = sc_kind;
                                    sc.repeated_in_loop = true;
                                    sc.pad = site_tag;
                                    sc.target_expr = addr_e;
                                    sc.value_expr = val_e;
                                    sum.subcalls.push_back(sc);
                                }
                            }
                            else {
                                StaticSubCallEffect sc{};
                                sc.kind = sc_kind;
                                sc.pad = static_cast<uint8_t>(cs_idx + 1u);
                                sc.guard_expr = build_path_guard_expr(st);
                                sc.target_expr = addr_e;
                                sc.value_expr = val_e;

                                auto const matches_fwd_len =
                                    [&](uint16_t const le) noexcept {
                                        if (st.forward_len_expr ==
                                                STATIC_EXPR_INVALID ||
                                            le == STATIC_EXPR_INVALID) {
                                            return false;
                                        }
                                        if (le == st.forward_len_expr) {
                                            return true;
                                        }
                                        auto const &fn =
                                            sum.exprs[st.forward_len_expr];
                                        return fn.op == StaticExprOp::And &&
                                               is_const(fn.a) &&
                                               const_val(fn.a) ==
                                                   0xffffffffULL &&
                                               fn.b == le;
                                    };

                                uint64_t in_off = 0, in_len = 0;
                                uint16_t sym_in_b = STATIC_EXPR_INVALID;
                                uint64_t sym_in_r = 0;
                                if (st.has_forwarded_calldata &&
                                    st.forward_len_expr == STATIC_EXPR_INVALID &&
                                    in_off_e == st.forward_dest_expr &&
                                    is_cds_minus_const(
                                        in_len_e, st.forward_src_off)) {
                                    sc.forwards_parent_calldata = true;
                                    sc.forward_src_offset = st.forward_src_off;
                                    sc.forward_len_expr = STATIC_EXPR_INVALID;
                                }
                                else {
                                    if (is_const_u64(in_len_e, in_len)) {
                                        if (in_len == 0u) {
                                            sc.has_known_input_size = true;
                                            sc.known_input_size = 0u;
                                        }
                                        else {
                                            SymByte const *in_cells = nullptr;
                                            size_t in_cap = 0;
                                            uint64_t cell_off = 0;
                                            if (is_const_u64(in_off_e, in_off)) {
                                                in_cells = st.mem.data();
                                                in_cap = mem_bytes;
                                                cell_off = in_off;
                                            }
                                            else if (decompose_sym_ptr(
                                                         in_off_e,
                                                         sym_in_b,
                                                         sym_in_r)) {
                                                if (SymRelArena const *ar =
                                                        find_sym_arena(
                                                            st, sym_in_b);
                                                    ar != nullptr) {
                                                    in_cells = ar->cells.data();
                                                    in_cap = ar->cells.size();
                                                    cell_off = sym_in_r;
                                                }
                                            }
                                            if (in_cells != nullptr) {
                                                sc.has_known_input_size = true;
                                                sc.known_input_size =
                                                    static_cast<uint32_t>(in_len);
                                                if (in_len >= 4 &&
                                                    cell_off + 4 <= in_cap) {
                                                    bool sel_const = true;
                                                    uint8_t sbuf[4]{};
                                                    for (uint8_t b = 0; b < 4;
                                                         ++b) {
                                                        auto const c =
                                                            in_cells[cell_off + b];
                                                        if (!try_eval_known_byte(
                                                                c.expr,
                                                                c.byte_idx,
                                                                sbuf[b])) {
                                                            sel_const = false;
                                                            break;
                                                        }
                                                    }
                                                    if (sel_const) {
                                                        sc.has_known_selector =
                                                            true;
                                                        sc.sub_selector =
                                                            (static_cast<uint32_t>(
                                                                 sbuf[0])
                                                             << 24) |
                                                            (static_cast<uint32_t>(
                                                                 sbuf[1])
                                                             << 16) |
                                                            (static_cast<uint32_t>(
                                                                 sbuf[2])
                                                             << 8) |
                                                            static_cast<uint32_t>(
                                                                sbuf[3]);
                                                    }
                                                }
                                                if (in_len > 4 &&
                                                    cell_off + 4 <= in_cap) {
                                                    uint64_t const n_words =
                                                        std::min<uint64_t>(
                                                            (in_len - 4 + 31) / 32,
                                                            16);
                                                    sc.arg_words_start =
                                                        static_cast<uint16_t>(
                                                            sum.subcall_arg_words
                                                                .size());
                                                    sc.arg_words_count =
                                                        static_cast<uint16_t>(
                                                            n_words);
                                                    for (uint64_t w = 0;
                                                         w < n_words;
                                                         ++w) {
                                                        uint64_t const w_off =
                                                            cell_off + 4 + w * 32;
                                                        if (w_off + 32 <= in_cap) {
                                                            sum.subcall_arg_words
                                                                .push_back(
                                                                    load_word_from_cells(
                                                                        in_cells,
                                                                        in_cap,
                                                                        w_off));
                                                        }
                                                        else {
                                                            sum.subcall_arg_words
                                                                .push_back(
                                                                    STATIC_EXPR_INVALID);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }

                                    if (!sc.has_known_selector &&
                                        !(sc.has_known_input_size &&
                                          sc.known_input_size == 0u) &&
                                        st.has_forwarded_calldata &&
                                        st.forward_len_expr !=
                                            STATIC_EXPR_INVALID &&
                                        in_off_e == st.forward_dest_expr &&
                                        matches_fwd_len(in_len_e)) {
                                        if (sc.arg_words_count > 0u) {
                                            sum.subcall_arg_words.resize(
                                                sc.arg_words_start);
                                            sc.arg_words_count = 0u;
                                        }
                                        sc.has_known_input_size = false;
                                        sc.forwards_parent_calldata = true;
                                        sc.forward_src_offset =
                                            st.forward_src_expr;
                                        sc.forward_len_expr =
                                            st.forward_len_expr;
                                    }
                                }

                                bool merged_existing_sc = false;
                                for (auto &esc : sum.subcalls) {
                                    if (esc.kind == sc.kind &&
                                        esc.repeated_in_loop ==
                                            sc.repeated_in_loop &&
                                        esc.pad == sc.pad &&
                                        esc.target_expr == sc.target_expr &&
                                        esc.value_expr == sc.value_expr &&
                                        esc.forwards_parent_calldata ==
                                            sc.forwards_parent_calldata &&
                                        esc.forward_src_offset ==
                                            sc.forward_src_offset &&
                                        esc.forward_len_expr ==
                                            sc.forward_len_expr &&
                                        esc.has_known_input_size ==
                                            sc.has_known_input_size &&
                                        esc.known_input_size ==
                                            sc.known_input_size &&
                                        esc.has_known_selector ==
                                            sc.has_known_selector &&
                                        esc.sub_selector == sc.sub_selector &&
                                        esc.arg_words_count ==
                                            sc.arg_words_count) {
                                        bool same_args = true;
                                        for (uint16_t w = 0;
                                             w < sc.arg_words_count;
                                             ++w) {
                                            if (sum.subcall_arg_words
                                                    [esc.arg_words_start + w] !=
                                                sum.subcall_arg_words
                                                    [sc.arg_words_start + w]) {
                                                same_args = false;
                                                break;
                                            }
                                        }
                                        if (same_args) {
                                            if (esc.guard_expr ==
                                                    sc.guard_expr ||
                                                esc.guard_expr ==
                                                    STATIC_EXPR_INVALID) {
                                                merged_existing_sc = true;
                                                break;
                                            }
                                            if (sc.guard_expr ==
                                                STATIC_EXPR_INVALID) {
                                                esc.guard_expr =
                                                    STATIC_EXPR_INVALID;
                                                merged_existing_sc = true;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if (merged_existing_sc) {
                                    if (sc.arg_words_count > 0u) {
                                        sum.subcall_arg_words.resize(
                                            sc.arg_words_start);
                                    }
                                }
                                else {
                                    sum.subcalls.push_back(sc);
                                }
                            }
                        }

                        // Soundly invalidate return buffer in caller memory!
                        uint64_t ro = 0, rl = 0;
                        uint16_t sym_ret_b = STATIC_EXPR_INVALID;
                        uint64_t sym_ret_r = 0;
                        if (is_const_u64(ret_len_e, rl) && rl == 0) {
                            // 0 bytes written
                        }
                        else if (
                            is_const_u64(ret_off_e, ro) &&
                            is_const_u64(ret_len_e, rl) && ro <= 1'048'576u) {
                            for (uint64_t i = 0;
                                 i < rl && ro + i < mem_bytes;
                                 ++i) {
                                st.mem[ro + i] = SymByte{};
                            }
                            invalidate_sym_arenas_for_const_write(st, ro, rl);
                            if (st.has_forwarded_calldata &&
                                (st.forward_dest_expr == STATIC_EXPR_INVALID ||
                                 ro + rl > expr_lo[st.forward_dest_expr])) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else if (
                            is_const_u64(ret_len_e, rl) &&
                            decompose_sym_ptr(ret_off_e, sym_ret_b, sym_ret_r)) {
                            bool const keep_fwd =
                                is_at_or_past_forwarded_end(st, ret_off_e);
                            invalidate_other_arenas_for_sym_write(
                                st, sym_ret_b, sym_ret_r, rl);
                            if (SymRelArena *ar = alloc_sym_arena(st, sym_ret_b);
                                ar != nullptr) {
                                for (uint64_t i = 0;
                                     i < rl && sym_ret_r + i < ar->cells.size();
                                     ++i) {
                                    ar->cells[sym_ret_r + i] = SymByte{};
                                }
                            }
                            if (!keep_fwd) {
                                clear_forwarded_calldata(st);
                            }
                        }
                        else if (
                            is_const_u64(ret_off_e, ro) && ro < mem_bytes) {
                            wipe_mem(st, static_cast<size_t>(ro));
                        }
                        else {
                            bool const keep_fwd =
                                is_at_or_past_forwarded_end(st, ret_off_e);
                            wipe_mem_from_expr(st, ret_off_e, keep_fwd);
                        }

                        st.last_rds_expr =
                            (enable_router_templates &&
                             mode != AnalyzeModeKind::DiscoverSelectors)
                                ? make_opaque_sym(0u, 0x0fffffffULL)
                                : STATIC_EXPR_INVALID;
                        st.stack.push_back(STATIC_EXPR_INVALID);
                        break;
                    }
                    }
                }

                if (aborted_block) {
                    continue;
                }

                switch (blk.terminator) {
                case Terminator::Stop:
                case Terminator::Return:
                case Terminator::Revert:
                case Terminator::InvalidInstruction:
                    break;
                case Terminator::SelfDestruct:
                    abort_path_or_mark_infinite(st, aborted_block);
                    break;
                case Terminator::FallThrough:
                    (void)enqueue(
                        static_cast<uint32_t>(blk.fallthrough_dest), st);
                    break;
                case Terminator::Jump: {
                    if (st.stack.empty()) {
                        break;
                    }
                    uint16_t const dst_e = st.stack.back();
                    st.stack.pop_back();
                    uint64_t pc = 0;
                    if (!is_const_u64(dst_e, pc)) {
                        abort_path_or_mark_infinite(st, aborted_block);
                        break;
                    }
                    auto const jit = ir.jump_dests().find(
                        static_cast<vm::compiler::byte_offset>(pc));
                    if (jit != ir.jump_dests().end()) {
                        (void)enqueue(static_cast<uint32_t>(jit->second), st);
                    }
                    // Note: jumping to an invalid JUMPDEST reverts the frame
                    // immediately with 0 further state effects!
                    break;
                }
                case Terminator::JumpI: {
                    if (st.stack.size() < 2) {
                        break;
                    }
                    uint16_t const dst_e = st.stack.back();
                    st.stack.pop_back();
                    uint16_t const cond_e = st.stack.back();
                    st.stack.pop_back();

                    bool take_true =
                        !is_const(cond_e) || const_val(cond_e) != 0;
                    bool take_false =
                        !is_const(cond_e) || const_val(cond_e) == 0;

                    // Normalize IsZero(c) -> flip polarity on c for correlated
                    // branch pruning & complementary diamond matching!
                    uint16_t norm_c = cond_e;
                    bool inv_c = false;
                    while (norm_c != STATIC_EXPR_INVALID &&
                           sum.exprs[norm_c].op == StaticExprOp::IsZero) {
                        norm_c = sum.exprs[norm_c].a;
                        inv_c = !inv_c;
                    }
                    if (is_nondet_expr(norm_c)) {
                        norm_c = STATIC_EXPR_INVALID;
                        inv_c = false;
                    }

                    if (enable_router_templates &&
                        mode != AnalyzeModeKind::DiscoverSelectors &&
                        take_true && take_false && st.path_valid &&
                        norm_c != STATIC_EXPR_INVALID) {
                        for (uint8_t k = 0; k < st.num_path_lits; ++k) {
                            if (st.path_lits[k].expr == norm_c) {
                                bool const norm_nonzero =
                                    !st.path_lits[k].is_zero;
                                bool const eff_nonzero =
                                    inv_c ? !norm_nonzero : norm_nonzero;
                                if (eff_nonzero) {
                                    take_false = false;
                                }
                                else {
                                    take_true = false;
                                }
                                break;
                            }
                        }
                    }

                    if (take_true && take_false && enable_router_templates &&
                        mode != AnalyzeModeKind::DiscoverSelectors) {
                        Stage1State st_false = st;
                        Stage1State st_true = st;

                        // solc 0.8 uint64 ABI allocation guard refinement:
                        // On the branch where unsigned `x <= C <= 2^64 - 1` is
                        // proven, `x == (x & 0xffffffffffffffff)` is an exact
                        // 256-bit identity with `expr_hi <= 2^64 - 1`!
                        if (norm_c != STATIC_EXPR_INVALID) {
                            auto const &nce = sum.exprs[norm_c];
                            uint16_t bound_x = STATIC_EXPR_INVALID;
                            bool clamp_on_norm_zero = false;
                            if (nce.op == StaticExprOp::Gt) {
                                if (is_const(nce.b) &&
                                    const_val(nce.b) <=
                                        0xffffffffffffffffULL) {
                                    bound_x = nce.a;
                                    clamp_on_norm_zero = true;
                                }
                                else if (
                                    is_const(nce.a) &&
                                    const_val(nce.a) <=
                                        (uint256_t{1} << 64)) {
                                    bound_x = nce.b;
                                    clamp_on_norm_zero = false;
                                }
                            }
                            else if (nce.op == StaticExprOp::Lt) {
                                if (is_const(nce.b) &&
                                    const_val(nce.b) <=
                                        (uint256_t{1} << 64)) {
                                    bound_x = nce.a;
                                    clamp_on_norm_zero = false;
                                }
                                else if (
                                    is_const(nce.a) &&
                                    const_val(nce.a) <=
                                        0xffffffffffffffffULL) {
                                    bound_x = nce.b;
                                    clamp_on_norm_zero = true;
                                }
                            }
                            if (bound_x != STATIC_EXPR_INVALID &&
                                !is_nondet_expr(bound_x) &&
                                expr_hi[bound_x] > 0xffffffffffffffffULL) {
                                Stage1State &clamped_st =
                                    (clamp_on_norm_zero == !inv_c) ? st_false
                                                                   : st_true;
                                uint16_t clamped_x = STATIC_EXPR_INVALID;
                                for (uint16_t &slot_v : clamped_st.stack) {
                                    if (slot_v == bound_x) {
                                        if (clamped_x == STATIC_EXPR_INVALID) {
                                            clamped_x = make_binary(
                                                StaticExprOp::And,
                                                make_const(
                                                    0xffffffffffffffffULL),
                                                bound_x);
                                        }
                                        if (clamped_x != STATIC_EXPR_INVALID) {
                                            slot_v = clamped_x;
                                        }
                                    }
                                }
                            }
                        }

                        uint64_t pc = 0;
                        bool const dst_is_const = is_const_u64(dst_e, pc);
                        auto const jit =
                            dst_is_const
                                ? ir.jump_dests().find(
                                      static_cast<vm::compiler::byte_offset>(pc))
                                : ir.jump_dests().end();

                        // If one side of JumpI is a pure revert sink (0 state
                        // reads/writes, 0 external calls, ends in REVERT),
                        // skip enqueuing the revert sink and do not pollute
                        // path_lits with the revert check!
                        if (dst_is_const && pure_revert_blks != nullptr) {
                            uint32_t const false_bid =
                                static_cast<uint32_t>(blk.fallthrough_dest);
                            bool const false_rev =
                                false_bid < pure_revert_blks->size() &&
                                (*pure_revert_blks)[false_bid] != 0u;
                            bool const true_rev =
                                (jit == ir.jump_dests().end()) ||
                                (jit->second < pure_revert_blks->size() &&
                                 (*pure_revert_blks)[jit->second] != 0u);
                            if (false_rev && true_rev) {
                                break;
                            }
                            if (true_rev && !false_rev) {
                                (void)enqueue(false_bid, st_false);
                                break;
                            }
                            if (false_rev && !true_rev) {
                                (void)enqueue(
                                    static_cast<uint32_t>(jit->second),
                                    st_true);
                                break;
                            }
                        }

                        if (norm_c == STATIC_EXPR_INVALID && st.path_valid) {
                            norm_c = make_opaque_sym(0u, 1u);
                            inv_c = false;
                        }
                        if (st.path_valid && norm_c != STATIC_EXPR_INVALID) {
                            auto const append_lit =
                                [](Stage1State &s, PathLit const lit) noexcept {
                                    if (s.num_path_lits == s.path_lits.size()) {
                                        for (size_t k = 1;
                                             k < s.path_lits.size();
                                             ++k) {
                                            s.path_lits[k - 1] = s.path_lits[k];
                                        }
                                        s.path_lits[s.path_lits.size() - 1] =
                                            lit;
                                    }
                                    else {
                                        s.path_lits[s.num_path_lits++] = lit;
                                    }
                                };
                            append_lit(
                                st_false,
                                PathLit{.expr = norm_c, .is_zero = !inv_c});
                            append_lit(
                                st_true,
                                PathLit{.expr = norm_c, .is_zero = inv_c});
                        }
                        else {
                            st_false.path_valid = false;
                            st_false.num_path_lits = 0u;
                            st_true.path_valid = false;
                            st_true.num_path_lits = 0u;
                        }

                        (void)enqueue(
                            static_cast<uint32_t>(blk.fallthrough_dest),
                            st_false);

                        if (!dst_is_const) {
                            abort_path_or_mark_infinite(st_true, aborted_block);
                            break;
                        }
                        if (jit != ir.jump_dests().end()) {
                            (void)enqueue(
                                static_cast<uint32_t>(jit->second), st_true);
                        }
                        break;
                    }

                    if (take_false) {
                        (void)enqueue(
                            static_cast<uint32_t>(blk.fallthrough_dest), st);
                    }
                    if (take_true) {
                        uint64_t pc = 0;
                        if (!is_const_u64(dst_e, pc)) {
                            abort_path_or_mark_infinite(st, aborted_block);
                            break;
                        }
                        auto const jit = ir.jump_dests().find(
                            static_cast<vm::compiler::byte_offset>(pc));
                        if (jit != ir.jump_dests().end()) {
                            (void)enqueue(
                                static_cast<uint32_t>(jit->second), st);
                        }
                    }
                    break;
                }
                }
            }
        }

        static bool dst_mismatch_stack(
            Stage1State const &a, Stage1State const &b) noexcept
        {
            return a.stack.size() != b.stack.size();
        }
    };

    // =========================================================================
    // Stage 2 & Runtime Instantiation Helpers
    // =========================================================================

    struct DirtySlotKey
    {
        Address addr{};
        bytes32_t slot{};
        bool operator==(DirtySlotKey const &) const noexcept = default;
    };

    struct DirtySlotKeyHash
    {
        using is_avalanching = void;
        size_t operator()(DirtySlotKey const &k) const noexcept
        {
            return hash_slot_key(k.addr, k.slot);
        }
    };

    struct AddressHash
    {
        using is_avalanching = void;
        size_t operator()(Address const &a) const noexcept
        {
            return hash_account_key(a);
        }
    };

    struct GuardDedupKey
    {
        Address addr{};
        PrestateGuardKind kind{PrestateGuardKind::AccountDead};
        bytes32_t slot{};
        bool operator==(GuardDedupKey const &) const noexcept = default;
    };

    struct GuardDedupKeyHash
    {
        using is_avalanching = void;
        size_t operator()(GuardDedupKey const &k) const noexcept
        {
            uint64_t const h = hash_slot_key(k.addr, k.slot);
            return fp_mix64(h ^ (static_cast<uint64_t>(k.kind) << 56));
        }
    };

    struct BlockDirtyTracker
    {
        struct CachedPreblockAcct
        {
            std::optional<Account> acct{};
            StaticContractSummary const *contract{nullptr};
        };

        bool has_prior_inf{false};
        ankerl::unordered_dense::set<DirtySlotKey, DirtySlotKeyHash>
            dirty_slots{};
        ankerl::unordered_dense::set<Address, AddressHash>
            all_storage_dirty_accts{};
        ankerl::unordered_dense::set<Address, AddressHash>
            all_keccak_dirty_accts{};
        ankerl::unordered_dense::set<Address, AddressHash>
            created_or_meta_dirty_accts{};
        ankerl::unordered_dense::set<Address, AddressHash>
            balance_debited_accts{};
        ankerl::unordered_dense::map<GuardDedupKey, uint32_t, GuardDedupKeyHash>
            guard_index{};
        mutable ankerl::unordered_dense::map<
            Address, CachedPreblockAcct, AddressHash>
            preblock_accts{};
        mutable ankerl::unordered_dense::map<
            DirtySlotKey, bytes32_t, DirtySlotKeyHash>
            preblock_slots{};
        struct PeSelHealth
        {
            uint16_t ok{0};
            uint16_t fail{0};
        };
        mutable ankerl::unordered_dense::map<uint64_t, PeSelHealth>
            pe_sel_health{};

        void clear()
        {
            has_prior_inf = false;
            dirty_slots.clear();
            all_storage_dirty_accts.clear();
            all_keccak_dirty_accts.clear();
            created_or_meta_dirty_accts.clear();
            balance_debited_accts.clear();
            guard_index.clear();
            preblock_accts.clear();
            preblock_slots.clear();
            pe_sel_health.clear();
        }

        [[nodiscard]] static bool is_small_flat_slot(bytes32_t const &slot) noexcept
        {
            bool flat = true;
            for (size_t i = 0; i < 30u; ++i) {
                if (slot.bytes[i] != 0u) {
                    flat = false;
                    break;
                }
            }
            if (flat) {
                return true;
            }
            // EIP-1967 implementation / beacon / admin slots and EIP-1822
            // proxiable slot are defined as `keccak256(...) - 1` so no
            // keccak256 mapping key can collide with them.
            using namespace monad::literals;
            static constexpr bytes32_t EIP1967_IMPL =
                0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc_bytes32;
            static constexpr bytes32_t EIP1967_BEACON =
                0xa3f0ad74e5423aebfd80d3ef4346578335a9a72aeaee59ff6cb3582b35133d50_bytes32;
            static constexpr bytes32_t EIP1967_ADMIN =
                0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103_bytes32;
            static constexpr bytes32_t EIP1822_IMPL =
                0xc5f16f0fcc639fa48a6947836d9850f504798523bf8c9a3a87d5876cf622bcf7_bytes32;
            static bytes32_t const ZOS_IMPL = [] {
                constexpr std::string_view k =
                    "org.zeppelinos.proxy.implementation";
                return to_bytes(keccak256(
                    {reinterpret_cast<uint8_t const *>(k.data()), k.size()}));
            }();
            static bytes32_t const ZOS_ADMIN = [] {
                constexpr std::string_view k = "org.zeppelinos.proxy.admin";
                return to_bytes(keccak256(
                    {reinterpret_cast<uint8_t const *>(k.data()), k.size()}));
            }();
            return slot == EIP1967_IMPL || slot == EIP1967_BEACON ||
                   slot == EIP1967_ADMIN || slot == EIP1822_IMPL ||
                   slot == ZOS_IMPL || slot == ZOS_ADMIN;
        }

        [[nodiscard]] bool
        is_slot_dirty(Address const &addr, bytes32_t const &slot) const noexcept
        {
            if (created_or_meta_dirty_accts.contains(addr) ||
                all_storage_dirty_accts.contains(addr)) {
                return true;
            }
            if (!is_small_flat_slot(slot) &&
                all_keccak_dirty_accts.contains(addr)) {
                return true;
            }
            return dirty_slots.contains(DirtySlotKey{addr, slot});
        }
    };

    // Per-transaction staged writes committed into BlockDirtyTracker once tx i
    // finishes footprint instantiation.
    struct TxPendingDirty
    {
        std::vector<DirtySlotKey> written_slots{};
        std::vector<Address> all_storage_written_accts{};
        std::vector<Address> all_keccak_written_accts{};
        std::vector<Address> meta_dirty_accts{};
        std::vector<Address> debited_accts{};
        std::vector<PrestateGuard> guards{};
    };

    // 3-valued bit-vector abstract value for Stage-2 concrete-calldata partial
    // evaluation (AbstractPE): bit k of `mask` is 1 iff bit k of `val` is exact.
    struct AbsVal
    {
        uint256_t val{0};
        uint256_t mask{0};
        bool is_keccak_top{false};

        static constexpr uint256_t ALL_ONES = ~uint256_t{0};
        static constexpr uint256_t ADDR_MASK = (uint256_t{1} << 160) - 1u;

        [[nodiscard]] constexpr bool is_exact() const noexcept
        {
            return mask == ALL_ONES;
        }
        [[nodiscard]] constexpr bool is_top() const noexcept
        {
            return mask == 0;
        }
        [[nodiscard]] constexpr bool has_exact_address() const noexcept
        {
            return (mask & ADDR_MASK) == ADDR_MASK;
        }
        [[nodiscard]] bool is_exact_u64(uint64_t &out) const noexcept
        {
            if (is_exact() && val <= std::numeric_limits<uint64_t>::max()) {
                out = static_cast<uint64_t>(val);
                return true;
            }
            return false;
        }
        [[nodiscard]] static constexpr AbsVal exact(uint256_t const &v) noexcept
        {
            return AbsVal{.val = v, .mask = ALL_ONES, .is_keccak_top = false};
        }
        [[nodiscard]] static constexpr AbsVal top() noexcept
        {
            return AbsVal{};
        }
        [[nodiscard]] static constexpr AbsVal top_keccak() noexcept
        {
            return AbsVal{.val = 0, .mask = 0, .is_keccak_top = true};
        }
        [[nodiscard]] constexpr bool is_non_flat_slot() const noexcept
        {
            return is_keccak_top || (((val & mask) >> 16) != 0u);
        }
        [[nodiscard]] static constexpr AbsVal
        join(AbsVal const &a, AbsVal const &b) noexcept
        {
            uint256_t const m = a.mask & b.mask & ~(a.val ^ b.val);
            bool const kt = a.is_non_flat_slot() && b.is_non_flat_slot();
            return AbsVal{.val = a.val & m, .mask = m, .is_keccak_top = kt};
        }
        constexpr bool operator==(AbsVal const &) const noexcept = default;
    };

    [[nodiscard]] AbsVal
    abs_and(AbsVal const &a, AbsVal const &b) noexcept
    {
        uint256_t const a_k0 = a.mask & ~a.val;
        uint256_t const b_k0 = b.mask & ~b.val;
        uint256_t const a_k1 = a.mask & a.val;
        uint256_t const b_k1 = b.mask & b.val;
        uint256_t const r_k0 = a_k0 | b_k0;
        uint256_t const r_k1 = a_k1 & b_k1;
        return AbsVal{.val = r_k1, .mask = r_k0 | r_k1};
    }

    [[nodiscard]] AbsVal
    abs_or(AbsVal const &a, AbsVal const &b) noexcept
    {
        uint256_t const a_k1 = a.mask & a.val;
        uint256_t const b_k1 = b.mask & b.val;
        uint256_t const a_k0 = a.mask & ~a.val;
        uint256_t const b_k0 = b.mask & ~b.val;
        uint256_t const r_k1 = a_k1 | b_k1;
        uint256_t const r_k0 = a_k0 & b_k0;
        return AbsVal{.val = r_k1, .mask = r_k0 | r_k1};
    }

    [[nodiscard]] AbsVal
    abs_xor(AbsVal const &a, AbsVal const &b) noexcept
    {
        uint256_t const m = a.mask & b.mask;
        return AbsVal{.val = (a.val ^ b.val) & m, .mask = m};
    }

    [[nodiscard]] AbsVal abs_not(AbsVal const &a) noexcept
    {
        return AbsVal{.val = (~a.val) & a.mask, .mask = a.mask};
    }

    [[nodiscard]] AbsVal
    abs_shl(AbsVal const &shift, AbsVal const &x) noexcept
    {
        if (!shift.is_exact()) {
            return AbsVal::top();
        }
        if (shift.val >= 256u) {
            return AbsVal::exact(0);
        }
        unsigned const s = static_cast<unsigned>(shift.val);
        if (s == 0u) {
            return x;
        }
        uint256_t const low_z = AbsVal::ALL_ONES >> (256u - s);
        uint256_t const m = (x.mask << s) | low_z;
        return AbsVal{.val = (x.val << s) & m, .mask = m};
    }

    [[nodiscard]] AbsVal
    abs_shr(AbsVal const &shift, AbsVal const &x) noexcept
    {
        if (!shift.is_exact()) {
            return AbsVal::top();
        }
        if (shift.val >= 256u) {
            return AbsVal::exact(0);
        }
        unsigned const s = static_cast<unsigned>(shift.val);
        if (s == 0u) {
            return x;
        }
        uint256_t const hi_z = AbsVal::ALL_ONES << (256u - s);
        uint256_t const m = (x.mask >> s) | hi_z;
        return AbsVal{.val = (x.val >> s) & m, .mask = m};
    }

    [[nodiscard]] AbsVal
    abs_sar(AbsVal const &shift, AbsVal const &x) noexcept
    {
        if (!shift.is_exact()) {
            return AbsVal::top();
        }
        if (x.is_exact()) {
            return AbsVal::exact(sar(shift.val, x.val));
        }
        bool const sign_known = ((x.mask >> 255u) & 1u) != 0u;
        bool const sign_neg = sign_known && (((x.val >> 255u) & 1u) != 0u);
        if (shift.val >= 256u) {
            return sign_known
                       ? AbsVal::exact(sign_neg ? AbsVal::ALL_ONES : uint256_t{0})
                       : AbsVal::top();
        }
        unsigned const s = static_cast<unsigned>(shift.val);
        if (s == 0u) {
            return x;
        }
        uint256_t const hi_bits = AbsVal::ALL_ONES << (256u - s);
        if (sign_known) {
            uint256_t const m = (x.mask >> s) | hi_bits;
            uint256_t const v = (x.val >> s) | (sign_neg ? hi_bits : uint256_t{0});
            return AbsVal{.val = v & m, .mask = m};
        }
        uint256_t const m = x.mask >> s;
        return AbsVal{.val = (x.val >> s) & m, .mask = m};
    }

    [[nodiscard]] AbsVal
    abs_byte(AbsVal const &idx, AbsVal const &x) noexcept
    {
        if (!idx.is_exact()) {
            return AbsVal::top();
        }
        if (idx.val >= 32u) {
            return AbsVal::exact(0);
        }
        unsigned const sh = 8u * (31u - static_cast<unsigned>(idx.val));
        uint256_t const bv = (x.val >> sh) & 0xffu;
        uint256_t const bm = (x.mask >> sh) & 0xffu;
        uint256_t const m = (~uint256_t{0xffu}) | bm;
        return AbsVal{.val = bv & m, .mask = m};
    }

    [[nodiscard]] AbsVal
    abs_eq(AbsVal const &a, AbsVal const &b) noexcept
    {
        if (a.is_exact() && b.is_exact()) {
            return AbsVal::exact(a.val == b.val ? 1u : 0u);
        }
        if (((a.mask & b.mask) & (a.val ^ b.val)) != 0u) {
            return AbsVal::exact(0u);
        }
        return AbsVal::top();
    }

    [[nodiscard]] AbsVal abs_iszero(AbsVal const &a) noexcept
    {
        if (a.is_exact()) {
            return AbsVal::exact(a.val == 0u ? 1u : 0u);
        }
        if ((a.mask & a.val) != 0u) {
            return AbsVal::exact(0u);
        }
        return AbsVal::top();
    }

    // Symbolic calldata passed to subcalls when some words are Known and others
    // are Unknown (e.g. Pair.swap(Unknown, Unknown, Known(recipient), "")).
    struct SymCallDataView
    {
        bool exact_bytes{true};
        std::span<uint8_t const> raw{};
        uint8_t const *raw_known{nullptr};
        bool has_known_size{true};
        uint32_t size{0};
        bool has_known_selector{false};
        uint32_t selector{0};
        // Optional known 32-byte words at offset 4 + 32*w
        std::array<std::optional<uint256_t>, 16> arg_words{};
        uint8_t num_arg_words{0};

        static SymCallDataView from_raw(std::span<uint8_t const> const bytes)
        {
            SymCallDataView v{};
            v.exact_bytes = true;
            v.raw = bytes;
            v.raw_known = nullptr;
            v.has_known_size = true;
            v.size = static_cast<uint32_t>(bytes.size());
            if (bytes.size() >= 4) {
                v.has_known_selector = true;
                v.selector = (static_cast<uint32_t>(bytes[0]) << 24) |
                             (static_cast<uint32_t>(bytes[1]) << 16) |
                             (static_cast<uint32_t>(bytes[2]) << 8) |
                             static_cast<uint32_t>(bytes[3]);
            }
            return v;
        }

        static SymCallDataView from_masked(
            std::span<uint8_t const> const bytes, uint8_t const *const known)
        {
            if (known == nullptr || bytes.empty()) {
                return from_raw(bytes);
            }
            bool all_known = true;
            for (size_t i = 0; i < bytes.size(); ++i) {
                if (known[i] == 0u) {
                    all_known = false;
                    break;
                }
            }
            if (all_known) {
                return from_raw(bytes);
            }
            SymCallDataView v{};
            v.exact_bytes = false;
            v.raw = bytes;
            v.raw_known = known;
            v.has_known_size = true;
            v.size = static_cast<uint32_t>(bytes.size());
            if (bytes.size() >= 4u && known[0] && known[1] && known[2] &&
                known[3]) {
                v.has_known_selector = true;
                v.selector = (static_cast<uint32_t>(bytes[0]) << 24) |
                             (static_cast<uint32_t>(bytes[1]) << 16) |
                             (static_cast<uint32_t>(bytes[2]) << 8) |
                             static_cast<uint32_t>(bytes[3]);
            }
            return v;
        }

        [[nodiscard]] std::optional<uint256_t>
        load_word(uint64_t const off) const noexcept
        {
            if (exact_bytes) {
                return load_calldata_word(raw, off);
            }
            if (raw_known != nullptr) {
                if (off >= size) {
                    return uint256_t{0};
                }
                uint8_t buf[32]{};
                for (uint64_t b = 0; b < 32u; ++b) {
                    uint64_t const idx = off + b;
                    if (idx >= size) {
                        buf[b] = 0u;
                    }
                    else if (raw_known[idx] == 0u) {
                        return std::nullopt;
                    }
                    else {
                        buf[b] = raw[idx];
                    }
                }
                return load_be<uint256_t>(buf);
            }
            if (has_known_size && off >= size) {
                return uint256_t{0};
            }
            if (off == 0 && has_known_selector) {
                if (has_known_size && size == 4) {
                    return uint256_t{selector} << 224;
                }
                if (num_arg_words >= 1 && arg_words[0].has_value()) {
                    return (uint256_t{selector} << 224) |
                           (*arg_words[0] >> 32);
                }
            }
            if (off >= 4) {
                uint64_t const rel = off - 4;
                uint64_t const idx0 = rel >> 5;
                uint64_t const rem = rel & 31ULL;
                auto const word_at =
                    [&](uint64_t const idx) -> std::optional<uint256_t> {
                    if (idx < num_arg_words) {
                        return arg_words[idx];
                    }
                    if (has_known_size && 4u + idx * 32u >= size) {
                        return uint256_t{0};
                    }
                    return std::nullopt;
                };
                if (rem == 0) {
                    return word_at(idx0);
                }
                auto const w0 = word_at(idx0);
                auto const w1 = word_at(idx0 + 1u);
                if (w0.has_value() && w1.has_value()) {
                    unsigned const shl_bits = static_cast<unsigned>(rem * 8u);
                    unsigned const shr_bits = 256u - shl_bits;
                    return (*w0 << shl_bits) | (*w1 >> shr_bits);
                }
            }
            return std::nullopt;
        }

        [[nodiscard]] AbsVal load_abs_word(uint64_t const off) const noexcept
        {
            if (exact_bytes) {
                return AbsVal::exact(load_calldata_word(raw, off));
            }
            if (raw_known != nullptr) {
                if (off >= size) {
                    return AbsVal::exact(0);
                }
                uint8_t vbuf[32]{};
                uint8_t mbuf[32]{};
                for (uint64_t b = 0; b < 32u; ++b) {
                    uint64_t const idx = off + b;
                    if (idx >= size) {
                        vbuf[b] = 0u;
                        mbuf[b] = 0xffu;
                    }
                    else if (raw_known[idx] != 0u) {
                        vbuf[b] = raw[idx];
                        mbuf[b] = 0xffu;
                    }
                    else {
                        vbuf[b] = 0u;
                        mbuf[b] = 0x00u;
                    }
                }
                return AbsVal{
                    .val = load_be<uint256_t>(vbuf),
                    .mask = load_be<uint256_t>(mbuf)};
            }
            if (auto const w = load_word(off); w.has_value()) {
                return AbsVal::exact(*w);
            }
            if (off == 0u && has_known_selector) {
                uint256_t v = uint256_t{selector} << 224u;
                uint256_t m = uint256_t{0xffffffffULL} << 224u;
                if (has_known_size && size < 32u) {
                    uint32_t const pad_bytes = 32u - size;
                    m |= (AbsVal::ALL_ONES >> (256u - 8u * pad_bytes));
                }
                return AbsVal{.val = v & m, .mask = m};
            }
            return AbsVal::top();
        }
    };

    struct FrameCtx
    {
        Address self_addr{};
        Address caller{};
        Address origin{};
        std::optional<uint256_t> call_value{};
        SymCallDataView calldata{};
        uint32_t depth{0};
        bool is_static{false};
    };

    struct MemoEntry
    {
        uint256_t val{};
        bool has_val{false};
    };

    struct StaticSet4
    {
        std::array<uint256_t, 4> vals{};
        uint8_t count{0};
        bool ok{false};

        bool add_unique(uint256_t const &v) noexcept
        {
            for (uint8_t i = 0; i < count; ++i) {
                if (vals[i] == v) {
                    return true;
                }
            }
            if (count >= vals.size()) {
                return false;
            }
            vals[count++] = v;
            return true;
        }
    };

    struct PreEvalSubCall
    {
        StaticSubCallKind kind{StaticSubCallKind::Call};
        bool repeated_in_loop{false};
        StaticSet4 targets{};
        std::optional<uint256_t> val_u{};
        SymCallDataView sub_cd{};
    };

    struct FrameScratch
    {
        std::vector<MemoEntry> memo{};
        std::vector<uint8_t> memo_vis{};
        std::vector<DirtySlotKey> written_slots{};
        std::vector<PreEvalSubCall> pre_subcalls{};
        std::vector<std::pair<Address, uint8_t>> addr_flags_snap{};
        std::vector<std::pair<Address, uint8_t>> ret_addr_flags_snap{};
    };

    struct InstantiatorScratch
    {
        TxPendingDirty pending_dirty{};
        std::vector<std::pair<Address, uint8_t>> addr_storage_flags{};
        std::array<FrameScratch, MAX_SUBCALL_DEPTH + 2> frames{};
        std::vector<std::vector<uint64_t>> recycled_u64_vecs{};

        void clear_tx() noexcept
        {
            pending_dirty.written_slots.clear();
            pending_dirty.all_storage_written_accts.clear();
            pending_dirty.all_keccak_written_accts.clear();
            pending_dirty.meta_dirty_accts.clear();
            pending_dirty.debited_accts.clear();
            pending_dirty.guards.clear();
            addr_storage_flags.clear();
        }
    };

    struct InfDiagKey
    {
        Address top_to{};
        uint32_t top_sel{0};
        Address fail_addr{};
        uint32_t fail_sel{0};
        uint8_t reason{0};
        uint8_t pad[3]{};

        bool operator==(InfDiagKey const &) const noexcept = default;
    };

    struct InfDiagKeyHash
    {
        using is_avalanching = void;
        size_t operator()(InfDiagKey const &k) const noexcept
        {
            uint64_t h = hash_account_key(k.top_to) ^
                         fp_mix64(hash_account_key(k.fail_addr) +
                                  (static_cast<uint64_t>(k.top_sel) << 32) +
                                  static_cast<uint64_t>(k.fail_sel) +
                                  (static_cast<uint64_t>(k.reason) << 56));
            return static_cast<size_t>(fp_mix64(h));
        }
    };

    enum class InfReason : uint8_t
    {
        None = 0,
        NoToOrAuth = 1,
        TopMetaDirty = 2,
        SelSumInf = 3,
        SelSumNull = 4,
        AcctEffUnk = 5,
        SubTargetUnk = 6,
        SubTargetPoison = 7,
        SubMetaDirty = 8,
        SubDepthOrCount = 9,
        SubLoopNonSelf = 10,
        SubLoopDelegate = 11,
        PeStepLimit = 12,
        PeStateLimit = 13,
        PeDynJump = 14,
        PeCreateOrDestruct = 15,
        PeOpcode = 16,
        CmTopAcct = 17,
        CmSubAcct = 18,
        CmPeCode = 19,
        CmStage1Code = 20,
        CmSloadFail = 21,
        Other = 22,
    };

    [[nodiscard]] char const *inf_reason_name(InfReason const r) noexcept
    {
        switch (r) {
        case InfReason::NoToOrAuth:
            return "no_to_or_auth";
        case InfReason::TopMetaDirty:
            return "top_meta_dirty";
        case InfReason::SelSumInf:
            return "sel_sum_inf";
        case InfReason::SelSumNull:
            return "sel_sum_null";
        case InfReason::AcctEffUnk:
            return "acct_eff_unk";
        case InfReason::SubTargetUnk:
            return "sub_target_unk";
        case InfReason::SubTargetPoison:
            return "sub_poison";
        case InfReason::SubMetaDirty:
            return "sub_meta_dirty";
        case InfReason::SubDepthOrCount:
            return "sub_depth_or_cnt";
        case InfReason::SubLoopNonSelf:
            return "sub_loop_nonself";
        case InfReason::SubLoopDelegate:
            return "sub_loop_delegate";
        case InfReason::PeStepLimit:
            return "pe_step_limit";
        case InfReason::PeStateLimit:
            return "pe_state_limit";
        case InfReason::PeDynJump:
            return "pe_dyn_jump";
        case InfReason::PeCreateOrDestruct:
            return "pe_create_destr";
        case InfReason::PeOpcode:
            return "pe_opcode";
        case InfReason::CmTopAcct:
            return "cm_top_acct";
        case InfReason::CmSubAcct:
            return "cm_sub_acct";
        case InfReason::CmPeCode:
            return "cm_pe_code";
        case InfReason::CmStage1Code:
            return "cm_stage1_code";
        case InfReason::CmSloadFail:
            return "cm_sload_fail";
        default:
            return "other";
        }
    }

    struct InfDiagCollector
    {
        int top_n{0};
        std::mutex mtx{};
        std::array<uint64_t, 24> reason_counts{};
        std::array<uint64_t, 24> cm_reason_counts{};
        std::array<uint64_t, 24> sload_cm_under_counts{};
        ankerl::unordered_dense::map<InfDiagKey, uint64_t, InfDiagKeyHash>
            counts{};
        uint64_t pe_ok_cnt{0};
        uint64_t pe_fail_cnt{0};
        uint64_t pe_cap_cnt{0};
        uint64_t pe_ok_ns{0};
        uint64_t pe_fail_ns{0};
        uint64_t pe_cap_ns{0};
        uint64_t pe_build_cnt{0};
        uint64_t pe_build_ns{0};
        struct PeFailPcKey
        {
            Address addr{};
            uint32_t sel{0};
            uint32_t pc{0};
            uint8_t reason{0};
            uint8_t wl{0};
            bool operator==(PeFailPcKey const &) const noexcept = default;
        };
        struct PeFailPcKeyHash
        {
            using is_avalanching = void;
            size_t operator()(PeFailPcKey const &k) const noexcept
            {
                return static_cast<size_t>(fp_mix64(
                    hash_account_key(k.addr) ^
                    (static_cast<uint64_t>(k.sel) << 32) ^
                    (static_cast<uint64_t>(k.pc) << 8) ^
                    (static_cast<uint64_t>(k.reason) << 1) ^ k.wl));
            }
        };
        ankerl::unordered_dense::map<PeFailPcKey, uint64_t, PeFailPcKeyHash>
            pe_fail_pcs{};

        void record_pe_timing(
            bool const is_cap, bool const ok, uint64_t const ns)
        {
            if (MONAD_LIKELY(top_n <= 0)) {
                return;
            }
            std::lock_guard<std::mutex> const lk{mtx};
            if (is_cap) {
                ++pe_cap_cnt;
                pe_cap_ns += ns;
            }
            else if (ok) {
                ++pe_ok_cnt;
                pe_ok_ns += ns;
            }
            else {
                ++pe_fail_cnt;
                pe_fail_ns += ns;
            }
        }

        void record_pe_build(uint64_t const ns)
        {
            if (MONAD_LIKELY(top_n <= 0)) {
                return;
            }
            std::lock_guard<std::mutex> const lk{mtx};
            ++pe_build_cnt;
            pe_build_ns += ns;
        }

        void record_pe_fail_pc(
            Address const &addr, uint32_t const sel, uint32_t const pc,
            InfReason const r, bool const wl)
        {
            if (MONAD_LIKELY(top_n <= 0)) {
                return;
            }
            std::lock_guard<std::mutex> const lk{mtx};
            ++pe_fail_pcs[PeFailPcKey{
                .addr = addr,
                .sel = sel,
                .pc = pc,
                .reason = static_cast<uint8_t>(r),
                .wl = static_cast<uint8_t>(wl ? 1u : 0u)}];
        }

        InfDiagCollector()
        {
            if (char const *const env = std::getenv("MONAD_DUMP_INF_TOP");
                env != nullptr && *env != '\0') {
                top_n = std::atoi(env);
            }
        }

        void record(
            InfDiagKey const &k, bool const is_cache_miss = false,
            InfReason const underlying_sload_reason = InfReason::None)
        {
            if (MONAD_LIKELY(top_n <= 0)) {
                return;
            }
            std::lock_guard<std::mutex> const lk{mtx};
            if (is_cache_miss) {
                if (k.reason < cm_reason_counts.size()) {
                    ++cm_reason_counts[k.reason];
                }
                if (static_cast<InfReason>(k.reason) == InfReason::CmSloadFail &&
                    static_cast<size_t>(underlying_sload_reason) <
                        sload_cm_under_counts.size()) {
                    ++sload_cm_under_counts[static_cast<size_t>(
                        underlying_sload_reason)];
                }
                return;
            }
            if (k.reason < reason_counts.size()) {
                ++reason_counts[k.reason];
            }
            ++counts[k];
        }

        void dump_if_enabled()
        {
            if (top_n <= 0) {
                return;
            }
            std::lock_guard<std::mutex> const lk{mtx};
            uint64_t cm_total = 0;
            for (uint64_t const c : cm_reason_counts) {
                cm_total += c;
            }
            if (cm_total > 0) {
                LOG_INFO("=== CACHE_MISS_INF BREAKDOWN (total={}) ===", cm_total);
                for (size_t r = 1; r < cm_reason_counts.size(); ++r) {
                    if (cm_reason_counts[r] > 0) {
                        LOG_INFO(
                            "  cm_reason={:<18} count={:8} ({:5.2f}%)",
                            inf_reason_name(static_cast<InfReason>(r)),
                            cm_reason_counts[r],
                            100.0 * static_cast<double>(cm_reason_counts[r]) /
                                static_cast<double>(
                                    std::max<uint64_t>(1u, cm_total)));
                    }
                }
                uint64_t sl_tot = 0;
                for (uint64_t const c : sload_cm_under_counts) {
                    sl_tot += c;
                }
                if (sl_tot > 0) {
                    LOG_INFO("  --- cm_sload_fail underlying reasons (total={}) ---", sl_tot);
                    for (size_t r = 0; r < sload_cm_under_counts.size(); ++r) {
                        if (sload_cm_under_counts[r] > 0) {
                            LOG_INFO(
                                "    under={:<18} count={:8} ({:5.2f}%)",
                                inf_reason_name(static_cast<InfReason>(r)),
                                sload_cm_under_counts[r],
                                100.0 *
                                    static_cast<double>(
                                        sload_cm_under_counts[r]) /
                                    static_cast<double>(
                                        std::max<uint64_t>(1u, sl_tot)));
                        }
                    }
                }
            }
            if (pe_ok_cnt + pe_fail_cnt + pe_cap_cnt + pe_build_cnt > 0u) {
                LOG_INFO(
                    "=== PE PROFILE: ok={} ({:.3f}s, {:.1f}us/call), "
                    "fail={} ({:.3f}s, {:.1f}us/call), cap={} ({:.3f}s), "
                    "art_build={} ({:.3f}s) ===",
                    pe_ok_cnt,
                    static_cast<double>(pe_ok_ns) / 1e9,
                    static_cast<double>(pe_ok_ns) /
                        (1e3 * static_cast<double>(std::max<uint64_t>(1u, pe_ok_cnt))),
                    pe_fail_cnt,
                    static_cast<double>(pe_fail_ns) / 1e9,
                    static_cast<double>(pe_fail_ns) /
                        (1e3 * static_cast<double>(std::max<uint64_t>(1u, pe_fail_cnt))),
                    pe_cap_cnt,
                    static_cast<double>(pe_cap_ns) / 1e9,
                    pe_build_cnt,
                    static_cast<double>(pe_build_ns) / 1e9);
                std::vector<std::pair<PeFailPcKey, uint64_t>> pitems(
                    pe_fail_pcs.begin(), pe_fail_pcs.end());
                std::sort(
                    pitems.begin(),
                    pitems.end(),
                    [](auto const &a, auto const &b) {
                        return a.second > b.second;
                    });
                size_t const plim = std::min<size_t>(15u, pitems.size());
                for (size_t i = 0; i < plim; ++i) {
                    auto const &[pk, pcnt] = pitems[i];
                    LOG_INFO(
                        "  PE_FAIL #{:02} cnt={:5} addr={}:0x{:08x} pc=0x{:x} "
                        "wl={} reason={}",
                        i + 1,
                        pcnt,
                        pk.addr,
                        pk.sel,
                        pk.pc,
                        pk.wl,
                        inf_reason_name(static_cast<InfReason>(pk.reason)));
                }
            }
            if (counts.empty()) {
                return;
            }
            uint64_t total = 0;
            for (uint64_t const c : reason_counts) {
                total += c;
            }
            LOG_INFO("=== ANALYSIS_INF CENSUS (total={}) ===", total);
            for (size_t r = 1; r < reason_counts.size(); ++r) {
                if (reason_counts[r] > 0) {
                    LOG_INFO(
                        "  reason={:<18} count={:8} ({:5.2f}%)",
                        inf_reason_name(static_cast<InfReason>(r)),
                        reason_counts[r],
                        100.0 * static_cast<double>(reason_counts[r]) /
                            static_cast<double>(std::max<uint64_t>(1u, total)));
                }
            }
            std::vector<std::pair<InfDiagKey, uint64_t>> items(
                counts.begin(), counts.end());
            std::sort(
                items.begin(),
                items.end(),
                [](auto const &a, auto const &b) {
                    return a.second > b.second;
                });
            size_t const lim = std::min<size_t>(
                static_cast<size_t>(top_n), items.size());
            uint64_t cum = 0;
            for (size_t i = 0; i < lim; ++i) {
                auto const &[k, cnt] = items[i];
                cum += cnt;
                LOG_INFO(
                    "  #{:02} cnt={:6} ({:5.2f}% cum={:5.2f}%) top={}:0x{:08x} "
                    "fail={}:0x{:08x} reason={}",
                    i + 1,
                    cnt,
                    100.0 * static_cast<double>(cnt) /
                        static_cast<double>(std::max<uint64_t>(1u, total)),
                    100.0 * static_cast<double>(cum) /
                        static_cast<double>(std::max<uint64_t>(1u, total)),
                    k.top_to,
                    k.top_sel,
                    k.fail_addr,
                    k.fail_sel,
                    inf_reason_name(static_cast<InfReason>(k.reason)));
            }
        }
    };

    InfDiagCollector &inf_diag_collector()
    {
        static InfDiagCollector inst{};
        return inst;
    }

    struct Instantiator
    {
        StaticSummaryStore const &store;
        BlockState const &block_state;
        BlockHeader const &header;
        BlockStaticEnv const &env;
        BlockDirtyTracker const &block_dirty;
        InstantiatorScratch &scratch;
        TxFootprint &fp;
        uint32_t tx_index{0};
        bool allow_prestate_guards{false};

        TxPendingDirty &pending_dirty{scratch.pending_dirty};
        uint32_t subcall_count{0};
        bool hit_cache_miss{false};
        bool sload_cache_missed{false};
        bool sload_dirty_or_missed{false};
        bool used_router_spec{false};
        bool used_wildcard_storage{false};
        bool used_abstract_pe{false};
        uint32_t pe_steps_remaining{1600u};
        Address fail_addr{};
        uint32_t fail_sel{0};
        InfReason fail_reason{InfReason::None};
        struct FailedPeEntry
        {
            uint64_t key{0};
            InfReason reason{InfReason::None};
            Address faddr{};
            uint32_t fsel{0};
        };
        std::vector<FailedPeEntry> failed_pe_calls{};
        struct ActiveSStoreVal
        {
            Address addr{};
            bytes32_t slot{};
            AbsVal val{};
        };
        std::vector<ActiveSStoreVal> active_sstore_vals{};
        std::vector<std::pair<Address, uint8_t>> &addr_storage_flags{
            scratch.addr_storage_flags};

        void taint_active_sstore_slot(
            Address const &addr, bytes32_t const &slot) noexcept
        {
            for (auto &av : active_sstore_vals) {
                if (av.addr == addr && av.slot == slot) {
                    av.val = AbsVal::top();
                }
            }
        }

        void taint_active_sstore_all(
            Address const &addr, bool const keccak_only = false) noexcept
        {
            for (auto &av : active_sstore_vals) {
                if (av.addr == addr &&
                    (!keccak_only ||
                     !BlockDirtyTracker::is_small_flat_slot(av.slot))) {
                    av.val = AbsVal::top();
                }
            }
        }

        struct FrameRollbackSnap
        {
            size_t reads_sz{0};
            size_t writes_sz{0};
            size_t guards_sz{0};
            size_t ws_sz{0};
            size_t all_w_sz{0};
            size_t all_kw_sz{0};
            size_t meta_d_sz{0};
            size_t deb_sz{0};
            std::vector<std::pair<Address, uint8_t>> *addr_flags_buf{nullptr};
            uint32_t subcall_cnt{0};
            bool used_wcard{false};
            bool fp_wcard{false};
            bool touches_fee{false};
            bool sload_cmiss{false};
            bool sload_dirty{false};
            bool used_rspec{false};
            bool hit_cmiss{false};
        };

        [[nodiscard]] FrameRollbackSnap take_frame_snap(
            std::vector<std::pair<Address, uint8_t>> &buf) const
        {
            buf = addr_storage_flags;
            return FrameRollbackSnap{
                .reads_sz = fp.reads.size(),
                .writes_sz = fp.writes.size(),
                .guards_sz = pending_dirty.guards.size(),
                .ws_sz = pending_dirty.written_slots.size(),
                .all_w_sz = pending_dirty.all_storage_written_accts.size(),
                .all_kw_sz = pending_dirty.all_keccak_written_accts.size(),
                .meta_d_sz = pending_dirty.meta_dirty_accts.size(),
                .deb_sz = pending_dirty.debited_accts.size(),
                .addr_flags_buf = &buf,
                .subcall_cnt = subcall_count,
                .used_wcard = used_wildcard_storage,
                .fp_wcard = fp.has_wildcard_storage,
                .touches_fee = fp.touches_fee_recipient,
                .sload_cmiss = sload_cache_missed,
                .sload_dirty = sload_dirty_or_missed,
                .used_rspec = used_router_spec,
                .hit_cmiss = hit_cache_miss};
        }

        void restore_frame_snap(FrameRollbackSnap const &s)
        {
            fp.reads.resize(s.reads_sz);
            fp.writes.resize(s.writes_sz);
            pending_dirty.guards.resize(s.guards_sz);
            pending_dirty.written_slots.resize(s.ws_sz);
            pending_dirty.all_storage_written_accts.resize(s.all_w_sz);
            pending_dirty.all_keccak_written_accts.resize(s.all_kw_sz);
            pending_dirty.meta_dirty_accts.resize(s.meta_d_sz);
            pending_dirty.debited_accts.resize(s.deb_sz);
            if (s.addr_flags_buf != nullptr) {
                addr_storage_flags = *s.addr_flags_buf;
            }
            subcall_count = s.subcall_cnt;
            used_wildcard_storage = s.used_wcard;
            fp.has_wildcard_storage = s.fp_wcard;
            fp.touches_fee_recipient = s.touches_fee;
            sload_cache_missed = s.sload_cmiss;
            sload_dirty_or_missed = s.sload_dirty;
            used_router_spec = s.used_rspec;
            hit_cache_miss = s.hit_cmiss;
            fp.infinite = false;
            fail_reason = InfReason::None;
            fail_addr = Address{};
            fail_sel = 0u;
        }

        [[nodiscard]] PeCodeArtifact const *
        get_pe_artifact(bytes32_t const &code_hash) const
        {
            struct TlPeEntry
            {
                uint64_t store_id{0};
                bytes32_t code_hash{};
                std::shared_ptr<PeCodeArtifact const> art{};
            };
            thread_local std::array<TlPeEntry, 512> tl_pe{};

            uint64_t w0 = 0;
            std::memcpy(&w0, code_hash.bytes, sizeof(w0));
            size_t const cidx =
                static_cast<size_t>((w0 * 0x9e3779b97f4a7c15ULL) >> 55);
            auto &ce = tl_pe[cidx];
            uint64_t const sid = store.store_id();
            if (sid != 0u && ce.store_id == sid && ce.code_hash == code_hash &&
                ce.art != nullptr) {
                return ce.art.get();
            }

            auto art = store.find_pe_artifact(code_hash);
            if (art == nullptr) {
                auto icode = block_state.try_find_intercode_cached(code_hash);
                if (icode == nullptr) {
                    return nullptr;
                }
                bool const do_prof =
                    MONAD_UNLIKELY(inf_diag_collector().top_n > 0);
                auto const t0 = do_prof ? std::chrono::steady_clock::now()
                                        : std::chrono::steady_clock::time_point{};
                art = store.find_or_build_pe_artifact(
                    code_hash, {icode->code(), *icode->code_size()});
                if (do_prof) {
                    inf_diag_collector().record_pe_build(static_cast<uint64_t>(
                        std::chrono::duration_cast<std::chrono::nanoseconds>(
                            std::chrono::steady_clock::now() - t0)
                            .count()));
                }
            }
            if (art != nullptr && sid != 0u) {
                ce.store_id = sid;
                ce.code_hash = code_hash;
                ce.art = art;
            }
            return art.get();
        }

        [[nodiscard]] bool is_pure_precompile(Address const &a) const noexcept
        {
            return env.is_pure_precompile != nullptr &&
                   env.is_pure_precompile(a);
        }

        void emit_guard(PrestateGuard g)
        {
            g.max_tx_idx = tx_index;
            pending_dirty.guards.push_back(g);
        }

        void mark_inf(
            bool const cache_miss = false,
            InfReason const reason = InfReason::Other,
            Address const &faddr = Address{},
            uint32_t const fsel = 0u) noexcept
        {
            fp.infinite = true;
            if (cache_miss) {
                hit_cache_miss = true;
            }
            if (fail_reason == InfReason::None) {
                fail_reason = reason;
                fail_addr = faddr;
                fail_sel = fsel;
            }
        }

        // Look up account in pre-block BlockState/DbCache and check whether its
        // liveness / code_hash can be trusted across prior txs in this block.
        enum class AcctStatus : uint8_t
        {
            CacheMiss = 0,
            KnownAliveImmutableMeta = 1,
            KnownAliveMutableMeta = 2,
            KnownDead = 3,
            UnknownMaybeCreatedOrDestroyed = 4,
        };

        struct ResolvedAccount
        {
            AcctStatus status{AcctStatus::CacheMiss};
            std::optional<Account> acct{};
            StaticContractSummary const *contract{nullptr};
        };

        [[nodiscard]] bool is_pending_meta_dirty(Address const &addr) const noexcept
        {
            return std::find(
                       pending_dirty.meta_dirty_accts.begin(),
                       pending_dirty.meta_dirty_accts.end(),
                       addr) != pending_dirty.meta_dirty_accts.end();
        }

        bool lookup_preblock_account(
            Address const &addr, std::optional<Account> &out_acct,
            StaticContractSummary const **const out_contract = nullptr) const
        {
            if (auto const it = block_dirty.preblock_accts.find(addr);
                it != block_dirty.preblock_accts.end()) {
                out_acct = it->second.acct;
                if (out_contract != nullptr) {
                    *out_contract = it->second.contract;
                }
                return true;
            }
            if (!block_state.try_read_account_cached(addr, out_acct)) {
                return false;
            }
            StaticContractSummary const *contract = nullptr;
            if (out_acct.has_value() && out_acct->code_hash != NULL_HASH) {
                contract = store.find(out_acct->code_hash);
                if (contract == nullptr) {
                    if (auto icode = block_state.try_find_intercode_cached(
                            out_acct->code_hash);
                        icode != nullptr) {
                        if (store.has_async_workers()) {
                            store.enqueue_async_analyze(
                                out_acct->code_hash,
                                {icode->code(), *icode->code_size()});
                        }
                        else {
                            contract = store.find_or_analyze(
                                out_acct->code_hash,
                                {icode->code(), *icode->code_size()});
                        }
                    }
                }
            }
            block_dirty.preblock_accts.emplace(
                addr,
                BlockDirtyTracker::CachedPreblockAcct{
                    .acct = out_acct, .contract = contract});
            if (out_contract != nullptr) {
                *out_contract = contract;
            }
            return true;
        }

        ResolvedAccount resolve_account(Address const &addr)
        {
            ResolvedAccount r{};
            if (!lookup_preblock_account(addr, r.acct, &r.contract)) {
                r.status = AcctStatus::CacheMiss;
                return r;
            }

            if (is_dead(r.acct)) {
                if (block_dirty.created_or_meta_dirty_accts.contains(addr) ||
                    is_pending_meta_dirty(addr) ||
                    (env.is_fee_recipient(addr) && tx_index > 0)) {
                    r.status = AcctStatus::UnknownMaybeCreatedOrDestroyed;
                }
                else if (block_dirty.has_prior_inf && !allow_prestate_guards) {
                    r.status = AcctStatus::UnknownMaybeCreatedOrDestroyed;
                }
                else {
                    if (block_dirty.has_prior_inf) {
                        emit_guard(PrestateGuard{
                            .addr = addr,
                            .kind = PrestateGuardKind::AccountDead});
                    }
                    r.status = AcctStatus::KnownDead;
                }
                return r;
            }

            // Account is alive in pre-block state! Could an earlier tx in this
            // block have destroyed it or changed its code_hash?
            if (block_dirty.created_or_meta_dirty_accts.contains(addr) ||
                is_pending_meta_dirty(addr)) {
                r.status = AcctStatus::UnknownMaybeCreatedOrDestroyed;
                return r;
            }

            if (r.acct->code_hash == NULL_HASH) {
                // Alive EOA: if nonce > 0 (and not EIP-7702 delegated), EIP-684
                // guarantees CREATE/CREATE2 can NEVER deploy code here and it
                // can NEVER become dead!
                if (r.acct->nonce > 0) {
                    r.status = AcctStatus::KnownAliveImmutableMeta;
                }
                else if (block_dirty.has_prior_inf && !allow_prestate_guards) {
                    r.status = AcctStatus::UnknownMaybeCreatedOrDestroyed;
                }
                else {
                    if (block_dirty.has_prior_inf) {
                        emit_guard(PrestateGuard{
                            .addr = addr,
                            .kind = PrestateGuardKind::
                                AccountSameCodeAndIncarnation,
                            .expected_incarnation = r.acct->incarnation,
                            .expected_hash_or_val = r.acct->code_hash});
                    }
                    r.status = AcctStatus::KnownAliveImmutableMeta;
                }
                return r;
            }

            // Alive contract: under EIP-6780 (post-Cancun, pre-EIP-8246),
            // pre-existing contracts (incarnation from an earlier block) CANNOT
            // be destroyed by SELFDESTRUCT!
            if (env.eip_6780_active && !env.eip_8246_active &&
                !env.eip_7702_active) {
                r.status = AcctStatus::KnownAliveImmutableMeta;
                return r;
            }

            if (r.contract != nullptr && !r.contract->can_be_destroyed) {
                r.status = AcctStatus::KnownAliveImmutableMeta;
                return r;
            }

            if (block_dirty.has_prior_inf) {
                if (!allow_prestate_guards) {
                    r.status = AcctStatus::UnknownMaybeCreatedOrDestroyed;
                    return r;
                }
                emit_guard(PrestateGuard{
                    .addr = addr,
                    .kind = PrestateGuardKind::AccountSameCodeAndIncarnation,
                    .expected_incarnation = r.acct->incarnation,
                    .expected_hash_or_val = r.acct->code_hash});
            }

            r.status = (r.contract != nullptr)
                           ? AcctStatus::KnownAliveImmutableMeta
                           : AcctStatus::KnownAliveMutableMeta;
            return r;
        }

        void emit_meta_read(Address const &addr, ResolvedAccount const &ra)
        {
            if (env.is_fee_recipient(addr)) {
                if (!env.is_monad_chain &&
                    (ra.status == AcctStatus::KnownAliveImmutableMeta ||
                     ra.status == AcctStatus::KnownAliveMutableMeta)) {
                    fp.reads.push_back(hash_account_key(addr));
                }
                else {
                    fp.touches_fee_recipient = true;
                }
                return;
            }
            fp.reads.push_back(hash_account_key(addr));
            // On Monad (MONAD_FOUR+), dipped_into_reserve checks balance on
            // every EOA (code_hash == NULL_HASH) in state.current_.
            bool const monad_rb_eoa =
                env.is_monad_chain &&
                (!ra.acct.has_value() || ra.acct->code_hash == NULL_HASH);
            if (monad_rb_eoa ||
                (ra.status != AcctStatus::KnownAliveImmutableMeta &&
                 ra.status != AcctStatus::KnownAliveMutableMeta)) {
                fp.reads.push_back(hash_acct_bal_exact_key(addr));
            }
        }

        void emit_exact_balance_read(Address const &addr)
        {
            if (env.is_fee_recipient(addr)) {
                fp.touches_fee_recipient = true;
            }
            fp.reads.push_back(hash_account_key(addr));
            fp.reads.push_back(hash_acct_bal_exact_key(addr));
        }

        uint8_t &storage_flags_for(Address const &addr)
        {
            for (auto &[a, fl] : addr_storage_flags) {
                if (a == addr) {
                    return fl;
                }
            }
            addr_storage_flags.emplace_back(addr, 0u);
            return addr_storage_flags.back().second;
        }

        void emit_slot_key_only(
            Address const &addr, bytes32_t const &slot, bool const is_write)
        {
            if (env.is_fee_recipient(addr)) {
                fp.touches_fee_recipient = true;
            }
            uint8_t &fl = storage_flags_for(addr);
            if ((fl & 1u) == 0u) {
                fl |= 1u;
                fp.reads.push_back(hash_storage_wildcard_write_key(addr));
            }
            uint64_t const sk = hash_slot_key(addr, slot);
            if (is_write) {
                if ((fl & 2u) == 0u) {
                    fl |= 2u;
                    fp.reads.push_back(hash_storage_wildcard_read_key(addr));
                }
                fp.writes.push_back(sk);
            }
            else {
                fp.reads.push_back(sk);
            }
        }

        void emit_all_storage_raw(Address const &addr, bool const is_write)
        {
            if (env.is_fee_recipient(addr)) {
                fp.touches_fee_recipient = true;
            }
            used_wildcard_storage = true;
            fp.has_wildcard_storage = true;
            uint8_t &fl = storage_flags_for(addr);
            if (is_write) {
                if ((fl & 8u) == 0u) {
                    fl |= (8u | 4u | 2u | 1u);
                    fp.writes.push_back(hash_storage_wildcard_write_key(addr));
                    fp.writes.push_back(hash_storage_wildcard_read_key(addr));
                }
            }
            else {
                if ((fl & (8u | 4u)) == 0u) {
                    fl |= (4u | 2u);
                    if ((fl & 1u) == 0u) {
                        fl |= 1u;
                        fp.reads.push_back(
                            hash_storage_wildcard_write_key(addr));
                    }
                    fp.writes.push_back(hash_storage_wildcard_read_key(addr));
                }
            }
        }

        void emit_slot_access(
            Address const &addr, bytes32_t const &slot, bool const is_write)
        {
            emit_slot_key_only(addr, slot, is_write);
            if (is_write) {
                pending_dirty.written_slots.push_back(DirtySlotKey{addr, slot});
                if (!active_sstore_vals.empty()) {
                    taint_active_sstore_slot(addr, slot);
                }
            }
        }

        void emit_all_storage_access(Address const &addr, bool const is_write)
        {
            emit_all_storage_raw(addr, is_write);
            if (is_write) {
                if (std::find(
                        pending_dirty.all_storage_written_accts.begin(),
                        pending_dirty.all_storage_written_accts.end(),
                        addr) ==
                    pending_dirty.all_storage_written_accts.end()) {
                    pending_dirty.all_storage_written_accts.push_back(addr);
                }
                if (!active_sstore_vals.empty()) {
                    taint_active_sstore_all(addr, /*keccak_only=*/false);
                }
            }
        }

        void emit_all_keccak_storage_access(Address const &addr)
        {
            emit_all_storage_raw(addr, /*is_write=*/true);
            if (std::find(
                    pending_dirty.all_keccak_written_accts.begin(),
                    pending_dirty.all_keccak_written_accts.end(),
                    addr) == pending_dirty.all_keccak_written_accts.end()) {
                pending_dirty.all_keccak_written_accts.push_back(addr);
            }
            if (!active_sstore_vals.empty()) {
                taint_active_sstore_all(addr, /*keccak_only=*/true);
            }
        }

        std::optional<uint256_t> try_read_clean_sload(
            Address const &addr, bytes32_t const &slot,
            std::optional<PrestateGuard> *const deferred_guard = nullptr)
        {
            if (deferred_guard != nullptr) {
                deferred_guard->reset();
            }
            if (block_dirty.has_prior_inf && !allow_prestate_guards) {
                sload_dirty_or_missed = true;
                return std::nullopt;
            }
            if (block_dirty.is_slot_dirty(addr, slot) ||
                is_pending_meta_dirty(addr)) {
                sload_dirty_or_missed = true;
                return std::nullopt;
            }
            // Also check if THIS tx already wrote (addr, slot) or wildcard
            // storage on addr in an earlier subcall!
            if (std::find(
                    pending_dirty.all_storage_written_accts.begin(),
                    pending_dirty.all_storage_written_accts.end(),
                    addr) != pending_dirty.all_storage_written_accts.end()) {
                sload_dirty_or_missed = true;
                return std::nullopt;
            }
            if (!BlockDirtyTracker::is_small_flat_slot(slot) &&
                std::find(
                    pending_dirty.all_keccak_written_accts.begin(),
                    pending_dirty.all_keccak_written_accts.end(),
                    addr) != pending_dirty.all_keccak_written_accts.end()) {
                sload_dirty_or_missed = true;
                return std::nullopt;
            }
            for (auto const &ws : pending_dirty.written_slots) {
                if (ws.addr == addr && ws.slot == slot) {
                    sload_dirty_or_missed = true;
                    return std::nullopt;
                }
            }
            std::optional<Account> acct;
            if (!lookup_preblock_account(addr, acct)) {
                sload_cache_missed = true;
                sload_dirty_or_missed = true;
                return std::nullopt;
            }
            if (!acct.has_value() || is_dead(acct)) {
                if (env.is_fee_recipient(addr) && tx_index > 0) {
                    sload_dirty_or_missed = true;
                    return std::nullopt;
                }
                if (block_dirty.has_prior_inf) {
                    PrestateGuard g{
                        .addr = addr,
                        .kind = PrestateGuardKind::AccountDead,
                        .max_tx_idx = tx_index};
                    if (deferred_guard != nullptr) {
                        *deferred_guard = g;
                    }
                    else {
                        emit_guard(g);
                    }
                }
                return uint256_t{0};
            }
            bytes32_t val{};
            DirtySlotKey const dsk{addr, slot};
            if (auto const sit = block_dirty.preblock_slots.find(dsk);
                sit != block_dirty.preblock_slots.end()) {
                val = sit->second;
            }
            else if (!block_state.try_read_storage_cached(
                         addr, acct->incarnation, slot, val)) {
                sload_cache_missed = true;
                sload_dirty_or_missed = true;
                return std::nullopt;
            }
            else {
                block_dirty.preblock_slots.emplace(dsk, val);
            }
            if (block_dirty.has_prior_inf) {
                PrestateGuard g{
                    .addr = addr,
                    .kind = PrestateGuardKind::SlotUnchanged,
                    .max_tx_idx = tx_index,
                    .expected_incarnation = acct->incarnation,
                    .expected_hash_or_val = val,
                    .slot = slot};
                if (deferred_guard != nullptr) {
                    *deferred_guard = g;
                }
                else {
                    emit_guard(g);
                }
            }
            return load_be<uint256_t>(val);
        }

        // Evaluate an expression node from a Stage 1 StaticSelectorSummary
        std::optional<uint256_t> eval_summary_expr(
            StaticSelectorSummary const &sum, FrameCtx const &fctx,
            uint16_t const eid, MemoEntry *const memo,
            uint8_t *const memo_vis)
        {
            if (eid == STATIC_EXPR_INVALID || eid >= sum.exprs.size()) {
                return std::nullopt;
            }
            if (memo_vis[eid] == 2u) {
                return memo[eid].has_val
                           ? std::optional<uint256_t>{memo[eid].val}
                           : std::nullopt;
            }
            if (memo_vis[eid] == 1u) {
                return std::nullopt;
            }
            memo_vis[eid] = 1u;

            auto const &n = sum.exprs[eid];
            std::optional<uint256_t> res = std::nullopt;

            switch (n.op) {
            case StaticExprOp::Const:
                res = n.imm;
                break;
            case StaticExprOp::SelfAddress:
                res = address_to_u256(fctx.self_addr);
                break;
            case StaticExprOp::Caller:
                res = address_to_u256(fctx.caller);
                break;
            case StaticExprOp::Origin:
                res = address_to_u256(fctx.origin);
                break;
            case StaticExprOp::CallValue:
                res = fctx.call_value;
                break;
            case StaticExprOp::CallDataSize:
                if (fctx.calldata.has_known_size) {
                    res = uint256_t{fctx.calldata.size};
                }
                break;
            case StaticExprOp::Coinbase:
                res = address_to_u256(header.beneficiary);
                break;
            case StaticExprOp::Timestamp:
                res = uint256_t{header.timestamp};
                break;
            case StaticExprOp::Number:
                res = uint256_t{header.number};
                break;
            case StaticExprOp::PrevRandao:
                res = header.difficulty
                          ? header.difficulty
                          : load_be<uint256_t>(header.prev_randao);
                break;
            case StaticExprOp::GasLimit:
                res = uint256_t{header.gas_limit};
                break;
            case StaticExprOp::ChainId:
                res = env.chain_id;
                break;
            case StaticExprOp::BaseFee:
                res = header.base_fee_per_gas.value_or(0);
                break;
            case StaticExprOp::CodeSize:
                res = n.imm;
                break;
            case StaticExprOp::CallDataLoad: {
                auto const off =
                    eval_summary_expr(sum, fctx, n.a, memo, memo_vis);
                if (off.has_value() &&
                    *off <= std::numeric_limits<uint64_t>::max()) {
                    res = fctx.calldata.load_word(static_cast<uint64_t>(*off));
                }
                break;
            }
            case StaticExprOp::SLoad: {
                auto const slot_u =
                    eval_summary_expr(sum, fctx, n.a, memo, memo_vis);
                if (slot_u.has_value()) {
                    bytes32_t const sk = store_be_as<bytes32_t>(*slot_u);
                    emit_slot_key_only(fctx.self_addr, sk, /*is_write=*/false);
                    res = try_read_clean_sload(fctx.self_addr, sk);
                }
                else {
                    emit_all_storage_raw(fctx.self_addr, /*is_write=*/false);
                }
                break;
            }
            case StaticExprOp::Keccak256: {
                std::array<uint8_t, MAX_KECCAK_LEN> buf{};
                size_t pos = 0;
                bool ok = true;
                for (uint16_t i = 0; i < n.b; ++i) {
                    auto const &sl = sum.keccak_slices[n.a + i];
                    auto const v =
                        eval_summary_expr(sum, fctx, sl.expr, memo, memo_vis);
                    if (!v.has_value() || pos + sl.byte_len > MAX_KECCAK_LEN) {
                        ok = false;
                        break;
                    }
                    auto const wb = store_be_as<bytes32_t>(*v);
                    std::memcpy(
                        buf.data() + pos, wb.bytes + sl.byte_off, sl.byte_len);
                    pos += sl.byte_len;
                }
                if (ok) {
                    auto const h = keccak256({buf.data(), pos});
                    res = load_be<uint256_t>(h.bytes);
                }
                break;
            }
            case StaticExprOp::IsZero:
            case StaticExprOp::Not:
            case StaticExprOp::Clz: {
                auto const va =
                    eval_summary_expr(sum, fctx, n.a, memo, memo_vis);
                if (va.has_value()) {
                    res = eval_unary_u256(n.op, *va);
                }
                break;
            }
            case StaticExprOp::AddMod:
            case StaticExprOp::MulMod: {
                auto const va =
                    eval_summary_expr(sum, fctx, n.a, memo, memo_vis);
                auto const vb =
                    eval_summary_expr(sum, fctx, n.b, memo, memo_vis);
                auto const vc =
                    eval_summary_expr(sum, fctx, n.c, memo, memo_vis);
                if (va && vb && vc) {
                    res = (n.op == StaticExprOp::AddMod)
                              ? (*vc == 0 ? uint256_t{0}
                                          : addmod(*va, *vb, *vc))
                              : (*vc == 0 ? uint256_t{0}
                                          : mulmod(*va, *vb, *vc));
                }
                break;
            }
            case StaticExprOp::Select: {
                auto const va =
                    eval_summary_expr(sum, fctx, n.a, memo, memo_vis);
                if (va.has_value()) {
                    res = (*va != 0)
                              ? eval_summary_expr(
                                    sum, fctx, n.b, memo, memo_vis)
                              : eval_summary_expr(
                                    sum, fctx, n.c, memo, memo_vis);
                }
                else {
                    auto const vb =
                        eval_summary_expr(sum, fctx, n.b, memo, memo_vis);
                    auto const vc =
                        eval_summary_expr(sum, fctx, n.c, memo, memo_vis);
                    if (vb.has_value() && vc.has_value() && *vb == *vc) {
                        res = *vb;
                    }
                }
                break;
            }
            case StaticExprOp::OpaqueSym:
                break;
            default: {
                auto const va =
                    eval_summary_expr(sum, fctx, n.a, memo, memo_vis);
                // Short-circuit AND/OR/MUL with 0!
                if (n.op == StaticExprOp::And && va && *va == 0) {
                    res = uint256_t{0};
                    break;
                }
                auto const vb =
                    eval_summary_expr(sum, fctx, n.b, memo, memo_vis);
                if (n.op == StaticExprOp::And && vb && *vb == 0) {
                    res = uint256_t{0};
                    break;
                }
                if (va && vb) {
                    res = eval_binary_u256(n.op, *va, *vb);
                }
                else if (
                    fctx.calldata.has_known_selector &&
                    (!fctx.calldata.has_known_size ||
                     fctx.calldata.size >= 4u)) {
                    auto const is_cd0 = [&](uint16_t const id) noexcept {
                        if (id == STATIC_EXPR_INVALID) {
                            return false;
                        }
                        auto const &ce = sum.exprs[id];
                        return ce.op == StaticExprOp::CallDataLoad &&
                               ce.a != STATIC_EXPR_INVALID &&
                               sum.exprs[ce.a].op == StaticExprOp::Const &&
                               sum.exprs[ce.a].imm == 0u;
                    };
                    uint256_t const top4_m = uint256_t{0xffffffffULL} << 224;
                    if (n.op == StaticExprOp::Shr && va && *va >= 224u &&
                        *va < 256u && is_cd0(n.b)) {
                        res = (uint256_t{fctx.calldata.selector} << 224) >>
                              static_cast<unsigned>(*va);
                    }
                    else if (
                        n.op == StaticExprOp::And &&
                        ((va && (*va & ~top4_m) == 0u && is_cd0(n.b)) ||
                         (vb && (*vb & ~top4_m) == 0u && is_cd0(n.a)))) {
                        uint256_t const m = va ? *va : *vb;
                        res = (uint256_t{fctx.calldata.selector} << 224) & m;
                    }
                    else if (n.op == StaticExprOp::Shr && va && *va >= 256) {
                        res = uint256_t{0};
                    }
                    else if (n.op == StaticExprOp::Shl && va && *va >= 256) {
                        res = uint256_t{0};
                    }
                }
                else if (
                    n.op == StaticExprOp::Shr && va &&
                    *va >= 256) {
                    res = uint256_t{0};
                }
                else if (
                    n.op == StaticExprOp::Shl && va &&
                    *va >= 256) {
                    res = uint256_t{0};
                }
                break;
            }
            }

            if (res.has_value()) {
                memo[eid].val = *res;
                memo[eid].has_val = true;
            }
            else {
                memo[eid].has_val = false;
            }
            memo_vis[eid] = 2u;
            return res;
        }

        // Bounded multi-value evaluation (<= 4 concrete values) when a Select
        // condition is unknown at runtime (e.g. Select(runtime_cond, token0, token1)).
        StaticSet4 eval_summary_expr_set(
            StaticSelectorSummary const &sum, FrameCtx const &fctx,
            uint16_t const eid, MemoEntry *const memo,
            uint8_t *const memo_vis, uint32_t const depth = 0)
        {
            auto const single =
                eval_summary_expr(sum, fctx, eid, memo, memo_vis);
            if (single.has_value()) {
                StaticSet4 out{};
                out.vals[0] = *single;
                out.count = 1u;
                out.ok = true;
                return out;
            }
            if (depth > 6u || eid == STATIC_EXPR_INVALID ||
                eid >= sum.exprs.size()) {
                return {};
            }

            auto const &n = sum.exprs[eid];
            switch (n.op) {
            case StaticExprOp::Select: {
                if (n.a < sum.exprs.size() && memo_vis[n.a] == 2u &&
                    memo[n.a].has_val) {
                    uint16_t const chosen = (memo[n.a].val != 0) ? n.b : n.c;
                    return eval_summary_expr_set(
                        sum, fctx, chosen, memo, memo_vis, depth + 1u);
                }
                auto const sb = eval_summary_expr_set(
                    sum, fctx, n.b, memo, memo_vis, depth + 1u);
                if (!sb.ok) {
                    return {};
                }
                auto const sc = eval_summary_expr_set(
                    sum, fctx, n.c, memo, memo_vis, depth + 1u);
                if (!sc.ok) {
                    return {};
                }
                StaticSet4 out = sb;
                for (uint8_t i = 0; i < sc.count; ++i) {
                    if (!out.add_unique(sc.vals[i])) {
                        return {};
                    }
                }
                return out;
            }
            case StaticExprOp::CallDataLoad: {
                auto const sa = eval_summary_expr_set(
                    sum, fctx, n.a, memo, memo_vis, depth + 1u);
                if (!sa.ok || sa.count == 0u) {
                    return {};
                }
                StaticSet4 out{};
                out.ok = true;
                for (uint8_t i = 0; i < sa.count; ++i) {
                    if (sa.vals[i] > std::numeric_limits<uint64_t>::max()) {
                        return {};
                    }
                    auto const w = fctx.calldata.load_word(
                        static_cast<uint64_t>(sa.vals[i]));
                    if (!w.has_value() || !out.add_unique(*w)) {
                        return {};
                    }
                }
                return out;
            }
            case StaticExprOp::Add:
            case StaticExprOp::Sub:
            case StaticExprOp::And:
            case StaticExprOp::Or:
            case StaticExprOp::XOr:
            case StaticExprOp::Shl:
            case StaticExprOp::Shr: {
                auto const sa = eval_summary_expr_set(
                    sum, fctx, n.a, memo, memo_vis, depth + 1u);
                if (!sa.ok) {
                    return {};
                }
                auto const sb = eval_summary_expr_set(
                    sum, fctx, n.b, memo, memo_vis, depth + 1u);
                if (!sb.ok) {
                    return {};
                }
                if (static_cast<uint32_t>(sa.count) *
                        static_cast<uint32_t>(sb.count) >
                    4u) {
                    return {};
                }
                StaticSet4 out{};
                out.ok = true;
                for (uint8_t i = 0; i < sa.count; ++i) {
                    for (uint8_t j = 0; j < sb.count; ++j) {
                        if (!out.add_unique(eval_binary_u256(
                                n.op, sa.vals[i], sb.vals[j]))) {
                            return {};
                        }
                    }
                }
                return out;
            }
            case StaticExprOp::Keccak256: {
                if (n.b == 0u || n.b > 3u) {
                    return {};
                }
                std::array<StaticSet4, 3> slice_sets{};
                uint32_t prod = 1u;
                size_t total_bytes = 0u;
                for (uint16_t k = 0; k < n.b; ++k) {
                    auto const &sl = sum.keccak_slices[n.a + k];
                    total_bytes += sl.byte_len;
                    if (total_bytes > MAX_KECCAK_LEN) {
                        return {};
                    }
                    slice_sets[k] = eval_summary_expr_set(
                        sum, fctx, sl.expr, memo, memo_vis, depth + 1u);
                    if (!slice_sets[k].ok || slice_sets[k].count == 0u) {
                        return {};
                    }
                    prod *= slice_sets[k].count;
                    if (prod > 4u) {
                        return {};
                    }
                }
                StaticSet4 out{};
                out.ok = true;
                uint8_t const c0 = slice_sets[0].count;
                uint8_t const c1 = (n.b >= 2u) ? slice_sets[1].count : 1u;
                uint8_t const c2 = (n.b >= 3u) ? slice_sets[2].count : 1u;
                for (uint8_t i0 = 0; i0 < c0; ++i0) {
                    for (uint8_t i1 = 0; i1 < c1; ++i1) {
                        for (uint8_t i2 = 0; i2 < c2; ++i2) {
                            std::array<uint8_t, MAX_KECCAK_LEN> buf{};
                            size_t pos = 0;
                            uint256_t const chosen[3]{
                                slice_sets[0].vals[i0],
                                (n.b >= 2u) ? slice_sets[1].vals[i1]
                                            : uint256_t{0},
                                (n.b >= 3u) ? slice_sets[2].vals[i2]
                                            : uint256_t{0}};
                            for (uint16_t k = 0; k < n.b; ++k) {
                                auto const &sl = sum.keccak_slices[n.a + k];
                                auto const wb = store_be_as<bytes32_t>(chosen[k]);
                                std::memcpy(
                                    buf.data() + pos,
                                    wb.bytes + sl.byte_off,
                                    sl.byte_len);
                                pos += sl.byte_len;
                            }
                            auto const h = keccak256({buf.data(), pos});
                            if (!out.add_unique(load_be<uint256_t>(h.bytes))) {
                                return {};
                            }
                        }
                    }
                }
                return out;
            }
            default:
                return {};
            }
        }

        void handle_blockhash_effect(std::optional<uint256_t> const &bn)
        {
            auto const ra = resolve_account(BLOCK_HISTORY_ADDRESS);
            emit_meta_read(BLOCK_HISTORY_ADDRESS, ra);
            if (env.eip_2935_active ||
                ra.status == AcctStatus::CacheMiss ||
                ra.status == AcctStatus::UnknownMaybeCreatedOrDestroyed ||
                (ra.acct.has_value() && ra.acct->code_hash != NULL_HASH)) {
                if (bn.has_value()) {
                    uint256_t const idx = *bn % 8191u;
                    emit_slot_access(
                        BLOCK_HISTORY_ADDRESS,
                        store_be_as<bytes32_t>(idx),
                        /*is_write=*/false);
                }
                else {
                    emit_all_storage_access(
                        BLOCK_HISTORY_ADDRESS, /*is_write=*/false);
                }
            }
        }

        void dispatch_subcall(
            FrameCtx const &parent_ctx, StaticSubCallKind const kind,
            Address const &target, std::optional<uint256_t> const &val_opt,
            SymCallDataView const &sub_cd, bool const repeated_in_loop = false,
            bool const capture_ret = false,
            std::vector<uint8_t> *const out_ret_v = nullptr,
            std::vector<uint8_t> *const out_ret_k = nullptr,
            bool *const out_ret_det = nullptr)
        {
            if (out_ret_det != nullptr) {
                *out_ret_det = false;
            }
            if (fp.infinite) {
                return;
            }
            if (++subcall_count > MAX_SUBCALLS_PER_TX ||
                parent_ctx.depth >= MAX_SUBCALL_DEPTH) {
                mark_inf(false, InfReason::SubDepthOrCount, target, 0u);
                return;
            }

            if (target == staking::STAKING_CA && env.is_monad_chain) {
                mark_inf();
                return;
            }

            std::optional<uint256_t> const eff_val =
                (repeated_in_loop &&
                 !(val_opt.has_value() && *val_opt == 0))
                    ? std::nullopt
                    : val_opt;
            bool const is_zero_val = eff_val.has_value() && *eff_val == 0;
            bool const definitely_nonzero_val =
                val_opt.has_value() && *val_opt > 0;

            // Pure precompile fast path:
            // Note that in execute_call_message -> pre_call, STATICCALL calls
            // state.touch(target) and CALL(val=0) calls state.add_to_balance(target, 0),
            // both of which read `target` into state.original_[target]! Only
            // DELEGATECALL (or a reverting nonzero-value CALL inside STATICCALL)
            // avoids touching state.original_[target].
            if (is_pure_precompile(target)) {
                auto const try_eval_pure_precompile = [&]() {
                    if (!capture_ret || out_ret_v == nullptr ||
                        out_ret_k == nullptr || out_ret_det == nullptr) {
                        return;
                    }
                    if (target == Address{4} && sub_cd.has_known_size &&
                        sub_cd.size <= 4096u &&
                        (sub_cd.exact_bytes || sub_cd.raw_known != nullptr)) {
                        out_ret_v->assign(sub_cd.raw.begin(), sub_cd.raw.end());
                        if (sub_cd.exact_bytes) {
                            out_ret_k->assign(sub_cd.raw.size(), 1u);
                        }
                        else {
                            out_ret_k->assign(
                                sub_cd.raw_known,
                                sub_cd.raw_known + sub_cd.raw.size());
                        }
                        *out_ret_det = true;
                        return;
                    }
                    if (!sub_cd.exact_bytes) {
                        return;
                    }
                    byte_string_view const in{
                        sub_cd.raw.data(), sub_cd.raw.size()};
                    if (target == Address{1} || target == Address{2} ||
                        target == Address{3}) {
                        PrecompileResult const res =
                            (target == Address{1})
                                ? ecrecover_execute(in)
                                : (target == Address{2}
                                       ? sha256_execute(in)
                                       : ripemd160_execute(in));
                        if (res.status_code == MONAD_STATUS_SUCCESS) {
                            if (res.obuf != nullptr && res.output_size > 0u) {
                                out_ret_v->assign(
                                    res.obuf, res.obuf + res.output_size);
                                out_ret_k->assign(res.output_size, 1u);
                            }
                            else {
                                out_ret_v->clear();
                                out_ret_k->clear();
                            }
                            if (res.obuf != nullptr) {
                                std::free(res.obuf);
                            }
                            *out_ret_det = true;
                        }
                        else if (res.obuf != nullptr) {
                            std::free(res.obuf);
                        }
                    }
                };
                if (kind == StaticSubCallKind::DelegateCall) {
                    return;
                }
                if (kind == StaticSubCallKind::StaticCall) {
                    auto const ra = resolve_account(target);
                    emit_meta_read(target, ra);
                    try_eval_pure_precompile();
                    return;
                }
                // StaticSubCallKind::Call
                if (parent_ctx.is_static) {
                    if (definitely_nonzero_val) {
                        return;
                    }
                    auto const ra = resolve_account(target);
                    emit_meta_read(target, ra);
                    try_eval_pure_precompile();
                    return;
                }
                if (is_zero_val) {
                    auto const ra = resolve_account(target);
                    emit_meta_read(target, ra);
                    try_eval_pure_precompile();
                    return;
                }
                // Positive/unknown ETH transfer to precompile:
                auto const ra = resolve_account(target);
                if (ra.status == AcctStatus::CacheMiss) {
                    mark_inf(/*cache_miss=*/true, InfReason::CmSubAcct, target, 0u);
                    return;
                }
                emit_value_transfer(parent_ctx.self_addr, target, ra, eff_val);
                return;
            }

            auto const ra = resolve_account(target);
            if (ra.status == AcctStatus::CacheMiss) {
                mark_inf(/*cache_miss=*/true, InfReason::CmSubAcct, target, 0u);
                return;
            }
            if (ra.status == AcctStatus::UnknownMaybeCreatedOrDestroyed) {
                mark_inf(false, InfReason::SubMetaDirty, target, 0u);
                return;
            }

            auto const dispatch_contract_or_pe = [&](FrameCtx const &child) {
                if (kind == StaticSubCallKind::StaticCall && capture_ret &&
                    out_ret_v != nullptr && out_ret_k != nullptr &&
                    out_ret_det != nullptr && store.abstract_pe_enabled() &&
                    pe_steps_remaining > 0u &&
                    child.depth + 1u < MAX_SUBCALL_DEPTH) {
                    auto const snap = take_frame_snap(
                        scratch.frames[parent_ctx.depth].ret_addr_flags_snap);
                    uint32_t const saved_budget = pe_steps_remaining;
                    bool det = false;
                    if (execute_abstract_pe(
                            ra.acct->code_hash,
                            child,
                            /*capture_return=*/true,
                            out_ret_v,
                            out_ret_k,
                            &det,
                            /*local_step_cap=*/320u) &&
                        det) {
                        *out_ret_det = true;
                        used_abstract_pe = true;
                        return;
                    }
                    restore_frame_snap(snap);
                    pe_steps_remaining = saved_budget;
                    *out_ret_det = false;
                }
                if (ra.contract != nullptr) {
                    execute_contract_frame(*ra.contract, child);
                    return;
                }
                if (store.abstract_pe_enabled() && pe_steps_remaining > 0u) {
                    if (!execute_abstract_pe(ra.acct->code_hash, child)) {
                        if (!fp.infinite) {
                            mark_inf(
                                /*cache_miss=*/true,
                                InfReason::CmPeCode,
                                target,
                                0u);
                        }
                    }
                    else {
                        used_abstract_pe = true;
                    }
                    return;
                }
                mark_inf(
                    /*cache_miss=*/true, InfReason::CmStage1Code, target, 0u);
            };

            if (kind == StaticSubCallKind::StaticCall) {
                emit_meta_read(target, ra);
                if (ra.status == AcctStatus::KnownDead ||
                    ra.acct->code_hash == NULL_HASH) {
                    if (capture_ret && out_ret_v != nullptr &&
                        out_ret_k != nullptr && out_ret_det != nullptr) {
                        out_ret_v->clear();
                        out_ret_k->clear();
                        *out_ret_det = true;
                    }
                    return;
                }
                if (ra.contract == nullptr && !store.abstract_pe_enabled()) {
                    mark_inf(/*cache_miss=*/true);
                    return;
                }
                if (repeated_in_loop && ra.contract != nullptr &&
                    !ra.contract->is_trivial_empty &&
                    !ra.contract->is_self_contained &&
                    !sub_cd.has_known_selector) {
                    mark_inf(false, InfReason::SubLoopNonSelf, target, 0u);
                    return;
                }
                FrameCtx child{};
                child.self_addr = target;
                child.caller = parent_ctx.self_addr;
                child.origin = parent_ctx.origin;
                child.call_value = uint256_t{0};
                child.calldata =
                    repeated_in_loop
                        ? SymCallDataView{
                              .exact_bytes = false,
                              .has_known_size = false,
                              .has_known_selector = sub_cd.has_known_selector,
                              .selector = sub_cd.selector}
                        : sub_cd;
                child.depth = parent_ctx.depth + 1u;
                child.is_static = true;
                dispatch_contract_or_pe(child);
                return;
            }

            if (kind == StaticSubCallKind::DelegateCall) {
                if (repeated_in_loop) {
                    mark_inf(false, InfReason::SubLoopDelegate, target, 0u);
                    return;
                }
                emit_meta_read(target, ra);
                if (ra.status == AcctStatus::KnownDead ||
                    ra.acct->code_hash == NULL_HASH) {
                    return;
                }
                if (ra.contract == nullptr && !store.abstract_pe_enabled()) {
                    mark_inf(/*cache_miss=*/true);
                    return;
                }
                FrameCtx child = parent_ctx;
                child.calldata = sub_cd;
                child.depth = parent_ctx.depth + 1u;
                dispatch_contract_or_pe(child);
                return;
            }

            // StaticSubCallKind::Call
            if (parent_ctx.is_static && definitely_nonzero_val) {
                // Non-zero value CALL inside STATICCALL reverts in call.cpp:124
                // AFTER ctx->host->access_account(target) in call.cpp:86!
                if (!(env.eip_3651_active && target == header.beneficiary)) {
                    emit_meta_read(target, ra);
                }
                return;
            }

            bool const effective_zero_val = is_zero_val || parent_ctx.is_static;
            if (effective_zero_val) {
                if (ra.status == AcctStatus::KnownDead) {
                    // Touching a dead/empty account with 0 value:
                    if (env.is_fee_recipient(target)) {
                        fp.touches_fee_recipient = true;
                    }
                    fp.writes.push_back(hash_account_key(target));
                    fp.writes.push_back(hash_acct_bal_exact_key(target));
                    return;
                }
                emit_meta_read(target, ra);
            }
            else {
                emit_value_transfer(parent_ctx.self_addr, target, ra, eff_val);
            }

            if (ra.status == AcctStatus::KnownDead ||
                !ra.acct.has_value() || ra.acct->code_hash == NULL_HASH) {
                return;
            }
            if (ra.contract == nullptr && !store.abstract_pe_enabled()) {
                mark_inf(/*cache_miss=*/true);
                return;
            }
            if (repeated_in_loop && ra.contract != nullptr &&
                !ra.contract->is_trivial_empty &&
                !ra.contract->is_self_contained && !sub_cd.has_known_selector) {
                mark_inf(false, InfReason::SubLoopNonSelf, target, 0u);
                return;
            }

            FrameCtx child{};
            child.self_addr = target;
            child.caller = parent_ctx.self_addr;
            child.origin = parent_ctx.origin;
            child.call_value =
                effective_zero_val ? std::optional<uint256_t>{0} : eff_val;
            child.calldata =
                repeated_in_loop
                    ? SymCallDataView{
                          .exact_bytes = false,
                          .has_known_size = false,
                          .has_known_selector = sub_cd.has_known_selector,
                          .selector = sub_cd.selector}
                    : sub_cd;
            child.depth = parent_ctx.depth + 1u;
            child.is_static = parent_ctx.is_static;
            dispatch_contract_or_pe(child);
        }

        void emit_value_transfer(
            Address const &from, Address const &to,
            ResolvedAccount const &to_ra,
            std::optional<uint256_t> const &val_opt)
        {
            // Debit `from`:
            if (env.is_fee_recipient(from)) {
                fp.touches_fee_recipient = true;
            }
            fp.reads.push_back(hash_account_key(from));
            std::optional<Account> from_acct;
            bool const from_clean_sufficient =
                val_opt.has_value() &&
                !block_dirty.has_prior_inf &&
                !block_dirty.balance_debited_accts.contains(from) &&
                std::find(
                    pending_dirty.debited_accts.begin(),
                    pending_dirty.debited_accts.end(),
                    from) == pending_dirty.debited_accts.end() &&
                block_state.try_read_account_cached(from, from_acct) &&
                from_acct.has_value() && !is_dead(from_acct) &&
                from_acct->balance >= *val_opt;
            fp.writes.push_back(
                from_clean_sufficient ? hash_acct_bal_relaxed_key(from)
                                      : hash_acct_bal_exact_key(from));
            pending_dirty.debited_accts.push_back(from);

            // Credit `to`:
            if (env.is_fee_recipient(to)) {
                if (!env.is_monad_chain &&
                    (to_ra.status == AcctStatus::KnownAliveImmutableMeta ||
                     to_ra.status == AcctStatus::KnownAliveMutableMeta)) {
                    fp.reads.push_back(hash_account_key(to));
                    fp.writes.push_back(hash_acct_bal_relaxed_key(to));
                }
                else {
                    fp.touches_fee_recipient = true;
                }
                return;
            }

            if (to_ra.status == AcctStatus::KnownAliveImmutableMeta ||
                to_ra.status == AcctStatus::KnownAliveMutableMeta) {
                fp.reads.push_back(hash_account_key(to));
                fp.writes.push_back(hash_acct_bal_relaxed_key(to));
            }
            else {
                // Creating a previously dead account mutates ACCT_META + BAL!
                fp.writes.push_back(hash_account_key(to));
                fp.writes.push_back(hash_acct_bal_exact_key(to));
                pending_dirty.meta_dirty_accts.push_back(to);
            }
        }

        bool execute_abstract_pe(
            bytes32_t const &code_hash, FrameCtx const &fctx,
            bool const capture_return = false,
            std::vector<uint8_t> *const out_ret_val = nullptr,
            std::vector<uint8_t> *const out_ret_known = nullptr,
            bool *const out_ret_det = nullptr,
            uint32_t const local_step_cap = 0u)
        {
            if (out_ret_det != nullptr) {
                *out_ret_det = false;
            }
            if (fp.infinite || pe_steps_remaining == 0u) {
                return false;
            }
            uint64_t pe_fail_key = 0u;
            uint64_t pe_health_key = 0u;
            auto const cur_frame_sel_early = [&]() noexcept -> uint32_t {
                if (fctx.calldata.exact_bytes &&
                    fctx.calldata.raw.size() >= 4u) {
                    return (static_cast<uint32_t>(fctx.calldata.raw[0]) << 24) |
                           (static_cast<uint32_t>(fctx.calldata.raw[1]) << 16) |
                           (static_cast<uint32_t>(fctx.calldata.raw[2]) << 8) |
                           static_cast<uint32_t>(fctx.calldata.raw[3]);
                }
                return fctx.calldata.has_known_selector
                           ? fctx.calldata.selector
                           : 0u;
            };
            if (!capture_return) {
                uint64_t chw0 = 0u;
                std::memcpy(&chw0, code_hash.bytes, sizeof(chw0));
                uint32_t const esel = cur_frame_sel_early();
                pe_health_key = fp_mix64(
                    chw0 ^ (static_cast<uint64_t>(esel) << 1) ^
                    (fctx.calldata.exact_bytes ? 1ULL : 0ULL));
                if (auto const hit =
                        block_dirty.pe_sel_health.find(pe_health_key);
                    hit != block_dirty.pe_sel_health.end() &&
                    hit->second.fail >= 6u &&
                    static_cast<uint32_t>(hit->second.ok) * 8u <
                        hit->second.fail) {
                    mark_inf(false, InfReason::PeStepLimit, fctx.self_addr, esel);
                    return false;
                }
                pe_fail_key = fp_mix64(
                    chw0 ^ hash_account_key(fctx.self_addr) ^
                    fp_mix64(hash_account_key(fctx.caller)) ^
                    (fctx.is_static ? 0x101u : 0x202u) ^
                    (fctx.call_value.has_value()
                         ? (*fctx.call_value == 0u ? 1ULL : 2ULL)
                         : 3ULL));
                pe_fail_key = fp_mix64(
                    pe_fail_key ^
                    (static_cast<uint64_t>(pending_dirty.written_slots.size())
                     << 32) ^
                    (static_cast<uint64_t>(
                         pending_dirty.all_storage_written_accts.size())
                     << 16) ^
                    static_cast<uint64_t>(active_sstore_vals.size()));
                if (fctx.calldata.exact_bytes) {
                    pe_fail_key =
                        fp_mix64(pe_fail_key ^ fctx.calldata.raw.size() ^ 0x55u);
                    for (uint8_t const b : fctx.calldata.raw) {
                        pe_fail_key = fp_mix64(pe_fail_key ^ b);
                    }
                }
                else if (fctx.calldata.raw_known != nullptr) {
                    pe_fail_key =
                        fp_mix64(pe_fail_key ^ fctx.calldata.raw.size() ^ 0xaau);
                    for (size_t i = 0; i < fctx.calldata.raw.size(); ++i) {
                        pe_fail_key = fp_mix64(
                            pe_fail_key ^
                            (static_cast<uint64_t>(fctx.calldata.raw[i]) << 8) ^
                            fctx.calldata.raw_known[i]);
                    }
                }
                else {
                    pe_fail_key = fp_mix64(
                        pe_fail_key ^
                        (fctx.calldata.has_known_size
                             ? (static_cast<uint64_t>(fctx.calldata.size) << 32)
                             : 0xdeadbeef00000000ULL) ^
                        (fctx.calldata.has_known_selector
                             ? fctx.calldata.selector
                             : 0u));
                }
                for (auto const &fe : failed_pe_calls) {
                    if (fe.key == pe_fail_key) {
                        mark_inf(false, fe.reason, fe.faddr, fe.fsel);
                        return false;
                    }
                }
            }
            PeCodeArtifact const *const art = get_pe_artifact(code_hash);
            if (art == nullptr) {
                if (!capture_return) {
                    mark_inf(
                        /*cache_miss=*/true,
                        InfReason::CmPeCode,
                        fctx.self_addr,
                        0u);
                }
                return false;
            }
            auto const &ir = art->ir;
            if (ir.blocks().empty()) {
                if (capture_return && out_ret_val != nullptr &&
                    out_ret_known != nullptr && out_ret_det != nullptr) {
                    out_ret_val->clear();
                    out_ret_known->clear();
                    *out_ret_det = true;
                }
                return true;
            }

            struct PeProfScope
            {
                Instantiator *self;
                uint64_t fail_key;
                uint64_t health_key;
                bool active;
                bool is_cap;
                bool ok{false};
                std::chrono::steady_clock::time_point t0;
                ~PeProfScope()
                {
                    if (!is_cap && !self->hit_cache_miss &&
                        !self->sload_cache_missed) {
                        auto &h = self->block_dirty.pe_sel_health[health_key];
                        if (ok) {
                            if (h.ok < 65000u) {
                                ++h.ok;
                            }
                        }
                        else {
                            if (h.fail < 65000u) {
                                ++h.fail;
                            }
                            if (self->failed_pe_calls.size() < 32u) {
                                self->failed_pe_calls.push_back(FailedPeEntry{
                                    .key = fail_key,
                                    .reason = self->fail_reason,
                                    .faddr = self->fail_addr,
                                    .fsel = self->fail_sel});
                            }
                        }
                    }
                    if (MONAD_UNLIKELY(active)) {
                        inf_diag_collector().record_pe_timing(
                            is_cap,
                            ok,
                            static_cast<uint64_t>(
                                std::chrono::duration_cast<
                                    std::chrono::nanoseconds>(
                                    std::chrono::steady_clock::now() - t0)
                                    .count()));
                    }
                }
            } pe_prof{
                .self = this,
                .fail_key = pe_fail_key,
                .health_key = pe_health_key,
                .active =
                    static_cast<bool>(MONAD_UNLIKELY(inf_diag_collector().top_n > 0)),
                .is_cap = capture_return,
                .ok = false,
                .t0 = MONAD_UNLIKELY(inf_diag_collector().top_n > 0)
                          ? std::chrono::steady_clock::now()
                          : std::chrono::steady_clock::time_point{}};

            constexpr size_t PE_MAX_MEM = 4096u;
            constexpr size_t PE_MAX_STATES = 96u;
            constexpr uint32_t PE_MAX_WL_ENQUEUES = 112u;
            uint32_t local_steps = 0u;
            uint32_t wl_enqueues = 0u;
            uint32_t const eff_local_cap =
                (local_step_cap > 0u) ? local_step_cap : pe_steps_remaining;

            auto const cur_frame_sel = [&]() noexcept -> uint32_t {
                if (fctx.calldata.exact_bytes &&
                    fctx.calldata.raw.size() >= 4u) {
                    return (static_cast<uint32_t>(fctx.calldata.raw[0]) << 24) |
                           (static_cast<uint32_t>(fctx.calldata.raw[1]) << 16) |
                           (static_cast<uint32_t>(fctx.calldata.raw[2]) << 8) |
                           static_cast<uint32_t>(fctx.calldata.raw[3]);
                }
                return fctx.calldata.has_known_selector
                           ? fctx.calldata.selector
                           : 0u;
            };

            struct PeState
            {
                std::vector<AbsVal> stack{};
                std::vector<uint8_t> mem_val{};
                std::vector<uint8_t> mem_known{};
                bool mem_wiped_above{false};
                std::vector<uint8_t> ret_val{};
                std::vector<uint8_t> ret_known{};
                uint32_t ret_size{0};
                bool ret_size_known{true};
                bool local_dirty_all{false};
                bool local_dirty_keccak{false};
                std::vector<std::pair<bytes32_t, AbsVal>> local_written_slots{};
                std::vector<std::pair<bytes32_t, AbsVal>> local_tstore_slots{};
                bool local_tstore_dirty_all{false};
            };

            auto const pe_ensure_mem = [](PeState &st, size_t const end) {
                if (end > st.mem_val.size()) {
                    size_t const old = st.mem_val.size();
                    st.mem_val.resize(end, 0u);
                    st.mem_known.resize(end, st.mem_wiped_above ? 0u : 1u);
                    (void)old;
                }
            };
            auto const pe_wipe_all = [](PeState &st) {
                st.mem_val.clear();
                st.mem_known.clear();
                st.mem_wiped_above = true;
            };
            auto const pe_wipe_from = [](PeState &st, uint64_t const off) {
                if (off < st.mem_known.size()) {
                    std::memset(
                        st.mem_known.data() + off,
                        0,
                        st.mem_known.size() - static_cast<size_t>(off));
                }
                st.mem_wiped_above = true;
            };
            auto const pe_wipe_range = [&](PeState &st,
                                           uint64_t const off,
                                           uint64_t const len) {
                if (len == 0u) {
                    return;
                }
                if (off >= PE_MAX_MEM) {
                    st.mem_wiped_above = true;
                    return;
                }
                size_t const clamped_len = static_cast<size_t>(
                    std::min<uint64_t>(len, PE_MAX_MEM - off));
                size_t const end = static_cast<size_t>(off) + clamped_len;
                pe_ensure_mem(st, end);
                std::memset(st.mem_known.data() + off, 0, clamped_len);
                if (len > PE_MAX_MEM - off) {
                    st.mem_wiped_above = true;
                }
            };
            auto const pe_mload = [&](PeState const &st,
                                      AbsVal const &off_v) -> AbsVal {
                uint64_t off = 0;
                if (!off_v.is_exact_u64(off)) {
                    return AbsVal::top();
                }
                if (off >= PE_MAX_MEM) {
                    return st.mem_wiped_above ? AbsVal::top()
                                              : AbsVal::exact(0);
                }
                uint8_t vbuf[32]{};
                uint8_t mbuf[32]{};
                for (uint64_t b = 0; b < 32u; ++b) {
                    uint64_t const idx = off + b;
                    if (idx < st.mem_val.size()) {
                        if (st.mem_known[idx] != 0u) {
                            vbuf[b] = st.mem_val[idx];
                            mbuf[b] = 0xffu;
                        }
                    }
                    else if (!st.mem_wiped_above) {
                        vbuf[b] = 0u;
                        mbuf[b] = 0xffu;
                    }
                }
                return AbsVal{
                    .val = load_be<uint256_t>(vbuf),
                    .mask = load_be<uint256_t>(mbuf)};
            };
            auto const pe_mstore = [&](PeState &st,
                                       AbsVal const &off_v,
                                       AbsVal const &v) {
                uint64_t off = 0;
                if (!off_v.is_exact_u64(off)) {
                    pe_wipe_all(st);
                    return;
                }
                if (off >= PE_MAX_MEM) {
                    st.mem_wiped_above = true;
                    return;
                }
                bytes32_t const vb = store_be_as<bytes32_t>(v.val);
                bytes32_t const mb = store_be_as<bytes32_t>(v.mask);
                size_t const n = static_cast<size_t>(
                    std::min<uint64_t>(32u, PE_MAX_MEM - off));
                pe_ensure_mem(st, static_cast<size_t>(off) + n);
                for (size_t b = 0; b < n; ++b) {
                    if (mb.bytes[b] == 0xffu) {
                        st.mem_val[off + b] = vb.bytes[b];
                        st.mem_known[off + b] = 1u;
                    }
                    else {
                        st.mem_val[off + b] = 0u;
                        st.mem_known[off + b] = 0u;
                    }
                }
                if (n < 32u) {
                    st.mem_wiped_above = true;
                }
            };
            auto const pe_mstore8 = [&](PeState &st,
                                        AbsVal const &off_v,
                                        AbsVal const &v) {
                uint64_t off = 0;
                if (!off_v.is_exact_u64(off)) {
                    pe_wipe_all(st);
                    return;
                }
                if (off >= PE_MAX_MEM) {
                    st.mem_wiped_above = true;
                    return;
                }
                pe_ensure_mem(st, static_cast<size_t>(off) + 1u);
                if ((v.mask & 0xffu) == 0xffu) {
                    st.mem_val[off] = static_cast<uint8_t>(v.val & 0xffu);
                    st.mem_known[off] = 1u;
                }
                else {
                    st.mem_val[off] = 0u;
                    st.mem_known[off] = 0u;
                }
            };
            auto const pe_read_slice = [&](PeState const &st,
                                           uint64_t const off,
                                           size_t const len,
                                           std::vector<uint8_t> &dv,
                                           std::vector<uint8_t> &dk) {
                dv.resize(len);
                dk.resize(len);
                for (size_t i = 0; i < len; ++i) {
                    uint64_t const idx = off + i;
                    if (idx < st.mem_val.size()) {
                        dv[i] = st.mem_val[idx];
                        dk[i] = st.mem_known[idx];
                    }
                    else {
                        dv[i] = 0u;
                        dk[i] = st.mem_wiped_above ? 0u : 1u;
                    }
                }
            };

            auto const compute_pe_rsig = [&](PeState const &st) noexcept {
                uint64_t h = 0x9e3779b97f4a7c15ULL ^ st.stack.size();
                uint32_t found = 0;
                for (size_t idx = st.stack.size(); idx > 0 && found < 8u;
                     --idx) {
                    uint64_t v = 0;
                    if (st.stack[idx - 1].is_exact_u64(v) &&
                        art->lookup_jumpdest(v) != PeCodeArtifact::INVALID_BID) {
                        h = fp_mix64(h ^ ((idx << 32) | v));
                        ++found;
                    }
                }
                return h;
            };

            auto const join_pe_state = [](PeState &dst, PeState const &src,
                                          bool &changed) -> bool {
                if (dst.stack.size() != src.stack.size()) {
                    return false;
                }
                changed = false;
                for (size_t i = 0; i < dst.stack.size(); ++i) {
                    AbsVal const j = AbsVal::join(dst.stack[i], src.stack[i]);
                    if (!(j == dst.stack[i])) {
                        dst.stack[i] = j;
                        changed = true;
                    }
                }
                size_t const msz =
                    std::max(dst.mem_val.size(), src.mem_val.size());
                if (dst.mem_val.size() < msz) {
                    dst.mem_val.resize(msz, 0u);
                    dst.mem_known.resize(msz, dst.mem_wiped_above ? 0u : 1u);
                }
                for (size_t i = 0; i < msz; ++i) {
                    if (dst.mem_known[i] == 0u) {
                        continue;
                    }
                    uint8_t const sv =
                        (i < src.mem_val.size()) ? src.mem_val[i] : 0u;
                    uint8_t const sk = (i < src.mem_known.size())
                                           ? src.mem_known[i]
                                           : (src.mem_wiped_above ? 0u : 1u);
                    if (sk == 0u || sv != dst.mem_val[i]) {
                        dst.mem_known[i] = 0u;
                        dst.mem_val[i] = 0u;
                        changed = true;
                    }
                }
                if (src.mem_wiped_above && !dst.mem_wiped_above) {
                    dst.mem_wiped_above = true;
                    changed = true;
                }
                if (dst.ret_size_known) {
                    if (!src.ret_size_known || dst.ret_size != src.ret_size) {
                        dst.ret_size_known = false;
                        dst.ret_val.clear();
                        dst.ret_known.clear();
                        changed = true;
                    }
                    else {
                        for (size_t i = 0; i < dst.ret_known.size(); ++i) {
                            if (dst.ret_known[i] != 0u &&
                                (i >= src.ret_known.size() ||
                                 src.ret_known[i] == 0u ||
                                 src.ret_val[i] != dst.ret_val[i])) {
                                dst.ret_known[i] = 0u;
                                dst.ret_val[i] = 0u;
                                changed = true;
                            }
                        }
                    }
                }
                if (src.local_dirty_keccak && !dst.local_dirty_keccak) {
                    dst.local_dirty_keccak = true;
                    changed = true;
                }
                if (src.local_dirty_all && !dst.local_dirty_all) {
                    dst.local_dirty_all = true;
                    dst.local_written_slots.clear();
                    changed = true;
                }
                else if (!dst.local_dirty_all) {
                    for (auto &[dsk, dv] : dst.local_written_slots) {
                        bool found_in_src = false;
                        for (auto const &[ssk, sv] : src.local_written_slots) {
                            if (ssk == dsk) {
                                AbsVal const j = AbsVal::join(dv, sv);
                                if (!(j == dv)) {
                                    dv = j;
                                    changed = true;
                                }
                                found_in_src = true;
                                break;
                            }
                        }
                        if (!found_in_src && !dv.is_top()) {
                            dv = AbsVal::top();
                            changed = true;
                        }
                    }
                    for (auto const &[ssk, sv] : src.local_written_slots) {
                        (void)sv;
                        bool found = false;
                        for (auto const &[dsk, _] : dst.local_written_slots) {
                            if (dsk == ssk) {
                                found = true;
                                break;
                            }
                        }
                        if (!found) {
                            if (dst.local_written_slots.size() >= 64u) {
                                dst.local_dirty_all = true;
                                dst.local_written_slots.clear();
                                changed = true;
                                break;
                            }
                            dst.local_written_slots.emplace_back(
                                ssk, AbsVal::top());
                            changed = true;
                        }
                    }
                }
                if (src.local_tstore_dirty_all && !dst.local_tstore_dirty_all) {
                    dst.local_tstore_dirty_all = true;
                    dst.local_tstore_slots.clear();
                    changed = true;
                }
                else if (!dst.local_tstore_dirty_all) {
                    for (auto &[dsk, dv] : dst.local_tstore_slots) {
                        bool found_in_src = false;
                        for (auto const &[ssk, sv] : src.local_tstore_slots) {
                            if (ssk == dsk) {
                                AbsVal const j = AbsVal::join(dv, sv);
                                if (!(j == dv)) {
                                    dv = j;
                                    changed = true;
                                }
                                found_in_src = true;
                                break;
                            }
                        }
                        if (!found_in_src && !dv.is_top()) {
                            dv = AbsVal::top();
                            changed = true;
                        }
                    }
                    for (auto const &[ssk, sv] : src.local_tstore_slots) {
                        (void)sv;
                        bool found = false;
                        for (auto const &[dsk, _] : dst.local_tstore_slots) {
                            if (dsk == ssk) {
                                found = true;
                                break;
                            }
                        }
                        if (!found) {
                            if (dst.local_tstore_slots.size() >= 32u) {
                                dst.local_tstore_dirty_all = true;
                                dst.local_tstore_slots.clear();
                                changed = true;
                                break;
                            }
                            dst.local_tstore_slots.emplace_back(
                                ssk, AbsVal::top());
                            changed = true;
                        }
                    }
                }
                return true;
            };

            struct PeKey
            {
                uint32_t bid;
                uint64_t rsig;
                bool operator==(PeKey const &) const noexcept = default;
            };
            struct PeKeyHash
            {
                size_t operator()(PeKey const &k) const noexcept
                {
                    return fp_mix64(
                        k.rsig ^ (static_cast<uint64_t>(k.bid) << 32));
                }
            };
            struct PePqItem
            {
                uint32_t rpo;
                uint32_t seq;
                PeKey key;
                bool operator>(PePqItem const &o) const noexcept
                {
                    return rpo != o.rpo ? (rpo > o.rpo) : (seq > o.seq);
                }
            };

            bool worklist_mode = false;
            ankerl::unordered_dense::map<PeKey, PeState, PeKeyHash> states{};
            ankerl::unordered_dense::map<uint32_t, std::vector<uint64_t>>
                bid_rsigs{};
            std::priority_queue<
                PePqItem, std::vector<PePqItem>, std::greater<PePqItem>>
                pq{};
            ankerl::unordered_dense::set<PeKey, PeKeyHash> in_pq{};
            uint32_t pq_seq = 0;

            auto const enqueue_pe = [&](uint32_t const bid,
                                        PeState const &st_in) -> bool {
                if (bid >= ir.blocks().size() ||
                    ++wl_enqueues > PE_MAX_WL_ENQUEUES) {
                    return false;
                }
                uint64_t const rsig = compute_pe_rsig(st_in);
                PeKey const k{bid, rsig};
                if (auto it = states.find(k); it != states.end()) {
                    bool chg = false;
                    if (!join_pe_state(it->second, st_in, chg)) {
                        return false;
                    }
                    if (chg && !in_pq.contains(k)) {
                        in_pq.insert(k);
                        pq.push(PePqItem{art->rpo_ranks[bid], pq_seq++, k});
                    }
                    return true;
                }
                auto &rs_list = bid_rsigs[bid];
                if (rs_list.size() < 8u && states.size() < PE_MAX_STATES) {
                    rs_list.push_back(rsig);
                    states.emplace(k, st_in);
                    in_pq.insert(k);
                    pq.push(PePqItem{art->rpo_ranks[bid], pq_seq++, k});
                    return true;
                }
                for (uint64_t const ers : rs_list) {
                    PeKey const ek{bid, ers};
                    auto &dst = states.at(ek);
                    if (dst.stack.size() == st_in.stack.size()) {
                        bool chg = false;
                        if (!join_pe_state(dst, st_in, chg)) {
                            return false;
                        }
                        if (chg && !in_pq.contains(ek)) {
                            in_pq.insert(ek);
                            pq.push(
                                PePqItem{art->rpo_ranks[bid], pq_seq++, ek});
                        }
                        return true;
                    }
                }
                return false;
            };

            // Stack-aware pure-revert lookahead: proves that a JumpI arm
            // unconditionally reverts with zero state reads/writes/calls even
            // when it calls shared Solidity `--via-ir` ABI-encoding helpers.
            auto const is_pure_revert_probe =
                [&](uint32_t const start_bid,
                    std::vector<AbsVal> const &init_stack) -> bool {
                struct ProbeFrame
                {
                    uint32_t bid;
                    std::vector<AbsVal> stk;
                };
                std::vector<ProbeFrame> work{};
                work.reserve(4);
                work.push_back(ProbeFrame{start_bid, init_stack});
                uint32_t psteps = 0u;
                while (!work.empty()) {
                    ProbeFrame pf = std::move(work.back());
                    work.pop_back();
                    for (;;) {
                        if (++psteps > 40u || pf.bid >= ir.blocks().size()) {
                            return false;
                        }
                        if (pf.bid < art->pure_revert_blks.size() &&
                            art->pure_revert_blks[pf.bid] != 0u) {
                            break; // guaranteed pure revert
                        }
                        auto const &pblk = ir.blocks()[pf.bid];
                        bool underflow = false;
                        for (Instruction const &ins : pblk.instrs) {
                            if (pf.stk.size() < ins.stack_args()) {
                                underflow = true;
                                break;
                            }
                            switch (ins.opcode()) {
                            case OpCode::Push:
                                pf.stk.push_back(
                                    AbsVal::exact(ins.immediate_value()));
                                break;
                            case OpCode::Pop:
                                pf.stk.pop_back();
                                break;
                            case OpCode::Dup:
                            case OpCode::DupN: {
                                uint8_t const n = ins.index();
                                pf.stk.push_back(pf.stk[pf.stk.size() - n]);
                                break;
                            }
                            case OpCode::Swap:
                            case OpCode::SwapN: {
                                uint8_t const n = ins.index();
                                std::swap(
                                    pf.stk.back(),
                                    pf.stk[pf.stk.size() - 1u - n]);
                                break;
                            }
                            case OpCode::Exchange: {
                                auto const [n, m] = ins.exchange_indices();
                                std::swap(
                                    pf.stk[pf.stk.size() - 1u - n],
                                    pf.stk[pf.stk.size() - 1u - m]);
                                break;
                            }
                            case OpCode::MStore:
                            case OpCode::MStore8:
                            case OpCode::MCopy:
                            case OpCode::CallDataCopy:
                            case OpCode::CodeCopy:
                            case OpCode::ReturnDataCopy:
                            case OpCode::TStore:
                            case OpCode::Log:
                                for (uint8_t k = 0; k < ins.stack_args(); ++k) {
                                    pf.stk.pop_back();
                                }
                                break;
                            case OpCode::Add: {
                                auto const a = pf.stk.back();
                                pf.stk.pop_back();
                                auto const b = pf.stk.back();
                                pf.stk.pop_back();
                                pf.stk.push_back(
                                    (a.is_exact() && b.is_exact())
                                        ? AbsVal::exact(a.val + b.val)
                                        : AbsVal::top());
                                break;
                            }
                            case OpCode::Sub: {
                                auto const a = pf.stk.back();
                                pf.stk.pop_back();
                                auto const b = pf.stk.back();
                                pf.stk.pop_back();
                                pf.stk.push_back(
                                    (a.is_exact() && b.is_exact())
                                        ? AbsVal::exact(a.val - b.val)
                                        : AbsVal::top());
                                break;
                            }
                            case OpCode::Eq: {
                                auto const a = pf.stk.back();
                                pf.stk.pop_back();
                                auto const b = pf.stk.back();
                                pf.stk.pop_back();
                                pf.stk.push_back(abs_eq(a, b));
                                break;
                            }
                            case OpCode::IsZero: {
                                auto const a = pf.stk.back();
                                pf.stk.pop_back();
                                pf.stk.push_back(abs_iszero(a));
                                break;
                            }
                            case OpCode::And: {
                                auto const a = pf.stk.back();
                                pf.stk.pop_back();
                                auto const b = pf.stk.back();
                                pf.stk.pop_back();
                                pf.stk.push_back(abs_and(a, b));
                                break;
                            }
                            case OpCode::Or: {
                                auto const a = pf.stk.back();
                                pf.stk.pop_back();
                                auto const b = pf.stk.back();
                                pf.stk.pop_back();
                                pf.stk.push_back(abs_or(a, b));
                                break;
                            }
                            case OpCode::Mul:
                            case OpCode::Div:
                            case OpCode::SDiv:
                            case OpCode::Mod:
                            case OpCode::SMod:
                            case OpCode::AddMod:
                            case OpCode::MulMod:
                            case OpCode::Exp:
                            case OpCode::SignExtend:
                            case OpCode::Lt:
                            case OpCode::Gt:
                            case OpCode::SLt:
                            case OpCode::SGt:
                            case OpCode::XOr:
                            case OpCode::Not:
                            case OpCode::Byte:
                            case OpCode::Shl:
                            case OpCode::Shr:
                            case OpCode::Sar:
                            case OpCode::Clz:
                            case OpCode::Sha3:
                            case OpCode::Address:
                            case OpCode::Origin:
                            case OpCode::Caller:
                            case OpCode::CallValue:
                            case OpCode::CallDataLoad:
                            case OpCode::CallDataSize:
                            case OpCode::CodeSize:
                            case OpCode::Coinbase:
                            case OpCode::Timestamp:
                            case OpCode::Number:
                            case OpCode::Difficulty:
                            case OpCode::GasLimit:
                            case OpCode::ChainId:
                            case OpCode::BaseFee:
                            case OpCode::Pc:
                            case OpCode::ReturnDataSize:
                            case OpCode::GasPrice:
                            case OpCode::MSize:
                            case OpCode::Gas:
                            case OpCode::BlobBaseFee:
                            case OpCode::SlotNum:
                            case OpCode::BlobHash:
                            case OpCode::TLoad:
                            case OpCode::MLoad:
                                for (uint8_t k = 0; k < ins.stack_args(); ++k) {
                                    pf.stk.pop_back();
                                }
                                pf.stk.push_back(AbsVal::top());
                                break;
                            default:
                                // State-touching or unknown opcode: cannot prune
                                return false;
                            }
                        }
                        if (underflow) {
                            break; // stack underflow reverts immediately
                        }
                        bool done_branch = false;
                        switch (pblk.terminator) {
                        case Terminator::Revert:
                        case Terminator::InvalidInstruction:
                            done_branch = true;
                            break;
                        case Terminator::FallThrough:
                            pf.bid = static_cast<uint32_t>(
                                pblk.fallthrough_dest);
                            break;
                        case Terminator::Jump: {
                            if (pf.stk.empty()) {
                                done_branch = true;
                                break;
                            }
                            AbsVal const dv = pf.stk.back();
                            pf.stk.pop_back();
                            uint64_t jpc = 0;
                            if (!dv.is_exact_u64(jpc)) {
                                return false;
                            }
                            uint32_t const nb = art->lookup_jumpdest(jpc);
                            if (nb == PeCodeArtifact::INVALID_BID) {
                                done_branch = true;
                            }
                            else {
                                pf.bid = nb;
                            }
                            break;
                        }
                        case Terminator::JumpI: {
                            if (pf.stk.size() < 2u) {
                                done_branch = true;
                                break;
                            }
                            AbsVal const dv = pf.stk.back();
                            pf.stk.pop_back();
                            AbsVal const cv = pf.stk.back();
                            pf.stk.pop_back();
                            bool const ct = !(cv.is_exact() && cv.val == 0u);
                            bool const cf = ((cv.mask & cv.val) == 0u);
                            uint64_t jpc = 0;
                            bool const dex = dv.is_exact_u64(jpc);
                            uint32_t const tb =
                                dex ? art->lookup_jumpdest(jpc)
                                    : PeCodeArtifact::INVALID_BID;
                            uint32_t const fb = static_cast<uint32_t>(
                                pblk.fallthrough_dest);
                            if (ct && !cf) {
                                if (!dex) {
                                    return false;
                                }
                                if (tb == PeCodeArtifact::INVALID_BID) {
                                    done_branch = true;
                                }
                                else {
                                    pf.bid = tb;
                                }
                            }
                            else if (cf && !ct) {
                                pf.bid = fb;
                            }
                            else if (ct && cf) {
                                if (!dex) {
                                    return false;
                                }
                                if (tb != PeCodeArtifact::INVALID_BID) {
                                    if (work.size() >= 4u) {
                                        return false;
                                    }
                                    work.push_back(ProbeFrame{tb, pf.stk});
                                }
                                pf.bid = fb;
                            }
                            else {
                                done_branch = true;
                            }
                            break;
                        }
                        default:
                            return false;
                        }
                        if (done_branch) {
                            break;
                        }
                    }
                }
                return true;
            };

            ankerl::unordered_dense::map<uint32_t, uint8_t> inline_be_cnt{};

            struct SeenPeCall
            {
                uint64_t hash;
                size_t ws_sz;
                size_t all_w_sz;
                size_t all_kw_sz;
            };
            std::vector<SeenPeCall> seen_calls{};

            PeState cur_st{};
            cur_st.stack.reserve(32);
            uint32_t cur_bid = 0u;
            bool has_cur = true;

            while (has_cur) {
                if (fp.infinite) {
                    return false;
                }
                if (pe_steps_remaining == 0u || ++local_steps > eff_local_cap) {
                    if (!capture_return) {
                        mark_inf(
                            false,
                            InfReason::PeStepLimit,
                            fctx.self_addr,
                            cur_frame_sel());
                    }
                    return false;
                }
                --pe_steps_remaining;

                auto const &blk = ir.blocks()[cur_bid];
                bool aborted_path = false;
                bool fatal_inf = false;

                auto const pop1 = [&]() -> AbsVal {
                    if (cur_st.stack.empty()) {
                        aborted_path = true;
                        return AbsVal::top();
                    }
                    AbsVal const v = cur_st.stack.back();
                    cur_st.stack.pop_back();
                    return v;
                };

                for (Instruction const &ins : blk.instrs) {
                    if (aborted_path || fatal_inf) {
                        break;
                    }
                    if (cur_st.stack.size() < ins.stack_args()) {
                        aborted_path = true;
                        break;
                    }

                    switch (ins.opcode()) {
                    case OpCode::Push:
                        cur_st.stack.push_back(
                            AbsVal::exact(ins.immediate_value()));
                        break;
                    case OpCode::Pop:
                        (void)pop1();
                        break;
                    case OpCode::Dup:
                    case OpCode::DupN: {
                        uint8_t const n = ins.index();
                        cur_st.stack.push_back(
                            cur_st.stack[cur_st.stack.size() - n]);
                        break;
                    }
                    case OpCode::Swap:
                    case OpCode::SwapN: {
                        uint8_t const n = ins.index();
                        std::swap(
                            cur_st.stack.back(),
                            cur_st.stack[cur_st.stack.size() - 1u - n]);
                        break;
                    }
                    case OpCode::Exchange: {
                        auto const [n, m] = ins.exchange_indices();
                        std::swap(
                            cur_st.stack[cur_st.stack.size() - 1u - n],
                            cur_st.stack[cur_st.stack.size() - 1u - m]);
                        break;
                    }
                    case OpCode::Add: {
                        auto const a = pop1(), b = pop1();
                        if (a.is_exact() && b.is_exact()) {
                            cur_st.stack.push_back(AbsVal::exact(a.val + b.val));
                        }
                        else if (a.is_exact() && a.val == 0u) {
                            cur_st.stack.push_back(b);
                        }
                        else if (b.is_exact() && b.val == 0u) {
                            cur_st.stack.push_back(a);
                        }
                        else if (
                            (a.is_keccak_top && b.is_exact() &&
                             b.val < 65536u) ||
                            (b.is_keccak_top && a.is_exact() &&
                             a.val < 65536u)) {
                            cur_st.stack.push_back(AbsVal::top_keccak());
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::Sub: {
                        auto const a = pop1(), b = pop1();
                        if (a.is_exact() && b.is_exact()) {
                            cur_st.stack.push_back(AbsVal::exact(a.val - b.val));
                        }
                        else if (b.is_exact() && b.val == 0u) {
                            cur_st.stack.push_back(a);
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::Mul: {
                        auto const a = pop1(), b = pop1();
                        if (a.is_exact() && b.is_exact()) {
                            cur_st.stack.push_back(AbsVal::exact(a.val * b.val));
                        }
                        else if (
                            (a.is_exact() && a.val == 0u) ||
                            (b.is_exact() && b.val == 0u)) {
                            cur_st.stack.push_back(AbsVal::exact(0u));
                        }
                        else if (a.is_exact() && a.val == 1u) {
                            cur_st.stack.push_back(b);
                        }
                        else if (b.is_exact() && b.val == 1u) {
                            cur_st.stack.push_back(a);
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::Div:
                    case OpCode::SDiv:
                    case OpCode::Mod:
                    case OpCode::SMod: {
                        auto const a = pop1(), b = pop1();
                        if (b.is_exact() && b.val == 0u) {
                            cur_st.stack.push_back(AbsVal::exact(0u));
                        }
                        else if (a.is_exact() && b.is_exact()) {
                            StaticExprOp const sop =
                                (ins.opcode() == OpCode::Div)
                                    ? StaticExprOp::Div
                                    : (ins.opcode() == OpCode::SDiv
                                           ? StaticExprOp::SDiv
                                           : (ins.opcode() == OpCode::Mod
                                                  ? StaticExprOp::Mod
                                                  : StaticExprOp::SMod));
                            cur_st.stack.push_back(AbsVal::exact(
                                eval_binary_u256(sop, a.val, b.val)));
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::AddMod:
                    case OpCode::MulMod: {
                        auto const a = pop1(), b = pop1(), m = pop1();
                        if (m.is_exact() && m.val == 0u) {
                            cur_st.stack.push_back(AbsVal::exact(0u));
                        }
                        else if (a.is_exact() && b.is_exact() && m.is_exact()) {
                            cur_st.stack.push_back(AbsVal::exact(
                                ins.opcode() == OpCode::AddMod
                                    ? addmod(a.val, b.val, m.val)
                                    : mulmod(a.val, b.val, m.val)));
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::Exp: {
                        auto const a = pop1(), b = pop1();
                        if (a.is_exact() && b.is_exact()) {
                            cur_st.stack.push_back(
                                AbsVal::exact(exp(a.val, b.val)));
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::SignExtend: {
                        auto const b = pop1(), x = pop1();
                        if (b.is_exact() && x.is_exact()) {
                            cur_st.stack.push_back(
                                AbsVal::exact(signextend(b.val, x.val)));
                        }
                        else if (b.is_exact() && b.val >= 31u) {
                            cur_st.stack.push_back(x);
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::Lt:
                    case OpCode::Gt:
                    case OpCode::SLt:
                    case OpCode::SGt: {
                        auto const a = pop1(), b = pop1();
                        if (a.is_exact() && b.is_exact()) {
                            StaticExprOp const sop =
                                (ins.opcode() == OpCode::Lt)
                                    ? StaticExprOp::Lt
                                    : (ins.opcode() == OpCode::Gt
                                           ? StaticExprOp::Gt
                                           : (ins.opcode() == OpCode::SLt
                                                  ? StaticExprOp::SLt
                                                  : StaticExprOp::SGt));
                            cur_st.stack.push_back(AbsVal::exact(
                                eval_binary_u256(sop, a.val, b.val)));
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::Eq: {
                        auto const a = pop1(), b = pop1();
                        cur_st.stack.push_back(abs_eq(a, b));
                        break;
                    }
                    case OpCode::IsZero: {
                        cur_st.stack.push_back(abs_iszero(pop1()));
                        break;
                    }
                    case OpCode::And: {
                        auto const a = pop1(), b = pop1();
                        cur_st.stack.push_back(abs_and(a, b));
                        break;
                    }
                    case OpCode::Or: {
                        auto const a = pop1(), b = pop1();
                        cur_st.stack.push_back(abs_or(a, b));
                        break;
                    }
                    case OpCode::XOr: {
                        auto const a = pop1(), b = pop1();
                        cur_st.stack.push_back(abs_xor(a, b));
                        break;
                    }
                    case OpCode::Not: {
                        cur_st.stack.push_back(abs_not(pop1()));
                        break;
                    }
                    case OpCode::Byte: {
                        auto const idx = pop1(), x = pop1();
                        cur_st.stack.push_back(abs_byte(idx, x));
                        break;
                    }
                    case OpCode::Shl: {
                        auto const sh = pop1(), x = pop1();
                        cur_st.stack.push_back(abs_shl(sh, x));
                        break;
                    }
                    case OpCode::Shr: {
                        auto const sh = pop1(), x = pop1();
                        cur_st.stack.push_back(abs_shr(sh, x));
                        break;
                    }
                    case OpCode::Sar: {
                        auto const sh = pop1(), x = pop1();
                        cur_st.stack.push_back(abs_sar(sh, x));
                        break;
                    }
                    case OpCode::Clz: {
                        auto const a = pop1();
                        cur_st.stack.push_back(
                            a.is_exact() ? AbsVal::exact(countl_zero(a.val))
                                         : AbsVal::top());
                        break;
                    }
                    case OpCode::Sha3: {
                        auto const off_v = pop1(), len_v = pop1();
                        uint64_t off = 0, len = 0;
                        if (len_v.is_exact_u64(len) && len == 0u) {
                            auto const h = keccak256({});
                            cur_st.stack.push_back(
                                AbsVal::exact(load_be<uint256_t>(h.bytes)));
                        }
                        else if (
                            off_v.is_exact_u64(off) &&
                            len_v.is_exact_u64(len) && len <= 1024u &&
                            off <= PE_MAX_MEM && len <= PE_MAX_MEM - off) {
                            std::array<uint8_t, 1024> kbuf{};
                            bool all_ok = true;
                            for (uint64_t i = 0; i < len; ++i) {
                                uint64_t const idx = off + i;
                                if (idx < cur_st.mem_val.size()) {
                                    if (cur_st.mem_known[idx] == 0u) {
                                        all_ok = false;
                                        break;
                                    }
                                    kbuf[i] = cur_st.mem_val[idx];
                                }
                                else if (cur_st.mem_wiped_above) {
                                    all_ok = false;
                                    break;
                                }
                            }
                            if (all_ok) {
                                auto const h = keccak256(
                                    {kbuf.data(), static_cast<size_t>(len)});
                                cur_st.stack.push_back(
                                    AbsVal::exact(load_be<uint256_t>(h.bytes)));
                            }
                            else {
                                cur_st.stack.push_back(AbsVal::top_keccak());
                            }
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top_keccak());
                        }
                        break;
                    }
                    case OpCode::Address:
                        cur_st.stack.push_back(
                            AbsVal::exact(address_to_u256(fctx.self_addr)));
                        break;
                    case OpCode::Origin:
                        cur_st.stack.push_back(
                            AbsVal::exact(address_to_u256(fctx.origin)));
                        break;
                    case OpCode::Caller:
                        cur_st.stack.push_back(
                            AbsVal::exact(address_to_u256(fctx.caller)));
                        break;
                    case OpCode::CallValue:
                        cur_st.stack.push_back(
                            fctx.call_value.has_value()
                                ? AbsVal::exact(*fctx.call_value)
                                : AbsVal::top());
                        break;
                    case OpCode::CallDataLoad: {
                        auto const off_v = pop1();
                        uint64_t off = 0;
                        if (off_v.is_exact_u64(off)) {
                            cur_st.stack.push_back(
                                fctx.calldata.load_abs_word(off));
                        }
                        else {
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::CallDataSize:
                        cur_st.stack.push_back(
                            fctx.calldata.has_known_size
                                ? AbsVal::exact(fctx.calldata.size)
                                : AbsVal::top());
                        break;
                    case OpCode::CodeSize:
                        cur_st.stack.push_back(
                            AbsVal::exact(art->bytecode.size()));
                        break;
                    case OpCode::Coinbase:
                        cur_st.stack.push_back(
                            AbsVal::exact(address_to_u256(header.beneficiary)));
                        break;
                    case OpCode::Timestamp:
                        cur_st.stack.push_back(AbsVal::exact(header.timestamp));
                        break;
                    case OpCode::Number:
                        cur_st.stack.push_back(AbsVal::exact(header.number));
                        break;
                    case OpCode::Difficulty:
                        cur_st.stack.push_back(AbsVal::exact(
                            header.difficulty
                                ? header.difficulty
                                : load_be<uint256_t>(header.prev_randao)));
                        break;
                    case OpCode::GasLimit:
                        cur_st.stack.push_back(AbsVal::exact(header.gas_limit));
                        break;
                    case OpCode::ChainId:
                        cur_st.stack.push_back(AbsVal::exact(env.chain_id));
                        break;
                    case OpCode::BaseFee:
                        cur_st.stack.push_back(
                            AbsVal::exact(header.base_fee_per_gas.value_or(0)));
                        break;
                    case OpCode::Pc:
                        cur_st.stack.push_back(AbsVal::exact(ins.pc()));
                        break;
                    case OpCode::ReturnDataSize:
                        cur_st.stack.push_back(
                            cur_st.ret_size_known
                                ? AbsVal::exact(cur_st.ret_size)
                                : AbsVal::top());
                        break;
                    case OpCode::GasPrice:
                    case OpCode::MSize:
                    case OpCode::Gas:
                    case OpCode::BlobBaseFee:
                    case OpCode::SlotNum:
                        cur_st.stack.push_back(AbsVal::top());
                        break;
                    case OpCode::BlobHash:
                        (void)pop1();
                        cur_st.stack.push_back(AbsVal::top());
                        break;
                    case OpCode::TLoad: {
                        auto const slot_v = pop1();
                        if (!slot_v.is_exact()) {
                            cur_st.stack.push_back(AbsVal::top());
                            break;
                        }
                        bytes32_t const sk = store_be_as<bytes32_t>(slot_v.val);
                        bool found = false;
                        for (auto const &[tsk, tv] : cur_st.local_tstore_slots) {
                            if (tsk == sk) {
                                cur_st.stack.push_back(tv);
                                found = true;
                                break;
                            }
                        }
                        if (!found) {
                            if (!cur_st.local_tstore_dirty_all &&
                                fctx.depth == 0u) {
                                cur_st.stack.push_back(AbsVal::exact(0u));
                            }
                            else {
                                cur_st.stack.push_back(AbsVal::top());
                            }
                        }
                        break;
                    }
                    case OpCode::TStore: {
                        auto const slot_v = pop1();
                        auto const val_v = pop1();
                        if (fctx.is_static) {
                            aborted_path = true;
                            break;
                        }
                        if (!slot_v.is_exact()) {
                            cur_st.local_tstore_dirty_all = true;
                            cur_st.local_tstore_slots.clear();
                        }
                        else if (!cur_st.local_tstore_dirty_all) {
                            bytes32_t const sk =
                                store_be_as<bytes32_t>(slot_v.val);
                            bool updated = false;
                            for (auto &[tsk, tv] : cur_st.local_tstore_slots) {
                                if (tsk == sk) {
                                    tv = val_v;
                                    updated = true;
                                    break;
                                }
                            }
                            if (!updated) {
                                if (cur_st.local_tstore_slots.size() >= 32u) {
                                    cur_st.local_tstore_dirty_all = true;
                                    cur_st.local_tstore_slots.clear();
                                }
                                else {
                                    cur_st.local_tstore_slots.emplace_back(
                                        sk, val_v);
                                }
                            }
                        }
                        break;
                    }
                    case OpCode::Log: {
                        for (uint8_t k = 0; k < ins.stack_args(); ++k) {
                            (void)pop1();
                        }
                        if (fctx.is_static) {
                            aborted_path = true;
                        }
                        break;
                    }
                    case OpCode::Balance: {
                        auto const av = pop1();
                        if (!av.has_exact_address()) {
                            fatal_inf = true;
                            if (!capture_return) {
                                mark_inf(
                                    false,
                                    InfReason::AcctEffUnk,
                                    fctx.self_addr,
                                    cur_frame_sel());
                            }
                            break;
                        }
                        emit_exact_balance_read(u256_to_address(av.val));
                        cur_st.stack.push_back(AbsVal::top());
                        break;
                    }
                    case OpCode::SelfBalance:
                        emit_exact_balance_read(fctx.self_addr);
                        cur_st.stack.push_back(AbsVal::top());
                        break;
                    case OpCode::ExtCodeSize:
                    case OpCode::ExtCodeHash: {
                        auto const av = pop1();
                        if (!av.has_exact_address()) {
                            fatal_inf = true;
                            if (!capture_return) {
                                mark_inf(
                                    false,
                                    InfReason::AcctEffUnk,
                                    fctx.self_addr,
                                    cur_frame_sel());
                            }
                            break;
                        }
                        Address const target = u256_to_address(av.val);
                        auto const ra = resolve_account(target);
                        emit_meta_read(target, ra);
                        if (ra.status == AcctStatus::KnownDead) {
                            cur_st.stack.push_back(AbsVal::exact(0u));
                        }
                        else if (
                            ra.status == AcctStatus::KnownAliveImmutableMeta ||
                            ra.status == AcctStatus::KnownAliveMutableMeta) {
                            if (ins.opcode() == OpCode::ExtCodeHash) {
                                cur_st.stack.push_back(AbsVal::exact(
                                    load_be<uint256_t>(
                                        ra.acct->code_hash.bytes)));
                            }
                            else if (ra.acct->code_hash == NULL_HASH) {
                                cur_st.stack.push_back(AbsVal::exact(0u));
                            }
                            else if (ra.contract != nullptr) {
                                cur_st.stack.push_back(
                                    AbsVal::exact(ra.contract->code_size));
                            }
                            else if (
                                auto ic = block_state.try_find_intercode_cached(
                                    ra.acct->code_hash);
                                ic != nullptr) {
                                cur_st.stack.push_back(
                                    AbsVal::exact(*ic->code_size()));
                            }
                            else {
                                cur_st.stack.push_back(AbsVal::top());
                            }
                        }
                        else {
                            if (ra.status == AcctStatus::CacheMiss) {
                                sload_cache_missed = true;
                            }
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    case OpCode::ExtCodeCopy: {
                        auto const av = pop1();
                        auto const dst_v = pop1();
                        auto const src_v = pop1();
                        auto const len_v = pop1();
                        if (!av.has_exact_address()) {
                            fatal_inf = true;
                            if (!capture_return) {
                                mark_inf(
                                    false,
                                    InfReason::AcctEffUnk,
                                    fctx.self_addr,
                                    cur_frame_sel());
                            }
                            break;
                        }
                        Address const target = u256_to_address(av.val);
                        auto const ra = resolve_account(target);
                        emit_meta_read(target, ra);
                        uint64_t dst = 0, src = 0, len = 0;
                        if (len_v.is_exact_u64(len) && len == 0u) {
                            break;
                        }
                        if (dst_v.is_exact_u64(dst) &&
                            src_v.is_exact_u64(src) &&
                            len_v.is_exact_u64(len) &&
                            (ra.status == AcctStatus::KnownDead ||
                             ra.status == AcctStatus::KnownAliveImmutableMeta ||
                             ra.status == AcctStatus::KnownAliveMutableMeta)) {
                            std::span<uint8_t const> ecode{};
                            vm::SharedIntercode ic_hold{};
                            bool have_code = false;
                            if (ra.status == AcctStatus::KnownDead ||
                                ra.acct->code_hash == NULL_HASH) {
                                have_code = true;
                            }
                            else if (
                                ic_hold = block_state.try_find_intercode_cached(
                                    ra.acct->code_hash);
                                ic_hold != nullptr) {
                                ecode = {ic_hold->code(), *ic_hold->code_size()};
                                have_code = true;
                            }
                            if (have_code && dst < PE_MAX_MEM) {
                                size_t const n = static_cast<size_t>(
                                    std::min<uint64_t>(len, PE_MAX_MEM - dst));
                                pe_ensure_mem(
                                    cur_st, static_cast<size_t>(dst) + n);
                                for (size_t i = 0; i < n; ++i) {
                                    uint64_t const si = src + i;
                                    cur_st.mem_val[dst + i] =
                                        (si < ecode.size()) ? ecode[si] : 0u;
                                    cur_st.mem_known[dst + i] = 1u;
                                }
                                if (len > PE_MAX_MEM - dst) {
                                    cur_st.mem_wiped_above = true;
                                }
                                break;
                            }
                        }
                        if (dst_v.is_exact_u64(dst) &&
                            len_v.is_exact_u64(len)) {
                            pe_wipe_range(cur_st, dst, len);
                        }
                        else if (dst_v.is_exact_u64(dst)) {
                            pe_wipe_from(cur_st, dst);
                        }
                        else {
                            pe_wipe_all(cur_st);
                        }
                        break;
                    }
                    case OpCode::BlockHash: {
                        auto const bn_v = pop1();
                        handle_blockhash_effect(
                            bn_v.is_exact() ? std::optional<uint256_t>{bn_v.val}
                                            : std::nullopt);
                        cur_st.stack.push_back(AbsVal::top());
                        break;
                    }
                    case OpCode::MLoad: {
                        auto const off_v = pop1();
                        cur_st.stack.push_back(pe_mload(cur_st, off_v));
                        break;
                    }
                    case OpCode::MStore: {
                        auto const off_v = pop1(), val_v = pop1();
                        pe_mstore(cur_st, off_v, val_v);
                        break;
                    }
                    case OpCode::MStore8: {
                        auto const off_v = pop1(), val_v = pop1();
                        pe_mstore8(cur_st, off_v, val_v);
                        break;
                    }
                    case OpCode::MCopy: {
                        auto const dst_v = pop1(), src_v = pop1(),
                                   len_v = pop1();
                        uint64_t dst = 0, src = 0, len = 0;
                        if (len_v.is_exact_u64(len) && len == 0u) {
                            break;
                        }
                        if (dst_v.is_exact_u64(dst) &&
                            src_v.is_exact_u64(src) &&
                            len_v.is_exact_u64(len) && dst < PE_MAX_MEM) {
                            size_t const n = static_cast<size_t>(
                                std::min<uint64_t>(len, PE_MAX_MEM - dst));
                            std::vector<uint8_t> tv, tk;
                            pe_read_slice(cur_st, src, n, tv, tk);
                            pe_ensure_mem(cur_st, static_cast<size_t>(dst) + n);
                            std::memcpy(cur_st.mem_val.data() + dst, tv.data(), n);
                            std::memcpy(
                                cur_st.mem_known.data() + dst, tk.data(), n);
                            if (len > PE_MAX_MEM - dst) {
                                cur_st.mem_wiped_above = true;
                            }
                        }
                        else if (
                            dst_v.is_exact_u64(dst) &&
                            len_v.is_exact_u64(len)) {
                            pe_wipe_range(cur_st, dst, len);
                        }
                        else if (dst_v.is_exact_u64(dst)) {
                            pe_wipe_from(cur_st, dst);
                        }
                        else {
                            pe_wipe_all(cur_st);
                        }
                        break;
                    }
                    case OpCode::CallDataCopy: {
                        auto const dst_v = pop1(), src_v = pop1(),
                                   len_v = pop1();
                        uint64_t dst = 0, src = 0, len = 0;
                        if (len_v.is_exact_u64(len) && len == 0u) {
                            break;
                        }
                        if (dst_v.is_exact_u64(dst) &&
                            src_v.is_exact_u64(src) &&
                            len_v.is_exact_u64(len) &&
                            (fctx.calldata.exact_bytes ||
                             fctx.calldata.raw_known != nullptr) &&
                            dst < PE_MAX_MEM) {
                            size_t const n = static_cast<size_t>(
                                std::min<uint64_t>(len, PE_MAX_MEM - dst));
                            pe_ensure_mem(cur_st, static_cast<size_t>(dst) + n);
                            for (size_t i = 0; i < n; ++i) {
                                uint64_t const si = src + i;
                                if (si >= fctx.calldata.size) {
                                    cur_st.mem_val[dst + i] = 0u;
                                    cur_st.mem_known[dst + i] = 1u;
                                }
                                else if (
                                    fctx.calldata.raw_known == nullptr ||
                                    fctx.calldata.raw_known[si] != 0u) {
                                    cur_st.mem_val[dst + i] =
                                        fctx.calldata.raw[si];
                                    cur_st.mem_known[dst + i] = 1u;
                                }
                                else {
                                    cur_st.mem_val[dst + i] = 0u;
                                    cur_st.mem_known[dst + i] = 0u;
                                }
                            }
                            if (len > PE_MAX_MEM - dst) {
                                cur_st.mem_wiped_above = true;
                            }
                        }
                        else if (
                            dst_v.is_exact_u64(dst) &&
                            len_v.is_exact_u64(len)) {
                            pe_wipe_range(cur_st, dst, len);
                        }
                        else if (dst_v.is_exact_u64(dst)) {
                            pe_wipe_from(cur_st, dst);
                        }
                        else {
                            pe_wipe_all(cur_st);
                        }
                        break;
                    }
                    case OpCode::CodeCopy: {
                        auto const dst_v = pop1(), src_v = pop1(),
                                   len_v = pop1();
                        uint64_t dst = 0, src = 0, len = 0;
                        if (len_v.is_exact_u64(len) && len == 0u) {
                            break;
                        }
                        if (dst_v.is_exact_u64(dst) &&
                            src_v.is_exact_u64(src) &&
                            len_v.is_exact_u64(len) && dst < PE_MAX_MEM) {
                            size_t const n = static_cast<size_t>(
                                std::min<uint64_t>(len, PE_MAX_MEM - dst));
                            pe_ensure_mem(cur_st, static_cast<size_t>(dst) + n);
                            for (size_t i = 0; i < n; ++i) {
                                uint64_t const si = src + i;
                                cur_st.mem_val[dst + i] =
                                    (si < art->bytecode.size())
                                        ? art->bytecode[si]
                                        : 0u;
                                cur_st.mem_known[dst + i] = 1u;
                            }
                            if (len > PE_MAX_MEM - dst) {
                                cur_st.mem_wiped_above = true;
                            }
                        }
                        else if (
                            dst_v.is_exact_u64(dst) &&
                            len_v.is_exact_u64(len)) {
                            pe_wipe_range(cur_st, dst, len);
                        }
                        else if (dst_v.is_exact_u64(dst)) {
                            pe_wipe_from(cur_st, dst);
                        }
                        else {
                            pe_wipe_all(cur_st);
                        }
                        break;
                    }
                    case OpCode::ReturnDataCopy: {
                        auto const dst_v = pop1(), src_v = pop1(),
                                   len_v = pop1();
                        uint64_t dst = 0, src = 0, len = 0;
                        if (len_v.is_exact_u64(len) && len == 0u) {
                            break;
                        }
                        if (dst_v.is_exact_u64(dst) &&
                            src_v.is_exact_u64(src) &&
                            len_v.is_exact_u64(len) && cur_st.ret_size_known) {
                            if (src > cur_st.ret_size ||
                                len > cur_st.ret_size - src) {
                                aborted_path = true;
                                break;
                            }
                            if (dst < PE_MAX_MEM) {
                                size_t const n = static_cast<size_t>(
                                    std::min<uint64_t>(len, PE_MAX_MEM - dst));
                                pe_ensure_mem(
                                    cur_st, static_cast<size_t>(dst) + n);
                                for (size_t i = 0; i < n; ++i) {
                                    uint64_t const si = src + i;
                                    cur_st.mem_val[dst + i] =
                                        (si < cur_st.ret_val.size())
                                            ? cur_st.ret_val[si]
                                            : 0u;
                                    cur_st.mem_known[dst + i] =
                                        (si < cur_st.ret_known.size())
                                            ? cur_st.ret_known[si]
                                            : 0u;
                                }
                                if (len > PE_MAX_MEM - dst) {
                                    cur_st.mem_wiped_above = true;
                                }
                            }
                            else {
                                cur_st.mem_wiped_above = true;
                            }
                        }
                        else if (
                            dst_v.is_exact_u64(dst) &&
                            len_v.is_exact_u64(len)) {
                            pe_wipe_range(cur_st, dst, len);
                        }
                        else if (dst_v.is_exact_u64(dst)) {
                            pe_wipe_from(cur_st, dst);
                        }
                        else {
                            pe_wipe_all(cur_st);
                        }
                        break;
                    }
                    case OpCode::SLoad: {
                        auto const slot_v = pop1();
                        if (!slot_v.is_exact()) {
                            emit_all_storage_access(
                                fctx.self_addr, /*is_write=*/false);
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        else {
                            bytes32_t const sk =
                                store_be_as<bytes32_t>(slot_v.val);
                            emit_slot_key_only(
                                fctx.self_addr, sk, /*is_write=*/false);
                            bool found_local = false;
                            for (auto const &[lsk, lv] :
                                 cur_st.local_written_slots) {
                                if (lsk == sk) {
                                    cur_st.stack.push_back(lv);
                                    found_local = true;
                                    break;
                                }
                            }
                            if (found_local) {
                                break;
                            }
                            if (cur_st.local_dirty_all ||
                                (cur_st.local_dirty_keccak &&
                                 !BlockDirtyTracker::is_small_flat_slot(sk))) {
                                cur_st.stack.push_back(AbsVal::top());
                                break;
                            }
                            bool found_active = false;
                            for (size_t ai = active_sstore_vals.size(); ai > 0;
                                 --ai) {
                                auto const &av = active_sstore_vals[ai - 1u];
                                if (av.addr == fctx.self_addr &&
                                    av.slot == sk) {
                                    cur_st.stack.push_back(av.val);
                                    found_active = true;
                                    break;
                                }
                            }
                            if (found_active) {
                                break;
                            }
                            if (auto const sv =
                                    try_read_clean_sload(fctx.self_addr, sk);
                                sv.has_value()) {
                                cur_st.stack.push_back(AbsVal::exact(*sv));
                            }
                            else {
                                cur_st.stack.push_back(AbsVal::top());
                            }
                        }
                        break;
                    }
                    case OpCode::SStore: {
                        auto const slot_v = pop1();
                        auto const val_v = pop1();
                        if (fctx.is_static) {
                            aborted_path = true;
                            break;
                        }
                        if (!slot_v.is_exact()) {
                            if (slot_v.is_non_flat_slot()) {
                                emit_all_keccak_storage_access(fctx.self_addr);
                                cur_st.local_dirty_keccak = true;
                                for (auto &[lsk, lv] :
                                     cur_st.local_written_slots) {
                                    if (!BlockDirtyTracker::is_small_flat_slot(
                                            lsk)) {
                                        lv = AbsVal::top();
                                    }
                                }
                            }
                            else {
                                emit_all_storage_access(
                                    fctx.self_addr, /*is_write=*/true);
                                cur_st.local_dirty_all = true;
                                cur_st.local_written_slots.clear();
                            }
                        }
                        else {
                            bytes32_t const sk =
                                store_be_as<bytes32_t>(slot_v.val);
                            emit_slot_access(
                                fctx.self_addr, sk, /*is_write=*/true);
                            if (!cur_st.local_dirty_all) {
                                bool updated = false;
                                for (auto &[lsk, lv] :
                                     cur_st.local_written_slots) {
                                    if (lsk == sk) {
                                        lv = val_v;
                                        updated = true;
                                        break;
                                    }
                                }
                                if (!updated) {
                                    if (cur_st.local_written_slots.size() >=
                                        64u) {
                                        cur_st.local_dirty_all = true;
                                        cur_st.local_written_slots.clear();
                                    }
                                    else {
                                        cur_st.local_written_slots.emplace_back(
                                            sk, val_v);
                                    }
                                }
                            }
                        }
                        break;
                    }
                    case OpCode::Create:
                    case OpCode::Create2:
                    case OpCode::CallCode: {
                        for (uint8_t k = 0; k < ins.stack_args(); ++k) {
                            (void)pop1();
                        }
                        if (fctx.is_static &&
                            ins.opcode() != OpCode::CallCode) {
                            aborted_path = true;
                            break;
                        }
                        fatal_inf = true;
                        if (!capture_return) {
                            mark_inf(
                                false,
                                InfReason::PeCreateOrDestruct,
                                fctx.self_addr,
                                cur_frame_sel());
                        }
                        break;
                    }
                    case OpCode::Call:
                    case OpCode::StaticCall:
                    case OpCode::DelegateCall: {
                        (void)pop1(); // gas
                        auto const addr_v = pop1();
                        AbsVal const val_v = (ins.opcode() == OpCode::Call)
                                                 ? pop1()
                                                 : AbsVal::exact(0u);
                        auto const in_off_v = pop1();
                        auto const in_len_v = pop1();
                        auto const ret_off_v = pop1();
                        auto const ret_len_v = pop1();

                        if (!addr_v.has_exact_address()) {
                            fatal_inf = true;
                            if (!capture_return) {
                                inf_diag_collector().record_pe_fail_pc(
                                    fctx.self_addr,
                                    cur_frame_sel(),
                                    static_cast<uint32_t>(ins.pc()),
                                    InfReason::SubTargetUnk,
                                    worklist_mode);
                                mark_inf(
                                    false,
                                    InfReason::SubTargetUnk,
                                    fctx.self_addr,
                                    cur_frame_sel());
                            }
                            break;
                        }
                        StaticSubCallKind const sc_kind =
                            (ins.opcode() == OpCode::Call)
                                ? StaticSubCallKind::Call
                                : (ins.opcode() == OpCode::StaticCall
                                       ? StaticSubCallKind::StaticCall
                                       : StaticSubCallKind::DelegateCall);
                        Address const target = u256_to_address(addr_v.val);
                        std::optional<uint256_t> const val_opt =
                            (sc_kind == StaticSubCallKind::Call)
                                ? (val_v.is_exact()
                                       ? std::optional<uint256_t>{val_v.val}
                                       : std::nullopt)
                                : std::optional<uint256_t>{0u};

                        std::vector<uint8_t> sub_v{};
                        std::vector<uint8_t> sub_k{};
                        SymCallDataView sub_cd{};
                        uint64_t ioff = 0, ilen = 0;
                        if (in_len_v.is_exact_u64(ilen) && ilen == 0u) {
                            sub_cd = SymCallDataView::from_raw({});
                        }
                        else if (
                            in_off_v.is_exact_u64(ioff) &&
                            in_len_v.is_exact_u64(ilen) && ilen <= PE_MAX_MEM) {
                            pe_read_slice(
                                cur_st,
                                ioff,
                                static_cast<size_t>(ilen),
                                sub_v,
                                sub_k);
                            sub_cd = SymCallDataView::from_masked(
                                sub_v, sub_k.data());
                        }
                        else {
                            sub_cd.exact_bytes = false;
                            sub_cd.has_known_size = in_len_v.is_exact_u64(ilen);
                            sub_cd.size = static_cast<uint32_t>(ilen);
                        }

                        uint64_t roff = 0, rlen = 0;
                        bool const is_pure_pre = is_pure_precompile(target);
                        bool const want_det_ret =
                            ((sc_kind == StaticSubCallKind::StaticCall) ||
                             (sc_kind == StaticSubCallKind::Call &&
                              is_pure_pre && val_opt.has_value() &&
                              *val_opt == 0u)) &&
                            (!ret_len_v.is_exact_u64(rlen) || rlen <= 256u) &&
                            (!capture_return || fctx.depth < 3u);

                        uint64_t ch =
                            fp_mix64(hash_account_key(target) ^
                                     (static_cast<uint64_t>(ins.pc()) << 16) ^
                                     static_cast<uint64_t>(sc_kind));
                        ch = fp_mix64(
                            ch ^ (val_opt.has_value()
                                      ? (*val_opt == 0u ? 1ULL : 2ULL)
                                      : 3ULL));
                        if (sub_cd.has_known_size) {
                            ch = fp_mix64(ch ^ sub_cd.size);
                            for (size_t bi = 0; bi < sub_v.size(); ++bi) {
                                ch = fp_mix64(
                                    ch ^
                                    (static_cast<uint64_t>(sub_v[bi]) << 8) ^
                                    sub_k[bi]);
                            }
                        }
                        size_t const cur_ws =
                            pending_dirty.written_slots.size();
                        size_t const cur_allw =
                            pending_dirty.all_storage_written_accts.size();
                        size_t const cur_allkw =
                            pending_dirty.all_keccak_written_accts.size();
                        bool already_seen = false;
                        if (!want_det_ret && !capture_return) {
                            for (auto const &sc_seen : seen_calls) {
                                if (sc_seen.hash == ch &&
                                    sc_seen.ws_sz == cur_ws &&
                                    sc_seen.all_w_sz == cur_allw &&
                                    sc_seen.all_kw_sz == cur_allkw) {
                                    already_seen = true;
                                    break;
                                }
                            }
                        }

                        std::vector<uint8_t> det_v{};
                        std::vector<uint8_t> det_k{};
                        bool det_ok = false;

                        if (!already_seen) {
                            auto saved_active = active_sstore_vals;
                            if (cur_st.local_dirty_all) {
                                taint_active_sstore_all(
                                    fctx.self_addr, /*keccak_only=*/false);
                            }
                            else {
                                if (cur_st.local_dirty_keccak) {
                                    taint_active_sstore_all(
                                        fctx.self_addr, /*keccak_only=*/true);
                                }
                                for (auto const &[lsk, lv] :
                                     cur_st.local_written_slots) {
                                    active_sstore_vals.push_back(
                                        ActiveSStoreVal{
                                            .addr = fctx.self_addr,
                                            .slot = lsk,
                                            .val = lv});
                                }
                            }
                            dispatch_subcall(
                                fctx,
                                sc_kind,
                                target,
                                val_opt,
                                sub_cd,
                                /*repeated_in_loop=*/false,
                                want_det_ret,
                                &det_v,
                                &det_k,
                                &det_ok);
                            active_sstore_vals = std::move(saved_active);
                            if (!active_sstore_vals.empty()) {
                                for (size_t wi = cur_ws;
                                     wi < pending_dirty.written_slots.size();
                                     ++wi) {
                                    taint_active_sstore_slot(
                                        pending_dirty.written_slots[wi].addr,
                                        pending_dirty.written_slots[wi].slot);
                                }
                                for (size_t ai = cur_allw;
                                     ai <
                                     pending_dirty.all_storage_written_accts
                                         .size();
                                     ++ai) {
                                    taint_active_sstore_all(
                                        pending_dirty
                                            .all_storage_written_accts[ai],
                                        false);
                                }
                                for (size_t ai = cur_allkw;
                                     ai <
                                     pending_dirty.all_keccak_written_accts
                                         .size();
                                     ++ai) {
                                    taint_active_sstore_all(
                                        pending_dirty
                                            .all_keccak_written_accts[ai],
                                        true);
                                }
                            }
                            if (fp.infinite) {
                                return false;
                            }
                            if (seen_calls.size() < 64u) {
                                seen_calls.push_back(SeenPeCall{
                                    .hash = ch,
                                    .ws_sz = cur_ws,
                                    .all_w_sz = cur_allw,
                                    .all_kw_sz = cur_allkw});
                            }
                        }

                        if (sc_kind == StaticSubCallKind::Call &&
                            fctx.is_static && val_opt.has_value() &&
                            *val_opt > 0u) {
                            aborted_path = true;
                            break;
                        }

                        if (sc_kind == StaticSubCallKind::DelegateCall) {
                            cur_st.local_dirty_all = true;
                            cur_st.local_written_slots.clear();
                            cur_st.local_tstore_dirty_all = true;
                            cur_st.local_tstore_slots.clear();
                        }
                        else if (sc_kind == StaticSubCallKind::Call) {
                            cur_st.local_tstore_dirty_all = true;
                            cur_st.local_tstore_slots.clear();
                            for (size_t wi = cur_ws;
                                 wi < pending_dirty.written_slots.size();
                                 ++wi) {
                                if (pending_dirty.written_slots[wi].addr ==
                                    fctx.self_addr) {
                                    cur_st.local_dirty_all = true;
                                    cur_st.local_written_slots.clear();
                                    break;
                                }
                            }
                            if (!cur_st.local_dirty_all) {
                                for (size_t ai = cur_allw;
                                     ai <
                                     pending_dirty.all_storage_written_accts
                                         .size();
                                     ++ai) {
                                    if (pending_dirty
                                            .all_storage_written_accts[ai] ==
                                        fctx.self_addr) {
                                        cur_st.local_dirty_all = true;
                                        cur_st.local_written_slots.clear();
                                        break;
                                    }
                                }
                            }
                            if (!cur_st.local_dirty_all &&
                                !cur_st.local_dirty_keccak) {
                                for (size_t ai = cur_allkw;
                                     ai <
                                     pending_dirty.all_keccak_written_accts
                                         .size();
                                     ++ai) {
                                    if (pending_dirty
                                            .all_keccak_written_accts[ai] ==
                                        fctx.self_addr) {
                                        cur_st.local_dirty_keccak = true;
                                        for (auto &[lsk, lv] :
                                             cur_st.local_written_slots) {
                                            if (!BlockDirtyTracker::
                                                    is_small_flat_slot(lsk)) {
                                                lv = AbsVal::top();
                                            }
                                        }
                                        break;
                                    }
                                }
                            }
                        }

                        if (det_ok) {
                            cur_st.ret_val = std::move(det_v);
                            cur_st.ret_known = std::move(det_k);
                            cur_st.ret_size =
                                static_cast<uint32_t>(cur_st.ret_val.size());
                            cur_st.ret_size_known = true;
                            if (ret_off_v.is_exact_u64(roff) &&
                                ret_len_v.is_exact_u64(rlen)) {
                                size_t const copy_n = static_cast<size_t>(
                                    std::min<uint64_t>(rlen, cur_st.ret_size));
                                if (copy_n > 0u && roff < PE_MAX_MEM) {
                                    size_t const cn = std::min<size_t>(
                                        copy_n,
                                        static_cast<size_t>(PE_MAX_MEM - roff));
                                    pe_ensure_mem(
                                        cur_st, static_cast<size_t>(roff) + cn);
                                    std::memcpy(
                                        cur_st.mem_val.data() + roff,
                                        cur_st.ret_val.data(),
                                        cn);
                                    std::memcpy(
                                        cur_st.mem_known.data() + roff,
                                        cur_st.ret_known.data(),
                                        cn);
                                    if (cn < copy_n) {
                                        cur_st.mem_wiped_above = true;
                                    }
                                }
                            }
                            else if (ret_off_v.is_exact_u64(roff)) {
                                pe_wipe_from(cur_st, roff);
                            }
                            else {
                                pe_wipe_all(cur_st);
                            }
                            cur_st.stack.push_back(AbsVal::exact(1u));
                        }
                        else {
                            cur_st.ret_val.clear();
                            cur_st.ret_known.clear();
                            cur_st.ret_size = 0u;
                            cur_st.ret_size_known = false;
                            if (ret_len_v.is_exact_u64(rlen) && rlen == 0u) {
                                // no memory written
                            }
                            else if (
                                ret_off_v.is_exact_u64(roff) &&
                                ret_len_v.is_exact_u64(rlen)) {
                                pe_wipe_range(cur_st, roff, rlen);
                            }
                            else if (ret_off_v.is_exact_u64(roff)) {
                                pe_wipe_from(cur_st, roff);
                            }
                            else {
                                pe_wipe_all(cur_st);
                            }
                            cur_st.stack.push_back(AbsVal::top());
                        }
                        break;
                    }
                    default:
                        fatal_inf = true;
                        if (!capture_return) {
                            mark_inf(
                                false,
                                InfReason::PeOpcode,
                                fctx.self_addr,
                                cur_frame_sel());
                        }
                        break;
                    }
                }

                if (fatal_inf) {
                    if (!capture_return && !fp.infinite) {
                        mark_inf(
                            false,
                            InfReason::PeOpcode,
                            fctx.self_addr,
                            cur_frame_sel());
                    }
                    return false;
                }

                bool took_inline_next = false;
                auto const step_to = [&](uint32_t const nxt) -> bool {
                    if (nxt >= ir.blocks().size()) {
                        return false;
                    }
                    if (!worklist_mode) {
                        cur_bid = nxt;
                        took_inline_next = true;
                        return true;
                    }
                    if (pq.empty() && !bid_rsigs.contains(nxt)) {
                        if (art->rpo_ranks[nxt] > art->rpo_ranks[cur_bid]) {
                            cur_bid = nxt;
                            took_inline_next = true;
                            return true;
                        }
                        uint8_t &bc = inline_be_cnt[nxt];
                        if (bc < 6u) {
                            ++bc;
                            cur_bid = nxt;
                            took_inline_next = true;
                            return true;
                        }
                    }
                    return enqueue_pe(nxt, cur_st);
                };
                if (!aborted_path) {
                    switch (blk.terminator) {
                    case Terminator::Stop:
                    case Terminator::Revert:
                    case Terminator::InvalidInstruction:
                        if (capture_return) {
                            return false;
                        }
                        break;
                    case Terminator::Return:
                        if (capture_return) {
                            if (worklist_mode || cur_st.stack.size() < 2u) {
                                return false;
                            }
                            AbsVal const off_v = cur_st.stack.back();
                            AbsVal const len_v =
                                cur_st.stack[cur_st.stack.size() - 2u];
                            uint64_t roff = 0, rlen = 0;
                            if (!off_v.is_exact_u64(roff) ||
                                !len_v.is_exact_u64(rlen) || rlen > 256u) {
                                return false;
                            }
                            if (out_ret_val != nullptr &&
                                out_ret_known != nullptr &&
                                out_ret_det != nullptr) {
                                pe_read_slice(
                                    cur_st,
                                    roff,
                                    static_cast<size_t>(rlen),
                                    *out_ret_val,
                                    *out_ret_known);
                                *out_ret_det = true;
                            }
                            return true;
                        }
                        break;
                    case Terminator::SelfDestruct:
                        if (fctx.is_static) {
                            break;
                        }
                        if (!capture_return) {
                            mark_inf(
                                false,
                                InfReason::PeCreateOrDestruct,
                                fctx.self_addr,
                                cur_frame_sel());
                        }
                        return false;
                    case Terminator::FallThrough: {
                        uint32_t const nxt =
                            static_cast<uint32_t>(blk.fallthrough_dest);
                        if (!step_to(nxt)) {
                            if (!capture_return) {
                                mark_inf(
                                    false,
                                    InfReason::PeStateLimit,
                                    fctx.self_addr,
                                    cur_frame_sel());
                            }
                            return false;
                        }
                        break;
                    }
                    case Terminator::Jump: {
                        if (cur_st.stack.empty()) {
                            if (capture_return) {
                                return false;
                            }
                            break;
                        }
                        AbsVal const dst_v = cur_st.stack.back();
                        cur_st.stack.pop_back();
                        uint64_t pc = 0;
                        if (!dst_v.is_exact_u64(pc)) {
                            if (!capture_return) {
                                mark_inf(
                                    false,
                                    InfReason::PeDynJump,
                                    fctx.self_addr,
                                    cur_frame_sel());
                            }
                            return false;
                        }
                        uint32_t const nxt = art->lookup_jumpdest(pc);
                        if (nxt != PeCodeArtifact::INVALID_BID) {
                            if (!step_to(nxt)) {
                                if (!capture_return) {
                                    mark_inf(
                                        false,
                                        InfReason::PeStateLimit,
                                        fctx.self_addr,
                                        cur_frame_sel());
                                }
                                return false;
                            }
                        }
                        else if (capture_return) {
                            return false;
                        }
                        break;
                    }
                    case Terminator::JumpI: {
                        if (cur_st.stack.size() < 2u) {
                            if (capture_return) {
                                return false;
                            }
                            break;
                        }
                        AbsVal const dst_v = cur_st.stack.back();
                        cur_st.stack.pop_back();
                        AbsVal const cond_v = cur_st.stack.back();
                        cur_st.stack.pop_back();

                        bool can_true =
                            !(cond_v.is_exact() && cond_v.val == 0u);
                        bool can_false = ((cond_v.mask & cond_v.val) == 0u);

                        uint64_t pc = 0;
                        bool const dst_exact = dst_v.is_exact_u64(pc);
                        uint32_t const true_bid =
                            dst_exact ? art->lookup_jumpdest(pc)
                                      : PeCodeArtifact::INVALID_BID;
                        uint32_t const false_bid =
                            static_cast<uint32_t>(blk.fallthrough_dest);

                        if (!capture_return && can_true && can_false &&
                            dst_exact) {
                            bool false_rev =
                                false_bid < art->pure_revert_blks.size() &&
                                art->pure_revert_blks[false_bid] != 0u;
                            bool true_rev =
                                (true_bid == PeCodeArtifact::INVALID_BID) ||
                                (true_bid < art->pure_revert_blks.size() &&
                                 art->pure_revert_blks[true_bid] != 0u);
                            if (!true_rev && !false_rev) {
                                true_rev = is_pure_revert_probe(
                                    true_bid, cur_st.stack);
                                if (!true_rev) {
                                    false_rev = is_pure_revert_probe(
                                        false_bid, cur_st.stack);
                                }
                            }
                            if (true_rev && !false_rev) {
                                can_true = false;
                            }
                            else if (false_rev && !true_rev) {
                                can_false = false;
                            }
                            else if (false_rev && true_rev) {
                                can_true = false;
                                can_false = false;
                            }
                        }

                        if (can_true && !can_false) {
                            if (!dst_exact) {
                                if (!capture_return) {
                                    mark_inf(
                                        false,
                                        InfReason::PeDynJump,
                                        fctx.self_addr,
                                        cur_frame_sel());
                                }
                                return false;
                            }
                            if (true_bid != PeCodeArtifact::INVALID_BID) {
                                if (!step_to(true_bid)) {
                                    if (!capture_return) {
                                        mark_inf(
                                            false,
                                            InfReason::PeStateLimit,
                                            fctx.self_addr,
                                            cur_frame_sel());
                                    }
                                    return false;
                                }
                            }
                            else if (capture_return) {
                                return false;
                            }
                        }
                        else if (can_false && !can_true) {
                            if (!step_to(false_bid)) {
                                if (!capture_return) {
                                    mark_inf(
                                        false,
                                        InfReason::PeStateLimit,
                                        fctx.self_addr,
                                        cur_frame_sel());
                                }
                                return false;
                            }
                        }
                        else if (can_true && can_false) {
                            if (capture_return) {
                                return false;
                            }
                            if (!dst_exact) {
                                mark_inf(
                                    false,
                                    InfReason::PeDynJump,
                                    fctx.self_addr,
                                    cur_frame_sel());
                                return false;
                            }
                            worklist_mode = true;
                            if (!enqueue_pe(false_bid, cur_st)) {
                                mark_inf(
                                    false,
                                    InfReason::PeStateLimit,
                                    fctx.self_addr,
                                    cur_frame_sel());
                                return false;
                            }
                            if (true_bid != PeCodeArtifact::INVALID_BID &&
                                !enqueue_pe(true_bid, cur_st)) {
                                mark_inf(
                                    false,
                                    InfReason::PeStateLimit,
                                    fctx.self_addr,
                                    cur_frame_sel());
                                return false;
                            }
                        }
                        else if (capture_return) {
                            return false;
                        }
                        break;
                    }
                    }
                }

                if (took_inline_next) {
                    continue;
                }
                if (!worklist_mode || pq.empty()) {
                    has_cur = false;
                }
                else {
                    PeKey const nk = pq.top().key;
                    pq.pop();
                    in_pq.erase(nk);
                    cur_bid = nk.bid;
                    cur_st = states.at(nk);
                }
            }
            if (!capture_return) {
                pe_prof.ok = true;
            }
            return !capture_return;
        }

        void execute_contract_frame(
            StaticContractSummary const &contract, FrameCtx const &fctx)
        {
            if (fp.infinite || contract.is_trivial_empty) {
                return;
            }
            bool const can_try_pe =
                store.abstract_pe_enabled() && pe_steps_remaining > 0u;
            uint32_t const pe_cap =
                (fctx.calldata.has_known_size ||
                 fctx.calldata.has_known_selector)
                    ? 0u
                    : 256u;

            // Fast zero-snapshot bypass: if Stage-1 will immediately bail on
            // `sel_sum == nullptr || sel_sum->is_infinite` without mutating
            // state (no spec, no self-multicall, not self-contained), go
            // straight to AbstractPE without copying `addr_storage_flags`.
            if (can_try_pe && !contract.is_self_contained) {
                StaticSelectorSummary const *fast_sel = nullptr;
                if (fctx.calldata.exact_bytes) {
                    if (!(fctx.calldata.raw.size() >= 1u &&
                          fctx.calldata.raw.size() < 4u)) {
                        fast_sel = &contract.summaries[contract.lookup_calldata_idx(
                            fctx.calldata.raw)];
                    }
                }
                else if (fctx.calldata.has_known_size && fctx.calldata.size == 0) {
                    fast_sel = &contract.summaries[contract.empty_calldata_idx];
                }
                else if (fctx.calldata.has_known_selector) {
                    fast_sel = &contract.summaries[contract.lookup_selector_idx(
                        fctx.calldata.selector)];
                }
                else if (
                    fctx.calldata.has_known_size && fctx.calldata.size >= 4u &&
                    contract.selectors.empty()) {
                    fast_sel =
                        &contract.summaries[contract.unmatched_selector_idx];
                }
                if (fast_sel == nullptr ||
                    (fast_sel->is_infinite && fast_sel->spec_count == 0u &&
                     fast_sel->self_multicall_arg_idx < 0)) {
                    if (execute_abstract_pe(
                            contract.code_hash,
                            fctx,
                            /*capture_return=*/false,
                            nullptr,
                            nullptr,
                            nullptr,
                            pe_cap)) {
                        used_abstract_pe = true;
                    }
                    return;
                }
            }

            FrameRollbackSnap pe_snap{};
            if (can_try_pe) {
                pe_snap = take_frame_snap(
                    scratch.frames[fctx.depth].addr_flags_snap);
            }
            execute_contract_frame_stage1(contract, fctx);
            if (fp.infinite && can_try_pe && !hit_cache_miss &&
                pe_steps_remaining > 0u) {
                restore_frame_snap(pe_snap);
                if (execute_abstract_pe(
                        contract.code_hash,
                        fctx,
                        /*capture_return=*/false,
                        nullptr,
                        nullptr,
                        nullptr,
                        pe_cap)) {
                    used_abstract_pe = true;
                }
            }
        }

        void execute_contract_frame_stage1(
            StaticContractSummary const &contract, FrameCtx const &fctx)
        {
            if (fp.infinite || contract.is_trivial_empty) {
                return;
            }

            auto const apply_self_contained_fallback = [&]() -> bool {
                if (!contract.is_self_contained) {
                    return false;
                }
                if (contract.contract_has_selfbalance) {
                    emit_exact_balance_read(fctx.self_addr);
                }
                if (!fctx.is_static && contract.contract_has_sstore) {
                    emit_all_storage_access(fctx.self_addr, /*is_write=*/true);
                }
                else if (
                    contract.contract_has_sload ||
                    contract.contract_has_sstore) {
                    emit_all_storage_access(fctx.self_addr, /*is_write=*/false);
                }
                return true;
            };

            StaticSelectorSummary const *sel_sum = nullptr;
            if (fctx.calldata.exact_bytes) {
                if (fctx.calldata.raw.size() >= 1u &&
                    fctx.calldata.raw.size() < 4u) {
                    sel_sum = nullptr;
                }
                else {
                    uint32_t const sel_idx =
                        contract.lookup_calldata_idx(fctx.calldata.raw);
                    sel_sum = &contract.summaries[sel_idx];
                }
            }
            else if (fctx.calldata.has_known_size && fctx.calldata.size == 0) {
                sel_sum = &contract.summaries[contract.empty_calldata_idx];
            }
            else if (fctx.calldata.has_known_selector) {
                uint32_t const sel_idx =
                    contract.lookup_selector_idx(fctx.calldata.selector);
                sel_sum = &contract.summaries[sel_idx];
            }
            else if (
                fctx.calldata.has_known_size && fctx.calldata.size >= 4u &&
                contract.selectors.empty()) {
                sel_sum = &contract.summaries[contract.unmatched_selector_idx];
            }

            if (sel_sum != nullptr) {
                if (sel_sum->spec_count > 0u && fctx.calldata.has_known_size) {
                    for (uint16_t k = 0; k < sel_sum->spec_count; ++k) {
                        auto const &spec =
                            contract.calldata_specs[sel_sum->spec_start + k];
                        if (fctx.calldata.size != spec.exact_cd_size) {
                            continue;
                        }
                        auto const w_head =
                            fctx.calldata.load_word(spec.head_off);
                        auto const w_len = fctx.calldata.load_word(
                            4u + static_cast<uint64_t>(spec.rel_off));
                        if (w_head.has_value() &&
                            *w_head == uint256_t{spec.rel_off} &&
                            w_len.has_value() &&
                            *w_len == uint256_t{spec.elem_len}) {
                            sel_sum = &contract.summaries[spec.summary_idx];
                            used_router_spec = true;
                            break;
                        }
                    }
                }

                if (sel_sum->self_multicall_arg_idx >= 0 &&
                    fctx.calldata.exact_bytes) {
                    if (fctx.depth >= MAX_SUBCALL_DEPTH) {
                        mark_inf();
                        return;
                    }
                    uint64_t const arg_idx =
                        static_cast<uint64_t>(sel_sum->self_multicall_arg_idx);
                    uint64_t const head_off = 4u + 32u * arg_idx;
                    uint64_t const expected_rel =
                        (arg_idx == 0u) ? 32u : 64u;
                    auto const raw = fctx.calldata.raw;
                    uint64_t const arr_base = 4u + expected_rel;
                    if (raw.size() >= arr_base + 32u &&
                        load_calldata_word(raw, head_off) ==
                            uint256_t{expected_rel}) {
                        uint256_t const cnt_u =
                            load_calldata_word(raw, arr_base);
                        if (cnt_u >= 1u && cnt_u <= 6u) {
                            size_t const cnt = static_cast<size_t>(cnt_u);
                            uint64_t const elem_heads = arr_base + 32u;
                            if (elem_heads + cnt * 32u <= raw.size()) {
                                std::array<std::span<uint8_t const>, 6>
                                    slices{};
                                bool ok = true;
                                for (size_t j = 0; j < cnt; ++j) {
                                    uint256_t const e_rel_u =
                                        load_calldata_word(
                                            raw, elem_heads + j * 32u);
                                    if (e_rel_u > raw.size()) {
                                        ok = false;
                                        break;
                                    }
                                    uint64_t const e_off =
                                        elem_heads +
                                        static_cast<uint64_t>(e_rel_u);
                                    if (e_off + 32u > raw.size()) {
                                        ok = false;
                                        break;
                                    }
                                    uint256_t const slen_u =
                                        load_calldata_word(raw, e_off);
                                    if (slen_u > 512u) {
                                        ok = false;
                                        break;
                                    }
                                    size_t const slen =
                                        static_cast<size_t>(slen_u);
                                    uint64_t const sdata = e_off + 32u;
                                    if (sdata + slen > raw.size()) {
                                        ok = false;
                                        break;
                                    }
                                    slices[j] = raw.subspan(
                                        static_cast<size_t>(sdata), slen);
                                }
                                if (ok) {
                                    used_router_spec = true;
                                    // `address(this).delegatecall(slices[j])`
                                    // dispatches to `fctx.self_addr`'s live
                                    // code (NOT `contract`), which is critical
                                    // when a Diamond/routed proxy delegates
                                    // `multicall` to a MulticallFacet whose
                                    // sub-selectors live on other facets!
                                    for (size_t j = 0; j < cnt; ++j) {
                                        dispatch_subcall(
                                            fctx,
                                            StaticSubCallKind::DelegateCall,
                                            fctx.self_addr,
                                            uint256_t{0},
                                            SymCallDataView::from_raw(
                                                slices[j]),
                                            /*repeated_in_loop=*/false);
                                        if (fp.infinite) {
                                            return;
                                        }
                                    }
                                    return;
                                }
                            }
                        }
                    }
                }
            }

            auto const cur_frame_sel = [&]() noexcept -> uint32_t {
                if (fctx.calldata.exact_bytes &&
                    fctx.calldata.raw.size() >= 4u) {
                    return (static_cast<uint32_t>(fctx.calldata.raw[0]) << 24) |
                           (static_cast<uint32_t>(fctx.calldata.raw[1]) << 16) |
                           (static_cast<uint32_t>(fctx.calldata.raw[2]) << 8) |
                           static_cast<uint32_t>(fctx.calldata.raw[3]);
                }
                return fctx.calldata.has_known_selector
                           ? fctx.calldata.selector
                           : 0u;
            };

            if (sel_sum == nullptr || sel_sum->is_infinite) {
                if (!apply_self_contained_fallback()) {
                    mark_inf(
                        false,
                        sel_sum == nullptr ? InfReason::SelSumNull
                                           : InfReason::SelSumInf,
                        fctx.self_addr,
                        cur_frame_sel());
                }
                return;
            }

            auto &fs = scratch.frames[fctx.depth];
            size_t const n_exprs = sel_sum->exprs.size();
            if (fs.memo.size() < n_exprs) {
                fs.memo.resize(n_exprs);
            }
            if (fs.memo_vis.size() < n_exprs) {
                fs.memo_vis.resize(n_exprs);
            }
            if (n_exprs > 0u) {
                std::memset(fs.memo_vis.data(), 0, n_exprs);
            }
            MemoEntry *const memo = fs.memo.data();
            uint8_t *const memo_vis = fs.memo_vis.data();

            for (auto const &ae : sel_sum->acct_effects) {
                if (ae.kind == StaticAcctEffectKind::BlockHashRead) {
                    auto const bn = eval_summary_expr(
                        *sel_sum, fctx, ae.extra_expr, memo, memo_vis);
                    handle_blockhash_effect(bn);
                    continue;
                }
                auto const addr_set = eval_summary_expr_set(
                    *sel_sum, fctx, ae.addr_expr, memo, memo_vis);
                if (!addr_set.ok || addr_set.count == 0u) {
                    if (!apply_self_contained_fallback()) {
                        mark_inf(
                            sload_cache_missed,
                            InfReason::AcctEffUnk,
                            fctx.self_addr,
                            cur_frame_sel());
                    }
                    return;
                }
                for (uint8_t k = 0; k < addr_set.count; ++k) {
                    Address const target = u256_to_address(addr_set.vals[k]);
                    if (ae.kind == StaticAcctEffectKind::ExactBalanceRead) {
                        emit_exact_balance_read(target);
                    }
                    else {
                        emit_meta_read(target, resolve_account(target));
                    }
                }
            }

            bool frame_all_write =
                !fctx.is_static && sel_sum->writes_all_self_storage;
            bool frame_keccak_all_write = false;
            bool frame_all_read =
                sel_sum->reads_all_self_storage ||
                (fctx.is_static && sel_sum->writes_all_self_storage);
            auto &frame_written_slots = fs.written_slots;
            frame_written_slots.clear();
            for (auto const &se : sel_sum->slot_effects) {
                bool const eff_write = se.is_write && !fctx.is_static;
                if (!eff_write && !se.is_read) {
                    continue;
                }
                auto const slot_set = eval_summary_expr_set(
                    *sel_sum, fctx, se.slot_expr, memo, memo_vis);
                if (!slot_set.ok || slot_set.count == 0u) {
                    if (eff_write) {
                        bool const is_keccak_slot =
                            se.slot_expr != STATIC_EXPR_INVALID &&
                            se.slot_expr < sel_sum->exprs.size() &&
                            sel_sum->exprs[se.slot_expr].op ==
                                StaticExprOp::Keccak256;
                        if (is_keccak_slot) {
                            frame_keccak_all_write = true;
                        }
                        else {
                            frame_all_write = true;
                        }
                    }
                    else {
                        frame_all_read = true;
                    }
                    continue;
                }
                for (uint8_t k = 0; k < slot_set.count; ++k) {
                    bytes32_t const sk = store_be_as<bytes32_t>(slot_set.vals[k]);
                    emit_slot_key_only(fctx.self_addr, sk, eff_write);
                    if (eff_write) {
                        frame_written_slots.push_back(
                            DirtySlotKey{fctx.self_addr, sk});
                    }
                }
            }

            auto &pre_subcalls = fs.pre_subcalls;
            pre_subcalls.clear();

            uint64_t repeated_site_mask = 0ULL;
            for (auto const &sc : sel_sum->subcalls) {
                if (sc.repeated_in_loop && sc.pad > 0u && sc.pad <= 64u) {
                    repeated_site_mask |= (1ULL << (sc.pad - 1u));
                }
            }

            for (size_t sc_idx = 0; sc_idx < sel_sum->subcalls.size();
                 ++sc_idx) {
                auto const &sc = sel_sum->subcalls[sc_idx];
                if (!sc.repeated_in_loop && sc.pad > 0u && sc.pad <= 64u &&
                    ((repeated_site_mask >> (sc.pad - 1u)) & 1ULL) != 0ULL) {
                    continue;
                }

                bool guard_definitely_true = false;
                if (sc.guard_expr != STATIC_EXPR_INVALID) {
                    bool const saved_sload_cmiss = sload_cache_missed;
                    size_t const saved_guards_sz = pending_dirty.guards.size();
                    auto const gv = eval_summary_expr(
                        *sel_sum, fctx, sc.guard_expr, memo, memo_vis);
                    if (gv.has_value() && *gv == 0u) {
                        sload_cache_missed = saved_sload_cmiss;
                        continue;
                    }
                    if (gv.has_value()) {
                        guard_definitely_true = true;
                    }
                    // Since we are NOT pruning `sc`, soundness does not rely
                    // on `guard_expr` evaluating to non-zero; roll back any
                    // PrestateGuards added solely for `guard_expr` SLOADs!
                    if (pending_dirty.guards.size() > saved_guards_sz) {
                        pending_dirty.guards.resize(saved_guards_sz);
                        if (n_exprs > 0u) {
                            std::memset(memo_vis, 0, n_exprs);
                        }
                    }
                }

                auto const target_set = eval_summary_expr_set(
                    *sel_sum, fctx, sc.target_expr, memo, memo_vis);
                if (!target_set.ok || target_set.count == 0u) {
                    if (!apply_self_contained_fallback()) {
                        bool const blame_cm =
                            !(sc.pad == 0xFFu && guard_definitely_true) &&
                            sload_cache_missed;
                        mark_inf(
                            blame_cm,
                            sc.pad == 0xFFu ? InfReason::SubTargetPoison
                                            : InfReason::SubTargetUnk,
                            fctx.self_addr,
                            cur_frame_sel());
                    }
                    return;
                }
                auto const val_u =
                    (sc.kind == StaticSubCallKind::Call)
                        ? eval_summary_expr(
                              *sel_sum, fctx, sc.value_expr, memo, memo_vis)
                        : std::optional<uint256_t>{0};

                SymCallDataView sub_cd{};
                if (sc.repeated_in_loop) {
                    sub_cd.exact_bytes = false;
                    sub_cd.has_known_size = false;
                    sub_cd.has_known_selector = sc.has_known_selector;
                    sub_cd.selector = sc.sub_selector;
                }
                else if (sc.forwards_parent_calldata) {
                    if (sc.forward_len_expr != STATIC_EXPR_INVALID) {
                        auto const src_u = eval_summary_expr(
                            *sel_sum,
                            fctx,
                            sc.forward_src_offset,
                            memo,
                            memo_vis);
                        auto const len_u = eval_summary_expr(
                            *sel_sum, fctx, sc.forward_len_expr, memo, memo_vis);
                        if (len_u.has_value() && *len_u <= 65536u) {
                            uint32_t const dlen = static_cast<uint32_t>(*len_u);
                            if (dlen == 0u) {
                                sub_cd = SymCallDataView::from_raw({});
                            }
                            else if (
                                fctx.calldata.exact_bytes &&
                                src_u.has_value() &&
                                *src_u <= fctx.calldata.raw.size() &&
                                dlen <=
                                    fctx.calldata.raw.size() -
                                        static_cast<size_t>(*src_u)) {
                                sub_cd = SymCallDataView::from_raw(
                                    fctx.calldata.raw.subspan(
                                        static_cast<size_t>(*src_u), dlen));
                            }
                            else {
                                sub_cd.exact_bytes = false;
                                sub_cd.has_known_size = true;
                                sub_cd.size = dlen;
                            }
                        }
                        else {
                            sub_cd.exact_bytes = false;
                            sub_cd.has_known_size = false;
                        }
                    }
                    else if (fctx.calldata.exact_bytes) {
                        size_t const off = std::min<size_t>(
                            sc.forward_src_offset, fctx.calldata.raw.size());
                        sub_cd = SymCallDataView::from_raw(
                            fctx.calldata.raw.subspan(off));
                    }
                    else if (sc.forward_src_offset == 0) {
                        sub_cd = fctx.calldata;
                    }
                    else {
                        sub_cd.exact_bytes = false;
                        sub_cd.has_known_size = false;
                    }
                }
                else {
                    sub_cd.exact_bytes = false;
                    sub_cd.has_known_size = sc.has_known_input_size;
                    sub_cd.size = sc.known_input_size;
                    sub_cd.has_known_selector = sc.has_known_selector;
                    sub_cd.selector = sc.sub_selector;
                    sub_cd.num_arg_words =
                        static_cast<uint8_t>(std::min<uint16_t>(
                            sc.arg_words_count,
                            static_cast<uint16_t>(sub_cd.arg_words.size())));
                    for (uint16_t w = 0;
                         w < sc.arg_words_count && w < sub_cd.arg_words.size();
                         ++w) {
                        uint16_t const we =
                            sel_sum->subcall_arg_words[sc.arg_words_start + w];
                        sub_cd.arg_words[w] = eval_summary_expr(
                            *sel_sum, fctx, we, memo, memo_vis);
                    }
                }
                pre_subcalls.push_back(PreEvalSubCall{
                    .kind = sc.kind,
                    .repeated_in_loop = sc.repeated_in_loop,
                    .targets = target_set,
                    .val_u = val_u,
                    .sub_cd = sub_cd});
            }

            // Commit intra-frame writes to pending_dirty BEFORE dispatching
            // child frames (so any reentrant/callback view call sees self_addr's
            // written slots as dirty)!
            for (auto const &ws : frame_written_slots) {
                pending_dirty.written_slots.push_back(ws);
                if (!active_sstore_vals.empty()) {
                    taint_active_sstore_slot(ws.addr, ws.slot);
                }
            }
            if (frame_all_write) {
                emit_all_storage_access(fctx.self_addr, /*is_write=*/true);
            }
            else if (frame_keccak_all_write) {
                emit_all_keccak_storage_access(fctx.self_addr);
            }
            else if (frame_all_read) {
                emit_all_storage_access(fctx.self_addr, /*is_write=*/false);
            }

            for (auto const &psc : pre_subcalls) {
                for (uint8_t k = 0; k < psc.targets.count; ++k) {
                    dispatch_subcall(
                        fctx,
                        psc.kind,
                        u256_to_address(psc.targets.vals[k]),
                        psc.val_u,
                        psc.sub_cd,
                        psc.repeated_in_loop);
                    if (fp.infinite) {
                        return;
                    }
                }
            }
        }
    };

    // Binary file I/O helpers for StaticSummaryStore
    template <typename T>
    void write_pod(std::vector<uint8_t> &buf, T const &v)
    {
        static_assert(std::is_trivially_copyable_v<T>);
        size_t const off = buf.size();
        buf.resize(off + sizeof(T));
        std::memcpy(buf.data() + off, &v, sizeof(T));
    }

    template <typename T>
    void write_vec_pod(std::vector<uint8_t> &buf, std::vector<T> const &vec)
    {
        static_assert(std::is_trivially_copyable_v<T>);
        uint32_t const n = static_cast<uint32_t>(vec.size());
        write_pod(buf, n);
        if (n > 0) {
            size_t const off = buf.size();
            size_t const bytes = static_cast<size_t>(n) * sizeof(T);
            buf.resize(off + bytes);
            std::memcpy(buf.data() + off, vec.data(), bytes);
        }
    }

    template <typename T>
    T read_pod_buf(uint8_t const *const data, size_t const sz, size_t &off)
    {
        static_assert(std::is_trivially_copyable_v<T>);
        MONAD_ASSERT_THROW(off + sizeof(T) <= sz, "truncated summary file");
        T val{};
        std::memcpy(&val, data + off, sizeof(T));
        off += sizeof(T);
        return val;
    }

    template <typename T>
    void read_vec_pod(
        uint8_t const *const data, size_t const sz, size_t &off,
        std::vector<T> &out)
    {
        static_assert(std::is_trivially_copyable_v<T>);
        uint32_t const n = read_pod_buf<uint32_t>(data, sz, off);
        size_t const bytes = static_cast<size_t>(n) * sizeof(T);
        MONAD_ASSERT_THROW(off + bytes <= sz, "truncated summary vec");
        out.resize(n);
        if (n > 0) {
            std::memcpy(out.data(), data + off, bytes);
            off += bytes;
        }
    }

    template <typename T>
    void skip_vec_pod(uint8_t const *const data, size_t const sz, size_t &off)
    {
        static_assert(std::is_trivially_copyable_v<T>);
        uint32_t const n = read_pod_buf<uint32_t>(data, sz, off);
        size_t const bytes = static_cast<size_t>(n) * sizeof(T);
        MONAD_ASSERT_THROW(off + bytes <= sz, "truncated summary vec");
        off += bytes;
    }

    void write_exprs_compact(
        std::vector<uint8_t> &buf, std::vector<StaticExprNode> const &exprs)
    {
        uint32_t const n = static_cast<uint32_t>(exprs.size());
        write_pod(buf, n);
        for (auto const &en : exprs) {
            uint8_t imm_kind = 0u;
            if (en.imm != 0) {
                imm_kind = ((en.imm >> 64) == 0) ? 1u : 2u;
            }
            uint8_t const tag = static_cast<uint8_t>(
                (imm_kind << 6) | (static_cast<uint8_t>(en.op) & 0x3Fu));
            write_pod(buf, tag);
            write_pod(buf, en.pad);
            write_pod(buf, en.a);
            write_pod(buf, en.b);
            write_pod(buf, en.c);
            if (imm_kind == 1u) {
                uint64_t const lo = static_cast<uint64_t>(en.imm);
                write_pod(buf, lo);
            }
            else if (imm_kind == 2u) {
                write_pod(buf, en.imm);
            }
        }
    }

    void read_exprs_compact(
        uint8_t const *const data, size_t const sz, size_t &off,
        std::vector<StaticExprNode> &out)
    {
        uint32_t const n = read_pod_buf<uint32_t>(data, sz, off);
        out.resize(n);
        for (uint32_t i = 0; i < n; ++i) {
            uint8_t const tag = read_pod_buf<uint8_t>(data, sz, off);
            uint8_t const pad = read_pod_buf<uint8_t>(data, sz, off);
            uint16_t const a = read_pod_buf<uint16_t>(data, sz, off);
            uint16_t const b = read_pod_buf<uint16_t>(data, sz, off);
            uint16_t const c = read_pod_buf<uint16_t>(data, sz, off);
            uint8_t const imm_kind = tag >> 6;
            uint256_t imm{0};
            if (imm_kind == 1u) {
                imm = uint256_t{read_pod_buf<uint64_t>(data, sz, off)};
            }
            else if (imm_kind == 2u) {
                imm = read_pod_buf<uint256_t>(data, sz, off);
            }
            out[i] = StaticExprNode{
                .op = static_cast<StaticExprOp>(tag & 0x3Fu),
                .pad = pad,
                .a = a,
                .b = b,
                .c = c,
                .imm = imm};
        }
    }

    StaticContractSummary decode_contract_summary(
        uint8_t const *const data, size_t const sz, size_t off)
    {
        StaticContractSummary cs{};
        cs.code_hash = read_pod_buf<bytes32_t>(data, sz, off);
        cs.code_size = read_pod_buf<uint32_t>(data, sz, off);
        uint8_t const cflags = read_pod_buf<uint8_t>(data, sz, off);
        cs.can_be_destroyed = (cflags & 1u) != 0;
        cs.is_trivial_empty = (cflags & 2u) != 0;
        cs.is_self_contained = (cflags & 4u) != 0;
        cs.contract_has_sload = (cflags & 8u) != 0;
        cs.contract_has_sstore = (cflags & 16u) != 0;
        cs.contract_has_selfbalance = (cflags & 32u) != 0;
        cs.empty_calldata_idx = read_pod_buf<uint32_t>(data, sz, off);
        cs.unmatched_selector_idx = read_pod_buf<uint32_t>(data, sz, off);
        read_vec_pod(data, sz, off, cs.selectors);
        read_vec_pod(data, sz, off, cs.calldata_specs);

        uint32_t const n_sums = read_pod_buf<uint32_t>(data, sz, off);
        cs.summaries.resize(n_sums);
        for (uint32_t k = 0; k < n_sums; ++k) {
            auto &s = cs.summaries[k];
            uint8_t const sflags = read_pod_buf<uint8_t>(data, sz, off);
            s.is_infinite = (sflags & 1u) != 0;
            s.reads_all_self_storage = (sflags & 2u) != 0;
            s.writes_all_self_storage = (sflags & 4u) != 0;
            bool const empty_vecs = (sflags & 8u) != 0;
            s.self_multicall_arg_idx = read_pod_buf<int8_t>(data, sz, off);
            s.spec_count = read_pod_buf<uint16_t>(data, sz, off);
            s.spec_start = read_pod_buf<uint32_t>(data, sz, off);
            if (!empty_vecs) {
                read_exprs_compact(data, sz, off, s.exprs);
                read_vec_pod(data, sz, off, s.keccak_slices);
                read_vec_pod(data, sz, off, s.acct_effects);
                read_vec_pod(data, sz, off, s.slot_effects);
                read_vec_pod(data, sz, off, s.subcalls);
                read_vec_pod(data, sz, off, s.subcall_arg_words);
            }
        }
        return cs;
    }

    int8_t detect_self_multicall_arg_idx(
        BasicBlocksIR const &ir, std::span<uint8_t const> const bytecode,
        std::vector<uint32_t> const &rpo_ranks, uint32_t const sel,
        std::vector<uint32_t> const &discovered)
    {
        if (ir.blocks().empty()) {
            return -1;
        }

        // Step A: Reachable-CFG safety proof across all inputs: verify that for
        // selector `sel`, EVERY reachable path executes ZERO storage, balance,
        // metadata, create, or external-call ops other than DELEGATECALL(self).
        enum class MKind : uint8_t
        {
            Top = 0,
            Const = 1,
            Cd0 = 2,
            Sel = 3,
            Self = 4,
            AddrMask = 5,
        };
        struct MVal
        {
            MKind kind{MKind::Top};
            uint64_t c{0};
            constexpr bool operator==(MVal const &o) const noexcept
            {
                return kind == o.kind && (kind != MKind::Const || c == o.c);
            }
        };
        struct MKey
        {
            uint32_t bid;
            uint64_t rsig;
            bool operator==(MKey const &) const noexcept = default;
        };
        struct MKeyHash
        {
            size_t operator()(MKey const &k) const noexcept
            {
                return fp_mix64(
                    k.rsig ^ (static_cast<uint64_t>(k.bid) << 32));
            }
        };

        auto const rsig_of = [&](std::vector<MVal> const &stk) noexcept {
            uint64_t h = 0x9e3779b97f4a7c15ULL ^ stk.size();
            uint32_t found = 0;
            for (size_t idx = stk.size(); idx > 0 && found < 2; --idx) {
                auto const &el = stk[idx - 1];
                if (el.kind == MKind::Const && el.c <= bytecode.size() &&
                    ir.jump_dests().contains(
                        static_cast<vm::compiler::byte_offset>(el.c))) {
                    h = fp_mix64(h ^ ((idx << 32) | el.c));
                    ++found;
                }
            }
            return h;
        };

        ankerl::unordered_dense::map<MKey, std::vector<MVal>, MKeyHash>
            mstates{};
        std::vector<MKey> mwork{};
        ankerl::unordered_dense::set<MKey, MKeyHash> mqueued{};
        bool cfg_failed = false;
        bool saw_self_delegate = false;

        auto const menqueue = [&](uint32_t const bid,
                                  std::vector<MVal> const &stk) {
            if (bid >= ir.blocks().size()) {
                cfg_failed = true;
                return;
            }
            MKey const key{bid, rsig_of(stk)};
            auto const it = mstates.find(key);
            if (it == mstates.end()) {
                if (mstates.size() >= 256u) {
                    cfg_failed = true;
                    return;
                }
                mstates.emplace(key, stk);
                mwork.push_back(key);
                mqueued.insert(key);
                return;
            }
            auto &dst = it->second;
            if (dst.size() != stk.size()) {
                cfg_failed = true;
                return;
            }
            bool chg = false;
            for (size_t i = 0; i < dst.size(); ++i) {
                if (!(dst[i] == stk[i]) && dst[i].kind != MKind::Top) {
                    dst[i] = MVal{};
                    chg = true;
                }
            }
            if (chg && !mqueued.contains(key)) {
                mwork.push_back(key);
                mqueued.insert(key);
            }
        };

        menqueue(0u, {});
        size_t msteps = 0;
        while (!mwork.empty() && !cfg_failed) {
            if (++msteps > 600u) {
                cfg_failed = true;
                break;
            }
            MKey const ck = mwork.back();
            mwork.pop_back();
            mqueued.erase(ck);
            auto stk = mstates.at(ck);
            auto const &blk = ir.blocks()[ck.bid];
            bool aborted = false;

            auto const mpop = [&]() -> MVal {
                if (stk.empty()) {
                    aborted = true;
                    return MVal{};
                }
                MVal v = stk.back();
                stk.pop_back();
                return v;
            };

            for (Instruction const &ins : blk.instrs) {
                if (aborted || cfg_failed) {
                    break;
                }
                if (stk.size() < ins.stack_args()) {
                    aborted = true;
                    break;
                }
                switch (ins.opcode()) {
                case OpCode::Push: {
                    auto const &imm = ins.immediate_value();
                    if (imm <= std::numeric_limits<uint64_t>::max()) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = static_cast<uint64_t>(imm)});
                    }
                    else if (imm == (uint256_t{1} << 224)) {
                        stk.push_back(MVal{.kind = MKind::Const, .c = 1ULL << 63});
                    }
                    else if (imm == ((uint256_t{1} << 160) - 1u)) {
                        stk.push_back(MVal{.kind = MKind::AddrMask});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::Pop:
                    (void)mpop();
                    break;
                case OpCode::Dup:
                case OpCode::DupN:
                    stk.push_back(stk[stk.size() - ins.index()]);
                    break;
                case OpCode::Swap:
                case OpCode::SwapN:
                    std::swap(
                        stk.back(), stk[stk.size() - 1u - ins.index()]);
                    break;
                case OpCode::Exchange: {
                    auto const [n, m] = ins.exchange_indices();
                    std::swap(
                        stk[stk.size() - 1u - n], stk[stk.size() - 1u - m]);
                    break;
                }
                case OpCode::Address:
                    stk.push_back(MVal{.kind = MKind::Self});
                    break;
                case OpCode::CallDataLoad: {
                    auto const o = mpop();
                    if (o.kind == MKind::Const && o.c == 0u) {
                        stk.push_back(MVal{.kind = MKind::Cd0});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::Shr: {
                    auto const sh = mpop(), v = mpop();
                    if (sh.kind == MKind::Const && sh.c == 224u &&
                        v.kind == MKind::Cd0) {
                        stk.push_back(MVal{.kind = MKind::Sel});
                    }
                    else if (sh.kind == MKind::Const && v.kind == MKind::Const) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = sh.c >= 64u ? 0u : (v.c >> sh.c)});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::Div: {
                    auto const a = mpop(), b = mpop();
                    if (a.kind == MKind::Cd0 && b.kind == MKind::Const &&
                        b.c == (1ULL << 63)) {
                        stk.push_back(MVal{.kind = MKind::Sel});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::And: {
                    auto const a = mpop(), b = mpop();
                    if ((a.kind == MKind::Const && a.c == 0xffffffffULL &&
                         b.kind == MKind::Sel) ||
                        (b.kind == MKind::Const && b.c == 0xffffffffULL &&
                         a.kind == MKind::Sel)) {
                        stk.push_back(MVal{.kind = MKind::Sel});
                    }
                    else if (
                        (a.kind == MKind::Self && b.kind == MKind::AddrMask) ||
                        (b.kind == MKind::Self && a.kind == MKind::AddrMask)) {
                        stk.push_back(MVal{.kind = MKind::Self});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::Eq: {
                    auto const a = mpop(), b = mpop();
                    if (a.kind == MKind::Sel && b.kind == MKind::Const &&
                        b.c <= 0xffffffffULL) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (b.c == sel) ? 1u : 0u});
                    }
                    else if (
                        b.kind == MKind::Sel && a.kind == MKind::Const &&
                        a.c <= 0xffffffffULL) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (a.c == sel) ? 1u : 0u});
                    }
                    else if (
                        a.kind == MKind::Const && b.kind == MKind::Const &&
                        a.c != (1ULL << 63) && b.c != (1ULL << 63)) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (a.c == b.c) ? 1u : 0u});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::Sub:
                case OpCode::XOr: {
                    auto const a = mpop(), b = mpop();
                    if (a.kind == MKind::Sel && b.kind == MKind::Const &&
                        b.c <= 0xffffffffULL) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (b.c == sel) ? 0u : 1u});
                    }
                    else if (
                        b.kind == MKind::Sel && a.kind == MKind::Const &&
                        a.c <= 0xffffffffULL) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (a.c == sel) ? 0u : 1u});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::Lt: {
                    auto const a = mpop(), b = mpop();
                    if (a.kind == MKind::Sel && b.kind == MKind::Const &&
                        b.c <= 0xffffffffULL) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (sel < b.c) ? 1u : 0u});
                    }
                    else if (
                        b.kind == MKind::Sel && a.kind == MKind::Const &&
                        a.c <= 0xffffffffULL) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (a.c < sel) ? 1u : 0u});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::Gt: {
                    auto const a = mpop(), b = mpop();
                    if (a.kind == MKind::Sel && b.kind == MKind::Const &&
                        b.c <= 0xffffffffULL) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (sel > b.c) ? 1u : 0u});
                    }
                    else if (
                        b.kind == MKind::Sel && a.kind == MKind::Const &&
                        a.c <= 0xffffffffULL) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (a.c > sel) ? 1u : 0u});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::IsZero: {
                    auto const a = mpop();
                    if (a.kind == MKind::Const && a.c != (1ULL << 63)) {
                        stk.push_back(MVal{
                            .kind = MKind::Const,
                            .c = (a.c == 0u) ? 1u : 0u});
                    }
                    else {
                        stk.push_back(MVal{});
                    }
                    break;
                }
                case OpCode::DelegateCall: {
                    (void)mpop(); // gas
                    auto const addr = mpop();
                    (void)mpop();
                    (void)mpop();
                    (void)mpop();
                    (void)mpop();
                    if (addr.kind != MKind::Self) {
                        cfg_failed = true;
                        break;
                    }
                    saw_self_delegate = true;
                    stk.push_back(MVal{});
                    break;
                }
                case OpCode::Balance:
                case OpCode::SelfBalance:
                case OpCode::ExtCodeSize:
                case OpCode::ExtCodeHash:
                case OpCode::ExtCodeCopy:
                case OpCode::BlockHash:
                case OpCode::SLoad:
                case OpCode::SStore:
                case OpCode::Create:
                case OpCode::Create2:
                case OpCode::Call:
                case OpCode::CallCode:
                case OpCode::StaticCall:
                    cfg_failed = true;
                    break;
                case OpCode::MStore:
                case OpCode::MStore8:
                case OpCode::MCopy:
                case OpCode::CallDataCopy:
                case OpCode::CodeCopy:
                case OpCode::ReturnDataCopy:
                case OpCode::TStore:
                case OpCode::Log: {
                    for (uint8_t k = 0; k < ins.stack_args(); ++k) {
                        (void)mpop();
                    }
                    break;
                }
                default: {
                    for (uint8_t k = 0; k < ins.stack_args(); ++k) {
                        (void)mpop();
                    }
                    stk.push_back(MVal{});
                    break;
                }
                }
            }

            if (aborted || cfg_failed) {
                continue;
            }
            switch (blk.terminator) {
            case Terminator::Stop:
            case Terminator::Return:
            case Terminator::Revert:
            case Terminator::InvalidInstruction:
                break;
            case Terminator::SelfDestruct:
                cfg_failed = true;
                break;
            case Terminator::FallThrough:
                menqueue(static_cast<uint32_t>(blk.fallthrough_dest), stk);
                break;
            case Terminator::Jump: {
                if (stk.empty()) {
                    break;
                }
                MVal const dst = stk.back();
                stk.pop_back();
                if (dst.kind != MKind::Const || dst.c > bytecode.size()) {
                    cfg_failed = true;
                    break;
                }
                auto const jit = ir.jump_dests().find(
                    static_cast<vm::compiler::byte_offset>(dst.c));
                if (jit != ir.jump_dests().end()) {
                    menqueue(static_cast<uint32_t>(jit->second), stk);
                }
                break;
            }
            case Terminator::JumpI: {
                if (stk.size() < 2) {
                    break;
                }
                MVal const dst = stk.back();
                stk.pop_back();
                MVal const cond = stk.back();
                stk.pop_back();
                if (dst.kind != MKind::Const || dst.c > bytecode.size()) {
                    cfg_failed = true;
                    break;
                }
                bool const t_false =
                    (cond.kind != MKind::Const || cond.c == (1ULL << 63) ||
                     cond.c == 0u);
                bool const t_true =
                    (cond.kind != MKind::Const || cond.c == (1ULL << 63) ||
                     cond.c != 0u);
                if (t_false) {
                    menqueue(static_cast<uint32_t>(blk.fallthrough_dest), stk);
                }
                if (t_true) {
                    auto const jit = ir.jump_dests().find(
                        static_cast<vm::compiler::byte_offset>(dst.c));
                    if (jit != ir.jump_dests().end()) {
                        menqueue(static_cast<uint32_t>(jit->second), stk);
                    }
                }
                break;
            }
            }
        }

        if (cfg_failed || !saw_self_delegate) {
            return -1;
        }

        // Step B: Verify exact canonical `bytes[]` slice forwarding on K=2
        for (int8_t arg_idx = 0; arg_idx <= 1; ++arg_idx) {
            uint16_t const head_off =
                static_cast<uint16_t>(4u + 32u * static_cast<uint16_t>(arg_idx));
            uint16_t const rel_off = (arg_idx == 0) ? 32u : 64u;
            uint64_t const arr_base = 4u + rel_off;
            uint64_t const elem_heads = arr_base + 32u;
            // Element 0 at rel 64 (offset elem_heads + 64), len = 68 (padded 96)
            // Element 1 at rel 192 (offset elem_heads + 192), len = 68 (padded 96)
            uint64_t const e0 = elem_heads + 64u;
            uint64_t const e1 = elem_heads + 192u;
            uint32_t const total_cd = static_cast<uint32_t>(e1 + 32u + 96u);

            std::vector<uint8_t> raw_cd(total_cd, 0u);
            raw_cd[0] = static_cast<uint8_t>((sel >> 24) & 0xffu);
            raw_cd[1] = static_cast<uint8_t>((sel >> 16) & 0xffu);
            raw_cd[2] = static_cast<uint8_t>((sel >> 8) & 0xffu);
            raw_cd[3] = static_cast<uint8_t>(sel & 0xffu);
            auto const put_u256 = [&](uint64_t const pos, uint256_t const &v) {
                auto const wb = store_be_as<bytes32_t>(v);
                std::memcpy(raw_cd.data() + pos, wb.bytes, 32u);
            };
            if (arg_idx == 1) {
                // Deadline word = max uint64 so deadline >= timestamp passes!
                put_u256(4u, uint256_t{std::numeric_limits<uint64_t>::max()});
            }
            put_u256(head_off, uint256_t{rel_off});
            put_u256(arr_base, uint256_t{2u});
            put_u256(elem_heads, uint256_t{64u});
            put_u256(elem_heads + 32u, uint256_t{192u});
            put_u256(e0, uint256_t{68u});
            raw_cd[e0 + 32u] = 0x11u;
            raw_cd[e0 + 33u] = 0x22u;
            raw_cd[e0 + 34u] = 0x33u;
            raw_cd[e0 + 35u] = 0x44u;
            put_u256(e0 + 36u, uint256_t{0xaa11u});
            put_u256(e0 + 68u, uint256_t{0xbb22u});
            put_u256(e1, uint256_t{68u});
            raw_cd[e1 + 32u] = 0x55u;
            raw_cd[e1 + 33u] = 0x66u;
            raw_cd[e1 + 34u] = 0x77u;
            raw_cd[e1 + 35u] = 0x88u;
            put_u256(e1 + 36u, uint256_t{0xcc33u});
            put_u256(e1 + 68u, uint256_t{0xdd44u});

            CallDataSpecConfig spec{
                .active = true,
                .has_fixed_raw = true,
                .exact_cd_size = total_cd,
                .head_off = head_off,
                .rel_off = rel_off,
                .elem_len = 2u,
                .fixed_raw = raw_cd};

            Stage1Builder tb{
                ir,
                bytecode,
                AnalyzeModeKind::KnownSelector,
                sel,
                discovered,
                nullptr,
                true,
                &rpo_ranks,
                &spec};
            tb.run();
            std::vector<StaticSubCallEffect const *> real_scs{};
            for (auto const &tsc : tb.sum.subcalls) {
                if (tsc.pad != 0xFFu) {
                    real_scs.push_back(&tsc);
                }
            }
            if (!tb.sum.is_infinite && !tb.sum.reads_all_self_storage &&
                !tb.sum.writes_all_self_storage && tb.sum.acct_effects.empty() &&
                tb.sum.slot_effects.empty() && real_scs.size() == 2u) {
                auto const &sc0 = *real_scs[0];
                auto const &sc1 = *real_scs[1];
                if (sc0.kind == StaticSubCallKind::DelegateCall &&
                    sc1.kind == StaticSubCallKind::DelegateCall &&
                    sc0.target_expr != STATIC_EXPR_INVALID &&
                    sc1.target_expr != STATIC_EXPR_INVALID &&
                    sc0.has_known_input_size && sc0.known_input_size == 68u &&
                    sc1.has_known_input_size && sc1.known_input_size == 68u &&
                    sc0.has_known_selector && sc0.sub_selector == 0x11223344u &&
                    sc1.has_known_selector && sc1.sub_selector == 0x55667788u &&
                    sc0.arg_words_count == 2u && sc1.arg_words_count == 2u) {
                    uint16_t const a00 =
                        tb.sum.subcall_arg_words[sc0.arg_words_start];
                    uint16_t const a01 =
                        tb.sum.subcall_arg_words[sc0.arg_words_start + 1u];
                    uint16_t const a10 =
                        tb.sum.subcall_arg_words[sc1.arg_words_start];
                    uint16_t const a11 =
                        tb.sum.subcall_arg_words[sc1.arg_words_start + 1u];
                    if (tb.is_const(a00) && tb.const_val(a00) == 0xaa11u &&
                        tb.is_const(a01) && tb.const_val(a01) == 0xbb22u &&
                        tb.is_const(a10) && tb.const_val(a10) == 0xcc33u &&
                        tb.is_const(a11) && tb.const_val(a11) == 0xdd44u) {
                        return arg_idx;
                    }
                }
            }
        }
        return -1;
    }

    void compact_selector_summary(StaticSelectorSummary &s)
    {
        if (s.is_infinite ||
            (s.acct_effects.empty() && s.slot_effects.empty() &&
             s.subcalls.empty())) {
            bool const inf = s.is_infinite;
            bool const ras = !inf && s.reads_all_self_storage;
            bool const was = !inf && s.writes_all_self_storage;
            int8_t const mca = s.self_multicall_arg_idx;
            uint16_t const spc = s.spec_count;
            uint32_t const sps = s.spec_start;
            s = StaticSelectorSummary{
                .is_infinite = inf,
                .reads_all_self_storage = ras,
                .writes_all_self_storage = was,
                .self_multicall_arg_idx = mca,
                .spec_count = spc,
                .spec_start = sps};
            return;
        }

        size_t const n_exprs = s.exprs.size();
        std::vector<uint8_t> live(n_exprs, 0u);
        auto const mark = [&](uint16_t const id) noexcept {
            if (id != STATIC_EXPR_INVALID && id < n_exprs) {
                live[id] = 1u;
            }
        };

        for (auto const &ae : s.acct_effects) {
            mark(ae.addr_expr);
            mark(ae.extra_expr);
        }
        for (auto const &se : s.slot_effects) {
            mark(se.slot_expr);
        }
        for (auto const &sc : s.subcalls) {
            mark(sc.guard_expr);
            mark(sc.target_expr);
            if (sc.kind == StaticSubCallKind::Call) {
                mark(sc.value_expr);
            }
            if (sc.forwards_parent_calldata &&
                sc.forward_len_expr != STATIC_EXPR_INVALID) {
                mark(sc.forward_src_offset);
                mark(sc.forward_len_expr);
            }
        }
        for (uint16_t const aw : s.subcall_arg_words) {
            mark(aw);
        }

        for (size_t idx = n_exprs; idx > 0; --idx) {
            uint16_t const id = static_cast<uint16_t>(idx - 1u);
            if (!live[id]) {
                continue;
            }
            auto const &n = s.exprs[id];
            if (n.op == StaticExprOp::Keccak256) {
                for (uint16_t k = 0; k < n.b; ++k) {
                    mark(s.keccak_slices[n.a + k].expr);
                }
            }
            else {
                mark(n.a);
                mark(n.b);
                mark(n.c);
            }
        }

        std::vector<uint16_t> remap(n_exprs, STATIC_EXPR_INVALID);
        std::vector<StaticExprNode> new_exprs{};
        std::vector<StaticKeccakSlice> new_slices{};

        for (uint16_t id = 0; id < n_exprs; ++id) {
            if (!live[id]) {
                continue;
            }
            remap[id] = static_cast<uint16_t>(new_exprs.size());
            StaticExprNode nn = s.exprs[id];
            if (nn.op == StaticExprOp::Keccak256) {
                uint16_t const new_start =
                    static_cast<uint16_t>(new_slices.size());
                for (uint16_t k = 0; k < nn.b; ++k) {
                    StaticKeccakSlice sl = s.keccak_slices[nn.a + k];
                    sl.expr = (sl.expr != STATIC_EXPR_INVALID)
                                  ? remap[sl.expr]
                                  : STATIC_EXPR_INVALID;
                    new_slices.push_back(sl);
                }
                nn.a = new_start;
            }
            else {
                if (nn.a != STATIC_EXPR_INVALID) {
                    nn.a = remap[nn.a];
                }
                if (nn.b != STATIC_EXPR_INVALID) {
                    nn.b = remap[nn.b];
                }
                if (nn.c != STATIC_EXPR_INVALID) {
                    nn.c = remap[nn.c];
                }
            }
            new_exprs.push_back(nn);
        }

        auto const map_id = [&](uint16_t const id) noexcept -> uint16_t {
            return (id != STATIC_EXPR_INVALID && id < n_exprs)
                       ? remap[id]
                       : STATIC_EXPR_INVALID;
        };
        for (auto &ae : s.acct_effects) {
            ae.addr_expr = map_id(ae.addr_expr);
            ae.extra_expr = map_id(ae.extra_expr);
        }
        for (auto &se : s.slot_effects) {
            se.slot_expr = map_id(se.slot_expr);
        }
        for (auto &sc : s.subcalls) {
            sc.guard_expr = map_id(sc.guard_expr);
            sc.target_expr = map_id(sc.target_expr);
            sc.value_expr = (sc.kind == StaticSubCallKind::Call)
                                ? map_id(sc.value_expr)
                                : STATIC_EXPR_INVALID;
            if (sc.forwards_parent_calldata &&
                sc.forward_len_expr != STATIC_EXPR_INVALID) {
                sc.forward_src_offset = map_id(sc.forward_src_offset);
                sc.forward_len_expr = map_id(sc.forward_len_expr);
            }
        }
        for (uint16_t &aw : s.subcall_arg_words) {
            aw = map_id(aw);
        }

        new_exprs.shrink_to_fit();
        new_slices.shrink_to_fit();
        s.exprs = std::move(new_exprs);
        s.keccak_slices = std::move(new_slices);
        s.acct_effects.shrink_to_fit();
        s.slot_effects.shrink_to_fit();
        s.subcalls.shrink_to_fit();
        s.subcall_arg_words.shrink_to_fit();
    }
} // namespace

uint32_t StaticContractSummary::lookup_calldata_idx(
    std::span<uint8_t const> const calldata) const noexcept
{
    if (calldata.size() < 4) {
        if (calldata.empty()) {
            return empty_calldata_idx;
        }
        return unmatched_selector_idx;
    }
    uint32_t const sel = (static_cast<uint32_t>(calldata[0]) << 24) |
                         (static_cast<uint32_t>(calldata[1]) << 16) |
                         (static_cast<uint32_t>(calldata[2]) << 8) |
                         static_cast<uint32_t>(calldata[3]);
    return lookup_selector_idx(sel);
}

uint32_t StaticContractSummary::lookup_selector_idx(
    uint32_t const selector) const noexcept
{
    auto const it = std::lower_bound(
        selectors.begin(),
        selectors.end(),
        selector,
        [](StaticSelectorMapEntry const &p, uint32_t const s) {
            return p.selector < s;
        });
    if (it != selectors.end() && it->selector == selector) {
        return it->summary_idx;
    }
    return unmatched_selector_idx;
}

StaticSelectorSummary const &StaticContractSummary::lookup_calldata(
    std::span<uint8_t const> const calldata) const noexcept
{
    return summaries[lookup_calldata_idx(calldata)];
}

StaticSelectorSummary const &
StaticContractSummary::lookup_selector(uint32_t const selector) const noexcept
{
    return summaries[lookup_selector_idx(selector)];
}

StaticContractSummary analyze_contract_bytecode(
    bytes32_t const &code_hash, std::span<uint8_t const> const bytecode,
    StaticAnalysisMode const mode)
{
    StaticContractSummary res{};
    res.code_hash = code_hash;
    res.code_size = static_cast<uint32_t>(bytecode.size());

    if (bytecode.empty()) {
        res.is_trivial_empty = true;
        res.is_self_contained = true;
        StaticSelectorSummary empty_sum{};
        empty_sum.is_infinite = false;
        res.summaries.push_back(std::move(empty_sum));
        return res;
    }

    auto const ir =
        BasicBlocksIR::unsafe_from<EvmTraits<MONAD_ETH_PRAGUE>>(bytecode);
    res.is_self_contained = true;
    for (auto const &blk : ir.blocks()) {
        if (blk.terminator == Terminator::SelfDestruct) {
            res.can_be_destroyed = true;
            res.is_self_contained = false;
        }
        for (auto const &ins : blk.instrs) {
            switch (ins.opcode()) {
            case OpCode::DelegateCall:
            case OpCode::CallCode:
                res.can_be_destroyed = true;
                res.is_self_contained = false;
                break;
            case OpCode::Call:
            case OpCode::StaticCall:
            case OpCode::Create:
            case OpCode::Create2:
            case OpCode::Balance:
            case OpCode::ExtCodeSize:
            case OpCode::ExtCodeCopy:
            case OpCode::ExtCodeHash:
            case OpCode::BlockHash:
                res.is_self_contained = false;
                break;
            case OpCode::SLoad:
                res.contract_has_sload = true;
                break;
            case OpCode::SStore:
                res.contract_has_sstore = true;
                break;
            case OpCode::SelfBalance:
                res.contract_has_selfbalance = true;
                break;
            default:
                break;
            }
        }
    }

    bool const enable_routers = (mode != StaticAnalysisMode::Phase1Base);
    std::vector<uint32_t> const rpo_ranks =
        enable_routers ? compute_rpo_ranks(ir, bytecode.size())
                       : std::vector<uint32_t>{};
    std::vector<uint32_t> const *const rpo_ptr =
        enable_routers ? &rpo_ranks : nullptr;
    std::vector<uint8_t> const pure_revert_blks =
        enable_routers ? compute_pure_revert_blocks(ir, bytecode.size())
                       : std::vector<uint8_t>{};
    std::vector<uint8_t> const *const pure_rev_ptr =
        enable_routers ? &pure_revert_blks : nullptr;

    // 1. Discover 4-byte function selectors compared in entry dispatchers
    std::vector<uint32_t> discovered{};
    {
        Stage1Builder disc{
            ir,
            bytecode,
            AnalyzeModeKind::DiscoverSelectors,
            0u,
            discovered,
            &discovered};
        disc.run();
    }
    std::sort(discovered.begin(), discovered.end());
    discovered.erase(
        std::unique(discovered.begin(), discovered.end()), discovered.end());

    auto const intern_summary = [&](StaticSelectorSummary &&cand) -> uint32_t {
        for (uint32_t j = 0; j < static_cast<uint32_t>(res.summaries.size());
             ++j) {
            if (res.summaries[j] == cand) {
                return j;
            }
        }
        uint32_t const idx = static_cast<uint32_t>(res.summaries.size());
        res.summaries.push_back(std::move(cand));
        return idx;
    };

    // 2. Empty calldata summary (e.g. receive() external payable)
    {
        Stage1Builder b_empty{
            ir,
            bytecode,
            AnalyzeModeKind::EmptyCalldata,
            0u,
            discovered,
            nullptr,
            enable_routers,
            rpo_ptr,
            nullptr,
            pure_rev_ptr};
        b_empty.run();
        (void)compact_selector_summary(b_empty.sum);
        res.empty_calldata_idx = intern_summary(std::move(b_empty.sum));
    }

    // 3. Unmatched selector summary (e.g. EIP-1967 Proxy fallback())
    {
        Stage1Builder b_unmatched{
            ir,
            bytecode,
            AnalyzeModeKind::UnmatchedSelector,
            0u,
            discovered,
            nullptr,
            enable_routers,
            rpo_ptr,
            nullptr,
            pure_rev_ptr};
        b_unmatched.run();
        (void)compact_selector_summary(b_unmatched.sum);
        res.unmatched_selector_idx = intern_summary(std::move(b_unmatched.sum));
    }

    // 4. Per-selector summaries (+ Phase-1 calldata-shape & multicall specs)
    res.selectors.reserve(discovered.size());
    for (uint32_t const sel : discovered) {
        Stage1Builder b_sel{
            ir,
            bytecode,
            AnalyzeModeKind::KnownSelector,
            sel,
            discovered,
            nullptr,
            enable_routers,
            rpo_ptr,
            nullptr,
            pure_rev_ptr};
        b_sel.run();

        auto const has_unconditional_opaque_delegatecall =
            [](StaticSelectorSummary const &s) noexcept {
                for (auto const &sc : s.subcalls) {
                    if (sc.kind == StaticSubCallKind::DelegateCall &&
                        sc.guard_expr == STATIC_EXPR_INVALID &&
                        !sc.forwards_parent_calldata && !sc.has_known_selector &&
                        !(sc.has_known_input_size && sc.known_input_size == 0u)) {
                        return true;
                    }
                }
                return false;
            };

        if (!b_sel.sum.is_infinite &&
            has_unconditional_opaque_delegatecall(b_sel.sum)) {
            b_sel.sum.is_infinite = true;
        }

        bool has_unspecialized_subcall = false;
        if (!b_sel.sum.is_infinite) {
            for (auto const &sc : b_sel.sum.subcalls) {
                if (sc.repeated_in_loop || sc.pad == 0xFFu ||
                    (!sc.forwards_parent_calldata && !sc.has_known_selector &&
                     !(sc.has_known_input_size && sc.known_input_size == 0u))) {
                    has_unspecialized_subcall = true;
                    break;
                }
            }
        }

        std::vector<StaticSelectorSummary> spec_sums{};
        std::vector<StaticCalldataSpec> new_specs{};

        if (enable_routers &&
            (b_sel.sum.is_infinite || b_sel.used_poison_abort ||
             has_unspecialized_subcall)) {
            b_sel.sum.self_multicall_arg_idx = detect_self_multicall_arg_idx(
                ir, bytecode, rpo_ranks, sel, discovered);

            if (b_sel.sum.self_multicall_arg_idx < 0 &&
                b_sel.dynamic_head_offsets.size() == 1u) {
                uint16_t const head_off = b_sel.dynamic_head_offsets[0];
                uint16_t inferred_tuple_bytes = 0u;
                for (auto const &en : b_sel.sum.exprs) {
                    if (en.op == StaticExprOp::CallDataLoad &&
                        en.a != STATIC_EXPR_INVALID &&
                        b_sel.sum.exprs[en.a].op == StaticExprOp::Const &&
                        b_sel.sum.exprs[en.a].imm >= 4u &&
                        b_sel.sum.exprs[en.a].imm <= 324u) {
                        uint64_t const co =
                            static_cast<uint64_t>(b_sel.sum.exprs[en.a].imm);
                        if (((co - 4u) % 32u) == 0u) {
                            inferred_tuple_bytes = std::max<uint16_t>(
                                inferred_tuple_bytes,
                                static_cast<uint16_t>((co - 4u) + 32u));
                        }
                    }
                }
                uint16_t const rel_off = std::max<uint16_t>(
                    {b_sel.min_tuple_bytes,
                     inferred_tuple_bytes,
                     static_cast<uint16_t>((head_off - 4u) + 32u)});

                constexpr std::array<uint16_t, 4> ELEM_LENS{0u, 2u, 3u, 4u};
                for (uint16_t const elen : ELEM_LENS) {
                    uint32_t const exact_sz =
                        4u + static_cast<uint32_t>(rel_off) + 32u +
                        static_cast<uint32_t>(elen) * 32u;
                    CallDataSpecConfig cfg{
                        .active = true,
                        .exact_cd_size = exact_sz,
                        .head_off = head_off,
                        .rel_off = rel_off,
                        .elem_len = elen,
                        .fixed_raw = {}};
                    Stage1Builder sb{
                        ir,
                        bytecode,
                        AnalyzeModeKind::KnownSelector,
                        sel,
                        discovered,
                        nullptr,
                        true,
                        rpo_ptr,
                        &cfg,
                        pure_rev_ptr};
                    sb.run();
                    bool sb_has_loop_or_poison = false;
                    for (auto const &ssc : sb.sum.subcalls) {
                        if (ssc.repeated_in_loop || ssc.pad == 0xFFu) {
                            sb_has_loop_or_poison = true;
                            break;
                        }
                    }
                    if (!sb.sum.is_infinite && !sb_has_loop_or_poison &&
                        !has_unconditional_opaque_delegatecall(sb.sum)) {
                        (void)compact_selector_summary(sb.sum);
                        new_specs.push_back(StaticCalldataSpec{
                            .exact_cd_size = exact_sz,
                            .head_off = head_off,
                            .rel_off = rel_off,
                            .elem_len = elen,
                            .pad = 0u,
                            .summary_idx = 0u});
                        spec_sums.push_back(std::move(sb.sum));
                    }
                }
            }
        }

        if (!new_specs.empty()) {
            b_sel.sum.spec_start =
                static_cast<uint32_t>(res.calldata_specs.size());
            b_sel.sum.spec_count = static_cast<uint16_t>(new_specs.size());
        }
        (void)compact_selector_summary(b_sel.sum);
        uint32_t const idx = intern_summary(std::move(b_sel.sum));
        res.selectors.push_back(
            StaticSelectorMapEntry{.selector = sel, .summary_idx = idx});

        for (size_t k = 0; k < new_specs.size(); ++k) {
            new_specs[k].summary_idx = intern_summary(std::move(spec_sums[k]));
            res.calldata_specs.push_back(new_specs[k]);
        }
    }
    res.summaries.shrink_to_fit();
    res.selectors.shrink_to_fit();
    res.calldata_specs.shrink_to_fit();

    // Check if every summary has zero effects and !is_infinite:
    bool all_noop = !res.summaries.empty();
    for (auto const &s : res.summaries) {
        if (s.is_infinite || s.reads_all_self_storage ||
            s.writes_all_self_storage || s.spec_count > 0u ||
            s.self_multicall_arg_idx >= 0 || !s.acct_effects.empty() ||
            !s.slot_effects.empty() || !s.subcalls.empty()) {
            all_noop = false;
            break;
        }
    }
    if (all_noop) {
        res.is_trivial_empty = true;
    }

    return res;
}

void StaticSummaryStore::start_async_workers(unsigned const num_workers)
{
    stop_async_workers();
    if (num_workers == 0u) {
        return;
    }
    {
        std::lock_guard<std::mutex> const lk{async_mutex_};
        async_stop_ = false;
    }
    async_workers_.reserve(num_workers);
    for (unsigned i = 0; i < num_workers; ++i) {
        async_workers_.emplace_back([this]() {
            for (;;) {
                std::pair<bytes32_t, std::vector<uint8_t>> item{};
                {
                    std::unique_lock<std::mutex> lk{async_mutex_};
                    async_cv_.wait(lk, [this]() {
                        return async_stop_ || !async_queue_.empty();
                    });
                    if (async_stop_ && async_queue_.empty()) {
                        return;
                    }
                    item = std::move(async_queue_.back());
                    async_queue_.pop_back();
                }
                auto analyzed = std::make_shared<StaticContractSummary const>(
                    analyze_contract_bytecode(
                        item.first, item.second, mode_));
                {
                    std::unique_lock<std::shared_mutex> const wlock{
                        dynamic_mutex_};
                    dynamic_cache_.emplace(item.first, std::move(analyzed));
                }
            }
        });
    }
}

void StaticSummaryStore::stop_async_workers() noexcept
{
    {
        std::lock_guard<std::mutex> const lk{async_mutex_};
        async_stop_ = true;
    }
    async_cv_.notify_all();
    for (auto &th : async_workers_) {
        if (th.joinable()) {
            th.join();
        }
    }
    async_workers_.clear();
}

void StaticSummaryStore::enqueue_async_analyze(
    bytes32_t const &code_hash,
    std::span<uint8_t const> const bytecode) const
{
    std::lock_guard<std::mutex> const lk{async_mutex_};
    if (async_stop_) {
        return;
    }
    uint8_t &seen = async_seen_[code_hash];
    if (seen < 3u && ++seen < 3u) {
        return;
    }
    if (!async_queued_.insert(code_hash).second) {
        return;
    }
    async_queue_.emplace_back(
        code_hash, std::vector<uint8_t>{bytecode.begin(), bytecode.end()});
    async_cv_.notify_one();
}

StaticSummaryStore::StaticSummaryStore(StaticAnalysisMode const mode) noexcept
    : mode_{mode}
    , store_id_{next_summary_store_id()}
{
}

StaticSummaryStore::StaticSummaryStore(std::filesystem::path const &path)
    : store_id_{next_summary_store_id()}
{
    load_from_file(path);
}

StaticSummaryStore::~StaticSummaryStore()
{
    store_id_ = 0u;
    stop_async_workers();
    if (mmap_base_ != nullptr) {
        (void)::munmap(const_cast<uint8_t *>(mmap_base_), mmap_size_);
        mmap_base_ = nullptr;
        mmap_size_ = 0;
    }
}

void StaticSummaryStore::insert_preloaded(StaticContractSummary &&summary)
{
    if (preloaded_index_.contains(summary.code_hash)) {
        return;
    }
    uint32_t const idx = static_cast<uint32_t>(preloaded_summaries_.size());
    preloaded_index_.emplace(summary.code_hash, idx);
    preloaded_summaries_.push_back(std::move(summary));
}

StaticContractSummary const *
StaticSummaryStore::find(bytes32_t const &code_hash) const noexcept
{
    if (!preloaded_index_.empty()) {
        if (auto const it = preloaded_index_.find(code_hash);
            it != preloaded_index_.end()) {
            return &preloaded_summaries_[it->second];
        }
    }

    struct TlSummaryCacheEntry
    {
        uint64_t store_id{0};
        bytes32_t code_hash{};
        StaticContractSummary const *ptr{nullptr};
    };
    thread_local std::array<TlSummaryCacheEntry, 2048> tl_cache{};

    uint64_t w0 = 0;
    std::memcpy(&w0, code_hash.bytes, sizeof(w0));
    size_t const cidx =
        static_cast<size_t>((w0 * 0x9e3779b97f4a7c15ULL) >> 53);
    auto &ce = tl_cache[cidx];
    uint64_t const sid = store_id_;
    if (sid != 0u && ce.store_id == sid && ce.code_hash == code_hash) {
        return ce.ptr;
    }

    StaticContractSummary const *found = nullptr;
    {
        std::shared_lock<std::shared_mutex> const rlock{dynamic_mutex_};
        if (auto const dit = dynamic_cache_.find(code_hash);
            dit != dynamic_cache_.end()) {
            found = dit->second.get();
        }
    }
    if (found == nullptr && mmap_base_ != nullptr) {
        if (auto const mit = mmap_offsets_.find(code_hash);
            mit != mmap_offsets_.end()) {
            auto decoded = std::make_shared<StaticContractSummary const>(
                decode_contract_summary(mmap_base_, mmap_size_, mit->second));
            std::unique_lock<std::shared_mutex> const wlock{dynamic_mutex_};
            auto const [it, _] =
                dynamic_cache_.emplace(code_hash, std::move(decoded));
            found = it->second.get();
        }
    }
    if (found != nullptr && sid != 0u) {
        ce.store_id = sid;
        ce.code_hash = code_hash;
        ce.ptr = found;
    }
    return found;
}

StaticContractSummary const *StaticSummaryStore::find_or_analyze(
    bytes32_t const &code_hash, std::span<uint8_t const> const bytecode) const
{
    if (auto const *const existing = find(code_hash); existing != nullptr) {
        return existing;
    }
    auto analyzed = std::make_shared<StaticContractSummary const>(
        analyze_contract_bytecode(code_hash, bytecode, mode_));
    std::unique_lock<std::shared_mutex> const wlock{dynamic_mutex_};
    auto const [it, _] = dynamic_cache_.emplace(code_hash, std::move(analyzed));
    return it->second.get();
}

std::shared_ptr<PeCodeArtifact const>
StaticSummaryStore::find_pe_artifact(bytes32_t const &code_hash) const
{
    std::shared_lock<std::shared_mutex> const rlock{pe_ir_mutex_};
    if (auto const it = pe_ir_cache_.find(code_hash);
        it != pe_ir_cache_.end()) {
        return it->second;
    }
    return nullptr;
}

std::shared_ptr<PeCodeArtifact const>
StaticSummaryStore::find_or_build_pe_artifact(
    bytes32_t const &code_hash, std::span<uint8_t const> const bytecode) const
{
    if (auto existing = find_pe_artifact(code_hash); existing != nullptr) {
        return existing;
    }
    auto built = std::make_shared<PeCodeArtifact const>(bytecode);
    std::unique_lock<std::shared_mutex> const wlock{pe_ir_mutex_};
    auto const [it, _] = pe_ir_cache_.emplace(code_hash, std::move(built));
    return it->second;
}

void StaticSummaryStore::save_to_file(std::filesystem::path const &path) const
{
    int const fd =
        ::open(path.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) {
        throw std::system_error(errno, std::generic_category());
    }

    auto const write_fd = [&](uint8_t const *ptr, size_t rem) {
        while (rem > 0) {
            ssize_t const w = ::write(fd, ptr, rem);
            if (w < 0) {
                if (errno == EINTR) {
                    continue;
                }
                ::close(fd);
                throw std::system_error(errno, std::generic_category());
            }
            ptr += static_cast<size_t>(w);
            rem -= static_cast<size_t>(w);
        }
    };

    auto const pwrite_fd = [&](uint8_t const *ptr, size_t rem, off_t file_off) {
        while (rem > 0) {
            ssize_t const w = ::pwrite(fd, ptr, rem, file_off);
            if (w < 0) {
                if (errno == EINTR) {
                    continue;
                }
                ::close(fd);
                throw std::system_error(errno, std::generic_category());
            }
            ptr += static_cast<size_t>(w);
            rem -= static_cast<size_t>(w);
            file_off += static_cast<off_t>(w);
        }
    };

    uint64_t const count = preloaded_summaries_.size();
    constexpr size_t HDR_BYTES = 17u;
    size_t const index_bytes = count * sizeof(SummaryIndexEntry);

    std::vector<SummaryIndexEntry> index_entries(count);
    std::vector<uint8_t> buf{};
    buf.reserve(4 * 1024 * 1024);
    buf.insert(buf.end(), SUMMARY_FILE_MAGIC, SUMMARY_FILE_MAGIC + 8);
    uint8_t const m_byte = static_cast<uint8_t>(mode_);
    write_pod(buf, m_byte);
    write_pod(buf, count);
    write_fd(buf.data(), buf.size());
    buf.clear();

    if (index_bytes > 0) {
        std::vector<uint8_t> const zero_chunk(
            std::min<size_t>(index_bytes, 4 * 1024 * 1024), 0u);
        size_t rem_idx = index_bytes;
        while (rem_idx > 0) {
            size_t const step = std::min(rem_idx, zero_chunk.size());
            write_fd(zero_chunk.data(), step);
            rem_idx -= step;
        }
    }

    uint64_t flushed_file_off = HDR_BYTES + index_bytes;
    for (size_t idx = 0; idx < count; ++idx) {
        auto const &cs = preloaded_summaries_[idx];
        index_entries[idx] = SummaryIndexEntry{
            .code_hash = cs.code_hash,
            .offset = flushed_file_off + buf.size()};

        write_pod(buf, cs.code_hash);
        write_pod(buf, cs.code_size);
        uint8_t const cflags =
            (cs.can_be_destroyed ? 1u : 0u) | (cs.is_trivial_empty ? 2u : 0u) |
            (cs.is_self_contained ? 4u : 0u) |
            (cs.contract_has_sload ? 8u : 0u) |
            (cs.contract_has_sstore ? 16u : 0u) |
            (cs.contract_has_selfbalance ? 32u : 0u);
        write_pod(buf, cflags);
        write_pod(buf, cs.empty_calldata_idx);
        write_pod(buf, cs.unmatched_selector_idx);
        write_vec_pod(buf, cs.selectors);
        write_vec_pod(buf, cs.calldata_specs);

        uint32_t const n_sums = static_cast<uint32_t>(cs.summaries.size());
        write_pod(buf, n_sums);
        for (auto const &s : cs.summaries) {
            bool const empty_vecs =
                s.exprs.empty() && s.keccak_slices.empty() &&
                s.acct_effects.empty() && s.slot_effects.empty() &&
                s.subcalls.empty() && s.subcall_arg_words.empty();
            uint8_t const sflags =
                (s.is_infinite ? 1u : 0u) |
                (s.reads_all_self_storage ? 2u : 0u) |
                (s.writes_all_self_storage ? 4u : 0u) |
                (empty_vecs ? 8u : 0u);
            write_pod(buf, sflags);
            write_pod(buf, s.self_multicall_arg_idx);
            write_pod(buf, s.spec_count);
            write_pod(buf, s.spec_start);
            if (!empty_vecs) {
                write_exprs_compact(buf, s.exprs);
                write_vec_pod(buf, s.keccak_slices);
                write_vec_pod(buf, s.acct_effects);
                write_vec_pod(buf, s.slot_effects);
                write_vec_pod(buf, s.subcalls);
                write_vec_pod(buf, s.subcall_arg_words);
            }
        }

        if (buf.size() >= 4 * 1024 * 1024) {
            write_fd(buf.data(), buf.size());
            flushed_file_off += buf.size();
            buf.clear();
        }
    }

    if (!buf.empty()) {
        write_fd(buf.data(), buf.size());
        flushed_file_off += buf.size();
    }
    if (index_bytes > 0) {
        pwrite_fd(
            reinterpret_cast<uint8_t const *>(index_entries.data()),
            index_bytes,
            static_cast<off_t>(HDR_BYTES));
    }
    ::close(fd);
}

void StaticSummaryStore::load_from_file(std::filesystem::path const &path)
{
    stop_async_workers();
    store_id_ = next_summary_store_id();
    if (mmap_base_ != nullptr) {
        (void)::munmap(const_cast<uint8_t *>(mmap_base_), mmap_size_);
        mmap_base_ = nullptr;
        mmap_size_ = 0;
    }
    preloaded_summaries_.clear();
    preloaded_index_.clear();
    mmap_offsets_.clear();
    {
        std::unique_lock<std::shared_mutex> const wlock{dynamic_mutex_};
        dynamic_cache_.clear();
    }
    {
        std::lock_guard<std::mutex> const alk{async_mutex_};
        async_queue_.clear();
        async_seen_.clear();
        async_queued_.clear();
    }

    int const fd = ::open(path.c_str(), O_RDONLY);
    if (fd < 0) {
        throw std::system_error(errno, std::generic_category());
    }
    struct stat st{};
    if (::fstat(fd, &st) != 0) {
        int const err = errno;
        ::close(fd);
        throw std::system_error(err, std::generic_category());
    }
    size_t const file_sz = static_cast<size_t>(st.st_size);
    MONAD_ASSERT_THROW(file_sz >= 17u, "summary header too short");

    void *const mapped =
        ::mmap(nullptr, file_sz, PROT_READ, MAP_PRIVATE, fd, 0);
    int const mmap_err = errno;
    ::close(fd);
    if (mapped == MAP_FAILED) {
        throw std::system_error(mmap_err, std::generic_category());
    }

    auto const *const base = static_cast<uint8_t const *>(mapped);
    mmap_base_ = base;
    mmap_size_ = file_sz;

    size_t off = 0;
    MONAD_ASSERT_THROW(
        std::memcmp(base, SUMMARY_FILE_MAGIC, 8) == 0,
        "invalid static summary magic");
    off += 8;
    uint8_t const m_byte = read_pod_buf<uint8_t>(base, file_sz, off);
    mode_ = (m_byte == 0u)
                ? StaticAnalysisMode::Phase1Base
                : ((m_byte == 2u) ? StaticAnalysisMode::V7
                                  : StaticAnalysisMode::Phase1Routers);
    uint64_t const count = read_pod_buf<uint64_t>(base, file_sz, off);
    size_t const index_end = off + count * sizeof(SummaryIndexEntry);
    MONAD_ASSERT_THROW(index_end <= file_sz, "truncated summary index table");
    mmap_offsets_.reserve(count);

    for (uint64_t i = 0; i < count; ++i) {
        auto const ie = read_pod_buf<SummaryIndexEntry>(base, file_sz, off);
        MONAD_ASSERT_THROW(ie.offset < file_sz, "summary index offset out of range");
        mmap_offsets_.try_emplace(ie.code_hash, static_cast<size_t>(ie.offset));
    }

    size_t const page_sz = static_cast<size_t>(::sysconf(_SC_PAGESIZE));
    size_t const release_len = (index_end / page_sz) * page_sz;
    if (release_len > 0) {
        (void)::madvise(const_cast<uint8_t *>(base), release_len, MADV_DONTNEED);
    }

    start_async_workers(1u);
}

size_t build_static_summary_file(
    std::filesystem::path const &out_path,
    std::filesystem::path const &snapshot_code_path, TrieDb *const triedb,
    unsigned const num_threads, StaticAnalysisMode const mode)
{
    auto const t0 = std::chrono::steady_clock::now();
    ankerl::unordered_dense::map<bytes32_t, std::vector<uint8_t>, Bytes32Hash>
        raw_contracts{};

    if (!snapshot_code_path.empty() &&
        std::filesystem::is_regular_file(snapshot_code_path)) {
        LOG_INFO("Reading snapshot contracts from {}...", snapshot_code_path);
        std::ifstream in{snapshot_code_path, std::ios::binary};
        MONAD_ASSERT_THROW(in.good(), "failed to open snapshot code file");
        constexpr size_t HEADER_LEN = sizeof(bytes32_t) + sizeof(uint64_t);
        uint8_t hdr[HEADER_LEN]{};
        while (in.read(reinterpret_cast<char *>(hdr), HEADER_LEN)) {
            bytes32_t ch{};
            std::memcpy(ch.bytes, hdr, sizeof(bytes32_t));
            uint64_t const clen =
                unaligned_load<uint64_t>(hdr + sizeof(bytes32_t));
            std::vector<uint8_t> code(clen);
            if (clen > 0) {
                MONAD_ASSERT_THROW(
                    static_cast<bool>(
                        in.read(reinterpret_cast<char *>(code.data()),
                                static_cast<std::streamsize>(clen))),
                    "truncated snapshot code entry");
            }
            if (ch != NULL_HASH) {
                raw_contracts.try_emplace(ch, std::move(code));
            }
        }
        LOG_INFO(
            "Loaded {} unique contracts from snapshot", raw_contracts.size());
    }

    if (triedb != nullptr) {
        LOG_INFO(
            "Traversing CODE_NIBBLE subtrie at block {}...",
            triedb->get_block_number());
        std::mutex collect_mtx{};
        triedb->traverse_all_code(
            [&](bytes32_t const &ch, byte_string_view const code) {
                if (ch == NULL_HASH) {
                    return;
                }
                std::lock_guard<std::mutex> const lk{collect_mtx};
                if (!raw_contracts.contains(ch)) {
                    raw_contracts.emplace(
                        ch, std::vector<uint8_t>{code.begin(), code.end()});
                }
            });
        LOG_INFO(
            "Total unique contracts after TrieDb traversal: {}",
            raw_contracts.size());
    }

    std::vector<std::pair<bytes32_t, std::vector<uint8_t>>> items{};
    items.reserve(raw_contracts.size());
    for (auto &[ch, code] : raw_contracts) {
        items.emplace_back(ch, std::move(code));
    }
    raw_contracts.clear();

    size_t const total = items.size();
    std::vector<StaticContractSummary> results(total);
    unsigned const workers = std::max(1u, num_threads);
    std::atomic<size_t> next_idx{0};

    LOG_INFO(
        "Analyzing {} contract bytecodes across {} threads (mode={})...",
        total,
        workers,
        mode == StaticAnalysisMode::Phase1Base
            ? "phase1"
            : (mode == StaticAnalysisMode::V7 ? "v7" : "phase1-routers"));
    std::vector<std::thread> pool{};
    pool.reserve(workers);
    std::atomic<size_t> done_cnt{0};
    for (unsigned t = 0; t < workers; ++t) {
        pool.emplace_back([&]() {
            for (;;) {
                size_t const i =
                    next_idx.fetch_add(1u, std::memory_order_relaxed);
                if (i >= total) {
                    break;
                }
                results[i] = analyze_contract_bytecode(
                    items[i].first, items[i].second, mode);
                std::vector<uint8_t>{}.swap(items[i].second);
                size_t const d =
                    done_cnt.fetch_add(1u, std::memory_order_relaxed) + 1u;
                if (d % 200'000u == 0u || d == total) {
                    LOG_INFO("Analyzed {}/{} contracts...", d, total);
                }
            }
        });
    }
    for (auto &th : pool) {
        th.join();
    }
    std::vector<std::pair<bytes32_t, std::vector<uint8_t>>>{}.swap(items);

    StaticSummaryStore store{mode};
    uint64_t total_selectors = 0;
    uint64_t finite_selectors = 0;
    uint64_t wildcard_selectors = 0;
    uint64_t spec_selectors = 0;
    uint64_t multicall_selectors = 0;
    uint64_t self_contained_contracts = 0;
    for (auto &cs : results) {
        if (cs.is_self_contained) {
            ++self_contained_contracts;
        }
        for (auto const &[_, sidx] : cs.selectors) {
            ++total_selectors;
            auto const &s = cs.summaries[sidx];
            if (s.self_multicall_arg_idx >= 0) {
                ++multicall_selectors;
            }
            else if (s.spec_count > 0u) {
                ++spec_selectors;
            }
            if (!s.is_infinite) {
                ++finite_selectors;
                if (s.reads_all_self_storage || s.writes_all_self_storage) {
                    ++wildcard_selectors;
                }
            }
        }
        store.insert_preloaded(std::move(cs));
    }
    std::vector<StaticContractSummary>{}.swap(results);

    store.save_to_file(out_path);
    auto const ms = std::chrono::duration_cast<std::chrono::milliseconds>(
                        std::chrono::steady_clock::now() - t0)
                        .count();
    LOG_INFO(
        "Wrote {} contract summaries to {} in {} ms (self_contained={}, "
        "selectors={}, template_finite={}, wildcard_selectors={}, "
        "calldata_spec_selectors={}, multicall_selectors={})",
        store.size(),
        out_path,
        ms,
        self_contained_contracts,
        total_selectors,
        finite_selectors,
        wildcard_selectors,
        spec_selectors,
        multicall_selectors);
    return store.size();
}

namespace
{
    void instantiate_subblocks_impl(
        StaticSummaryStore const &store, BlockState const &block_state,
        std::span<SuperblockSubBlockInput const> const subblocks,
        bool const emit_epilogue_nodes,
        std::span<Address const> const all_fee_recipients,
        std::vector<TxFootprint> &out_footprints,
        StaticFootprintStats *const stats,
        std::vector<PrestateGuard> *const out_guards)
    {
        auto const t0 = std::chrono::steady_clock::now();
        size_t total_nodes = 0;
        size_t total_txs = 0;
        for (auto const &sb : subblocks) {
            total_txs += sb.transactions.size();
            total_nodes +=
                sb.transactions.size() + (emit_epilogue_nodes ? 1u : 0u);
        }
        if (out_guards != nullptr) {
            out_guards->clear();
        }

        thread_local BlockDirtyTracker block_dirty{};
        thread_local InstantiatorScratch inst_scratch{};
        block_dirty.clear();

        auto const recycle_vec = [&](std::vector<uint64_t> &v) {
            if (v.capacity() > 0 &&
                inst_scratch.recycled_u64_vecs.size() < 16384) {
                v.clear();
                inst_scratch.recycled_u64_vecs.push_back(std::move(v));
            }
        };
        auto const acquire_vec = [&](std::vector<uint64_t> &v, size_t min_cap) {
            v.clear();
            if (v.capacity() == 0 && !inst_scratch.recycled_u64_vecs.empty()) {
                v = std::move(inst_scratch.recycled_u64_vecs.back());
                inst_scratch.recycled_u64_vecs.pop_back();
                v.clear();
            }
            if (v.capacity() < min_cap) {
                v.reserve(min_cap);
            }
        };
        while (out_footprints.size() > total_nodes) {
            recycle_vec(out_footprints.back().reads);
            recycle_vec(out_footprints.back().writes);
            out_footprints.pop_back();
        }
        if (out_footprints.size() < total_nodes) {
            out_footprints.resize(total_nodes);
        }

        for (auto const &sb : subblocks) {
            if (sb.env.eip_7702_active) {
                for (auto const &tx_auths : sb.authorities) {
                    for (auto const &a : tx_auths) {
                        if (a.has_value()) {
                            block_dirty.created_or_meta_dirty_accts.insert(*a);
                        }
                    }
                }
            }
        }

        uint64_t cnt_pred = 0;
        uint64_t cnt_eoa = 0;
        uint64_t cnt_tmpl = 0;
        uint64_t cnt_rspec = 0;
        uint64_t cnt_wcard = 0;
        uint64_t cnt_pe = 0;
        uint64_t cnt_cmiss = 0;
        uint64_t cnt_ainf = 0;

        size_t node_idx = 0;
        for (auto const &sb : subblocks) {
            BlockHeader const &header = *sb.header;
            BlockStaticEnv const &env = sb.env;
            size_t const n = sb.transactions.size();

            for (size_t i = 0; i < n; ++i, ++node_idx) {
                auto const &tx = sb.transactions[i];
                Address const &sender = sb.senders[i];
                TxFootprint &slot_fp = out_footprints[node_idx];
                slot_fp.touches_fee_recipient = false;
                slot_fp.has_wildcard_storage = false;

                // Monad system tx, top-level contract creation, or EIP-7702
                // auth tx:
                if ((env.is_monad_chain && sender == SYSTEM_SENDER) ||
                    !tx.to.has_value() || !tx.authorization_list.empty()) {
                    slot_fp.infinite = true;
                    slot_fp.reads.clear();
                    slot_fp.writes.clear();
                    block_dirty.has_prior_inf = true;
                    ++cnt_ainf;
                    inf_diag_collector().record(InfDiagKey{
                        .top_to = tx.to.value_or(Address{}),
                        .top_sel = 0u,
                        .fail_addr = tx.to.value_or(Address{}),
                        .fail_sel = 0u,
                        .reason =
                            static_cast<uint8_t>(InfReason::NoToOrAuth)});
                    continue;
                }

                slot_fp.infinite = false;
                acquire_vec(slot_fp.reads, 12);
                acquire_vec(slot_fp.writes, 8);

                inst_scratch.clear_tx();
                Instantiator inst{
                    .store = store,
                    .block_state = block_state,
                    .header = header,
                    .env = env,
                    .block_dirty = block_dirty,
                    .scratch = inst_scratch,
                    .fp = slot_fp,
                    .tx_index = static_cast<uint32_t>(node_idx),
                    .allow_prestate_guards = (out_guards != nullptr)};

                // 1. Sender always mutates nonce + balance -> ACCT_META +
                // ACCT_BAL_EXACT
                if (env.is_fee_recipient(sender)) {
                    inst.fp.touches_fee_recipient = true;
                }
                inst.fp.writes.push_back(hash_account_key(sender));
                inst.fp.writes.push_back(hash_acct_bal_exact_key(sender));
                inst.pending_dirty.debited_accts.push_back(sender);

                // 2. EIP-2930 access_list
                for (auto const &ae : tx.access_list) {
                    if (inst.is_pure_precompile(ae.a) && ae.keys.empty()) {
                        continue;
                    }
                    if (env.eip_3651_active && ae.a == header.beneficiary &&
                        ae.keys.empty()) {
                        continue;
                    }
                    auto const ra = inst.resolve_account(ae.a);
                    inst.emit_meta_read(ae.a, ra);
                }

                // 3. Top-level recipient `*tx.to`
                Address const &to = *tx.to;
                bool is_plain_eoa = false;

                if (to == staking::STAKING_CA && env.is_monad_chain) {
                    inst.mark_inf();
                }
                else if (inst.is_pure_precompile(to)) {
                    is_plain_eoa = true;
                    auto const to_ra = inst.resolve_account(to);
                    if (tx.value == 0) {
                        inst.emit_meta_read(to, to_ra);
                    }
                    else if (to_ra.status == Instantiator::AcctStatus::CacheMiss) {
                        inst.mark_inf(
                            /*cache_miss=*/true, InfReason::CmTopAcct, to, 0u);
                    }
                    else {
                        inst.emit_value_transfer(sender, to, to_ra, tx.value);
                    }
                }
                else {
                    auto const to_ra = inst.resolve_account(to);
                    if (to_ra.status == Instantiator::AcctStatus::CacheMiss) {
                        inst.mark_inf(
                            /*cache_miss=*/true, InfReason::CmTopAcct, to, 0u);
                    }
                    else if (
                        to_ra.status == Instantiator::AcctStatus::
                                            UnknownMaybeCreatedOrDestroyed) {
                        inst.mark_inf(
                            false, InfReason::TopMetaDirty, to, 0u);
                    }
                    else {
                        // Account touch / value transfer on `to`
                        if (tx.value == 0) {
                            if (to_ra.status ==
                                Instantiator::AcctStatus::KnownDead) {
                                if (env.is_fee_recipient(to)) {
                                    inst.fp.touches_fee_recipient = true;
                                }
                                inst.fp.writes.push_back(hash_account_key(to));
                                inst.fp.writes.push_back(
                                    hash_acct_bal_exact_key(to));
                            }
                            else if (
                                !(env.eip_3651_active &&
                                  to == header.beneficiary &&
                                  (!to_ra.acct.has_value() ||
                                   to_ra.acct->code_hash == NULL_HASH))) {
                                // Note: even on beneficiary EOA, pre_call's
                                // transfer_balances(0) touches `to` -> enters
                                // current_ and original_!
                                inst.emit_meta_read(to, to_ra);
                            }
                            else {
                                inst.emit_meta_read(to, to_ra);
                            }
                        }
                        else {
                            inst.emit_value_transfer(
                                sender, to, to_ra, tx.value);
                        }

                        if (to_ra.status ==
                                Instantiator::AcctStatus::KnownDead ||
                            !to_ra.acct.has_value() ||
                            to_ra.acct->code_hash == NULL_HASH) {
                            is_plain_eoa = true;
                        }
                        else if (to_ra.contract == nullptr) {
                            if (store.abstract_pe_enabled() &&
                                to_ra.acct.has_value() &&
                                to_ra.acct->code_hash != NULL_HASH) {
                                FrameCtx root_ctx{};
                                root_ctx.self_addr = to;
                                root_ctx.caller = sender;
                                root_ctx.origin = sender;
                                root_ctx.call_value = tx.value;
                                root_ctx.calldata = SymCallDataView::from_raw(
                                    {tx.data.data(), tx.data.size()});
                                root_ctx.depth = 0u;
                                root_ctx.is_static = false;
                                if (inst.execute_abstract_pe(
                                        to_ra.acct->code_hash, root_ctx)) {
                                    inst.used_abstract_pe = true;
                                }
                                else if (!inst.fp.infinite) {
                                    inst.mark_inf(
                                        /*cache_miss=*/true,
                                        InfReason::CmPeCode,
                                        to,
                                        0u);
                                }
                            }
                            else {
                                inst.mark_inf(
                                    /*cache_miss=*/true,
                                    InfReason::CmStage1Code,
                                    to,
                                    0u);
                            }
                        }
                        else {
                            FrameCtx root_ctx{};
                            root_ctx.self_addr = to;
                            root_ctx.caller = sender;
                            root_ctx.origin = sender;
                            root_ctx.call_value = tx.value;
                            root_ctx.calldata = SymCallDataView::from_raw(
                                {tx.data.data(), tx.data.size()});
                            root_ctx.depth = 0u;
                            root_ctx.is_static = false;
                            inst.execute_contract_frame(
                                *to_ra.contract, root_ctx);
                        }
                    }
                }

                if (slot_fp.infinite) {
                    InfReason under_r = InfReason::None;
                    if (inst.sload_cache_missed && !inst.hit_cache_miss) {
                        under_r = inst.fail_reason;
                        inst.fail_reason = InfReason::CmSloadFail;
                        inst.hit_cache_miss = true;
                    }
                    slot_fp.touches_fee_recipient = false;
                    slot_fp.has_wildcard_storage = false;
                    slot_fp.reads.clear();
                    slot_fp.writes.clear();
                    block_dirty.has_prior_inf = true;
                    if (inst.hit_cache_miss) {
                        ++cnt_cmiss;
                        inf_diag_collector().record(
                            InfDiagKey{
                                .top_to = to,
                                .top_sel = 0u,
                                .fail_addr = inst.fail_addr,
                                .fail_sel = inst.fail_sel,
                                .reason =
                                    static_cast<uint8_t>(inst.fail_reason)},
                            /*is_cache_miss=*/true,
                            under_r);
                    }
                    else {
                        ++cnt_ainf;
                        uint32_t top_sel = 0u;
                        if (tx.data.size() >= 4u) {
                            top_sel =
                                (static_cast<uint32_t>(tx.data[0]) << 24) |
                                (static_cast<uint32_t>(tx.data[1]) << 16) |
                                (static_cast<uint32_t>(tx.data[2]) << 8) |
                                static_cast<uint32_t>(tx.data[3]);
                        }
                        inf_diag_collector().record(InfDiagKey{
                            .top_to = to,
                            .top_sel = top_sel,
                            .fail_addr = inst.fail_addr,
                            .fail_sel = inst.fail_sel,
                            .reason = static_cast<uint8_t>(inst.fail_reason)});
                    }
                }
                else {
                    if (out_guards != nullptr) {
                        for (auto const &g : inst.pending_dirty.guards) {
                            GuardDedupKey const gk{
                                .addr = g.addr, .kind = g.kind, .slot = g.slot};
                            auto const [git, inserted] =
                                block_dirty.guard_index.emplace(
                                    gk,
                                    static_cast<uint32_t>(out_guards->size()));
                            if (inserted) {
                                out_guards->push_back(g);
                                out_guards->back().dependent_txs.push_back(
                                    static_cast<uint32_t>(node_idx));
                            }
                            else {
                                auto &existing = (*out_guards)[git->second];
                                existing.max_tx_idx = std::max(
                                    existing.max_tx_idx, g.max_tx_idx);
                                if (existing.dependent_txs.empty() ||
                                    existing.dependent_txs.back() !=
                                        static_cast<uint32_t>(node_idx)) {
                                    existing.dependent_txs.push_back(
                                        static_cast<uint32_t>(node_idx));
                                }
                            }
                        }
                    }
                    if (slot_fp.touches_fee_recipient) {
                        // Flushing deferred block fees at commit mutates every
                        // fee recipient's balance (and meta if previously dead).
                        auto const emit_fee_flush = [&](Address const &r) {
                            slot_fp.writes.push_back(hash_account_key(r));
                            slot_fp.writes.push_back(
                                hash_acct_bal_exact_key(r));
                            std::optional<Account> fee_acct;
                            if (!inst.lookup_preblock_account(r, fee_acct) ||
                                is_dead(fee_acct)) {
                                inst.pending_dirty.meta_dirty_accts.push_back(
                                    r);
                            }
                        };
                        emit_fee_flush(env.fee_recipient);
                        for (Address const &r : all_fee_recipients) {
                            if (r != env.fee_recipient) {
                                emit_fee_flush(r);
                            }
                        }
                    }
                    for (auto const &ws : inst.pending_dirty.written_slots) {
                        block_dirty.dirty_slots.insert(ws);
                    }
                    for (auto const &wa :
                         inst.pending_dirty.all_storage_written_accts) {
                        block_dirty.all_storage_dirty_accts.insert(wa);
                    }
                    for (auto const &kwa :
                         inst.pending_dirty.all_keccak_written_accts) {
                        block_dirty.all_keccak_dirty_accts.insert(kwa);
                    }
                    for (auto const &ma : inst.pending_dirty.meta_dirty_accts) {
                        block_dirty.created_or_meta_dirty_accts.insert(ma);
                    }
                    for (auto const &da : inst.pending_dirty.debited_accts) {
                        block_dirty.balance_debited_accts.insert(da);
                    }
                    if (inst.used_wildcard_storage) {
                        ++cnt_wcard;
                    }
                    ++cnt_pred;
                    if (is_plain_eoa) {
                        ++cnt_eoa;
                    }
                    else if (inst.used_abstract_pe) {
                        ++cnt_pe;
                    }
                    else if (inst.used_router_spec) {
                        ++cnt_rspec;
                    }
                    else {
                        ++cnt_tmpl;
                    }
                }
            }

            if (emit_epilogue_nodes) {
                TxFootprint &wrap_fp = out_footprints[node_idx++];
                wrap_fp.touches_fee_recipient = false;
                wrap_fp.has_wildcard_storage = false;
                if (sb.epilogue_is_barrier) {
                    wrap_fp.infinite = true;
                    wrap_fp.reads.clear();
                    wrap_fp.writes.clear();
                    block_dirty.has_prior_inf = true;
                }
                else {
                    wrap_fp.infinite = false;
                    acquire_vec(wrap_fp.reads, 0);
                    acquire_vec(wrap_fp.writes, sb.withdrawals.size() * 2u);
                    for (auto const &w : sb.withdrawals) {
                        wrap_fp.writes.push_back(hash_account_key(w.recipient));
                        wrap_fp.writes.push_back(
                            hash_acct_bal_exact_key(w.recipient));
                        if (env.is_fee_recipient(w.recipient)) {
                            wrap_fp.touches_fee_recipient = true;
                        }
                        std::optional<Account> wa;
                        if (!block_state.try_read_account_cached(
                                w.recipient, wa) ||
                            is_dead(wa)) {
                            block_dirty.created_or_meta_dirty_accts.insert(
                                w.recipient);
                        }
                    }
                    if (wrap_fp.touches_fee_recipient) {
                        for (Address const &r : all_fee_recipients) {
                            wrap_fp.writes.push_back(hash_account_key(r));
                            wrap_fp.writes.push_back(
                                hash_acct_bal_exact_key(r));
                            std::optional<Account> fa;
                            if (!block_state.try_read_account_cached(r, fa) ||
                                is_dead(fa)) {
                                block_dirty.created_or_meta_dirty_accts.insert(
                                    r);
                            }
                        }
                    }
                }
            }
        }

        if (stats != nullptr) {
            auto const ns = static_cast<uint64_t>(
                std::chrono::duration_cast<std::chrono::nanoseconds>(
                    std::chrono::steady_clock::now() - t0)
                    .count());
            stats->total_txs.fetch_add(total_txs, std::memory_order_relaxed);
            stats->predicted_txs.fetch_add(cnt_pred, std::memory_order_relaxed);
            stats->eoa_txs.fetch_add(cnt_eoa, std::memory_order_relaxed);
            stats->template_txs.fetch_add(cnt_tmpl, std::memory_order_relaxed);
            stats->router_spec_txs.fetch_add(
                cnt_rspec, std::memory_order_relaxed);
            stats->pe_txs.fetch_add(cnt_pe, std::memory_order_relaxed);
            stats->wildcard_txs.fetch_add(cnt_wcard, std::memory_order_relaxed);
            stats->cache_miss_inf_txs.fetch_add(
                cnt_cmiss, std::memory_order_relaxed);
            stats->analysis_inf_txs.fetch_add(
                cnt_ainf, std::memory_order_relaxed);
            stats->analyze_ns.fetch_add(ns, std::memory_order_relaxed);
        }
    }
} // namespace

void instantiate_block_static_footprints(
    StaticSummaryStore const &store, BlockState const &block_state,
    BlockHeader const &header, BlockStaticEnv const &env,
    std::span<Transaction const> const transactions,
    std::span<Address const> const senders,
    std::span<std::vector<std::optional<Address>> const> const authorities,
    std::vector<TxFootprint> &out_footprints, StaticFootprintStats *const stats,
    std::vector<PrestateGuard> *const out_guards)
{
    SuperblockSubBlockInput const single{
        .header = &header,
        .env = env,
        .transactions = transactions,
        .senders = senders,
        .authorities = authorities,
        .withdrawals = {},
        .epilogue_is_barrier = false};
    std::array<Address, 1> const single_fee{env.fee_recipient};
    instantiate_subblocks_impl(
        store,
        block_state,
        std::span<SuperblockSubBlockInput const>{&single, 1u},
        /*emit_epilogue_nodes=*/false,
        single_fee,
        out_footprints,
        stats,
        out_guards);
}

void instantiate_superblock_static_footprints(
    StaticSummaryStore const &store, BlockState const &block_state,
    std::span<SuperblockSubBlockInput const> const subblocks,
    std::span<Address const> const all_fee_recipients,
    std::vector<TxFootprint> &out_footprints, StaticFootprintStats *const stats,
    std::vector<PrestateGuard> *const out_guards)
{
    instantiate_subblocks_impl(
        store,
        block_state,
        subblocks,
        /*emit_epilogue_nodes=*/true,
        all_fee_recipients,
        out_footprints,
        stats,
        out_guards);
}

uint64_t verify_static_footprints_against_ideal(
    uint64_t const block_number,
    std::span<Transaction const> const transactions,
    std::span<TxFootprint const> const static_fps,
    std::span<TxFootprintView const> const ideal_views,
    std::span<PrestateGuard const> const guards)
{
    MONAD_ASSERT(static_fps.size() == ideal_views.size());
    uint64_t violations = 0;

    static std::atomic<uint64_t> total_logged_violations{0};
    constexpr uint64_t MAX_LOGGED_VIOLATIONS = 64;

    ankerl::unordered_dense::set<uint64_t> s_reads{};
    ankerl::unordered_dense::set<uint64_t> s_writes{};
    ankerl::unordered_dense::set<uint64_t> inf_writes{};

    for (size_t i = 0; i < static_fps.size(); ++i) {
        auto const &sfp = static_fps[i];
        auto const &ifp = ideal_views[i];
        if (sfp.infinite) {
            if (!guards.empty()) {
                if (ifp.infinite) {
                    break;
                }
                inf_writes.clear();
                for (uint64_t const iw : ifp.writes) {
                    inf_writes.insert(canonical_commit_key(iw));
                }
                bool guard_tripped = false;
                for (auto const &g : guards) {
                    if (g.max_tx_idx <= i) {
                        continue;
                    }
                    uint64_t const acct_ck =
                        canonical_commit_key(hash_account_key(g.addr));
                    if (inf_writes.contains(acct_ck)) {
                        guard_tripped = true;
                        break;
                    }
                    if (g.kind == PrestateGuardKind::SlotUnchanged) {
                        uint64_t const slot_ck =
                            canonical_commit_key(hash_slot_key(g.addr, g.slot));
                        if (inf_writes.contains(slot_ck)) {
                            guard_tripped = true;
                            break;
                        }
                    }
                }
                if (guard_tripped) {
                    // Runtime barrier check triggers serial_fallback from i + 1
                    break;
                }
            }
            continue;
        }

        if (ifp.infinite) {
            if (total_logged_violations.fetch_add(1u, std::memory_order_relaxed) <
                MAX_LOGGED_VIOLATIONS) {
                LOG_ERROR(
                    "SOUNDNESS VIOLATION block={} tx={}: ideal is infinite but "
                    "static is finite!",
                    block_number,
                    i);
            }
            ++violations;
            continue;
        }

        if (ifp.touches_fee_recipient && !sfp.touches_fee_recipient) {
            if (total_logged_violations.fetch_add(1u, std::memory_order_relaxed) <
                MAX_LOGGED_VIOLATIONS) {
                LOG_ERROR(
                    "SOUNDNESS VIOLATION block={} tx={} to={}: missed "
                    "touches_fee_recipient!",
                    block_number,
                    i,
                    transactions[i].to.value_or(Address{}));
            }
            ++violations;
            continue;
        }

        s_reads.clear();
        s_writes.clear();
        for (uint64_t const k : sfp.writes) {
            s_writes.insert(canonical_commit_key(k));
        }
        for (uint64_t const k : sfp.reads) {
            s_reads.insert(canonical_commit_key(k));
        }

        bool bad = false;
        for (uint64_t const iw : ifp.writes) {
            if (sfp.has_wildcard_storage &&
                (iw & FP_KEY_TAG_MASK) == FP_KEY_TAG_SLOT) {
                // Exact (addr, slot) coverage for wildcard-storage txs is
                // verified against live State in ParallelCommitSystem::
                // verify_committed_tx_state().
                continue;
            }
            uint64_t const ck = canonical_commit_key(iw);
            if (!s_writes.contains(ck)) {
                if (total_logged_violations.fetch_add(
                        1u, std::memory_order_relaxed) <
                    MAX_LOGGED_VIOLATIONS) {
                    uint32_t const sel =
                        transactions[i].data.size() >= 4
                            ? ((static_cast<uint32_t>(transactions[i].data[0])
                                << 24) |
                               (static_cast<uint32_t>(transactions[i].data[1])
                                << 16) |
                               (static_cast<uint32_t>(transactions[i].data[2])
                                << 8) |
                               static_cast<uint32_t>(transactions[i].data[3]))
                            : 0u;
                    LOG_ERROR(
                        "SOUNDNESS VIOLATION block={} tx={} to={} sel=0x{:08x}: "
                        "missed WRITE key 0x{:016x} (tag={})",
                        block_number,
                        i,
                        transactions[i].to.value_or(Address{}),
                        sel,
                        iw,
                        iw >> 62);
                }
                bad = true;
                break;
            }
        }
        if (!bad) {
            for (uint64_t const ir_k : ifp.reads) {
                if (sfp.has_wildcard_storage &&
                    (ir_k & FP_KEY_TAG_MASK) == FP_KEY_TAG_SLOT) {
                    continue;
                }
                uint64_t const ck = canonical_commit_key(ir_k);
                if (!s_reads.contains(ck) && !s_writes.contains(ck)) {
                    if (total_logged_violations.fetch_add(
                            1u, std::memory_order_relaxed) <
                        MAX_LOGGED_VIOLATIONS) {
                        uint32_t const sel =
                            transactions[i].data.size() >= 4
                                ? ((static_cast<uint32_t>(
                                        transactions[i].data[0])
                                    << 24) |
                                   (static_cast<uint32_t>(
                                        transactions[i].data[1])
                                    << 16) |
                                   (static_cast<uint32_t>(
                                        transactions[i].data[2])
                                    << 8) |
                                   static_cast<uint32_t>(
                                       transactions[i].data[3]))
                                : 0u;
                        LOG_ERROR(
                            "SOUNDNESS VIOLATION block={} tx={} to={} "
                            "sel=0x{:08x}: missed READ key 0x{:016x} (tag={})",
                            block_number,
                            i,
                            transactions[i].to.value_or(Address{}),
                            sel,
                            ir_k,
                            ir_k >> 62);
                    }
                    bad = true;
                    break;
                }
            }
        }
        if (bad) {
            ++violations;
        }
    }

    return violations;
}

std::string StaticFootprintStats::format() const
{
    uint64_t const tot = total_txs.load(std::memory_order_relaxed);
    if (tot == 0) {
        return {};
    }
    uint64_t const pred = predicted_txs.load(std::memory_order_relaxed);
    uint64_t const eoa = eoa_txs.load(std::memory_order_relaxed);
    uint64_t const tmpl = template_txs.load(std::memory_order_relaxed);
    uint64_t const rspec = router_spec_txs.load(std::memory_order_relaxed);
    uint64_t const pe = pe_txs.load(std::memory_order_relaxed);
    uint64_t const wcard = wildcard_txs.load(std::memory_order_relaxed);
    uint64_t const cmiss = cache_miss_inf_txs.load(std::memory_order_relaxed);
    uint64_t const ainf = analysis_inf_txs.load(std::memory_order_relaxed);
    uint64_t const ns = analyze_ns.load(std::memory_order_relaxed);
    uint64_t const vblks = verified_blocks.load(std::memory_order_relaxed);
    uint64_t const viol = soundness_violations.load(std::memory_order_relaxed);

    double const pct = 100.0 * static_cast<double>(pred) /
                       static_cast<double>(std::max<uint64_t>(1u, tot));
    std::string out = std::format(
        ",static_fp=[predicted={}/{} ({:.2f}%),eoa={},tmpl={},rspec={},pe={},"
        "wcard={},cache_miss_inf={},analysis_inf={},inst_time={:.3f}s",
        pred,
        tot,
        pct,
        eoa,
        tmpl,
        rspec,
        pe,
        wcard,
        cmiss,
        ainf,
        static_cast<double>(ns) * 1e-9);
    if (vblks > 0) {
        out += std::format(
            ",verified_blks={},soundness_violations={}", vblks, viol);
    }
    out += "]";
    inf_diag_collector().dump_if_enabled();
    return out;
}

MONAD_NAMESPACE_END
