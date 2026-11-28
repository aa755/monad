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
#include <category/execution/ethereum/db/trie_db.hpp>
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
#include <cstring>
#include <fcntl.h>
#include <format>
#include <fstream>
#include <mutex>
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

struct StaticContractRuntimeCache
{
    std::mutex ir_mtx{};
    std::unique_ptr<vm::compiler::basic_blocks::BasicBlocksIR> ir{};
    std::vector<uint8_t> code_bytes{};
    bool ir_attempted{false};
    std::unique_ptr<std::atomic<uint8_t>[]> stage2_fail_streak{};
    std::unique_ptr<std::atomic<uint8_t>[]> stage2_seen_count{};
    uint32_t num_summaries{0};

    explicit StaticContractRuntimeCache(uint32_t const n_sums)
        : stage2_fail_streak{
              std::make_unique<std::atomic<uint8_t>[]>(n_sums + 1u)}
        , stage2_seen_count{
              std::make_unique<std::atomic<uint8_t>[]>(n_sums + 1u)}
        , num_summaries{n_sums}
    {
        for (uint32_t i = 0; i <= n_sums; ++i) {
            stage2_fail_streak[i].store(0u, std::memory_order_relaxed);
            stage2_seen_count[i].store(0u, std::memory_order_relaxed);
        }
    }
};

namespace
{
    using vm::compiler::Instruction;
    using vm::compiler::OpCode;
    using vm::compiler::basic_blocks::BasicBlocksIR;
    using vm::compiler::basic_blocks::Terminator;

    constexpr char SUMMARY_FILE_MAGIC[8] = {
        'M', 'S', 'U', 'M', '_', 'V', '0', '2'};

    constexpr size_t STAGE1_MEM_BYTES = 512;
    constexpr size_t STAGE2_MEM_BYTES = 256;
    constexpr size_t MAX_SELECTORS_PER_CONTRACT = 96;
    constexpr size_t MAX_STAGE1_STATES = 384;
    constexpr size_t MAX_STAGE1_STEPS = 800;
    constexpr size_t MAX_STAGE1_EXPRS = 4096;
    constexpr size_t MAX_STAGE2_STATES = 192;
    constexpr size_t MAX_STAGE2_STEPS = 256;
    constexpr uint32_t MAX_SUBCALL_DEPTH = 5;
    constexpr uint32_t MAX_SUBCALLS_PER_TX = 20;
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

    struct Stage1State
    {
        std::vector<uint16_t> stack{};
        std::array<SymByte, STAGE1_MEM_BYTES> mem{};
        bool has_forwarded_calldata{false};
        bool saw_sstore{false};
        uint16_t forward_dest_off{0};
        uint16_t forward_src_off{0};
    };

    struct Stage1Builder
    {
        BasicBlocksIR const &ir;
        std::span<uint8_t const> bytecode;
        AnalyzeModeKind mode;
        uint32_t target_selector{0};
        std::vector<uint32_t> const &all_known_selectors;
        std::vector<uint32_t> *out_discovered_selectors{nullptr};

        StaticSelectorSummary sum{};
        uint16_t zero_id{STATIC_EXPR_INVALID};
        uint16_t one_id{STATIC_EXPR_INVALID};
        bool saw_calldata_branch{false};

        Stage1Builder(
            BasicBlocksIR const &ir_, std::span<uint8_t const> const bc,
            AnalyzeModeKind const m, uint32_t const sel,
            std::vector<uint32_t> const &known_sels,
            std::vector<uint32_t> *const disc = nullptr)
            : ir{ir_}
            , bytecode{bc}
            , mode{m}
            , target_selector{sel}
            , all_known_selectors{known_sels}
            , out_discovered_selectors{disc}
        {
            sum.is_infinite = false;
            sum.needs_concrete_eval = false;
            zero_id = make_const(0);
            one_id = make_const(1);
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

        // O(1) lookup via node.pad bit computed incrementally in push_node()!
        [[nodiscard]] bool depends_on_calldata(uint16_t const id) const noexcept
        {
            return id != STATIC_EXPR_INVALID && sum.exprs[id].pad != 0u;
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
            switch (node.op) {
            case StaticExprOp::CallDataLoad:
            case StaticExprOp::CallDataSize:
                cd_dep = 1u;
                break;
            case StaticExprOp::Keccak256:
                for (uint16_t k = 0; k < node.b; ++k) {
                    if (depends_on_calldata(
                            sum.keccak_slices[node.a + k].expr)) {
                        cd_dep = 1u;
                        break;
                    }
                }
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
                break;
            }
            node.pad = cd_dep;

            // Deduplicate small pool entries to keep expression DAG tiny
            size_t const scan_limit = std::min<size_t>(sum.exprs.size(), 256u);
            for (size_t i = 0; i < scan_limit; ++i) {
                auto const &ex = sum.exprs[i];
                if (ex.op == node.op && ex.a == node.a && ex.b == node.b &&
                    ex.c == node.c && ex.imm == node.imm) {
                    return static_cast<uint16_t>(i);
                }
            }
            if (sum.exprs.size() >= MAX_STAGE1_EXPRS) {
                return STATIC_EXPR_INVALID;
            }
            auto const id = static_cast<uint16_t>(sum.exprs.size());
            sum.exprs.push_back(node);
            return id;
        }

        uint16_t make_const(uint256_t const &v)
        {
            return push_node(
                StaticExprNode{.op = StaticExprOp::Const, .imm = v});
        }

        uint16_t make_nullary(StaticExprOp const op)
        {
            if (op == StaticExprOp::CallDataSize &&
                mode == AnalyzeModeKind::EmptyCalldata) {
                return zero_id;
            }
            if (op == StaticExprOp::CodeSize) {
                return make_const(uint256_t{bytecode.size()});
            }
            return push_node(StaticExprNode{.op = op});
        }

        uint16_t make_calldataload(uint16_t const off_expr)
        {
            if (off_expr == STATIC_EXPR_INVALID) {
                return STATIC_EXPR_INVALID;
            }
            if (mode == AnalyzeModeKind::EmptyCalldata) {
                return zero_id;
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
            if (op == StaticExprOp::IsZero) {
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

            // Algebraic identities common in Solidity ABI decoding:
            if (op == StaticExprOp::Add) {
                if (a == zero_id) {
                    return b;
                }
                if (b == zero_id) {
                    return a;
                }
            }
            if (op == StaticExprOp::Sub && b == zero_id) {
                return a;
            }
            if (op == StaticExprOp::Or) {
                if (a == zero_id) {
                    return b;
                }
                if (b == zero_id) {
                    return a;
                }
                if (a == b) {
                    return a;
                }
            }
            if (op == StaticExprOp::And) {
                if (a == zero_id || b == zero_id) {
                    return zero_id;
                }
                if (a == b) {
                    return a;
                }
                // AND(mask, AND(mask, x)) == AND(mask, x)
                if (is_const(a) && sum.exprs[b].op == StaticExprOp::And &&
                    is_const(sum.exprs[b].a) &&
                    (const_val(a) & const_val(sum.exprs[b].a)) ==
                        const_val(sum.exprs[b].a)) {
                    return b;
                }
                if (is_const(b) && sum.exprs[a].op == StaticExprOp::And &&
                    is_const(sum.exprs[a].b) &&
                    (const_val(b) & const_val(sum.exprs[a].b)) ==
                        const_val(sum.exprs[a].b)) {
                    return a;
                }
            }
            if ((op == StaticExprOp::Shl || op == StaticExprOp::Shr) &&
                a == zero_id) {
                return b;
            }
            if (op == StaticExprOp::Eq && a == b) {
                return one_id;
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

        void wipe_mem(Stage1State &st, size_t const from = 0) const noexcept
        {
            for (size_t i = from; i < STAGE1_MEM_BYTES; ++i) {
                st.mem[i] = SymByte{};
            }
            st.has_forwarded_calldata = false;
        }

        uint16_t load_mem_word(Stage1State const &st, uint64_t const off)
        {
            if (off + 32 > STAGE1_MEM_BYTES) {
                return STATIC_EXPR_INVALID;
            }
            // Fast path: aligned 32-byte word
            uint16_t const first = st.mem[off].expr;
            if (first == STATIC_EXPR_INVALID) {
                return STATIC_EXPR_INVALID;
            }
            bool aligned = true;
            bool all_const = true;
            for (uint8_t b = 0; b < 32; ++b) {
                auto const cell = st.mem[off + b];
                if (cell.expr == STATIC_EXPR_INVALID) {
                    return STATIC_EXPR_INVALID;
                }
                if (cell.expr != first || cell.byte_idx != b) {
                    aligned = false;
                }
                if (!is_const(cell.expr)) {
                    all_const = false;
                }
            }
            if (aligned) {
                return first;
            }
            if (all_const) {
                uint8_t buf[32]{};
                for (uint8_t b = 0; b < 32; ++b) {
                    auto const cell = st.mem[off + b];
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
                uint16_t const e = st.mem[off + pos].expr;
                uint8_t const b0 = st.mem[off + pos].byte_idx;
                uint8_t len = 1;
                while (pos + len < 32 &&
                       st.mem[off + pos + len].expr == e &&
                       st.mem[off + pos + len].byte_idx == b0 + len) {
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

        uint16_t make_keccak_from_mem(
            Stage1State const &st, uint64_t const off, uint64_t const len)
        {
            if (len == 0) {
                auto const h = keccak256({});
                return make_const(load_be<uint256_t>(h.bytes));
            }
            if (len > MAX_KECCAK_LEN || off + len > STAGE1_MEM_BYTES) {
                return STATIC_EXPR_INVALID;
            }
            bool all_const = true;
            for (uint64_t i = 0; i < len; ++i) {
                if (st.mem[off + i].expr == STATIC_EXPR_INVALID) {
                    return STATIC_EXPR_INVALID;
                }
                if (!is_const(st.mem[off + i].expr)) {
                    all_const = false;
                }
            }
            if (all_const) {
                std::array<uint8_t, MAX_KECCAK_LEN> buf{};
                for (uint64_t i = 0; i < len; ++i) {
                    auto const cell = st.mem[off + i];
                    auto const wb =
                        store_be_as<bytes32_t>(const_val(cell.expr));
                    buf[i] = wb.bytes[cell.byte_idx];
                }
                auto const h = keccak256({buf.data(), static_cast<size_t>(len)});
                return make_const(load_be<uint256_t>(h.bytes));
            }

            if (sum.keccak_slices.size() + len > 0xFFFFu) {
                return STATIC_EXPR_INVALID;
            }
            auto const start = static_cast<uint16_t>(sum.keccak_slices.size());
            uint16_t count = 0;
            uint64_t pos = 0;
            while (pos < len) {
                uint16_t const e = st.mem[off + pos].expr;
                uint8_t const b0 = st.mem[off + pos].byte_idx;
                uint8_t run = 1;
                while (pos + run < len && b0 + run <= 32 &&
                       st.mem[off + pos + run].expr == e &&
                       st.mem[off + pos + run].byte_idx == b0 + run) {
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
            uint32_t found = 0;
            for (size_t idx = st.stack.size(); idx > 0 && found < 2; --idx) {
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

        bool join_into(Stage1State &dst, Stage1State const &src)
        {
            if (dst.stack.size() != src.stack.size()) {
                return false;
            }
            bool changed = false;
            for (size_t i = 0; i < dst.stack.size(); ++i) {
                if (dst.stack[i] != src.stack[i] &&
                    dst.stack[i] != STATIC_EXPR_INVALID) {
                    dst.stack[i] = STATIC_EXPR_INVALID;
                    changed = true;
                }
            }
            for (size_t i = 0; i < STAGE1_MEM_BYTES; ++i) {
                if (!(dst.mem[i] == src.mem[i]) &&
                    dst.mem[i].expr != STATIC_EXPR_INVALID) {
                    dst.mem[i] = SymByte{};
                    changed = true;
                }
            }
            if (dst.has_forwarded_calldata &&
                (!src.has_forwarded_calldata ||
                 dst.forward_dest_off != src.forward_dest_off ||
                 dst.forward_src_off != src.forward_src_off)) {
                dst.has_forwarded_calldata = false;
                changed = true;
            }
            if (!dst.saw_sstore && src.saw_sstore) {
                dst.saw_sstore = true;
                changed = true;
            }
            return changed;
        }

        void run()
        {
            if (ir.blocks().empty()) {
                return;
            }

            Stage1State init{};
            for (size_t i = 0; i < STAGE1_MEM_BYTES; ++i) {
                init.mem[i] = SymByte{.expr = zero_id, .byte_idx = 31};
            }

            struct StateKey
            {
                uint32_t block_id;
                uint64_t ret_sig;
                bool operator==(StateKey const &) const noexcept = default;
            };
            struct StateKeyHash
            {
                size_t operator()(StateKey const &k) const noexcept
                {
                    return fp_mix64(
                        k.ret_sig ^ (static_cast<uint64_t>(k.block_id) << 32));
                }
            };

            ankerl::unordered_dense::map<StateKey, Stage1State, StateKeyHash>
                states{};
            std::vector<StateKey> worklist{};
            size_t worklist_head = 0;
            ankerl::unordered_dense::set<StateKey, StateKeyHash> in_queue{};

            auto const enqueue = [&](uint32_t const bid,
                                     Stage1State const &st) -> bool {
                if (bid >= ir.blocks().size()) {
                    sum.is_infinite = true;
                    return false;
                }
                StateKey const key{bid, compute_return_pc_sig(st)};
                auto const it = states.find(key);
                if (it == states.end()) {
                    if (states.size() >= MAX_STAGE1_STATES) {
                        sum.is_infinite = true;
                        if (saw_calldata_branch) {
                            sum.needs_concrete_eval = true;
                        }
                        return false;
                    }
                    states.emplace(key, st);
                    worklist.push_back(key);
                    in_queue.insert(key);
                    return true;
                }
                if (dst_mismatch_stack(it->second, st)) {
                    sum.is_infinite = true;
                    if (saw_calldata_branch) {
                        sum.needs_concrete_eval = true;
                    }
                    return false;
                }
                if (join_into(it->second, st) && !in_queue.contains(key)) {
                    worklist.push_back(key);
                    in_queue.insert(key);
                }
                return true;
            };

            (void)enqueue(0u, init);

            size_t steps = 0;
            while (worklist_head < worklist.size()) {
                if (sum.is_infinite && mode != AnalyzeModeKind::DiscoverSelectors) {
                    break;
                }
                if (++steps > MAX_STAGE1_STEPS) {
                    sum.is_infinite = true;
                    if (saw_calldata_branch) {
                        sum.needs_concrete_eval = true;
                    }
                    break;
                }

                StateKey cur_key{};
                if (mode == AnalyzeModeKind::DiscoverSelectors) {
                    cur_key = worklist[worklist_head++];
                }
                else {
                    cur_key = worklist.back();
                    worklist.pop_back();
                }
                in_queue.erase(cur_key);

                Stage1State st = states.at(cur_key);
                auto const &blk = ir.blocks()[cur_key.block_id];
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
                        if (is_const_u64(off_e, off) &&
                            is_const_u64(len_e, len)) {
                            st.stack.push_back(
                                make_keccak_from_mem(st, off, len));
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
                        if (depends_on_calldata(off_e)) {
                            saw_calldata_branch = true;
                        }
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
                    case OpCode::GasPrice:
                    case OpCode::ReturnDataSize:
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
                            if (addr_e == STATIC_EXPR_INVALID) {
                                sum.is_infinite = true;
                                if (saw_calldata_branch) {
                                    sum.needs_concrete_eval = true;
                                }
                            }
                            else {
                                add_acct_effect(
                                    addr_e,
                                    StaticAcctEffectKind::ExactBalanceRead);
                            }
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
                            if (addr_e == STATIC_EXPR_INVALID) {
                                sum.is_infinite = true;
                                if (saw_calldata_branch) {
                                    sum.needs_concrete_eval = true;
                                }
                            }
                            else {
                                add_acct_effect(
                                    addr_e, StaticAcctEffectKind::MetaRead);
                            }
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
                            if (addr_e == STATIC_EXPR_INVALID) {
                                sum.is_infinite = true;
                                if (saw_calldata_branch) {
                                    sum.needs_concrete_eval = true;
                                }
                            }
                            else {
                                add_acct_effect(
                                    addr_e, StaticAcctEffectKind::MetaRead);
                            }
                        }
                        uint64_t dst = 0, len = 0;
                        if (is_const_u64(len_e, len) && len == 0) {
                            // no-op
                        }
                        else if (
                            is_const_u64(dst_e, dst) &&
                            is_const_u64(len_e, len)) {
                            for (uint64_t i = 0;
                                 i < len && dst + i < STAGE1_MEM_BYTES;
                                 ++i) {
                                st.mem[dst + i] = SymByte{};
                            }
                            st.has_forwarded_calldata = false;
                        }
                        else {
                            if (depends_on_calldata(dst_e) ||
                                depends_on_calldata(len_e)) {
                                saw_calldata_branch = true;
                            }
                            wipe_mem(st);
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
                        if (is_const_u64(off_e, off)) {
                            st.stack.push_back(load_mem_word(st, off));
                        }
                        else {
                            st.stack.push_back(STATIC_EXPR_INVALID);
                        }
                        break;
                    }
                    case OpCode::MStore: {
                        auto const off_e = pop1(), val_e = pop1();
                        uint64_t off = 0;
                        if (is_const_u64(off_e, off) && off <= 1'048'576u) {
                            for (uint8_t b = 0; b < 32; ++b) {
                                if (off + b < STAGE1_MEM_BYTES) {
                                    st.mem[off + b] =
                                        (val_e == STATIC_EXPR_INVALID)
                                            ? SymByte{}
                                            : SymByte{
                                                  .expr = val_e, .byte_idx = b};
                                }
                            }
                            if (st.has_forwarded_calldata &&
                                off + 32 > st.forward_dest_off) {
                                st.has_forwarded_calldata = false;
                            }
                        }
                        else {
                            if (depends_on_calldata(off_e)) {
                                saw_calldata_branch = true;
                            }
                            wipe_mem(st);
                        }
                        break;
                    }
                    case OpCode::MStore8: {
                        auto const off_e = pop1(), val_e = pop1();
                        uint64_t off = 0;
                        if (is_const_u64(off_e, off) && off <= 1'048'576u) {
                            if (off < STAGE1_MEM_BYTES) {
                                st.mem[off] =
                                    (val_e == STATIC_EXPR_INVALID)
                                        ? SymByte{}
                                        : SymByte{
                                              .expr = val_e, .byte_idx = 31};
                            }
                            st.has_forwarded_calldata = false;
                        }
                        else {
                            if (depends_on_calldata(off_e)) {
                                saw_calldata_branch = true;
                            }
                            wipe_mem(st);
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
                            src <= 1'048'576u && len <= STAGE1_MEM_BYTES) {
                            std::vector<SymByte> tmp(len);
                            for (uint64_t i = 0; i < len; ++i) {
                                tmp[i] = (src + i < STAGE1_MEM_BYTES)
                                             ? st.mem[src + i]
                                             : SymByte{};
                            }
                            for (uint64_t i = 0;
                                 i < len && dst + i < STAGE1_MEM_BYTES;
                                 ++i) {
                                st.mem[dst + i] = tmp[i];
                            }
                            st.has_forwarded_calldata = false;
                        }
                        else {
                            if (depends_on_calldata(dst_e) ||
                                depends_on_calldata(src_e) ||
                                depends_on_calldata(len_e)) {
                                saw_calldata_branch = true;
                            }
                            wipe_mem(st);
                        }
                        break;
                    }
                    case OpCode::CallDataCopy: {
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
                            len <= STAGE1_MEM_BYTES) {
                            for (uint64_t i = 0;
                                 i < len && dst + i < STAGE1_MEM_BYTES;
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
                            st.has_forwarded_calldata = false;
                        }
                        else if (
                            is_const_u64(dst_e, dst) &&
                            is_const_u64(src_e, src) && dst <= 256u &&
                            src <= 256u &&
                            ((len_e != STATIC_EXPR_INVALID &&
                              sum.exprs[len_e].op ==
                                  StaticExprOp::CallDataSize &&
                              src == 0) ||
                             (len_e != STATIC_EXPR_INVALID &&
                              sum.exprs[len_e].op == StaticExprOp::Sub &&
                              sum.exprs[len_e].a != STATIC_EXPR_INVALID &&
                              sum.exprs[sum.exprs[len_e].a].op ==
                                  StaticExprOp::CallDataSize &&
                              is_const(sum.exprs[len_e].b) &&
                              const_val(sum.exprs[len_e].b) == src))) {
                            // Standard proxy CALLDATACOPY(dst, src,
                            // CALLDATASIZE - src)!
                            wipe_mem(st, static_cast<size_t>(dst));
                            st.has_forwarded_calldata = true;
                            st.forward_dest_off = static_cast<uint16_t>(dst);
                            st.forward_src_off = static_cast<uint16_t>(src);
                        }
                        else {
                            if (depends_on_calldata(dst_e) ||
                                depends_on_calldata(src_e) ||
                                depends_on_calldata(len_e)) {
                                saw_calldata_branch = true;
                            }
                            wipe_mem(st);
                        }
                        break;
                    }
                    case OpCode::CodeCopy: {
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
                            len <= STAGE1_MEM_BYTES) {
                            for (uint64_t i = 0;
                                 i < len && dst + i < STAGE1_MEM_BYTES;
                                 ++i) {
                                uint8_t const byte_v =
                                    (src + i < bytecode.size())
                                        ? bytecode[src + i]
                                        : uint8_t{0};
                                st.mem[dst + i] = SymByte{
                                    .expr = make_const(byte_v), .byte_idx = 31};
                            }
                            st.has_forwarded_calldata = false;
                        }
                        else {
                            if (depends_on_calldata(dst_e) ||
                                depends_on_calldata(src_e) ||
                                depends_on_calldata(len_e)) {
                                saw_calldata_branch = true;
                            }
                            wipe_mem(st);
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
                                 i < len && dst + i < STAGE1_MEM_BYTES;
                                 ++i) {
                                st.mem[dst + i] = SymByte{};
                            }
                            st.has_forwarded_calldata = false;
                        }
                        else {
                            if (depends_on_calldata(dst_e) ||
                                depends_on_calldata(len_e)) {
                                saw_calldata_branch = true;
                            }
                            wipe_mem(st);
                        }
                        break;
                    }
                    case OpCode::SLoad: {
                        auto const slot_e = pop1();
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            if (slot_e == STATIC_EXPR_INVALID) {
                                sum.is_infinite = true;
                                if (saw_calldata_branch) {
                                    sum.needs_concrete_eval = true;
                                }
                                st.stack.push_back(STATIC_EXPR_INVALID);
                            }
                            else {
                                add_slot_effect(slot_e, /*is_write=*/false);
                                if (!st.saw_sstore) {
                                    st.stack.push_back(push_node(StaticExprNode{
                                        .op = StaticExprOp::SLoad,
                                        .a = slot_e}));
                                }
                                else {
                                    saw_calldata_branch = true;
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
                        st.saw_sstore = true;
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            if (slot_e == STATIC_EXPR_INVALID) {
                                sum.is_infinite = true;
                                if (saw_calldata_branch) {
                                    sum.needs_concrete_eval = true;
                                }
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
                        st.saw_sstore = true;
                        st.stack.push_back(STATIC_EXPR_INVALID);
                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            sum.is_infinite = true;
                        }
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
                            st.saw_sstore = true;
                        }

                        if (mode != AnalyzeModeKind::DiscoverSelectors) {
                            if (addr_e == STATIC_EXPR_INVALID) {
                                sum.is_infinite = true;
                                if (saw_calldata_branch) {
                                    sum.needs_concrete_eval = true;
                                }
                            }
                            else {
                                StaticSubCallEffect sc{};
                                sc.kind =
                                    (ins.opcode() == OpCode::Call)
                                        ? StaticSubCallKind::Call
                                        : (ins.opcode() == OpCode::StaticCall
                                               ? StaticSubCallKind::StaticCall
                                               : StaticSubCallKind::DelegateCall);
                                sc.target_expr = addr_e;
                                sc.value_expr = val_e;

                                uint64_t in_off = 0, in_len = 0;
                                if (st.has_forwarded_calldata &&
                                    is_const_u64(in_off_e, in_off) &&
                                    in_off == st.forward_dest_off &&
                                    in_len_e != STATIC_EXPR_INVALID &&
                                    ((sum.exprs[in_len_e].op ==
                                          StaticExprOp::CallDataSize &&
                                      st.forward_src_off == 0) ||
                                     (sum.exprs[in_len_e].op ==
                                          StaticExprOp::Sub &&
                                      sum.exprs[in_len_e].a !=
                                          STATIC_EXPR_INVALID &&
                                      sum.exprs[sum.exprs[in_len_e].a].op ==
                                          StaticExprOp::CallDataSize &&
                                      is_const(sum.exprs[in_len_e].b) &&
                                      const_val(sum.exprs[in_len_e].b) ==
                                          st.forward_src_off))) {
                                    sc.forwards_parent_calldata = true;
                                    sc.forward_src_offset = st.forward_src_off;
                                }
                                else if (
                                    is_const_u64(in_off_e, in_off) &&
                                    is_const_u64(in_len_e, in_len)) {
                                    sc.has_known_input_size = true;
                                    sc.known_input_size =
                                        static_cast<uint32_t>(in_len);
                                    if (in_len >= 4 &&
                                        in_off + 4 <= STAGE1_MEM_BYTES) {
                                        bool sel_const = true;
                                        uint8_t sbuf[4]{};
                                        for (uint8_t b = 0; b < 4; ++b) {
                                            auto const c = st.mem[in_off + b];
                                            if (!is_const(c.expr)) {
                                                sel_const = false;
                                                break;
                                            }
                                            auto const wb =
                                                store_be_as<bytes32_t>(
                                                    const_val(c.expr));
                                            sbuf[b] = wb.bytes[c.byte_idx];
                                        }
                                        if (sel_const) {
                                            sc.has_known_selector = true;
                                            sc.sub_selector =
                                                (static_cast<uint32_t>(sbuf[0])
                                                 << 24) |
                                                (static_cast<uint32_t>(sbuf[1])
                                                 << 16) |
                                                (static_cast<uint32_t>(sbuf[2])
                                                 << 8) |
                                                static_cast<uint32_t>(sbuf[3]);
                                        }
                                    }
                                    if (in_len > 4 &&
                                        in_off + 4 <= STAGE1_MEM_BYTES) {
                                        uint64_t const n_words = std::min<
                                            uint64_t>((in_len - 4 + 31) / 32, 8);
                                        sc.arg_words_start = static_cast<
                                            uint16_t>(
                                            sum.subcall_arg_words.size());
                                        sc.arg_words_count =
                                            static_cast<uint16_t>(n_words);
                                        for (uint64_t w = 0; w < n_words; ++w) {
                                            uint64_t const w_off =
                                                in_off + 4 + w * 32;
                                            if (w_off + 32 <=
                                                STAGE1_MEM_BYTES) {
                                                sum.subcall_arg_words.push_back(
                                                    load_mem_word(st, w_off));
                                            }
                                            else {
                                                sum.subcall_arg_words.push_back(
                                                    STATIC_EXPR_INVALID);
                                            }
                                        }
                                    }
                                }

                                sum.subcalls.push_back(sc);
                            }
                        }

                        // Soundly invalidate return buffer in caller memory!
                        uint64_t ro = 0, rl = 0;
                        if (is_const_u64(ret_len_e, rl) && rl == 0) {
                            // 0 bytes written
                        }
                        else if (
                            is_const_u64(ret_off_e, ro) &&
                            is_const_u64(ret_len_e, rl) && ro <= 1'048'576u) {
                            for (uint64_t i = 0;
                                 i < rl && ro + i < STAGE1_MEM_BYTES;
                                 ++i) {
                                st.mem[ro + i] = SymByte{};
                            }
                            if (st.has_forwarded_calldata &&
                                ro + rl > st.forward_dest_off) {
                                st.has_forwarded_calldata = false;
                            }
                        }
                        else if (
                            is_const_u64(ret_off_e, ro) &&
                            ro < STAGE1_MEM_BYTES) {
                            wipe_mem(st, static_cast<size_t>(ro));
                        }
                        else {
                            wipe_mem(st);
                        }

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
                    if (mode != AnalyzeModeKind::DiscoverSelectors) {
                        sum.is_infinite = true;
                    }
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
                        sum.is_infinite = true;
                        if (saw_calldata_branch || depends_on_calldata(dst_e)) {
                            sum.needs_concrete_eval = true;
                        }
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

                    bool const take_true =
                        !is_const(cond_e) || const_val(cond_e) != 0;
                    bool const take_false =
                        !is_const(cond_e) || const_val(cond_e) == 0;

                    if (take_true && take_false && depends_on_calldata(cond_e)) {
                        saw_calldata_branch = true;
                    }

                    if (take_false) {
                        (void)enqueue(
                            static_cast<uint32_t>(blk.fallthrough_dest), st);
                    }
                    if (take_true) {
                        uint64_t pc = 0;
                        if (!is_const_u64(dst_e, pc)) {
                            sum.is_infinite = true;
                            if (saw_calldata_branch ||
                                depends_on_calldata(dst_e)) {
                                sum.needs_concrete_eval = true;
                            }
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
        bool has_prior_inf{false};
        ankerl::unordered_dense::set<DirtySlotKey, DirtySlotKeyHash>
            dirty_slots{};
        ankerl::unordered_dense::set<Address, AddressHash>
            created_or_meta_dirty_accts{};
        ankerl::unordered_dense::set<Address, AddressHash>
            balance_debited_accts{};
        ankerl::unordered_dense::map<GuardDedupKey, uint32_t, GuardDedupKeyHash>
            guard_index{};

        void clear()
        {
            has_prior_inf = false;
            dirty_slots.clear();
            created_or_meta_dirty_accts.clear();
            balance_debited_accts.clear();
            guard_index.clear();
        }

        [[nodiscard]] bool
        is_slot_dirty(Address const &addr, bytes32_t const &slot) const noexcept
        {
            if (created_or_meta_dirty_accts.contains(addr)) {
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
        std::vector<Address> meta_dirty_accts{};
        std::vector<Address> debited_accts{};
        std::vector<PrestateGuard> guards{};
    };

    // Symbolic calldata passed to subcalls when some words are Known and others
    // are Unknown (e.g. Pair.swap(Unknown, Unknown, Known(recipient), "")).
    struct SymCallDataView
    {
        bool exact_bytes{true};
        std::span<uint8_t const> raw{};
        bool has_known_size{true};
        uint32_t size{0};
        bool has_known_selector{false};
        uint32_t selector{0};
        // Optional known 32-byte words at offset 4 + 32*w
        std::array<std::optional<uint256_t>, 8> arg_words{};
        uint8_t num_arg_words{0};

        static SymCallDataView from_raw(std::span<uint8_t const> const bytes)
        {
            SymCallDataView v{};
            v.exact_bytes = true;
            v.raw = bytes;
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

        [[nodiscard]] std::optional<uint256_t>
        load_word(uint64_t const off) const noexcept
        {
            if (exact_bytes) {
                return load_calldata_word(raw, off);
            }
            if (has_known_size && off >= size) {
                return uint256_t{0};
            }
            if (off == 0 && has_known_selector && has_known_size && size == 4) {
                return uint256_t{selector} << 224;
            }
            if (off >= 4 && ((off - 4) & 31ULL) == 0) {
                uint64_t const idx = (off - 4) >> 5;
                if (idx < num_arg_words) {
                    return arg_words[idx];
                }
                if (has_known_size && off >= size) {
                    return uint256_t{0};
                }
            }
            return std::nullopt;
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

    struct Instantiator
    {
        StaticSummaryStore const &store;
        BlockState const &block_state;
        BlockHeader const &header;
        BlockStaticEnv const &env;
        BlockDirtyTracker const &block_dirty;
        uint32_t tx_index{0};
        bool allow_prestate_guards{false};

        TxFootprint fp{};
        TxPendingDirty pending_dirty{};
        uint32_t subcall_count{0};
        bool hit_cache_miss{false};
        bool sload_cache_missed{false};
        bool sload_dirty_or_missed{false};
        bool used_concrete_eval{false};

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

        void mark_inf(bool const cache_miss = false) noexcept
        {
            fp.infinite = true;
            if (cache_miss) {
                hit_cache_miss = true;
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

        ResolvedAccount resolve_account(Address const &addr)
        {
            ResolvedAccount r{};
            if (!block_state.try_read_account_cached(addr, r.acct)) {
                r.status = AcctStatus::CacheMiss;
                return r;
            }

            if (r.acct.has_value() && r.acct->code_hash != NULL_HASH) {
                r.contract = store.find(r.acct->code_hash);
                if (r.contract == nullptr) {
                    if (auto icode =
                            block_state.try_find_intercode_cached(
                                r.acct->code_hash);
                        icode != nullptr) {
                        r.contract = store.find_or_analyze(
                            r.acct->code_hash,
                            {icode->code(), *icode->code_size()});
                    }
                }
            }

            if (is_dead(r.acct)) {
                if (block_dirty.created_or_meta_dirty_accts.contains(addr) ||
                    is_pending_meta_dirty(addr) ||
                    (addr == env.fee_recipient && tx_index > 0)) {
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
            if (addr == env.fee_recipient) {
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
            if (addr == env.fee_recipient) {
                fp.touches_fee_recipient = true;
            }
            fp.reads.push_back(hash_account_key(addr));
            fp.reads.push_back(hash_acct_bal_exact_key(addr));
        }

        void emit_slot_access(
            Address const &addr, bytes32_t const &slot, bool const is_write)
        {
            if (addr == env.fee_recipient) {
                fp.touches_fee_recipient = true;
            }
            uint64_t const sk = hash_slot_key(addr, slot);
            if (is_write) {
                fp.writes.push_back(sk);
                pending_dirty.written_slots.push_back(DirtySlotKey{addr, slot});
            }
            else {
                fp.reads.push_back(sk);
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
            // Also check if THIS tx already wrote (addr, slot) in an earlier
            // subcall!
            for (auto const &ws : pending_dirty.written_slots) {
                if (ws.addr == addr && ws.slot == slot) {
                    sload_dirty_or_missed = true;
                    return std::nullopt;
                }
            }
            std::optional<Account> acct;
            if (!block_state.try_read_account_cached(addr, acct)) {
                sload_cache_missed = true;
                sload_dirty_or_missed = true;
                return std::nullopt;
            }
            if (!acct.has_value() || is_dead(acct)) {
                if (addr == env.fee_recipient && tx_index > 0) {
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
            if (!block_state.try_read_storage_cached(
                    addr, acct->incarnation, slot, val)) {
                sload_cache_missed = true;
                sload_dirty_or_missed = true;
                return std::nullopt;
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
            uint16_t const eid,
            std::vector<std::optional<uint256_t>> &memo,
            std::vector<uint8_t> &memo_vis)
        {
            if (eid == STATIC_EXPR_INVALID || eid >= sum.exprs.size()) {
                return std::nullopt;
            }
            if (memo_vis[eid] == 2u) {
                return memo[eid];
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
                    emit_slot_access(fctx.self_addr, sk, /*is_write=*/false);
                    res = try_read_clean_sload(fctx.self_addr, sk);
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
            case StaticExprOp::MulMod:
            case StaticExprOp::Select: {
                auto const va =
                    eval_summary_expr(sum, fctx, n.a, memo, memo_vis);
                auto const vb =
                    eval_summary_expr(sum, fctx, n.b, memo, memo_vis);
                auto const vc =
                    eval_summary_expr(sum, fctx, n.c, memo, memo_vis);
                if (va && vb && vc) {
                    if (n.op == StaticExprOp::AddMod) {
                        res = *vc == 0 ? uint256_t{0} : addmod(*va, *vb, *vc);
                    }
                    else if (n.op == StaticExprOp::MulMod) {
                        res = *vc == 0 ? uint256_t{0} : mulmod(*va, *vb, *vc);
                    }
                    else {
                        res = (*va != 0) ? *vb : *vc;
                    }
                }
                break;
            }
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

            memo[eid] = res;
            memo_vis[eid] = 2u;
            return res;
        }

        // Stage 2: Concrete-Calldata + DbCache Kildall Evaluator for selectors
        // with calldata-dependent loops/branches (e.g. UniswapV2Router).
        void execute_concrete_eval(
            StaticContractSummary const &contract, uint32_t const sel_idx,
            FrameCtx const &fctx)
        {
            auto *const rcache = contract.runtime_cache.get();
            uint32_t const sel_slot =
                (rcache != nullptr && sel_idx < rcache->num_summaries)
                    ? sel_idx
                    : (rcache != nullptr ? rcache->num_summaries : 0u);
            if (rcache != nullptr &&
                rcache->stage2_fail_streak[sel_slot].load(
                    std::memory_order_relaxed) >= 2u) {
                mark_inf();
                return;
            }

            BasicBlocksIR const *ir_ptr = nullptr;
            std::span<uint8_t const> code_view{};
            bool code_cache_miss = false;
            if (rcache != nullptr) {
                std::lock_guard<std::mutex> const lk{rcache->ir_mtx};
                if (!rcache->ir_attempted) {
                    if (!contract.bytecode.empty()) {
                        rcache->code_bytes = contract.bytecode;
                        rcache->ir_attempted = true;
                    }
                    else if (contract.code_size > 0 &&
                             contract.code_size <= 24'576u) {
                        auto icode = block_state.try_find_intercode_cached(
                            contract.code_hash);
                        if (icode != nullptr) {
                            if (*icode->code_size() > 0 &&
                                *icode->code_size() <= 24'576u) {
                                rcache->code_bytes.assign(
                                    icode->code(),
                                    icode->code() + *icode->code_size());
                            }
                            rcache->ir_attempted = true;
                        }
                        else {
                            code_cache_miss = true;
                        }
                    }
                    else {
                        rcache->ir_attempted = true;
                    }
                    if (!rcache->code_bytes.empty()) {
                        rcache->ir = std::make_unique<BasicBlocksIR>(
                            BasicBlocksIR::unsafe_from<
                                EvmTraits<MONAD_ETH_PRAGUE>>(
                                rcache->code_bytes));
                    }
                }
                if (rcache->ir != nullptr) {
                    ir_ptr = rcache->ir.get();
                    code_view = rcache->code_bytes;
                }
            }
            if (ir_ptr == nullptr) {
                mark_inf(/*cache_miss=*/code_cache_miss);
                return;
            }

            used_concrete_eval = true;
            BasicBlocksIR const &ir = *ir_ptr;
            if (ir.blocks().empty()) {
                return;
            }

            static constexpr size_t STAGE2_MEM_CHUNKS =
                (STAGE2_MEM_BYTES + 31u) / 32u;

            struct CByte
            {
                uint8_t val{0};
                bool known{false};
            };
            using OptU256 = std::optional<uint256_t>;
            struct CVal
            {
                OptU256 v{};
                uint32_t gbits{0};
                bool missed_sload{false};

                constexpr CVal() noexcept = default;
                constexpr CVal(std::nullopt_t) noexcept
                    : v{std::nullopt}, gbits{0}, missed_sload{false}
                {
                }
                constexpr CVal(uint256_t const &x, uint32_t const g = 0) noexcept
                    : v{x}, gbits{g}, missed_sload{false}
                {
                }
                constexpr CVal(
                    OptU256 const &x, uint32_t const g = 0,
                    bool const ms = false) noexcept
                    : v{x}
                    , gbits{x.has_value() ? g : 0u}
                    , missed_sload{!x.has_value() && ms}
                {
                }
                [[nodiscard]] constexpr explicit operator bool() const noexcept
                {
                    return v.has_value();
                }
                [[nodiscard]] constexpr bool has_value() const noexcept
                {
                    return v.has_value();
                }
                [[nodiscard]] constexpr uint256_t const &operator*() const noexcept
                {
                    return *v;
                }
            };

            auto const unknown_cval = [](bool const ms) noexcept {
                CVal r{};
                r.missed_sload = ms;
                return r;
            };

            bool failed_on_missed_sload = false;
            std::vector<PrestateGuard> s2_guards{};
            uint32_t required_s2_gbits = 0u;
            auto const require_gbits = [&](uint32_t const g) noexcept {
                required_s2_gbits |= g;
            };
            auto const register_s2_guard = [&](PrestateGuard const &g) -> uint32_t {
                for (size_t idx = 0; idx < s2_guards.size(); ++idx) {
                    if (s2_guards[idx].addr == g.addr &&
                        s2_guards[idx].kind == g.kind &&
                        s2_guards[idx].slot == g.slot) {
                        return 1u << static_cast<uint32_t>(idx);
                    }
                }
                if (s2_guards.size() < 32u) {
                    uint32_t const bit = 1u << static_cast<uint32_t>(s2_guards.size());
                    s2_guards.push_back(g);
                    return bit;
                }
                emit_guard(g);
                return 0u;
            };

            auto const is_pure_terminal_block = [&](uint32_t start_bid) noexcept {
                uint32_t bid = start_bid;
                for (uint32_t hop = 0; hop < 3u; ++hop) {
                    if (bid >= ir.blocks().size()) {
                        return false;
                    }
                    auto const &b = ir.blocks()[bid];
                    for (Instruction const &bi : b.instrs) {
                        switch (bi.opcode()) {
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
                        case OpCode::DelegateCall:
                        case OpCode::StaticCall:
                            return false;
                        default:
                            break;
                        }
                    }
                    if (b.terminator == Terminator::Revert ||
                        b.terminator == Terminator::InvalidInstruction ||
                        b.terminator == Terminator::Stop ||
                        b.terminator == Terminator::Return) {
                        return true;
                    }
                    if (b.terminator == Terminator::FallThrough) {
                        bid = static_cast<uint32_t>(b.fallthrough_dest);
                        continue;
                    }
                    if (b.terminator == Terminator::Jump &&
                        !b.instrs.empty() &&
                        b.instrs.back().opcode() == OpCode::Push) {
                        uint256_t const jd = b.instrs.back().immediate_value();
                        if (jd <= code_view.size()) {
                            auto const jit = ir.jump_dests().find(
                                static_cast<vm::compiler::byte_offset>(
                                    static_cast<uint64_t>(jd)));
                            if (jit != ir.jump_dests().end()) {
                                bid = static_cast<uint32_t>(jit->second);
                                continue;
                            }
                        }
                    }
                    return false;
                }
                return false;
            };

            struct CState
            {
                std::vector<CVal> stack{};
                std::array<CByte, STAGE2_MEM_BYTES> mem{};
                std::array<uint32_t, STAGE2_MEM_CHUNKS> chunk_gbits{};
                std::array<uint8_t, STAGE2_MEM_CHUNKS> chunk_missed{};
                uint64_t written_mask{0};
            };

            std::vector<DirtySlotKey> s2_dirty_items{};
            auto const record_s2_mutations = [&](CState &st,
                                                 size_t const prev_ws,
                                                 size_t const prev_ma) {
                auto const add_item = [&](DirtySlotKey const &dk) {
                    for (size_t idx = 0; idx < s2_dirty_items.size(); ++idx) {
                        if (s2_dirty_items[idx] == dk) {
                            st.written_mask |=
                                (1ULL << static_cast<uint32_t>(idx));
                            return;
                        }
                    }
                    size_t const idx = s2_dirty_items.size();
                    if (idx >= 64u) {
                        mark_inf();
                        return;
                    }
                    s2_dirty_items.push_back(dk);
                    st.written_mask |= (1ULL << static_cast<uint32_t>(idx));
                };
                for (size_t k = prev_ws;
                     k < pending_dirty.written_slots.size() && !fp.infinite;
                     ++k) {
                    add_item(pending_dirty.written_slots[k]);
                }
                for (size_t k = prev_ma;
                     k < pending_dirty.meta_dirty_accts.size() && !fp.infinite;
                     ++k) {
                    add_item(DirtySlotKey{
                        .addr = pending_dirty.meta_dirty_accts[k],
                        .slot = bytes32_t{0xff}});
                }
            };

            struct CKey
            {
                uint32_t block_id;
                uint64_t ret_sig;
                bool operator==(CKey const &) const noexcept = default;
            };
            struct CKeyHash
            {
                size_t operator()(CKey const &k) const noexcept
                {
                    return fp_mix64(
                        k.ret_sig ^ (static_cast<uint64_t>(k.block_id) << 32));
                }
            };

            struct Stage2Scratch
            {
                ankerl::unordered_dense::map<CKey, CState, CKeyHash> states{};
                std::vector<CKey> worklist{};
                ankerl::unordered_dense::set<CKey, CKeyHash> in_queue{};
            };
            thread_local std::array<Stage2Scratch, MAX_SUBCALL_DEPTH + 2u>
                tl_s2_scratch{};
            Stage2Scratch &s2 =
                tl_s2_scratch[std::min<size_t>(fctx.depth, MAX_SUBCALL_DEPTH + 1u)];
            auto &states = s2.states;
            auto &worklist = s2.worklist;
            auto &in_queue = s2.in_queue;
            states.clear();
            worklist.clear();
            in_queue.clear();

            auto const ret_sig_of = [&](CState const &st) noexcept -> uint64_t {
                uint64_t h = 0x9e3779b97f4a7c15ULL ^ st.stack.size();
                uint32_t found = 0;
                for (size_t idx = st.stack.size(); idx > 0 && found < 2; --idx) {
                    auto const &el = st.stack[idx - 1];
                    if (el.has_value() && *el <= code_view.size() &&
                        ir.jump_dests().contains(
                            static_cast<vm::compiler::byte_offset>(
                                static_cast<uint64_t>(*el)))) {
                        h = fp_mix64(
                            h ^ ((idx << 32) | static_cast<uint64_t>(*el)));
                        ++found;
                    }
                }
                return h;
            };

            CState init{};
            for (size_t i = 0; i < STAGE2_MEM_BYTES; ++i) {
                init.mem[i] = CByte{.val = 0, .known = true};
            }

            auto const enqueue = [&](uint32_t const bid, CState const &st) {
                if (bid >= ir.blocks().size()) {
                    mark_inf();
                    return;
                }
                CKey const key{bid, ret_sig_of(st)};
                auto const it = states.find(key);
                if (it == states.end()) {
                    if (states.size() >= MAX_STAGE2_STATES) {
                        mark_inf();
                        return;
                    }
                    states.emplace(key, st);
                    worklist.push_back(key);
                    in_queue.insert(key);
                    return;
                }
                auto &dst = it->second;
                if (dst.stack.size() != st.stack.size()) {
                    mark_inf();
                    return;
                }
                bool changed = false;
                for (size_t i = 0; i < dst.stack.size(); ++i) {
                    if (dst.stack[i].has_value() &&
                        (!st.stack[i].has_value() ||
                         *dst.stack[i] != *st.stack[i])) {
                        dst.stack[i] =
                            unknown_cval(dst.stack[i].missed_sload || st.stack[i].missed_sload);
                        changed = true;
                    }
                    else if (
                        dst.stack[i].has_value() &&
                        (st.stack[i].gbits & ~dst.stack[i].gbits) != 0u) {
                        dst.stack[i].gbits |= st.stack[i].gbits;
                        changed = true;
                    }
                    else if (
                        !dst.stack[i].has_value() && !dst.stack[i].missed_sload &&
                        st.stack[i].missed_sload) {
                        dst.stack[i].missed_sload = true;
                        changed = true;
                    }
                }
                for (size_t i = 0; i < STAGE2_MEM_BYTES; ++i) {
                    if (dst.mem[i].known &&
                        (!st.mem[i].known || dst.mem[i].val != st.mem[i].val)) {
                        dst.mem[i] = CByte{.val = 0, .known = false};
                        changed = true;
                    }
                }
                for (size_t c = 0; c < STAGE2_MEM_CHUNKS; ++c) {
                    if ((st.chunk_gbits[c] & ~dst.chunk_gbits[c]) != 0u) {
                        dst.chunk_gbits[c] |= st.chunk_gbits[c];
                        changed = true;
                    }
                    if (!dst.chunk_missed[c] && st.chunk_missed[c]) {
                        dst.chunk_missed[c] = 1u;
                        changed = true;
                    }
                }
                if ((st.written_mask & ~dst.written_mask) != 0ULL) {
                    dst.written_mask |= st.written_mask;
                    changed = true;
                }
                if (changed && !in_queue.contains(key)) {
                    worklist.push_back(key);
                    in_queue.insert(key);
                }
            };

            enqueue(0u, init);

            auto const range_gbits = [&](CState const &st,
                                         size_t const off,
                                         size_t const len) noexcept -> uint32_t {
                if (len == 0 || off >= STAGE2_MEM_BYTES) {
                    return 0u;
                }
                size_t const end = std::min(off + len, STAGE2_MEM_BYTES);
                uint32_t gb = 0u;
                for (size_t c = off >> 5; c <= ((end - 1u) >> 5); ++c) {
                    gb |= st.chunk_gbits[c];
                }
                return gb;
            };

            auto const range_missed = [&](CState const &st,
                                          size_t const off,
                                          size_t const len) noexcept -> bool {
                if (len == 0 || off >= STAGE2_MEM_BYTES) {
                    return false;
                }
                size_t const end = std::min(off + len, STAGE2_MEM_BYTES);
                for (size_t c = off >> 5; c <= ((end - 1u) >> 5); ++c) {
                    if (st.chunk_missed[c] != 0u) {
                        return true;
                    }
                }
                return false;
            };

            auto const taint_range = [&](CState &st,
                                         size_t const off,
                                         size_t const len,
                                         uint32_t const gb,
                                         bool const ms) noexcept {
                if (len == 0 || off >= STAGE2_MEM_BYTES) {
                    return;
                }
                size_t const end = std::min(off + len, STAGE2_MEM_BYTES);
                for (size_t c = off >> 5; c <= ((end - 1u) >> 5); ++c) {
                    st.chunk_gbits[c] |= gb;
                    if (ms) {
                        st.chunk_missed[c] = 1u;
                    }
                }
            };

            auto const load_cword = [&](CState const &st,
                                        uint64_t const off) -> CVal {
                if (off + 32 > STAGE2_MEM_BYTES) {
                    return CVal{};
                }
                auto const o = static_cast<size_t>(off);
                uint8_t buf[32]{};
                for (size_t i = 0; i < 32; ++i) {
                    if (!st.mem[o + i].known) {
                        return unknown_cval(range_missed(st, o, 32));
                    }
                    buf[i] = st.mem[o + i].val;
                }
                return CVal{load_be<uint256_t>(buf), range_gbits(st, o, 32)};
            };

            auto const wipe_cmem = [&](CState &st, size_t const from = 0) {
                for (size_t i = from; i < STAGE2_MEM_BYTES; ++i) {
                    st.mem[i] = CByte{.val = 0, .known = false};
                }
            };

            size_t steps = 0;
            while (!worklist.empty() && !fp.infinite) {
                if (++steps > MAX_STAGE2_STEPS) {
                    mark_inf();
                    break;
                }
                CKey const ck = worklist.back();
                worklist.pop_back();
                in_queue.erase(ck);

                CState st = states.at(ck);
                auto const &blk = ir.blocks()[ck.block_id];
                bool aborted = false;

                auto const pop1 = [&]() -> CVal {
                    if (st.stack.empty()) {
                        aborted = true;
                        return CVal{};
                    }
                    CVal v = st.stack.back();
                    st.stack.pop_back();
                    return v;
                };

                auto const bin_op = [&](StaticExprOp const op) {
                    auto const a = pop1(), b = pop1();
                    if (op == StaticExprOp::And && a && *a == 0) {
                        st.stack.push_back(CVal{uint256_t{0}, a.gbits});
                        return;
                    }
                    if (op == StaticExprOp::And && b && *b == 0) {
                        st.stack.push_back(CVal{uint256_t{0}, b.gbits});
                        return;
                    }
                    if ((op == StaticExprOp::Shl || op == StaticExprOp::Shr) &&
                        a && *a >= 256) {
                        st.stack.push_back(CVal{uint256_t{0}, a.gbits});
                        return;
                    }
                    if (a && b) {
                        st.stack.push_back(
                            CVal{eval_binary_u256(op, *a, *b), a.gbits | b.gbits});
                    }
                    else {
                        st.stack.push_back(
                            unknown_cval(a.missed_sload || b.missed_sload));
                    }
                };

                for (Instruction const &ins : blk.instrs) {
                    if (aborted || fp.infinite) {
                        break;
                    }
                    if (st.stack.size() < ins.stack_args()) {
                        aborted = true;
                        break;
                    }
                    switch (ins.opcode()) {
                    case OpCode::Push:
                        st.stack.push_back(ins.immediate_value());
                        break;
                    case OpCode::Pop:
                        (void)pop1();
                        break;
                    case OpCode::Dup:
                    case OpCode::DupN:
                        st.stack.push_back(
                            st.stack[st.stack.size() - ins.index()]);
                        break;
                    case OpCode::Swap:
                    case OpCode::SwapN:
                        std::swap(
                            st.stack.back(),
                            st.stack[st.stack.size() - 1u - ins.index()]);
                        break;
                    case OpCode::Exchange: {
                        auto const [n, m] = ins.exchange_indices();
                        std::swap(
                            st.stack[st.stack.size() - 1u - n],
                            st.stack[st.stack.size() - 1u - m]);
                        break;
                    }
                    case OpCode::Add:
                        bin_op(StaticExprOp::Add);
                        break;
                    case OpCode::Mul:
                        bin_op(StaticExprOp::Mul);
                        break;
                    case OpCode::Sub:
                        bin_op(StaticExprOp::Sub);
                        break;
                    case OpCode::Div:
                        bin_op(StaticExprOp::Div);
                        break;
                    case OpCode::SDiv:
                        bin_op(StaticExprOp::SDiv);
                        break;
                    case OpCode::Mod:
                        bin_op(StaticExprOp::Mod);
                        break;
                    case OpCode::SMod:
                        bin_op(StaticExprOp::SMod);
                        break;
                    case OpCode::Exp:
                        bin_op(StaticExprOp::Exp);
                        break;
                    case OpCode::SignExtend:
                        bin_op(StaticExprOp::SignExtend);
                        break;
                    case OpCode::Lt:
                        bin_op(StaticExprOp::Lt);
                        break;
                    case OpCode::Gt:
                        bin_op(StaticExprOp::Gt);
                        break;
                    case OpCode::SLt:
                        bin_op(StaticExprOp::SLt);
                        break;
                    case OpCode::SGt:
                        bin_op(StaticExprOp::SGt);
                        break;
                    case OpCode::Eq:
                        bin_op(StaticExprOp::Eq);
                        break;
                    case OpCode::And:
                        bin_op(StaticExprOp::And);
                        break;
                    case OpCode::Or:
                        bin_op(StaticExprOp::Or);
                        break;
                    case OpCode::XOr:
                        bin_op(StaticExprOp::XOr);
                        break;
                    case OpCode::Byte:
                        bin_op(StaticExprOp::Byte);
                        break;
                    case OpCode::Shl:
                        bin_op(StaticExprOp::Shl);
                        break;
                    case OpCode::Shr:
                        bin_op(StaticExprOp::Shr);
                        break;
                    case OpCode::Sar:
                        bin_op(StaticExprOp::Sar);
                        break;
                    case OpCode::IsZero: {
                        auto const a = pop1();
                        st.stack.push_back(
                            a ? CVal{eval_unary_u256(StaticExprOp::IsZero, *a), a.gbits}
                              : unknown_cval(a.missed_sload));
                        break;
                    }
                    case OpCode::Not: {
                        auto const a = pop1();
                        st.stack.push_back(
                            a ? CVal{eval_unary_u256(StaticExprOp::Not, *a), a.gbits}
                              : unknown_cval(a.missed_sload));
                        break;
                    }
                    case OpCode::Clz: {
                        auto const a = pop1();
                        st.stack.push_back(
                            a ? CVal{eval_unary_u256(StaticExprOp::Clz, *a), a.gbits}
                              : unknown_cval(a.missed_sload));
                        break;
                    }
                    case OpCode::AddMod:
                    case OpCode::MulMod: {
                        auto const a = pop1(), b = pop1(), c = pop1();
                        if (a && b && c) {
                            st.stack.push_back(CVal{
                                *c == 0
                                    ? uint256_t{0}
                                    : (ins.opcode() == OpCode::AddMod
                                           ? addmod(*a, *b, *c)
                                           : mulmod(*a, *b, *c)),
                                a.gbits | b.gbits | c.gbits});
                        }
                        else {
                            st.stack.push_back(unknown_cval(
                                a.missed_sload || b.missed_sload ||
                                c.missed_sload));
                        }
                        break;
                    }
                    case OpCode::Sha3: {
                        auto const off = pop1(), len = pop1();
                        if (off && len && *len <= MAX_KECCAK_LEN &&
                            *off <= STAGE2_MEM_BYTES &&
                            static_cast<uint64_t>(*off) +
                                    static_cast<uint64_t>(*len) <=
                                STAGE2_MEM_BYTES) {
                            auto const o = static_cast<size_t>(*off);
                            auto const l = static_cast<size_t>(*len);
                            std::array<uint8_t, MAX_KECCAK_LEN> buf{};
                            bool ok = true;
                            for (size_t i = 0; i < l; ++i) {
                                if (!st.mem[o + i].known) {
                                    ok = false;
                                    break;
                                }
                                buf[i] = st.mem[o + i].val;
                            }
                            if (ok) {
                                auto const h = keccak256({buf.data(), l});
                                st.stack.push_back(CVal{
                                    load_be<uint256_t>(h.bytes),
                                    off.gbits | len.gbits | range_gbits(st, o, l)});
                            }
                            else {
                                st.stack.push_back(
                                    unknown_cval(range_missed(st, o, l)));
                            }
                        }
                        else {
                            st.stack.push_back(
                                unknown_cval(off.missed_sload || len.missed_sload));
                        }
                        break;
                    }
                    case OpCode::Address:
                        st.stack.push_back(address_to_u256(fctx.self_addr));
                        break;
                    case OpCode::Origin:
                        st.stack.push_back(address_to_u256(fctx.origin));
                        break;
                    case OpCode::Caller:
                        st.stack.push_back(address_to_u256(fctx.caller));
                        break;
                    case OpCode::CallValue:
                        st.stack.push_back(fctx.call_value);
                        break;
                    case OpCode::CallDataLoad: {
                        auto const off = pop1();
                        if (off && *off <= std::numeric_limits<uint64_t>::max()) {
                            st.stack.push_back(CVal{
                                fctx.calldata.load_word(
                                    static_cast<uint64_t>(*off)),
                                off.gbits});
                        }
                        else {
                            st.stack.push_back(CVal{});
                        }
                        break;
                    }
                    case OpCode::CallDataSize:
                        st.stack.push_back(
                            fctx.calldata.has_known_size
                                ? OptU256{fctx.calldata.size}
                                : std::nullopt);
                        break;
                    case OpCode::CodeSize:
                        st.stack.push_back(uint256_t{code_view.size()});
                        break;
                    case OpCode::Coinbase:
                        st.stack.push_back(address_to_u256(header.beneficiary));
                        break;
                    case OpCode::Timestamp:
                        st.stack.push_back(uint256_t{header.timestamp});
                        break;
                    case OpCode::Number:
                        st.stack.push_back(uint256_t{header.number});
                        break;
                    case OpCode::Difficulty:
                        st.stack.push_back(
                            header.difficulty
                                ? header.difficulty
                                : load_be<uint256_t>(header.prev_randao));
                        break;
                    case OpCode::GasLimit:
                        st.stack.push_back(uint256_t{header.gas_limit});
                        break;
                    case OpCode::ChainId:
                        st.stack.push_back(env.chain_id);
                        break;
                    case OpCode::BaseFee:
                        st.stack.push_back(header.base_fee_per_gas.value_or(0));
                        break;
                    case OpCode::Pc:
                        st.stack.push_back(uint256_t{ins.pc()});
                        break;
                    case OpCode::GasPrice:
                    case OpCode::ReturnDataSize:
                    case OpCode::MSize:
                    case OpCode::Gas:
                    case OpCode::BlobBaseFee:
                    case OpCode::SlotNum:
                        st.stack.push_back(std::nullopt);
                        break;
                    case OpCode::BlobHash:
                    case OpCode::TLoad:
                        (void)pop1();
                        st.stack.push_back(std::nullopt);
                        break;
                    case OpCode::TStore:
                        (void)pop1();
                        (void)pop1();
                        break;
                    case OpCode::Log:
                        for (uint8_t k = 0; k < ins.stack_args(); ++k) {
                            (void)pop1();
                        }
                        break;
                    case OpCode::Balance: {
                        auto const a = pop1();
                        if (!a) {
                            failed_on_missed_sload |= a.missed_sload;
                            mark_inf();
                        }
                        else {
                            require_gbits(a.gbits);
                            emit_exact_balance_read(u256_to_address(*a));
                        }
                        st.stack.push_back(CVal{});
                        break;
                    }
                    case OpCode::SelfBalance:
                        emit_exact_balance_read(fctx.self_addr);
                        st.stack.push_back(CVal{});
                        break;
                    case OpCode::ExtCodeSize:
                    case OpCode::ExtCodeHash: {
                        auto const a = pop1();
                        if (!a) {
                            failed_on_missed_sload |= a.missed_sload;
                            mark_inf();
                            st.stack.push_back(CVal{});
                        }
                        else {
                            require_gbits(a.gbits);
                            Address const target = u256_to_address(*a);
                            auto const ra = resolve_account(target);
                            emit_meta_read(target, ra);
                            if (ra.status == AcctStatus::KnownAliveImmutableMeta) {
                                if (ins.opcode() == OpCode::ExtCodeHash) {
                                    st.stack.push_back(CVal{
                                        load_be<uint256_t>(ra.acct->code_hash),
                                        a.gbits});
                                }
                                else if (ra.contract != nullptr) {
                                    st.stack.push_back(CVal{
                                        uint256_t{ra.contract->code_size},
                                        a.gbits});
                                }
                                else if (ra.acct->code_hash == NULL_HASH) {
                                    st.stack.push_back(
                                        CVal{uint256_t{0}, a.gbits});
                                }
                                else {
                                    st.stack.push_back(CVal{});
                                }
                            }
                            else if (ra.status == AcctStatus::KnownDead) {
                                st.stack.push_back(CVal{uint256_t{0}, a.gbits});
                            }
                            else {
                                st.stack.push_back(CVal{});
                            }
                        }
                        break;
                    }
                    case OpCode::ExtCodeCopy: {
                        auto const a = pop1(), dst = pop1();
                        (void)pop1();
                        auto const len = pop1();
                        if (!a) {
                            failed_on_missed_sload |= a.missed_sload;
                            mark_inf();
                        }
                        else {
                            require_gbits(a.gbits);
                            Address const target = u256_to_address(*a);
                            emit_meta_read(target, resolve_account(target));
                        }
                        if (len && *len == 0) {
                            require_gbits(len.gbits);
                        }
                        else if (dst && len && *dst <= 1'048'576u) {
                            require_gbits(dst.gbits | len.gbits);
                            auto const d = static_cast<size_t>(*dst);
                            auto const l = static_cast<size_t>(
                                std::min<uint256_t>(*len, STAGE2_MEM_BYTES));
                            for (size_t i = 0;
                                 i < l && d + i < STAGE2_MEM_BYTES;
                                 ++i) {
                                st.mem[d + i] = CByte{.val = 0, .known = false};
                            }
                        }
                        else {
                            wipe_cmem(st);
                        }
                        break;
                    }
                    case OpCode::BlockHash: {
                        auto const bn = pop1();
                        if (bn) {
                            require_gbits(bn.gbits);
                        }
                        else {
                            failed_on_missed_sload |= bn.missed_sload;
                        }
                        handle_blockhash_effect(bn.v);
                        st.stack.push_back(CVal{});
                        break;
                    }
                    case OpCode::MLoad: {
                        auto const off = pop1();
                        if (off && *off <= STAGE2_MEM_BYTES) {
                            CVal w =
                                load_cword(st, static_cast<uint64_t>(*off));
                            if (w) {
                                w.gbits |= off.gbits;
                            }
                            st.stack.push_back(w);
                        }
                        else {
                            st.stack.push_back(unknown_cval(off.missed_sload));
                        }
                        break;
                    }
                    case OpCode::MStore: {
                        auto const off = pop1(), val = pop1();
                        if (off && *off <= 1'048'576u) {
                            require_gbits(off.gbits);
                            auto const o = static_cast<size_t>(*off);
                            if (val.has_value()) {
                                auto const wb = store_be_as<bytes32_t>(*val);
                                taint_range(st, o, 32, off.gbits | val.gbits, false);
                                for (size_t i = 0;
                                     i < 32 && o + i < STAGE2_MEM_BYTES;
                                     ++i) {
                                    st.mem[o + i] = CByte{
                                        .val = wb.bytes[i], .known = true};
                                }
                            }
                            else {
                                taint_range(st, o, 32, 0u, val.missed_sload);
                                for (size_t i = 0;
                                     i < 32 && o + i < STAGE2_MEM_BYTES;
                                     ++i) {
                                    st.mem[o + i] =
                                        CByte{.val = 0, .known = false};
                                }
                            }
                        }
                        else {
                            wipe_cmem(st);
                        }
                        break;
                    }
                    case OpCode::MStore8: {
                        auto const off = pop1(), val = pop1();
                        if (off && *off <= 1'048'576u) {
                            require_gbits(off.gbits);
                            auto const o = static_cast<size_t>(*off);
                            if (o < STAGE2_MEM_BYTES) {
                                taint_range(
                                    st,
                                    o,
                                    1,
                                    val ? (off.gbits | val.gbits) : 0u,
                                    !val && val.missed_sload);
                                st.mem[o] =
                                    val ? CByte{.val = static_cast<uint8_t>(
                                                    *val & 0xffu),
                                                .known = true}
                                        : CByte{.val = 0, .known = false};
                            }
                        }
                        else {
                            wipe_cmem(st);
                        }
                        break;
                    }
                    case OpCode::MCopy: {
                        auto const dst = pop1(), src = pop1(), len = pop1();
                        if (len && *len == 0) {
                            require_gbits(len.gbits);
                        }
                        else if (
                            dst && src && len && *dst <= 1'048'576u &&
                            *src <= 1'048'576u && *len <= STAGE2_MEM_BYTES) {
                            uint32_t const cgb =
                                dst.gbits | src.gbits | len.gbits;
                            require_gbits(cgb);
                            auto const d = static_cast<size_t>(*dst);
                            auto const s = static_cast<size_t>(*src);
                            auto const l = static_cast<size_t>(*len);
                            taint_range(
                                st,
                                d,
                                l,
                                cgb | range_gbits(st, s, l),
                                range_missed(st, s, l));
                            std::vector<CByte> tmp(l);
                            for (size_t i = 0; i < l; ++i) {
                                tmp[i] = (s + i < STAGE2_MEM_BYTES &&
                                          st.mem[s + i].known)
                                             ? st.mem[s + i]
                                             : CByte{.val = 0, .known = false};
                            }
                            for (size_t i = 0;
                                 i < l && d + i < STAGE2_MEM_BYTES;
                                 ++i) {
                                st.mem[d + i] = tmp[i];
                            }
                        }
                        else {
                            wipe_cmem(st);
                        }
                        break;
                    }
                    case OpCode::CallDataCopy: {
                        auto const dst = pop1(), src = pop1(), len = pop1();
                        if (len && *len == 0) {
                            require_gbits(len.gbits);
                        }
                        else if (
                            dst && src && len && *dst <= 1'048'576u &&
                            *src <= 1'048'576u && *len <= STAGE2_MEM_BYTES) {
                            uint32_t const cgb =
                                dst.gbits | src.gbits | len.gbits;
                            require_gbits(cgb);
                            auto const d = static_cast<size_t>(*dst);
                            auto const s = static_cast<size_t>(*src);
                            auto const l = static_cast<size_t>(*len);
                            taint_range(st, d, l, cgb, false);
                            for (size_t i = 0;
                                 i < l && d + i < STAGE2_MEM_BYTES;
                                 ++i) {
                                if (fctx.calldata.exact_bytes) {
                                    uint8_t const bv =
                                        (s + i < fctx.calldata.raw.size())
                                            ? fctx.calldata.raw[s + i]
                                            : uint8_t{0};
                                    st.mem[d + i] =
                                        CByte{.val = bv, .known = true};
                                }
                                else {
                                    uint64_t const pos = s + i;
                                    auto const w =
                                        fctx.calldata.load_word(pos & ~31ULL);
                                    if (w.has_value()) {
                                        auto const wb =
                                            store_be_as<bytes32_t>(*w);
                                        st.mem[d + i] = CByte{
                                            .val = wb.bytes[pos & 31ULL],
                                            .known = true};
                                    }
                                    else {
                                        st.mem[d + i] =
                                            CByte{.val = 0, .known = false};
                                    }
                                }
                            }
                        }
                        else {
                            wipe_cmem(st);
                        }
                        break;
                    }
                    case OpCode::CodeCopy: {
                        auto const dst = pop1(), src = pop1(), len = pop1();
                        if (len && *len == 0) {
                            require_gbits(len.gbits);
                        }
                        else if (
                            dst && src && len && *dst <= 1'048'576u &&
                            *src <= 1'048'576u && *len <= STAGE2_MEM_BYTES) {
                            uint32_t const cgb =
                                dst.gbits | src.gbits | len.gbits;
                            require_gbits(cgb);
                            auto const d = static_cast<size_t>(*dst);
                            auto const s = static_cast<size_t>(*src);
                            auto const l = static_cast<size_t>(*len);
                            taint_range(st, d, l, cgb, false);
                            for (size_t i = 0;
                                 i < l && d + i < STAGE2_MEM_BYTES;
                                 ++i) {
                                uint8_t const bv =
                                    (s + i < code_view.size())
                                        ? code_view[s + i]
                                        : uint8_t{0};
                                st.mem[d + i] = CByte{.val = bv, .known = true};
                            }
                        }
                        else {
                            wipe_cmem(st);
                        }
                        break;
                    }
                    case OpCode::ReturnDataCopy: {
                        auto const dst = pop1();
                        (void)pop1();
                        auto const len = pop1();
                        if (len && *len == 0) {
                            require_gbits(len.gbits);
                        }
                        else if (dst && len && *dst <= 1'048'576u) {
                            require_gbits(dst.gbits | len.gbits);
                            auto const d = static_cast<size_t>(*dst);
                            auto const l = static_cast<size_t>(
                                std::min<uint256_t>(*len, STAGE2_MEM_BYTES));
                            for (size_t i = 0;
                                 i < l && d + i < STAGE2_MEM_BYTES;
                                 ++i) {
                                st.mem[d + i] = CByte{.val = 0, .known = false};
                            }
                        }
                        else {
                            wipe_cmem(st);
                        }
                        break;
                    }
                    case OpCode::SLoad: {
                        auto const sk_u = pop1();
                        if (!sk_u) {
                            failed_on_missed_sload |= sk_u.missed_sload;
                            mark_inf();
                            st.stack.push_back(CVal{});
                        }
                        else {
                            require_gbits(sk_u.gbits);
                            bytes32_t const sk = store_be_as<bytes32_t>(*sk_u);
                            emit_slot_access(
                                fctx.self_addr, sk, /*is_write=*/false);
                            std::optional<PrestateGuard> def_g{};
                            auto const sv = try_read_clean_sload(
                                fctx.self_addr, sk, &def_g);
                            uint32_t gb = sk_u.gbits;
                            if (sv.has_value() && def_g.has_value()) {
                                gb |= register_s2_guard(*def_g);
                            }
                            st.stack.push_back(
                                CVal{sv, gb, /*ms=*/!sv.has_value()});
                        }
                        break;
                    }
                    case OpCode::SStore: {
                        auto const sk_u = pop1();
                        (void)pop1();
                        if (fctx.is_static) {
                            aborted = true;
                            break;
                        }
                        if (!sk_u) {
                            failed_on_missed_sload |= sk_u.missed_sload;
                            mark_inf();
                        }
                        else {
                            require_gbits(sk_u.gbits);
                            size_t const prev_ws =
                                pending_dirty.written_slots.size();
                            size_t const prev_ma =
                                pending_dirty.meta_dirty_accts.size();
                            emit_slot_access(
                                fctx.self_addr,
                                store_be_as<bytes32_t>(*sk_u),
                                /*is_write=*/true);
                            record_s2_mutations(st, prev_ws, prev_ma);
                        }
                        break;
                    }
                    case OpCode::Create:
                    case OpCode::Create2:
                    case OpCode::CallCode:
                        for (uint8_t k = 0; k < ins.stack_args(); ++k) {
                            (void)pop1();
                        }
                        st.stack.push_back(CVal{});
                        mark_inf();
                        break;
                    case OpCode::Call:
                    case OpCode::StaticCall:
                    case OpCode::DelegateCall: {
                        (void)pop1(); // gas
                        auto const addr_u = pop1();
                        CVal const val_u =
                            (ins.opcode() == OpCode::Call) ? pop1()
                                                           : CVal{uint256_t{0}};
                        auto const in_off = pop1(), in_len = pop1();
                        auto const ret_off = pop1(), ret_len = pop1();

                        if (!addr_u) {
                            failed_on_missed_sload |= addr_u.missed_sload;
                            mark_inf();
                        }
                        else {
                            require_gbits(addr_u.gbits | val_u.gbits);
                            StaticSubCallKind const kind =
                                (ins.opcode() == OpCode::Call)
                                    ? StaticSubCallKind::Call
                                    : (ins.opcode() == OpCode::StaticCall
                                           ? StaticSubCallKind::StaticCall
                                           : StaticSubCallKind::DelegateCall);
                            SymCallDataView sub_cd{};
                            std::vector<uint8_t> exact_sub_buf{};
                            if (in_off && in_len && *in_off <= STAGE2_MEM_BYTES &&
                                *in_len <= STAGE2_MEM_BYTES &&
                                static_cast<uint64_t>(*in_off) +
                                        static_cast<uint64_t>(*in_len) <=
                                    STAGE2_MEM_BYTES) {
                                require_gbits(in_off.gbits | in_len.gbits);
                                auto const io = static_cast<size_t>(*in_off);
                                auto const il = static_cast<size_t>(*in_len);
                                bool all_known = true;
                                for (size_t i = 0; i < il; ++i) {
                                    if (!st.mem[io + i].known) {
                                        all_known = false;
                                        break;
                                    }
                                }
                                if (all_known) {
                                    require_gbits(range_gbits(st, io, il));
                                    exact_sub_buf.resize(il);
                                    for (size_t i = 0; i < il; ++i) {
                                        exact_sub_buf[i] = st.mem[io + i].val;
                                    }
                                    sub_cd = SymCallDataView::from_raw(
                                        exact_sub_buf);
                                }
                                else {
                                    sub_cd.exact_bytes = false;
                                    sub_cd.has_known_size = true;
                                    sub_cd.size = static_cast<uint32_t>(il);
                                    if (il >= 4 && st.mem[io].known &&
                                        st.mem[io + 1].known &&
                                        st.mem[io + 2].known &&
                                        st.mem[io + 3].known) {
                                        require_gbits(range_gbits(st, io, 4));
                                        sub_cd.has_known_selector = true;
                                        sub_cd.selector =
                                            (static_cast<uint32_t>(
                                                 st.mem[io].val)
                                             << 24) |
                                            (static_cast<uint32_t>(
                                                 st.mem[io + 1].val)
                                             << 16) |
                                            (static_cast<uint32_t>(
                                                 st.mem[io + 2].val)
                                             << 8) |
                                            static_cast<uint32_t>(
                                                st.mem[io + 3].val);
                                    }
                                    if (il > 4) {
                                        size_t const nw =
                                            std::min<size_t>((il - 4 + 31) / 32, 8);
                                        sub_cd.num_arg_words =
                                            static_cast<uint8_t>(nw);
                                        for (size_t w = 0; w < nw; ++w) {
                                            CVal const cw = load_cword(
                                                st, io + 4 + w * 32);
                                            if (cw) {
                                                require_gbits(cw.gbits);
                                            }
                                            sub_cd.arg_words[w] = cw.v;
                                        }
                                    }
                                }
                            }
                            else {
                                sub_cd.exact_bytes = false;
                                sub_cd.has_known_size = false;
                            }

                            size_t const prev_ws =
                                pending_dirty.written_slots.size();
                            size_t const prev_ma =
                                pending_dirty.meta_dirty_accts.size();
                            dispatch_subcall(
                                fctx,
                                kind,
                                u256_to_address(*addr_u),
                                val_u.v,
                                sub_cd);
                            record_s2_mutations(st, prev_ws, prev_ma);
                        }

                        if (ret_len && *ret_len == 0) {
                            require_gbits(ret_len.gbits);
                        }
                        else if (ret_off && ret_len && *ret_off <= 1'048'576u) {
                            require_gbits(ret_off.gbits | ret_len.gbits);
                            auto const ro = static_cast<size_t>(*ret_off);
                            auto const rl = static_cast<size_t>(
                                std::min<uint256_t>(*ret_len, STAGE2_MEM_BYTES));
                            for (size_t i = 0;
                                 i < rl && ro + i < STAGE2_MEM_BYTES;
                                 ++i) {
                                st.mem[ro + i] = CByte{.val = 0, .known = false};
                            }
                        }
                        else if (ret_off && *ret_off < STAGE2_MEM_BYTES) {
                            require_gbits(ret_off.gbits);
                            wipe_cmem(st, static_cast<size_t>(*ret_off));
                        }
                        else {
                            wipe_cmem(st);
                        }

                        st.stack.push_back(CVal{});
                        break;
                    }
                    }
                }

                if (aborted || fp.infinite) {
                    continue;
                }

                switch (blk.terminator) {
                case Terminator::Stop:
                case Terminator::Return:
                case Terminator::Revert:
                case Terminator::InvalidInstruction:
                    break;
                case Terminator::SelfDestruct:
                    if (!fctx.is_static) {
                        mark_inf();
                    }
                    break;
                case Terminator::FallThrough:
                    enqueue(static_cast<uint32_t>(blk.fallthrough_dest), st);
                    break;
                case Terminator::Jump: {
                    if (st.stack.empty()) {
                        break;
                    }
                    auto const dst = st.stack.back();
                    st.stack.pop_back();
                    if (!dst || *dst > code_view.size()) {
                        if (!dst) {
                            failed_on_missed_sload |= dst.missed_sload;
                            mark_inf();
                        }
                        else {
                            require_gbits(dst.gbits);
                        }
                        break;
                    }
                    require_gbits(dst.gbits);
                    auto const jit = ir.jump_dests().find(
                        static_cast<vm::compiler::byte_offset>(
                            static_cast<uint64_t>(*dst)));
                    if (jit != ir.jump_dests().end()) {
                        enqueue(static_cast<uint32_t>(jit->second), st);
                    }
                    break;
                }
                case Terminator::JumpI: {
                    if (st.stack.size() < 2) {
                        break;
                    }
                    auto const dst = st.stack.back();
                    st.stack.pop_back();
                    auto const cond = st.stack.back();
                    st.stack.pop_back();

                    if (!cond.has_value() && cond.missed_sload) {
                        failed_on_missed_sload = true;
                    }

                    bool const take_true = !cond.has_value() || *cond != 0;
                    bool const take_false = !cond.has_value() || *cond == 0;
                    if (cond.has_value() && cond.gbits != 0u) {
                        if (!take_false) {
                            if (!is_pure_terminal_block(
                                    static_cast<uint32_t>(blk.fallthrough_dest))) {
                                require_gbits(cond.gbits);
                            }
                        }
                        else if (!take_true) {
                            bool pruned_pure = false;
                            if (dst && *dst <= code_view.size()) {
                                auto const jit = ir.jump_dests().find(
                                    static_cast<vm::compiler::byte_offset>(
                                        static_cast<uint64_t>(*dst)));
                                if (jit != ir.jump_dests().end()) {
                                    pruned_pure = is_pure_terminal_block(
                                        static_cast<uint32_t>(jit->second));
                                }
                                else {
                                    pruned_pure = true;
                                }
                            }
                            if (!pruned_pure) {
                                require_gbits(cond.gbits);
                            }
                            else if (dst) {
                                require_gbits(dst.gbits);
                            }
                        }
                    }
                    if (take_false) {
                        enqueue(static_cast<uint32_t>(blk.fallthrough_dest), st);
                    }
                    if (take_true) {
                        if (!dst) {
                            failed_on_missed_sload |= dst.missed_sload;
                            mark_inf();
                            break;
                        }
                        require_gbits(dst.gbits);
                        if (*dst <= code_view.size()) {
                            auto const jit = ir.jump_dests().find(
                                static_cast<vm::compiler::byte_offset>(
                                    static_cast<uint64_t>(*dst)));
                            if (jit != ir.jump_dests().end()) {
                                enqueue(
                                    static_cast<uint32_t>(jit->second), st);
                            }
                        }
                    }
                    break;
                }
                }
            }

            if (!fp.infinite && required_s2_gbits != 0u) {
                for (size_t idx = 0; idx < s2_guards.size(); ++idx) {
                    if ((required_s2_gbits &
                         (1u << static_cast<uint32_t>(idx))) != 0u) {
                        emit_guard(s2_guards[idx]);
                    }
                }
            }

            if (rcache != nullptr) {
                if (!fp.infinite) {
                    rcache->stage2_fail_streak[sel_slot].store(
                        0u, std::memory_order_relaxed);
                }
                else if (!hit_cache_miss && !failed_on_missed_sload) {
                    uint8_t const cur = rcache->stage2_fail_streak[sel_slot].load(
                        std::memory_order_relaxed);
                    if (cur < 2u) {
                        rcache->stage2_fail_streak[sel_slot].store(
                            static_cast<uint8_t>(cur + 1u),
                            std::memory_order_relaxed);
                    }
                }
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
                    mark_inf();
                }
            }
        }

        void dispatch_subcall(
            FrameCtx const &parent_ctx, StaticSubCallKind const kind,
            Address const &target, std::optional<uint256_t> const &val_opt,
            SymCallDataView const &sub_cd)
        {
            if (fp.infinite) {
                return;
            }
            if (++subcall_count > MAX_SUBCALLS_PER_TX ||
                parent_ctx.depth >= MAX_SUBCALL_DEPTH) {
                mark_inf();
                return;
            }

            if (target == staking::STAKING_CA && env.is_monad_chain) {
                mark_inf();
                return;
            }

            bool const is_zero_val = val_opt.has_value() && *val_opt == 0;
            bool const definitely_nonzero_val =
                val_opt.has_value() && *val_opt > 0;

            // Pure precompile fast path:
            // Note that in execute_call_message -> pre_call, STATICCALL calls
            // state.touch(target) and CALL(val=0) calls state.add_to_balance(target, 0),
            // both of which read `target` into state.original_[target]! Only
            // DELEGATECALL (or a reverting nonzero-value CALL inside STATICCALL)
            // avoids touching state.original_[target].
            if (is_pure_precompile(target)) {
                if (kind == StaticSubCallKind::DelegateCall) {
                    return;
                }
                if (kind == StaticSubCallKind::StaticCall) {
                    auto const ra = resolve_account(target);
                    emit_meta_read(target, ra);
                    return;
                }
                // StaticSubCallKind::Call
                if (parent_ctx.is_static) {
                    if (definitely_nonzero_val) {
                        return;
                    }
                    auto const ra = resolve_account(target);
                    emit_meta_read(target, ra);
                    return;
                }
                if (is_zero_val) {
                    auto const ra = resolve_account(target);
                    emit_meta_read(target, ra);
                    return;
                }
                // Positive/unknown ETH transfer to precompile:
                auto const ra = resolve_account(target);
                if (ra.status == AcctStatus::CacheMiss) {
                    mark_inf(/*cache_miss=*/true);
                    return;
                }
                emit_value_transfer(parent_ctx.self_addr, target, ra, val_opt);
                return;
            }

            auto const ra = resolve_account(target);
            if (ra.status == AcctStatus::CacheMiss) {
                mark_inf(/*cache_miss=*/true);
                return;
            }
            if (ra.status == AcctStatus::UnknownMaybeCreatedOrDestroyed) {
                mark_inf();
                return;
            }

            if (kind == StaticSubCallKind::StaticCall) {
                emit_meta_read(target, ra);
                if (ra.status == AcctStatus::KnownDead ||
                    ra.acct->code_hash == NULL_HASH) {
                    return;
                }
                if (ra.contract == nullptr) {
                    mark_inf(/*cache_miss=*/true);
                    return;
                }
                FrameCtx child{};
                child.self_addr = target;
                child.caller = parent_ctx.self_addr;
                child.origin = parent_ctx.origin;
                child.call_value = uint256_t{0};
                child.calldata = sub_cd;
                child.depth = parent_ctx.depth + 1u;
                child.is_static = true;
                execute_contract_frame(*ra.contract, child);
                return;
            }

            if (kind == StaticSubCallKind::DelegateCall) {
                emit_meta_read(target, ra);
                if (ra.status == AcctStatus::KnownDead ||
                    ra.acct->code_hash == NULL_HASH) {
                    return;
                }
                if (ra.contract == nullptr) {
                    mark_inf(/*cache_miss=*/true);
                    return;
                }
                FrameCtx child = parent_ctx;
                child.calldata = sub_cd;
                child.depth = parent_ctx.depth + 1u;
                execute_contract_frame(*ra.contract, child);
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
                    if (target == env.fee_recipient) {
                        fp.touches_fee_recipient = true;
                    }
                    fp.writes.push_back(hash_account_key(target));
                    fp.writes.push_back(hash_acct_bal_exact_key(target));
                    return;
                }
                emit_meta_read(target, ra);
            }
            else {
                emit_value_transfer(parent_ctx.self_addr, target, ra, val_opt);
            }

            if (ra.status == AcctStatus::KnownDead ||
                !ra.acct.has_value() || ra.acct->code_hash == NULL_HASH) {
                return;
            }
            if (ra.contract == nullptr) {
                mark_inf(/*cache_miss=*/true);
                return;
            }

            FrameCtx child{};
            child.self_addr = target;
            child.caller = parent_ctx.self_addr;
            child.origin = parent_ctx.origin;
            child.call_value =
                effective_zero_val ? std::optional<uint256_t>{0} : val_opt;
            child.calldata = sub_cd;
            child.depth = parent_ctx.depth + 1u;
            child.is_static = parent_ctx.is_static;
            execute_contract_frame(*ra.contract, child);
        }

        void emit_value_transfer(
            Address const &from, Address const &to,
            ResolvedAccount const &to_ra,
            std::optional<uint256_t> const &val_opt)
        {
            // Debit `from`:
            if (from == env.fee_recipient) {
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
            if (to == env.fee_recipient) {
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

        void execute_contract_frame(
            StaticContractSummary const &contract, FrameCtx const &fctx)
        {
            if (fp.infinite || contract.is_trivial_empty) {
                return;
            }

            uint32_t sel_idx = UINT32_MAX;
            StaticSelectorSummary const *sel_sum = nullptr;
            if (fctx.calldata.exact_bytes) {
                sel_idx = contract.lookup_calldata_idx(fctx.calldata.raw);
                sel_sum = &contract.summaries[sel_idx];
            }
            else if (fctx.calldata.has_known_size && fctx.calldata.size == 0) {
                sel_idx = contract.empty_calldata_idx;
                sel_sum = &contract.summaries[sel_idx];
            }
            else if (fctx.calldata.has_known_selector) {
                sel_idx = contract.lookup_selector_idx(fctx.calldata.selector);
                sel_sum = &contract.summaries[sel_idx];
            }

            if (sel_sum == nullptr) {
                auto *const rc = contract.runtime_cache.get();
                if (rc != nullptr && store.size() > 1024u) {
                    uint8_t const seen =
                        rc->stage2_seen_count[rc->num_summaries].load(
                            std::memory_order_relaxed);
                    if (seen < 3u) {
                        rc->stage2_seen_count[rc->num_summaries].store(
                            static_cast<uint8_t>(seen + 1u),
                            std::memory_order_relaxed);
                        mark_inf();
                        return;
                    }
                }
                execute_concrete_eval(contract, sel_idx, fctx);
                return;
            }
            if (sel_sum->is_infinite) {
                if (fctx.calldata.exact_bytes ||
                    fctx.calldata.has_known_selector) {
                    auto *const rc = contract.runtime_cache.get();
                    if (!sel_sum->needs_concrete_eval && rc != nullptr &&
                        sel_idx < rc->num_summaries && store.size() > 1024u) {
                        uint8_t const seen = rc->stage2_seen_count[sel_idx].load(
                            std::memory_order_relaxed);
                        if (seen < 3u) {
                            rc->stage2_seen_count[sel_idx].store(
                                static_cast<uint8_t>(seen + 1u),
                                std::memory_order_relaxed);
                            mark_inf();
                            return;
                        }
                    }
                    execute_concrete_eval(contract, sel_idx, fctx);
                }
                else {
                    mark_inf();
                }
                return;
            }

            std::vector<std::optional<uint256_t>> memo(
                sel_sum->exprs.size(), std::nullopt);
            std::vector<uint8_t> memo_vis(sel_sum->exprs.size(), 0u);

            for (auto const &ae : sel_sum->acct_effects) {
                if (ae.kind == StaticAcctEffectKind::BlockHashRead) {
                    auto const bn = eval_summary_expr(
                        *sel_sum, fctx, ae.extra_expr, memo, memo_vis);
                    handle_blockhash_effect(bn);
                    continue;
                }
                auto const addr_u = eval_summary_expr(
                    *sel_sum, fctx, ae.addr_expr, memo, memo_vis);
                if (!addr_u.has_value()) {
                    if (!sload_dirty_or_missed && !sload_cache_missed &&
                        fctx.calldata.exact_bytes) {
                        execute_concrete_eval(contract, sel_idx, fctx);
                        return;
                    }
                    mark_inf(sload_cache_missed);
                    return;
                }
                Address const target = u256_to_address(*addr_u);
                if (ae.kind == StaticAcctEffectKind::ExactBalanceRead) {
                    emit_exact_balance_read(target);
                }
                else {
                    emit_meta_read(target, resolve_account(target));
                }
            }

            std::vector<DirtySlotKey> frame_written_slots{};
            for (auto const &se : sel_sum->slot_effects) {
                bool const eff_write = se.is_write && !fctx.is_static;
                if (!eff_write && !se.is_read) {
                    continue;
                }
                auto const slot_u = eval_summary_expr(
                    *sel_sum, fctx, se.slot_expr, memo, memo_vis);
                if (!slot_u.has_value()) {
                    if (!sload_dirty_or_missed && !sload_cache_missed &&
                        fctx.calldata.exact_bytes) {
                        execute_concrete_eval(contract, sel_idx, fctx);
                        return;
                    }
                    mark_inf(sload_cache_missed);
                    return;
                }
                bytes32_t const sk = store_be_as<bytes32_t>(*slot_u);
                if (fctx.self_addr == env.fee_recipient) {
                    fp.touches_fee_recipient = true;
                }
                uint64_t const hsk = hash_slot_key(fctx.self_addr, sk);
                if (eff_write) {
                    fp.writes.push_back(hsk);
                    frame_written_slots.push_back(
                        DirtySlotKey{fctx.self_addr, sk});
                }
                else {
                    fp.reads.push_back(hsk);
                }
            }
            for (auto const &ws : frame_written_slots) {
                pending_dirty.written_slots.push_back(ws);
            }

            for (auto const &sc : sel_sum->subcalls) {
                auto const target_u = eval_summary_expr(
                    *sel_sum, fctx, sc.target_expr, memo, memo_vis);
                if (!target_u.has_value()) {
                    if (!sload_dirty_or_missed && !sload_cache_missed &&
                        fctx.calldata.exact_bytes) {
                        execute_concrete_eval(contract, sel_idx, fctx);
                        return;
                    }
                    mark_inf(sload_cache_missed);
                    return;
                }
                auto const val_u =
                    (sc.kind == StaticSubCallKind::Call)
                        ? eval_summary_expr(
                              *sel_sum, fctx, sc.value_expr, memo, memo_vis)
                        : std::optional<uint256_t>{0};

                SymCallDataView sub_cd{};
                if (sc.forwards_parent_calldata) {
                    if (fctx.calldata.exact_bytes) {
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
                        static_cast<uint8_t>(sc.arg_words_count);
                    for (uint16_t w = 0; w < sc.arg_words_count && w < 8; ++w) {
                        uint16_t const we =
                            sel_sum->subcall_arg_words[sc.arg_words_start + w];
                        sub_cd.arg_words[w] =
                            eval_summary_expr(*sel_sum, fctx, we, memo, memo_vis);
                    }
                }

                dispatch_subcall(
                    fctx, sc.kind, u256_to_address(*target_u), val_u, sub_cd);
                if (fp.infinite) {
                    return;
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

    StaticContractSummary decode_contract_summary(
        uint8_t const *const data, size_t const sz, size_t off)
    {
        StaticContractSummary cs{};
        cs.code_hash = read_pod_buf<bytes32_t>(data, sz, off);
        cs.code_size = read_pod_buf<uint32_t>(data, sz, off);
        uint8_t const cflags = read_pod_buf<uint8_t>(data, sz, off);
        cs.can_be_destroyed = (cflags & 1u) != 0;
        cs.is_trivial_empty = (cflags & 2u) != 0;
        cs.empty_calldata_idx = read_pod_buf<uint32_t>(data, sz, off);
        cs.unmatched_selector_idx = read_pod_buf<uint32_t>(data, sz, off);
        read_vec_pod(data, sz, off, cs.selectors);
        read_vec_pod(data, sz, off, cs.bytecode);

        uint32_t const n_sums = read_pod_buf<uint32_t>(data, sz, off);
        cs.summaries.resize(n_sums);
        for (uint32_t k = 0; k < n_sums; ++k) {
            auto &s = cs.summaries[k];
            uint8_t const sflags = read_pod_buf<uint8_t>(data, sz, off);
            s.is_infinite = (sflags & 1u) != 0;
            s.needs_concrete_eval = (sflags & 2u) != 0;
            read_vec_pod(data, sz, off, s.exprs);
            read_vec_pod(data, sz, off, s.keccak_slices);
            read_vec_pod(data, sz, off, s.acct_effects);
            read_vec_pod(data, sz, off, s.slot_effects);
            read_vec_pod(data, sz, off, s.subcalls);
            read_vec_pod(data, sz, off, s.subcall_arg_words);
        }
        cs.runtime_cache = std::make_shared<StaticContractRuntimeCache>(n_sums);
        return cs;
    }
    bool compact_selector_summary(StaticSelectorSummary &s)
    {
        if (s.is_infinite ||
            (s.acct_effects.empty() && s.slot_effects.empty() &&
             s.subcalls.empty())) {
            bool const inf = s.is_infinite;
            bool const ce = s.needs_concrete_eval;
            s = StaticSelectorSummary{
                .is_infinite = inf, .needs_concrete_eval = ce};
            return ce;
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
            mark(sc.target_expr);
            if (sc.kind == StaticSubCallKind::Call) {
                mark(sc.value_expr);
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
        bool has_dyn_cdload = false;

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
                if (nn.op == StaticExprOp::CallDataLoad &&
                    (nn.a == STATIC_EXPR_INVALID ||
                     new_exprs[nn.a].op != StaticExprOp::Const)) {
                    has_dyn_cdload = true;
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
            sc.target_expr = map_id(sc.target_expr);
            sc.value_expr = (sc.kind == StaticSubCallKind::Call)
                                ? map_id(sc.value_expr)
                                : STATIC_EXPR_INVALID;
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
        return s.needs_concrete_eval || has_dyn_cdload;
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
    bytes32_t const &code_hash, std::span<uint8_t const> const bytecode)
{
    StaticContractSummary res{};
    res.code_hash = code_hash;
    res.code_size = static_cast<uint32_t>(bytecode.size());

    if (bytecode.empty()) {
        res.is_trivial_empty = true;
        StaticSelectorSummary empty_sum{};
        empty_sum.is_infinite = false;
        res.summaries.push_back(std::move(empty_sum));
        res.runtime_cache = std::make_shared<StaticContractRuntimeCache>(1u);
        return res;
    }

    auto const ir =
        BasicBlocksIR::unsafe_from<EvmTraits<MONAD_ETH_PRAGUE>>(bytecode);
    for (auto const &blk : ir.blocks()) {
        if (blk.terminator == Terminator::SelfDestruct) {
            res.can_be_destroyed = true;
        }
        for (auto const &ins : blk.instrs) {
            if (ins.opcode() == OpCode::DelegateCall ||
                ins.opcode() == OpCode::CallCode) {
                res.can_be_destroyed = true;
            }
        }
    }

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

    bool retain_bytecode = false;

    // 2. Empty calldata summary (e.g. receive() external payable)
    {
        Stage1Builder b_empty{
            ir, bytecode, AnalyzeModeKind::EmptyCalldata, 0u, discovered};
        b_empty.run();
        if (compact_selector_summary(b_empty.sum)) {
            retain_bytecode = true;
        }
        res.empty_calldata_idx = static_cast<uint32_t>(res.summaries.size());
        res.summaries.push_back(std::move(b_empty.sum));
    }

    // 3. Unmatched selector summary (e.g. EIP-1967 Proxy fallback())
    {
        Stage1Builder b_unmatched{
            ir, bytecode, AnalyzeModeKind::UnmatchedSelector, 0u, discovered};
        b_unmatched.run();
        if (compact_selector_summary(b_unmatched.sum)) {
            retain_bytecode = true;
        }
        res.unmatched_selector_idx = static_cast<uint32_t>(res.summaries.size());
        res.summaries.push_back(std::move(b_unmatched.sum));
    }

    // 4. Per-selector summaries
    res.selectors.reserve(discovered.size());
    for (uint32_t const sel : discovered) {
        Stage1Builder b_sel{
            ir, bytecode, AnalyzeModeKind::KnownSelector, sel, discovered};
        b_sel.run();
        if (compact_selector_summary(b_sel.sum)) {
            retain_bytecode = true;
        }
        uint32_t const idx = static_cast<uint32_t>(res.summaries.size());
        res.summaries.push_back(std::move(b_sel.sum));
        res.selectors.push_back(
            StaticSelectorMapEntry{.selector = sel, .summary_idx = idx});
    }
    res.summaries.shrink_to_fit();
    res.selectors.shrink_to_fit();

    if (retain_bytecode && bytecode.size() <= 24'576u) {
        res.bytecode.assign(bytecode.begin(), bytecode.end());
    }

    // Check if every summary has zero effects and !is_infinite:
    bool all_noop = !res.summaries.empty();
    for (auto const &s : res.summaries) {
        if (s.is_infinite || !s.acct_effects.empty() ||
            !s.slot_effects.empty() || !s.subcalls.empty()) {
            all_noop = false;
            break;
        }
    }
    if (all_noop) {
        res.is_trivial_empty = true;
    }
    res.runtime_cache = std::make_shared<StaticContractRuntimeCache>(
        static_cast<uint32_t>(res.summaries.size()));

    return res;
}

StaticSummaryStore::StaticSummaryStore(std::filesystem::path const &path)
{
    load_from_file(path);
}

StaticSummaryStore::~StaticSummaryStore()
{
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
    if (auto const it = preloaded_index_.find(code_hash);
        it != preloaded_index_.end()) {
        return &preloaded_summaries_[it->second];
    }
    {
        std::shared_lock<std::shared_mutex> const rlock{dynamic_mutex_};
        if (auto const dit = dynamic_cache_.find(code_hash);
            dit != dynamic_cache_.end()) {
            return dit->second.get();
        }
    }
    if (mmap_base_ != nullptr) {
        if (auto const mit = mmap_offsets_.find(code_hash);
            mit != mmap_offsets_.end()) {
            auto decoded = std::make_shared<StaticContractSummary const>(
                decode_contract_summary(mmap_base_, mmap_size_, mit->second));
            std::unique_lock<std::shared_mutex> const wlock{dynamic_mutex_};
            auto const [it, _] =
                dynamic_cache_.emplace(code_hash, std::move(decoded));
            return it->second.get();
        }
    }
    return nullptr;
}

StaticContractSummary const *StaticSummaryStore::find_or_analyze(
    bytes32_t const &code_hash, std::span<uint8_t const> const bytecode) const
{
    if (auto const *const existing = find(code_hash); existing != nullptr) {
        return existing;
    }
    auto analyzed = std::make_shared<StaticContractSummary const>(
        analyze_contract_bytecode(code_hash, bytecode));
    std::unique_lock<std::shared_mutex> const wlock{dynamic_mutex_};
    auto const [it, _] = dynamic_cache_.emplace(code_hash, std::move(analyzed));
    return it->second.get();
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

    std::vector<uint8_t> buf{};
    buf.reserve(4 * 1024 * 1024);
    buf.insert(buf.end(), SUMMARY_FILE_MAGIC, SUMMARY_FILE_MAGIC + 8);
    uint64_t const count = preloaded_summaries_.size();
    write_pod(buf, count);

    for (auto const &cs : preloaded_summaries_) {
        write_pod(buf, cs.code_hash);
        write_pod(buf, cs.code_size);
        uint8_t const cflags =
            (cs.can_be_destroyed ? 1u : 0u) | (cs.is_trivial_empty ? 2u : 0u);
        write_pod(buf, cflags);
        write_pod(buf, cs.empty_calldata_idx);
        write_pod(buf, cs.unmatched_selector_idx);
        write_vec_pod(buf, cs.selectors);
        write_vec_pod(buf, cs.bytecode);

        uint32_t const n_sums = static_cast<uint32_t>(cs.summaries.size());
        write_pod(buf, n_sums);
        for (auto const &s : cs.summaries) {
            uint8_t const sflags =
                (s.is_infinite ? 1u : 0u) | (s.needs_concrete_eval ? 2u : 0u);
            write_pod(buf, sflags);
            write_vec_pod(buf, s.exprs);
            write_vec_pod(buf, s.keccak_slices);
            write_vec_pod(buf, s.acct_effects);
            write_vec_pod(buf, s.slot_effects);
            write_vec_pod(buf, s.subcalls);
            write_vec_pod(buf, s.subcall_arg_words);
        }

        if (buf.size() >= 4 * 1024 * 1024) {
            write_fd(buf.data(), buf.size());
            buf.clear();
        }
    }

    if (!buf.empty()) {
        write_fd(buf.data(), buf.size());
    }
    ::close(fd);
}

void StaticSummaryStore::load_from_file(std::filesystem::path const &path)
{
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
    MONAD_ASSERT_THROW(file_sz >= 16u, "summary header too short");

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
    uint64_t const count = read_pod_buf<uint64_t>(base, file_sz, off);
    mmap_offsets_.reserve(count);

    for (uint64_t i = 0; i < count; ++i) {
        size_t const entry_off = off;
        bytes32_t const ch = read_pod_buf<bytes32_t>(base, file_sz, off);
        constexpr size_t FIXED_META_BYTES =
            sizeof(uint32_t) + sizeof(uint8_t) + sizeof(uint32_t) +
            sizeof(uint32_t);
        MONAD_ASSERT_THROW(
            off + FIXED_META_BYTES <= file_sz, "truncated summary metadata");
        off += FIXED_META_BYTES;
        skip_vec_pod<StaticSelectorMapEntry>(base, file_sz, off);
        skip_vec_pod<uint8_t>(base, file_sz, off);

        uint32_t const n_sums = read_pod_buf<uint32_t>(base, file_sz, off);
        for (uint32_t k = 0; k < n_sums; ++k) {
            MONAD_ASSERT_THROW(off + 1u <= file_sz, "truncated sflags");
            off += 1u;
            skip_vec_pod<StaticExprNode>(base, file_sz, off);
            skip_vec_pod<StaticKeccakSlice>(base, file_sz, off);
            skip_vec_pod<StaticAcctEffect>(base, file_sz, off);
            skip_vec_pod<StaticSlotEffect>(base, file_sz, off);
            skip_vec_pod<StaticSubCallEffect>(base, file_sz, off);
            skip_vec_pod<uint16_t>(base, file_sz, off);
        }
        mmap_offsets_.try_emplace(ch, entry_off);
    }
}

size_t build_static_summary_file(
    std::filesystem::path const &out_path,
    std::filesystem::path const &snapshot_code_path, TrieDb *const triedb,
    unsigned const num_threads)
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
        "Analyzing {} contract bytecodes across {} threads...", total, workers);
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
                    items[i].first, items[i].second);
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

    StaticSummaryStore store{};
    uint64_t total_selectors = 0;
    uint64_t finite_selectors = 0;
    uint64_t concrete_eval_selectors = 0;
    for (auto &cs : results) {
        for (auto const &[_, sidx] : cs.selectors) {
            ++total_selectors;
            if (!cs.summaries[sidx].is_infinite) {
                ++finite_selectors;
            }
            else if (cs.summaries[sidx].needs_concrete_eval) {
                ++concrete_eval_selectors;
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
        "Wrote {} contract summaries to {} in {} ms (selectors={}, "
        "template_finite={}, concrete_eval_capable={})",
        store.size(),
        out_path,
        ms,
        total_selectors,
        finite_selectors,
        concrete_eval_selectors);
    return store.size();
}

void instantiate_block_static_footprints(
    StaticSummaryStore const &store, BlockState const &block_state,
    BlockHeader const &header, BlockStaticEnv const &env,
    std::span<Transaction const> const transactions,
    std::span<Address const> const senders,
    std::span<std::vector<std::optional<Address>> const> const authorities,
    std::vector<TxFootprint> &out_footprints, StaticFootprintStats *const stats,
    std::vector<PrestateGuard> *const out_guards)
{
    auto const t0 = std::chrono::steady_clock::now();
    size_t const n = transactions.size();
    out_footprints.resize(n);
    if (out_guards != nullptr) {
        out_guards->clear();
    }

    thread_local BlockDirtyTracker block_dirty{};
    block_dirty.clear();

    if (env.eip_7702_active) {
        for (auto const &tx_auths : authorities) {
            for (auto const &a : tx_auths) {
                if (a.has_value()) {
                    block_dirty.created_or_meta_dirty_accts.insert(*a);
                }
            }
        }
    }

    uint64_t cnt_pred = 0;
    uint64_t cnt_eoa = 0;
    uint64_t cnt_tmpl = 0;
    uint64_t cnt_ceval = 0;
    uint64_t cnt_cmiss = 0;
    uint64_t cnt_ainf = 0;

    for (size_t i = 0; i < n; ++i) {
        auto const &tx = transactions[i];
        Address const &sender = senders[i];

        // Monad system tx, top-level contract creation, or EIP-7702 auth tx:
        if ((env.is_monad_chain && sender == SYSTEM_SENDER) ||
            !tx.to.has_value() || !tx.authorization_list.empty()) {
            out_footprints[i] = TxFootprint{.infinite = true};
            block_dirty.has_prior_inf = true;
            ++cnt_ainf;
            continue;
        }

        Instantiator inst{
            .store = store,
            .block_state = block_state,
            .header = header,
            .env = env,
            .block_dirty = block_dirty,
            .tx_index = static_cast<uint32_t>(i),
            .allow_prestate_guards = (out_guards != nullptr)};
        inst.fp.infinite = false;
        inst.fp.touches_fee_recipient = false;
        inst.fp.reads.reserve(12);
        inst.fp.writes.reserve(8);

        // 1. Sender always mutates nonce + balance -> ACCT_META + ACCT_BAL_EXACT
        if (sender == env.fee_recipient) {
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
                inst.mark_inf(/*cache_miss=*/true);
            }
            else {
                inst.emit_value_transfer(sender, to, to_ra, tx.value);
            }
        }
        else {
            auto const to_ra = inst.resolve_account(to);
            if (to_ra.status == Instantiator::AcctStatus::CacheMiss) {
                inst.mark_inf(/*cache_miss=*/true);
            }
            else if (
                to_ra.status ==
                Instantiator::AcctStatus::UnknownMaybeCreatedOrDestroyed) {
                inst.mark_inf();
            }
            else {
                // Account touch / value transfer on `to`
                if (tx.value == 0) {
                    if (to_ra.status == Instantiator::AcctStatus::KnownDead) {
                        if (to == env.fee_recipient) {
                            inst.fp.touches_fee_recipient = true;
                        }
                        inst.fp.writes.push_back(hash_account_key(to));
                        inst.fp.writes.push_back(hash_acct_bal_exact_key(to));
                    }
                    else if (
                        !(env.eip_3651_active && to == header.beneficiary &&
                          (!to_ra.acct.has_value() ||
                           to_ra.acct->code_hash == NULL_HASH))) {
                        // Note: even on beneficiary EOA, pre_call's
                        // transfer_balances(0) touches `to` -> enters current_
                        // and original_!
                        inst.emit_meta_read(to, to_ra);
                    }
                    else {
                        inst.emit_meta_read(to, to_ra);
                    }
                }
                else {
                    inst.emit_value_transfer(sender, to, to_ra, tx.value);
                }

                if (to_ra.status == Instantiator::AcctStatus::KnownDead ||
                    !to_ra.acct.has_value() ||
                    to_ra.acct->code_hash == NULL_HASH) {
                    is_plain_eoa = true;
                }
                else if (to_ra.contract == nullptr) {
                    inst.mark_inf(/*cache_miss=*/true);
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
                    inst.execute_contract_frame(*to_ra.contract, root_ctx);
                }
            }
            if (inst.fp.infinite &&
                (inst.sload_cache_missed || inst.hit_cache_miss)) {
                inst.hit_cache_miss = true;
            }
        }

        if (inst.fp.infinite) {
            if (inst.sload_cache_missed) {
                inst.hit_cache_miss = true;
            }
            out_footprints[i] = TxFootprint{.infinite = true};
            block_dirty.has_prior_inf = true;
            if (inst.hit_cache_miss) {
                ++cnt_cmiss;
            }
            else {
                ++cnt_ainf;
            }
        }
        else {
            if (out_guards != nullptr) {
                for (auto const &g : inst.pending_dirty.guards) {
                    GuardDedupKey const gk{
                        .addr = g.addr, .kind = g.kind, .slot = g.slot};
                    auto const [git, inserted] = block_dirty.guard_index.emplace(
                        gk, static_cast<uint32_t>(out_guards->size()));
                    if (inserted) {
                        out_guards->push_back(g);
                    }
                    else {
                        auto &existing = (*out_guards)[git->second];
                        existing.max_tx_idx =
                            std::max(existing.max_tx_idx, g.max_tx_idx);
                    }
                }
            }
            if (inst.fp.touches_fee_recipient) {
                // Flushing deferred block fees at commit mutates fee_recipient's
                // balance (and existence/meta if fee_recipient was previously dead).
                inst.fp.writes.push_back(hash_account_key(env.fee_recipient));
                inst.fp.writes.push_back(
                    hash_acct_bal_exact_key(env.fee_recipient));
                std::optional<Account> fee_acct;
                if (!block_state.try_read_account_cached(
                        env.fee_recipient, fee_acct) ||
                    is_dead(fee_acct)) {
                    inst.pending_dirty.meta_dirty_accts.push_back(
                        env.fee_recipient);
                }
            }
            for (auto const &ws : inst.pending_dirty.written_slots) {
                block_dirty.dirty_slots.insert(ws);
            }
            for (auto const &ma : inst.pending_dirty.meta_dirty_accts) {
                block_dirty.created_or_meta_dirty_accts.insert(ma);
            }
            for (auto const &da : inst.pending_dirty.debited_accts) {
                block_dirty.balance_debited_accts.insert(da);
            }
            out_footprints[i] = std::move(inst.fp);
            ++cnt_pred;
            if (is_plain_eoa) {
                ++cnt_eoa;
            }
            else if (inst.used_concrete_eval) {
                ++cnt_ceval;
            }
            else {
                ++cnt_tmpl;
            }
        }
    }

    if (stats != nullptr) {
        auto const ns = static_cast<uint64_t>(
            std::chrono::duration_cast<std::chrono::nanoseconds>(
                std::chrono::steady_clock::now() - t0)
                .count());
        stats->total_txs.fetch_add(n, std::memory_order_relaxed);
        stats->predicted_txs.fetch_add(cnt_pred, std::memory_order_relaxed);
        stats->eoa_txs.fetch_add(cnt_eoa, std::memory_order_relaxed);
        stats->template_txs.fetch_add(cnt_tmpl, std::memory_order_relaxed);
        stats->concrete_eval_txs.fetch_add(
            cnt_ceval, std::memory_order_relaxed);
        stats->cache_miss_inf_txs.fetch_add(
            cnt_cmiss, std::memory_order_relaxed);
        stats->analysis_inf_txs.fetch_add(cnt_ainf, std::memory_order_relaxed);
        stats->analyze_ns.fetch_add(ns, std::memory_order_relaxed);
    }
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
    uint64_t const ceval = concrete_eval_txs.load(std::memory_order_relaxed);
    uint64_t const cmiss = cache_miss_inf_txs.load(std::memory_order_relaxed);
    uint64_t const ainf = analysis_inf_txs.load(std::memory_order_relaxed);
    uint64_t const ns = analyze_ns.load(std::memory_order_relaxed);
    uint64_t const vblks = verified_blocks.load(std::memory_order_relaxed);
    uint64_t const viol = soundness_violations.load(std::memory_order_relaxed);

    double const pct = 100.0 * static_cast<double>(pred) /
                       static_cast<double>(std::max<uint64_t>(1u, tot));
    std::string out = std::format(
        ",static_fp=[predicted={}/{} ({:.2f}%),eoa={},tmpl={},ceval={},"
        "cache_miss_inf={},analysis_inf={},inst_time={:.3f}s",
        pred,
        tot,
        pct,
        eoa,
        tmpl,
        ceval,
        cmiss,
        ainf,
        static_cast<double>(ns) * 1e-9);
    if (vblks > 0) {
        out += std::format(
            ",verified_blks={},soundness_violations={}", vblks, viol);
    }
    out += "]";
    return out;
}

MONAD_NAMESPACE_END
