# Parallel Commit, Superblock Scaling, and EVM Static Footprint Analysis (`v1`–`v7`): Experiments Report

## TL;DR

We revived and hardened `monad#1071`'s parallel commit/retry engine (`ParallelCommitSystem`) on top of `#2810` + `#2850` + `#1966` (relaxed merge), built a zero-violation generic EVM static footprint analyzer (`v1`–`v7`), and benchmarked both single Ethereum blocks (`10k` and `100k` blocks from `18,000,001`) and Monad-scale bundled superblocks (`BUNDLE=10` ≈ `1,289` txs / `151M` gas and `BUNDLE=50` ≈ `6,446` txs / `755M` gas) at `4`, `8`, and `12` threads on `blkdiscard`-trimmed NVMe.

- **Verdict with near-100% upfront footprints (EIP-7928 BALs / proposer access lists): Decisively YES at Monad-scale block sizes.** Single ETH blocks (`140` txs / `15M` gas) severely underestimated parallel commit (`+3.8%`–`+4.7%` wall). At Monad block sizes (`BUNDLE=10` & `BUNDLE=50`), `100%` oracle parallel commit delivers **`+37.0%` to `+55.6%` faster EVM execution (`txe`)**, **`+23.8%` to `+36.4%` faster total block latency (`tot`)**, **`+19.4%` to `+28.8%` faster end-to-end wall time**, cuts retries by **`-3.0` to `-8.2 pp`**, and scales **`4×` better** from `4 → 12` threads (`+10.8%` vs. serial's `+2.7%` peak at `8t`).
- **Verdict with static bytecode analysis alone (even `v7` + `--dynamic-promotion`): NO.** Even after raising generic static coverage (zero hardcoded addresses/selectors, strict block-`18M` code snapshot hygiene, `0` soundness violations across `1,289,242` mainnet txs) from `53.6–58.1%` (`v6`) to **`72.17%`** (`1blk`) / **`65.62%`** (`BUNDLE=10`) / **`62.00%`** (`BUNDLE=50`) — and **`75.48%`** effective non-barrier coverage with `v7 + dyn` — and cutting superblock guard fallbacks by **`98–99.4%`** (`199/200 → 4/200`), the remaining `~24.5%` unpredicted DeFi/MEV txs insert a global commit barrier every **`~4.1` txs** (`imm_unblocked = 0.02%` vs. oracle `22.51%`; `rt% = 35.61%` vs. serial `35.62%` vs. oracle `27.41%`). Deep concrete-calldata partial evaluation (`AbstractPE`) also adds `56.5–89.7s` `inst_time`, making wall time `-13.3%` to `-16.1%` vs. serial (and even subtracting 100% of `inst_time`, execution + commit stays flat vs. serial).
- **Headline Results (`10,000` ETH blocks `18,000,001 .. 18,010,000`, `1,289,242` txs, `151.1B` gas, `blkdiscard`-trimmed NVMe, Ryzen 9 7950X @ `4.50 GHz`):**

| Bundle / Threads | Mode | Predicted | Fallbacks | Wall (s) | vs. Serial Wall | `txe` (s) | vs. Serial `txe` | `tot` (s) | vs. Serial `tot` | Retry `rt%` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`1blk` @ 4t** (`140` txs) | `serial` (`base_relaxed`) | — | — | `368.42s` | — | `211.13s` | — | `322.54s` | — | `16.38%` |
| **`1blk` @ 4t** | `v6` (2-run mean) | `58.1%` | — | `369.84s` | `-0.39%` | `213.13s` | `-0.94%` | `324.51s` | `-0.61%` | `16.70%` |
| **`1blk` @ 4t** | `v7` (`pe=164.7k`, `inst=89.7s`) | **`72.17%`** | `1 / 10k` | `429.50s` | `-14.22%` | `270.22s` | `-21.87%` | `382.48s` | `-15.67%` | `16.73%` |
| **`BUNDLE=10` @ 8t** (`1,289` txs) | `serial` | — | — | `327.20s` | — | `192.92s` | — | `270.57s` | — | `32.66%` |
| **`BUNDLE=10` @ 8t** | `v6` (whole-block fallback) | `56.40%` | `718 / 1k` | `335.85s` | `-2.58%` | `201.40s` | `-4.21%` | `280.52s` | `-3.55%` | `32.71%` |
| **`BUNDLE=10` @ 8t** | `v7` (`inst=68.7s`) | **`65.62%`** | **`4 / 1k`** | `384.89s` | `-14.99%` | `249.00s` | `-22.52%` | `329.21s` | `-17.81%` | `32.70%` |
| **`BUNDLE=10` @ 8t** | **`100%` oracle (BAL)** | `100.0%` | `0` | **`274.15s`** | **`+19.35%`** | **`140.80s`** | **`+37.02%`** | **`218.50s`** | **`+23.83%`** | **`28.77%`** |
| **`BUNDLE=50` @ 8t** (`6,446` txs) | `serial` | — | — | `302.19s` | — | `189.12s` | — | `252.25s` | — | `35.62%` |
| **`BUNDLE=50` @ 8t** | `v6` (whole-block fallback) | `53.59%` | `199 / 200` | `314.96s` | `-4.05%` | `199.14s` | `-5.03%` | `263.60s` | `-4.31%` | `35.64%` |
| **`BUNDLE=50` @ 8t** | `v6 + Pillar 1` (`inst=5.5s`) | `54.73%` | **`4 / 200`** | `310.26s` | `-2.60%` | `195.74s` | `-3.38%` | `258.99s` | `-2.60%` | `35.62%` |
| **`BUNDLE=50` @ 8t** | `v7` (`inst=56.5s`) | `62.00%` | **`4 / 200`** | `360.10s` | `-16.08%` | `244.18s` | `-22.55%` | `308.63s` | `-18.27%` | `35.62%` |
| **`BUNDLE=50` @ 8t** | `v7 + dyn` (`promoted=173.8k`) | **`75.48%` eff.** | **`4 / 200`** | `357.84s` | `-15.55%` | `243.17s` | `-22.23%` | `307.34s` | `-17.92%` | `35.61%` |
| **`BUNDLE=50` @ 8t** | **`100%` oracle (BAL)** | `100.0%` | `0` | **`239.07s`** | **`+26.40%`** | **`124.13s`** | **`+52.36%`** | **`188.10s`** | **`+34.10%`** | **`27.41%`** |
| **`BUNDLE=50` @ 12t** (`6,446` txs) | `serial` | — | — | `303.24s` | — | `190.62s` | — | `252.73s` | — | `35.62%` |
| **`BUNDLE=50` @ 12t** | **`100%` oracle (BAL)** | `100.0%` | `0` | **`235.36s`** | **`+28.84%`** | **`122.54s`** | **`+55.56%`** | **`185.34s`** | **`+36.36%`** | **`27.38%`** |

- **Independently Reusable Components Built & Verified (`815 / 815` unit/differential tests, `0` soundness violations, exact mainnet state roots):**
  1. **`ParallelCommitSystem` + Pillar 1** (`O(touched_addrs)` guard indexing + per-tx demotion, `-98%` to `-99.4%` fallbacks): production-ready for **EIP-7928 Block-Level Access Lists (BALs)** or proposer-supplied footprints.
  2. **`--superblock-bundle` Benchmark Harness** (ported from Draft PR `#2079`): exact per-sub-block gas and end-of-superblock mainnet state-root verification for Monad-scale benchmarking on Ethereum history.
  3. **`v7` Generic EVM Static Footprint Analyzer** (`72.17%` mainnet coverage, `0` violations across `1,289,242` txs): directly usable for **speculative async state/code pre-warming** or **conflict-aware tx-pool scheduling**, where missing `~28%` of dynamic DeFi/MEV txs degrades recall gracefully rather than creating global commit barriers.

### Branch Map (`aa755/monad`)

| Branch | Base / Lineage | Contents |
|---|---|---|
| `aa755/parallel-commit-base-relaxed` | `main` + `#2810` + `#2850` + `#1966` | Serial relaxed-merge baseline for clean diffs & A/B benchmarking. |
| `aa755/parallel-commit-oracle` | Stacked on `base-relaxed` (`8` commits) | Clean `ParallelCommitSystem` (4-tag `(R, W)` DAG, lock-free wait latch, deferred fee sink, zero-copy mmap BAL/ideal oracle). No static analyzer. |
| `aa755/parallel-commit-static-v7` | Stacked on `oracle` (`16` commits) | Full stack: Static Footprint Analyzer `v1`–`v7` (Pillar 1/2/3), `--superblock-bundle`, `815/815` tests, and this report (`docs/parallel_commit_experiments_report.md`). |

---

## 1. Background & Code Review of `monad#1071`

[monad#1071](https://github.com/category-labs/monad/pull/1071) (`aa755/parRetriesStaticAlloc`) addressed an Amdahl's-law bottleneck in Monad's optimistic execution engine: while initial speculative execution runs in parallel across fibers, **validation (`BlockState::can_merge`), state commits (`BlockState::merge`), and conflict re-executions (`StartRetry`) were strictly serialized** in transaction index order (`0, 1, ..., N-1`).

### Historical Context (Early 2025 Benchmarks)

| Benchmark Setup | Block Range | Footprint Source | Baseline TPS | Parallel Commit TPS | Gain | Key Observation |
|---|---|---|---:|---:|---:|---|
| Early Mainnet (SSD) | `0 .. 1M` | Static analysis (constants) | `957` | `998` | `+4.21%` | Simple transfers & flat contracts dominate; high static coverage. |
| DeFi Era (Jan '25) | `12M .. 12.08M` (`80,680` blks) | Static analysis (constants) | `3,476` | `3,511` | `+1.01%` | Only predicted `39.1%` of txs (`~75%` plain ETH transfers). |
| DeFi Era (`parRetriesExpr`) | `12M .. 12.01M` | Static + `CALLDATA` exprs | — | — | `+0.7%` cov. | Reversed `SHL`/`SHR` operands broke Solidity `>= 0.8` address decoding. |
| DeFi Era (Jan '25) | `12M .. 12.08M` | Ideal (recorded) footprints | `3,483` | `3,668` | `+5.32%` | Headroom confirmed; retries also dropped `-0.56%`. |
| DeFi Era (Apr '25 rebase) | `12M .. 12.08M` | Ideal footprints | `5,908` | `6,664` | `+12.79%` | Faster speculative execution doubled the serial commit fraction. |
| Stacked on Relaxed Merge (`#908`) | `12M .. 12.08M` | Ideal footprints | `~6,020` | `~6,455` | `+6.6%–8.3%` | Proved parallel commits/retries are complementary to relaxed merge. |

### Critical Bugs Found in `monad#1071` (All Fixed in This Revival)

1. **Missing Read-Set Opcodes Violating Serializability:** `STATICCALL`, `BALANCE`, `EXTCODESIZE`, `EXTCODECOPY`, `EXTCODEHASH`, `SELFDESTRUCT` beneficiary, and Berlin+ `DELEGATECALL`/`CALLCODE` target warming were omitted or misclassified, allowing out-of-order commits with stale reads or clobbered balances.
2. **Two Post-Merge / Shanghai Bugs (Root Cause of the `18M+3` Bad State Root):**
   - *Post-Merge `miner_reward == 0`:* `if (miner_reward) finalize_block_beneficiary_balance(...)` silently dropped all deferred priority fees from Paris onward (and on Monad).
   - *EIP-3651 coinbase prewarm:* Prewarming `header.beneficiary` inserted it into `state.original_`, making early out-of-order commits write `BENEFICIARY_BALANCE_ABSOLUTE` before `0..i-1` fees existed. Stacking on [#2810](https://github.com/category-labs/monad/pull/2810) + [#2850](https://github.com/category-labs/monad/pull/2850) (`StateHost::access_account` keeping precompiles and EIP-3651 beneficiary out of `State::original_`/`current_`) cleanly eliminates this pollution.
3. **Initially-Dead Beneficiary & EIP-161 Touch Semantics:** Unconditional `account.value().balance` crashed on non-existent pre-block beneficiaries (`std::bad_optional_access`), and unconditional `set_balance` on empty blocks touched dead accounts.
4. **Missing Envelope Footprints & Hardcoded Caps:** Ignored EIP-2930 `access_list`, EIP-7702 `authorization_list`/delegates, Monad stateful precompile `0x1000` (`STAKING_CA`), and had hardcoded `MAX_TRANSACTIONS = 800` and `MAX_BBLOCKS = 1829`.
5. **Cross-Block Use-After-Wakeup Race in `notifyDone`:** Waking `execute_block` before straggler fibers returned from `notifyDone` let old fibers mutate the next block's state after `reset()`. Fixed via a dedicated `active_fibers_` atomic drain counter decremented as the final instruction of each fiber.
6. **Reversed `SHL`/`SHR` & Wrong `DELEGATECALL` Context in `parRetriesExpr`:** `interpretExpression` computed `shift >> value` instead of `value >> shift`, breaking Solidity `>= 0.8` `SHR(96, CALLDATALOAD(...))` address decoding.

---

## 2. Revived `ParallelCommitSystem` Architecture (`M1` & `M1.5 / v4`)

```mermaid
flowchart LR
    subgraph Pre["1. Block Prologue & Prep"]
        H["execute_block_header"] --> B["Snapshot preblock beneficiary"]
        S["recover_senders + authorities"] --> FP["Compute (R_i, W_i) 4-Tag Keys"]
        B --> PCS["ParallelCommitSystem::init(N)"]
        FP --> PCS
    end

    subgraph Exec["2. Parallel Speculative Exec + Parallel Commits/Retries"]
        PCS --> T0["Fiber i: Speculative ExecuteTransaction"]
        T0 --> W["wait_for_conflicts(i): wait only on RAW / WAR / WAW edges"]
        W --> CM{"can_merge_par?"}
        CM -- "Yes" --> EF1["execute_final (record fee delta_i)"]
        CM -- "No (parallel retry)"] --> RT["Re-execute against BlockState"]
        RT --> EF2["execute_final (record fee delta_i)"]
        EF1 --> MP["merge_par + notify_done(i)"]
        EF2 --> MP
    end

    subgraph Post["3. Sequential Epilogue"]
        MP --> DR["Drain barrier (active_fibers == 0)"]
        DR --> FB["Flush deferred fee deltas + cumulative gas"]
        FB --> EP["Withdrawals + block_reward + destruct_touched_dead"]
    end
```

Key architectural upgrades implemented in [parallel_commit_system.hpp](../category/execution/ethereum/parallel_commit_system.hpp), [parallel_commit_system.cpp](../category/execution/ethereum/parallel_commit_system.cpp), [block_state.cpp](../category/execution/ethereum/state2/block_state.cpp), [execute_block.cpp](../category/execution/ethereum/execute_block.cpp), and [execute_transaction.cpp](../category/execution/ethereum/execute_transaction.cpp):

1. **4-Tag 64-Bit `(R_i, W_i)` Conflict Key Encoding (`MFP_RW04` Zero-Copy `mmap`):**
   - `TAG 0` (`SLOT(addr, slot)`): unblocks concurrent ERC-20 / NFT / router storage writes on disjoint slots.
   - `TAG 1` (`ACCT_META(addr)`): existence/`is_dead`, `nonce`, `code_hash`, `incarnation`.
   - `TAG 2` (`ACCT_BAL_RELAXED(addr)`) & `TAG 3` (`ACCT_BAL_EXACT(addr)`): share a 62-bit payload so `canonical_commit_key(k)` merges them in a single commit-DAG lookup while `is_hard_retry_key(k)` distinguishes true `BALANCE`/`SELFBALANCE` `RAW` retry hazards, decoupling `WETH.deposit` (`ACCT_BAL`) from `WETH.transferFrom` (`ACCT_META` + `SLOT` only).
   - Read-After-Read (`R_j ∩ R_i` with neither in `W`) creates **zero** dependency edges.
2. **Lock-Free `WAIT_BIT` + Inline `FiberWaitSlot` & Flat CSR DAG:**
   - Replaced per-tx `boost::fibers::promise`/`future` heap allocations (`14M+` allocs per `100k` blocks) with a lock-free `WAIT_BIT` (`0x8000'0000u`) atomic fast-path + inline `FiberWaitSlot`, a flat CSR dependency graph, and `16`-byte SBO fiber task lambdas (`static_assert(sizeof(task) <= 2 * sizeof(void*))`).
3. **Shared `StateDeltas::const_accessor` Storage-Only Merge + `StartRetry` `relaxed_validation = true`:**
   - Allows concurrent `WETH.deposit` (`ACCT_BAL`) and `WETH.transferFrom` (`SLOT` only) merges without clobbering concurrent balance updates or tripping false account mismatches on retry.
4. **Unconditional Deferred Beneficiary Fee Sink & Full Trait Coverage:**
   - Decouples fee-only `header.beneficiary` credits (across `98.5%` of mainnet txs), flushes fees unconditionally before withdrawals/rewards (fixing Paris+ `miner_reward == 0` and initially-dead fee recipients, e.g., block `18,012,644`), and handles EIP-2930 `access_list`, EIP-7702 `authorization_list`, and Monad `SYSTEM_SENDER` / `STAKING_CA` (`0x1000`).

---

## 3. Single-Block `10k` & `100k` Ceiling & 6-Way Ablation (`18,000,001 .. 18,100,000`)

### Hardware & Benchmark Discipline

- **Machine:** AMD Ryzen 9 7950X (`16C / 32T`, single NUMA node, `128 GB` RAM), CPU frequency pinned at **`4.50 GHz`** (`acpi-cpufreq` `userspace` governor).
- **Storage:** Dedicated raw `1.8 TB` NVMe partition (`/dev/triedb -> /dev/nvme1n1p1`) restored from a single compressed `18000000.archive` checkpoint before every timed run.
- **Toolchain:** `gcc-15` / `g++-15` (`15.2.0`) with `CMAKE_TOOLCHAIN_FILE=category/core/toolchains/gcc-avx2.cmake`.
- **Dataset:** Ethereum mainnet post-Shanghai blocks `18,000,001 .. 18,100,000` (`14,019,580` txs; `10k` slice `18,000,001 .. 18,010,000` has `1,289,242` txs, `151.1B` gas). Validator mode (no `--exec-event-ring`, no `--trace-calls`).
- **Verification:** **Zero state-root, receipt, or header mismatches** across **`420,000+` parallel-committed mainnet blocks** (`58.6M+` txs).

### 3.1 `100,000`-Block 6-Way Ablation (`18,000,001 .. 18,100,000`, `14,019,580` Txs, `--nthreads 4 --nfibers 256`)

| Variant | Commit / Stack | Run | Wall Time | Wall TPS | `ALL` `txe` | `ALL` `tpse` | `ALL` `tot_tps` | `W90k` `tpse` | Retries (`rt`) |
| :--- | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`base_main`** | Vanilla `main` (`93f0b03b5`) | `r1` | `4,059.53s` | `3,453.5` | `2,535.40s` | `5,529.5` | `3,680.6` | `5,712.3` | `99.13%` |
| **`base_2850`** | `main` + `#2810` + `#2850` | `r1/r2` mean | `3,614.26s` | `3,880.7` | `2,135.89s` | `6,568.5` | `4,154.9` | `6,830.4` | `43.57%` |
| **`main_relaxed`** | `main` + `#1966` (no `#2850`) | `r1` | `3,507.71s` | `3,996.8` | `1,988.22s` | `7,051.3` | `4,300.8` | `7,324.2` | `17.94%` |
| **`base_relaxed`** | `#2810` + `#2850` + `#1966` | `r1/r2` mean | `3,448.12s` | `4,065.9` | `1,974.71s` | `7,099.9` | `4,365.4` | `7,412.9` | `16.44%` |
| **`parcommit_2850`** | `#2850` + M1 address ideal | `r1/r2` mean | `3,529.90s` | `3,971.7` | `2,021.37s` | `6,935.7` | `4,251.3` | `7,226.7` | `40.69%` |
| **`parcommit_relaxed`** | `#2850+#1966` + M1 address ideal | `r1/r2` mean | `3,293.70s` | `4,257.1` | `1,815.80s` | `7,723.0` | `4,584.0` | `8,065.1` | `15.40%` |
| **`parcommit_v4_relaxed`** | `#2850+#1966` + M1.5 `v4` 4-tag ideal | `r1/r2` mean | **`3,318.15s`** | **`4,225.5`** | **`1,809.18s`** | **`7,750.8`** | **`4,570.6`** | **`8,045.3`** | **`14.83%`** |

### 3.2 Incremental & Cumulative Ablation Gains (`100k` Blocks)

| Feature / Comparison | Retry Rate (`rt`) | `ALL` `txe` Saved | `ALL` `tpse` Gain | `W90k` `tpse` Gain | Wall TPS Gain |
| :--- | :---: | ---: | ---: | ---: | ---: |
| **`#2850` alone** (`base_2850` vs. `base_main`) | `99.13% → 43.57%` | `-399.5s` | `+18.79%` | `+19.57%` | `+12.37%` |
| **`#1966` alone** (`main_relaxed` vs. `base_main`) | `99.13% → 17.94%` | `-547.2s` | `+27.52%` | `+28.22%` | `+15.73%` |
| **`#1966` on top of `#2850`** (`base_relaxed` vs. `base_2850`) | `43.57% → 16.44%` | `-161.2s` | `+8.09%` | `+8.53%` | `+4.77%` |
| **M1 `parcommit` on `#2850`** (`parcommit_2850` vs. `base_2850`) | `43.57% → 40.69%` | `-114.5s` | `+5.59%` | `+5.80%` | `+2.32%` |
| **M1 `parcommit` on `#2850+#1966`** (`parcommit_relaxed` vs. `base_relaxed`) | `16.44% → 15.40%` | **`-158.9s`** | **`+8.78%`** | **`+8.80%`** | **`+4.67%`** |
| **Full stack vs. vanilla `main`** (`parcommit_relaxed` vs. `base_main`) | `99.13% → 15.40%` | **`-719.6s`** | **`+39.67%`** | **`+41.19%`** | **`+23.23%`** |

*(Note: Testing `--exec-gate` on `10k` blocks reduced retries all the way to **`0.00%`**, but waiting before speculative execution stalled fibers and regressed `10k` wall time from `370.35s` to `388.59s`, confirming speculative execution + parallel retries outperforms gated non-speculative execution.)*

---

## 4. Static Footprint Analyzer Evolution (`v1`–`v6`) Under Strict Snapshot Hygiene

To replace the ideal oracle with live prediction from bytecode + calldata + RAM `DbCache`, we built [static_footprint_analyzer.hpp](../category/execution/ethereum/static_footprint_analyzer.hpp) and [static_footprint_analyzer.cpp](../category/execution/ethereum/static_footprint_analyzer.cpp) directly on top of `monad::vm::compiler::basic_blocks::BasicBlocksIR` and `monad::uint256_t`.

From **`v4.1` onward**, every experiment enforced **strict block-`18,000,000` snapshot hygiene** (`--code-snapshot <snapshots>/18000000/code` with **no `--db`**): zero contracts deployed after block `18,000,000` were pre-baked into the summary file (newly deployed contracts were analyzed online asynchronously only after $\ge 3$ hits), and zero contract addresses or protocol selectors were hardcoded.

### 4.1 Progression Across `v3.4` → `v4.1` → `v5.0`–`v5.3` → `v6`

1. **`v3.4` (`837543e4f`, Two-Stage Kildall + Runtime Concrete Eval):**
   - Stage 1 BFS selector discovery across Solidity `>= 0.5`, `0.4`, Vyper, and Yul dispatchers + 1-CFA return-PC context sensitivity + byte-accurate `SymByte[512]` memory + packed `Keccak256` slices + `PrestateGuard` verification.
   - Stage 2 ran a bounded runtime concrete-calldata interpreter (`execute_concrete_eval`) on `needs_concrete_eval` selectors, achieving `58.11%` coverage on `100k` blocks (`0` violations across `14.02M` txs), **but** cost `71.17s` `inst_time` and caused `6,382` (`6.38%`) whole-block `PrestateGuard` fallbacks.
2. **`v4.1` (`410a42e37`, Pure Phase-1 Variant A `phase1` vs. Variant B `phase1-routers`):**
   - Removed the `1,385`-LOC Stage-2 runtime bytecode interpreter entirely.
   - **Variant A (`phase1`):** Offline expression DAGs + slot-selective `SSTORE` aliasing (`const_written_mask` + `saw_keccak_sstore`). Offline build: `102.2s` on `32` threads (`3.8 GB`), `100k` `inst_time` cut `2.9×` (`71.2s → 24.8s`), fallbacks cut `10.8×` (`6,382 → 591`).
   - **Variant B (`phase1-routers`):** Added RPO min-heap worklist with `Select` (`ITE`) diamond merging (`sortTokens`/`zeroForOne`), `OpaqueSym` + `[lo, hi]` interval propagation, `sym_rel_mem` across `RETURNDATASIZE`-bumped free-memory pointers (`SafeERC20`), per-selector dynamic `address[]` specializations (`371,427` router specs), and `self_multicall_arg_idx` (`634` multicall specs). Offline build: `369.6s` (`4.8 GB`), predicting **`+111,722`** more txs on `100k` (`57.53%` vs. `56.73%`) and winning steady-state `W90k` (`-33.4s` 3-run mean vs. Variant A).
3. **`v5.0`–`v5.3` (`0bdd6e286` / `MSUM_V07`):**
   - **`v5.0`:** Per-account wildcard storage keys (`FP_KEY_TAG_ALL_SLOTS`) so self-contained contracts with dynamic `SLOAD(*)`/`SSTORE(*)` serialize only per-contract rather than becoming block-wide `INF` barriers (`+33,139` txs on `10k`).
   - **`v5.1`:** Opt-in `--dynamic-promotion` (extracting `(R, W)` from completed speculative `State` of `INF` txs): raised parallel-committable rate to `86.02%` on `10k`, but scanning `State` maps on `43.8%` of txs regressed `10k` wall (`379.3s → 387.8s`); kept opt-in (`default = false`).
   - **`v5.2`:** 256-bit 3-valued known-bits domain (`known_zeros`, `known_ones`), Diamond-proxy `forward_prefix_end`, and 128-bit `BoundInt` clamping `solc >= 0.8` checked ABI bounds (`17.3×` more `rspec` hits on `10k`).
   - **`v5.3`:** Path-guarded subcalls (`guard_expr` + rollback of untaken-guard `PrestateGuard`s, unlocking USDT `deprecated` and tax-token buys), pure-revert-sink pruning, dynamic calldata slice forwarding, out-of-RPO subroutine diamond re-queue, and lock-free L1 summary cache. Lifted strict-snapshot `100k` coverage to **`61.15%`** (`8,572,609 / 14,019,580`, **`-795,579` `analysis_inf`** vs. `v4.1b`, `0` violations).
4. **`v6` (`43c240491` / `MSUM_V08`, Pipelined Speculative Exec + Indexed `4.0 GB` Summaries):**
   - Diagnosed why `v5.3` trailed `v4.1b` on `100k` wall time: (i) serial block-start `inst_time + dag_build` stalled all worker threads (`~53s`), (ii) `9.3 GB` `MSUM_V07` linear scan at startup evicted Linux page cache (`+81s` `block_db` misses), and (iii) untrimmed NVMe FTL garbage collection accumulated across back-to-back `60 GB` restores.
   - **Fixes:** (i) Pipelined speculative execution (`DeferDagInitTag` / `finish_deferred_init`): dispatches EVM fibers at `t = 0` while main thread concurrently builds footprints & DAG (bonus: worker reads warm `DbCache`, cutting `cache_miss_inf` by `-23.4%` and raising `100k` coverage to **`61.63%`**); (ii) `MSUM_V08` front-loaded `41.2 MB` offset index + compact `imm` encoding + summary interning shrunk file `9.3 GB → 4.0 GB`, cold startup **`10.2s → 0.068s` (`150×` faster)**, and `10k` peak RSS **`19.0 GB → 10.9 GB`**; (iii) zero-malloc in-place `TxFootprint` reuse + symmetric `/usr/sbin/blkdiscard /dev/nvme1n1p1` + `POSIX_FADV_DONTNEED` before every timed run.

### 4.2 Strict-Snapshot Coverage Evolution (`18,000,000` Code Snapshot Only, `NO --db`)

| Version | Window | Summary Size | Cold Load | Finite Predicted | `rspec` (Routers / `multicall`) | `wcard` (Wildcard) | `cache_miss_inf` | `analysis_inf` | `inst_time` | Violations |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| **`v4.1a` (`phase1`)** | `10k` | `3.8 GB` | `~4.1s` | `681,129` (`52.83%`) | `0` | `0` | `31,807` | `576,306` | `2.01s` | **`0`** |
| **`v4.1b` (`phase1-routers`)** | `10k` | `4.8 GB` | `~5.2s` | `691,424` (`53.63%`) | `244` | `0` | `32,126` | `565,692` | `2.79s` | **`0`** |
| **`v5.3` (`MSUM_V07`)** | `10k` | `9.3 GB` | `~10.2s` | `737,527` (`57.21%`) | `12,877` | `33,641` | `59,724` | `491,991` | `3.54s` | **`0`** |
| **`v6` (`MSUM_V08 + pipe`)** | `10k` | **`4.0 GB`** | **`0.068s`** | **`749,310` (`58.12%`)** | `14,672` | `34,904` | `45,890` | `494,042` | `~6s` *(overlapped)* | **`0`** |
| **`v4.1a` (`phase1`)** | `100k` | `3.8 GB` | `~4.1s` | `7,953,720` (`56.73%`) | `0` | `0` | `197,326` | `5,868,534` | `24.75s` | **`0`** |
| **`v4.1b` (`phase1-routers`)** | `100k` | `4.8 GB` | `~5.2s` | `8,065,463` (`57.53%`) | `8,668` | `0` | `207,205` | `5,746,933` | `33.69s` | **`0`** |
| **`v5.3` (`MSUM_V07`)** | `100k` | `9.3 GB` | `~10.2s` | `8,572,609` (`61.15%`) | `141,185` | `383,064` | `495,617` | `4,951,354` | `45.88s` | **`0`** |
| **`v6` (`MSUM_V08 + pipe`)** | `100k` | **`4.0 GB`** | **`0.068s`** | **`8,640,467` (`61.63%`)** | **`157,537`** | **`396,802`** | **`379,434`** | `4,999,679` | *(overlapped)* | **`0`** |

### 4.3 Clean `blkdiscard`-Trimmed Single-Block Interleaved Sweep (`v6` vs. `v4.1b` vs. `base_relaxed`, `--nthreads 4 --nfibers 256`)

| Window | Configuration | Run | Run Wall | Startup+Run | Wall TPS | `ALL` `txe` | `ALL` `cmt` | `ALL` `tot` | Warm `txe` (`tpse`) |
| :---: | :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `10k` | **`base_relaxed`** *(trimmed serial)* | `r1` | `368.42s` | `368.42s` | `3,499.4` | `211.13s` | `88.94s` | `322.54s` | `93.09s` (`6,983.9`) |
| `10k` | **`v4.1b`** *(trimmed interleaved)* | `mean(r1,r2)` | `378.20s` | `383.41s` | `3,408.9` | `222.02s` | `89.07s` | `332.74s` | `100.80s` (`6,454.9`) |
| `10k` | **`v6`** *(trimmed interleaved)* | `mean(r1,r2)` | **`369.84s`** | **`369.92s`** | **`3,485.9`** | **`213.13s`** | `89.54s` | **`324.51s`** | **`94.28s` (`6,895.3`)** |
| `100k` | **`base_relaxed`** *(trimmed)* | `r1` | `3,443.51s` | `3,443.51s` | `4,071.3` | `1,878.18s` | `1,021.56s` | `3,129.13s` | `1,662.03s` (`7,659.5`) |
| `100k` | **`v4.1b`** *(trimmed interleaved)* | `mean(r1,r2)` | `3,485.77s` | `3,491.31s` | `4,021.9` | `1,941.57s` | `1,006.01s` | `3,175.51s` | `1,715.65s` (`7,420.1`) |
| `100k` | **`v6`** *(trimmed interleaved)* | `mean(r1,r2)` | **`3,423.40s`** | **`3,423.47s`** | **`4,095.2`** | **`1,869.63s`** | `1,014.60s` | **`3,112.36s`** | **`1,650.79s` (`7,711.6`)** |
| `100k` | **`v6`** *(3-run trimmed mean `r0..r2`)* | `mean(r0..r2)` | **`3,404.59s`** | **`3,405.39s`** | **`4,117.8`** | **`1,864.40s`** | `1,008.10s` | **`3,099.38s`** | **`1,646.38s` (`7,732.3`)** |
| `100k` | **`parcommit_v4_relaxed`** *(100% oracle)* | `mean(r1,r2)` | **`3,318.15s`** | **`3,320.29s`** | **`4,225.5`** | **`1,809.18s`** | `1,029.93s` | **`3,067.68s`** | **`1,582.85s` (`8,045.3`)** |

**Takeaway on single ETH blocks (`140` txs/block):** `v6` swept `v4.1b` `4-for-4` across both `10k` and `100k`, and edged out trimmed serial `base_relaxed` by **`+1.1%` wall (`-38.9s` on `100k` 3-run mean)**. However, even the `100%` ideal oracle only gained `+3.8%` wall on `140`-tx ETH blocks because MPT `cmt` (`~1,010s`) and small block parallelism masked the commit frontier. Stratifying our `W90k` single-block logs by tx count revealed a sharp inflection above `200–500` txs/block (reaching `+20.95%` `txe` for `v6` and `+43.26%` `txe` for `oracle` on `501–2,000`-tx ETH blocks) — motivating the Monad-scale superblock study next.

---

## 5. Monad-Scale Superblock Scaling Study (`BUNDLE=10` & `BUNDLE=50` at `4`, `8`, `12` Threads)

### 5.1 Methodology (Porting Maged Michael's Draft PR `#2079`)

Single Ethereum blocks (`18,000,001 .. 18,100,000`) average **`140.2` txs / `15.1M` gas** (`p50 = 132` txs) — roughly **`10×` smaller** than a full post-MIP-12 Monad block (`150M–200M` gas, `~1,000–2,000` txs). To evaluate parallel commit faithfully at Monad scale, we ported Maged Michael's superblock methodology (`origin/mm_superblock`, Draft PR `#2079`) onto our `v6` + `base_relaxed` stack as `--superblock-bundle K` (`1..256`, default `1`, commit `c7ac6f892`):

1. **Exact Mainnet Verification ([block_hash_buffer.hpp](../category/execution/ethereum/block_hash_buffer.hpp), [trie.cpp](../category/mpt/trie.cpp), [runloop_ethereum.cpp](../category/execution/runloop/runloop_ethereum.cpp)):**
   - Raised `BlockHashBuffer::N` from `256` to `512` so `256`-block `BLOCKHASH` lookback plus up to `256` preloaded sub-block hashes never wrap.
   - Ported empty-subtrie deletion handling and `fast_forward_next_version` in `category/mpt/trie.cpp`, plus relaxed `TrieDb::finalize` for `block_number >= latest_finalized`.
   - Asserted **exact per-sub-block `cumulative_gas_used == blocks[j].header.gas_used`** on every sub-block and **exact Ethereum mainnet `db.state_root() == last_block.header.state_root`** at every superblock boundary (while keeping `CommitBuilder` honestly Merkleizing all `K` blocks' receipts, txs, and withdrawals).
2. **Sound Multi-Beneficiary Parallel Superblock Execution:**
   - Extended `BlockState`, `ParallelCommitSystem`, `StaticFootprintAnalyzer`, and `ExecuteTransaction` for **per-tx multi-beneficiary deferred priority fees** (so normal txs across `K` sub-blocks with different builders never serialize on `coinbase`, while any tx touching any superblock beneficiary synchronizes cleanly) plus **synthetic per-sub-block withdrawal/epilogue DAG nodes** (`wrap_idx(j)` with `writes = withdrawals[j]`), letting sub-blocks `0 .. K-1` execute and commit concurrently.
   - Fixed a bounded-channel deadlock in `pipeline_dag` when `total_nodes > FiberGroup::channel_` (`1024`), replaced `O(buckets)` `sc.key_map.clear()` on every `inf` tx with `O(1)` epoch stamps (**`22.5×` faster** superblock DAG build: `586.7 ms → 26.1 ms` on `1k` `BUNDLE=50`), and replaced `serial_fallback` `notify_all()` broadcasts with point-to-point `commit_waiters_[next]` wakeups.

### 5.2 Complete `16 / 16` Clean `blkdiscard`-Trimmed `10,000`-Block Superblock Results

Every run was preceded by `/usr/sbin/blkdiscard /dev/nvme1n1p1`, `monad-mpt --restore` from `18000000.archive`, `POSIX_FADV_DONTNEED` on archive/summary/ideal files, `sync`, and `sleep 10`. All runs executed the exact same `10,000` ETH blocks (`1,289,242` txs, `151.1B` gas) and verified **100% exact Ethereum mainnet state roots** at every superblock boundary (`verify_b10_t4_v6` also confirmed **`soundness_violations = 0`** across all `1,289,242` txs). Note that `wall - tot ≈ 50–58s` is single-threaded `block_db` RLP disk loading outside block execution; `tot = sr + txe + cmt` is true validator block-processing latency.

| Bundle / Threads | Mode | Wall (s) | Wall TPS | vs. Serial Wall | `txe` (s) | `tpse` | vs. Serial `txe` | `cmt` (s) | `tot` (s) | vs. Serial `tot` | Retry `rt%` | Warm `W9k` `txe` (vs. Serial) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`1blk` @ 4t** (`140` txs, ref) | `serial` (`base_relaxed`) | `368.42s` | `3,499` | — | `211.13s` | `6,106` | — | `88.94s` | `322.54s` | — | `16.38%` | `188.58s` (—) |
| **`1blk` @ 4t** (ref) | `v6` (`58.1%` static, 2-run mean) | `369.84s` | `3,486` | `-0.39%` | `213.13s` | `6,049` | `-0.94%` | `89.54s` | `324.51s` | `-0.61%` | `16.70%` | `190.47s` (`-0.99%`) |
| **`1blk` @ 4t** (`100k` ref) | `100%` oracle (BAL) | `3,318.15s` | `4,225` | `+3.78%` | `1,809.18s` | `7,749` | `+3.81%` | `1,029.9s` | `3,067.7s` | `+2.00%` | `14.83%` | — |
| **`BUNDLE=10` @ 4t** (`1,289` txs, `151M` gas) | `serial` | `347.36s` | `3,712` | — | `203.88s` | `6,324` | — | `67.39s` | `290.20s` | — | `27.25%` | `182.74s` (—) |
| **`BUNDLE=10` @ 4t** | `v6` (`56.21%` static) | `352.93s` | `3,653` | `-1.58%` | `210.79s` | `6,116` | `-3.28%` | `67.23s` | `296.90s` | `-2.26%` | `27.30%` | `188.23s` (`-2.91%`) |
| **`BUNDLE=10` @ 4t** | **`100%` oracle (BAL)** | **`285.30s`** | **`4,519`** | **`+21.75%`** | **`145.99s`** | **`8,831`** | **`+39.66%`** | `65.42s` | **`229.94s`** | **`+26.21%`** | **`24.21%`** (`-3.04pp`) | **`129.65s` (`+40.95%`)** |
| **`BUNDLE=10` @ 8t** (`512` fibers) | `serial` | `327.20s` | `3,940` | — | `192.92s` | `6,683` | — | `65.84s` | `270.57s` | — | `32.66%` | `171.60s` (—) |
| **`BUNDLE=10` @ 8t** | `v6` (`56.40%` static) | `335.85s` | `3,839` | `-2.58%` | `201.40s` | `6,401` | `-4.21%` | `67.32s` | `280.52s` | `-3.55%` | `32.71%` | `178.75s` (`-4.00%`) |
| **`BUNDLE=10` @ 8t** | **`100%` oracle (BAL)** | **`274.15s`** | **`4,703`** | **`+19.35%`** | **`140.80s`** | **`9,156`** | **`+37.02%`** | `65.90s` | **`218.50s`** | **`+23.83%`** | **`28.77%`** (`-3.89pp`) | **`124.46s` (`+37.88%`)** |
| **`BUNDLE=50` @ 4t** (`6,446` txs, `755M` gas) | `serial` | `316.21s` | `4,077` | — | `195.81s` | `6,584` | — | `51.56s` | `265.40s` | — | `28.50%` | `175.37s` (—) |
| **`BUNDLE=50` @ 4t** | `v6` (`53.53%` static) | `325.07s` | `3,966` | `-2.72%` | `204.85s` | `6,294` | `-4.41%` | `51.46s` | `274.28s` | `-3.24%` | `28.51%` | `182.66s` (`-3.99%`) |
| **`BUNDLE=50` @ 4t** | **`100%` oracle (BAL)** | **`254.96s`** | **`5,057`** | **`+24.02%`** | **`135.77s`** | **`9,496`** | **`+44.22%`** | `51.06s` | **`204.68s`** | **`+29.66%`** | **`23.53%`** (`-4.97pp`) | **`120.73s` (`+45.26%`)** |
| **`BUNDLE=50` @ 8t** (`512` fibers) | `serial` | `302.19s` | `4,266` | — | `189.12s` | `6,817` | — | `51.95s` | `252.25s` | — | `35.62%` | `168.30s` (—) |
| **`BUNDLE=50` @ 8t** | `v6` (`53.59%` static) | `314.96s` | `4,093` | `-4.05%` | `199.14s` | `6,474` | `-5.03%` | `53.07s` | `263.60s` | `-4.31%` | `35.64%` | `176.60s` (`-4.70%`) |
| **`BUNDLE=50` @ 8t** | `v6 + dyn` (`236.9k` promoted, `4` fb) | `322.48s` | `3,998` | `-6.29%` | `207.27s` | `6,220` | `-8.76%` | `52.56s` | `271.37s` | `-7.05%` | `35.62%` | `183.96s` (`-8.51%`) |
| **`BUNDLE=50` @ 8t** | **`100%` oracle (BAL)** | **`239.07s`** | **`5,393`** | **`+26.40%`** | **`124.13s`** | **`10,386`** | **`+52.36%`** | `52.86s` | **`188.10s`** | **`+34.10%`** | **`27.41%`** (`-8.21pp`) | **`109.81s` (`+53.26%`)** |
| **`BUNDLE=50` @ 12t** (`512` fibers) | `serial` | `303.24s` | `4,252` | — | `190.62s` | `6,763` | — | `52.81s` | `252.73s` | — | `35.62%` | `169.53s` (—) |
| **`BUNDLE=50` @ 12t** | **`100%` oracle (BAL)** | **`235.36s`** | **`5,478`** | **`+28.84%`** | **`122.54s`** | **`10,521`** | **`+55.56%`** | `53.65s` | **`185.34s`** | **`+36.36%`** | **`27.38%`** (`-8.24pp`) | **`108.27s` (`+56.58%`)** |

### 5.3 Multi-Core Scaling (`4t → 8t → 12t` on `BUNDLE=50`)

| Configuration | `4t → 8t` `txe` | `4t → 8t` `tot` | `4t → 12t` `txe` | `4t → 12t` `tot` |
|---|---:|---:|---:|---:|
| **`BUNDLE=50` Serial Commit** | `+3.54%` | `+5.21%` | `+2.72%` *(regresses past 8t)* | `+5.01%` |
| **`BUNDLE=50` Parallel Commit (`100%` oracle / BAL)** | **`+9.38%`** | **`+8.81%`** | **`+10.80%`** *(**4× better scaling**)* | **`+10.43%`** |

At Monad-scale block sizes, serial retries surge from `16.4% → 27.3% → 35.6%` while MPT `cmt` amortizes from `88.9s → 66s → 52s`, making the single-threaded serial commit/retry frontier the dominant bottleneck. Under `100%` upfront footprints (`oracle`), parallel commits & retries push `tpse` past **`10,521` tx/s** on 12 cores while serial commit stalls at `6,763` tx/s.

---

## 6. Static Footprint `v7`: Per-Tx Guard Demotion, Bounded `ALL_SLOTS`, & Concrete-Calldata `AbstractPE`

To test whether substantially smarter generic EVM static analysis — plus fixing `v6`'s whole-block `PrestateGuard` fallback pathology on superblocks — could close the gap toward `100%` oracle (BAL), and to build independently useful EVM static-analysis primitives, we implemented and verified **`--static-mode v7`** (commit `628a09fa6`, zero hardcoded addresses or protocol selectors).

### 6.1 Three Architectural Pillars

1. **Pillar 1 — Static-DAG Per-Tx `PrestateGuard` Demotion + `O(touched_addrs)` Guard Checking ([parallel_commit_system.hpp](../category/execution/ethereum/parallel_commit_system.hpp), [parallel_commit_system.cpp](../category/execution/ethereum/parallel_commit_system.cpp), [execute_transaction.cpp](../category/execution/ethereum/execute_transaction.cpp)):**
   - Previously, in static-DAG mode, any single invalidated `PrestateGuard` forced the entire remaining superblock into `serial_fallback` (`653–718 / 1,000` on `BUNDLE=10`, `199 / 200` on `BUNDLE=50`), and guard verification scanned `O(active_guards)` on every tx commit.
   - Added per-address guard indexing (`O(state.current().size())` checks) and targeted per-tx demotion (`demote_tx_to_serial_barrier`) affecting only the txs dependent on a tripped guard.
   - Cut `BUNDLE=50` fallbacks **`199 / 200 → 4 / 200` (`-98.0%`)**, `BUNDLE=10` fallbacks **`653–718 / 1,000 → 4 / 1,000` (`-99.4%`)**, and `1blk` fallbacks to **`1 / 10,000`**.
2. **Pillar 2 — Bounded-Callee `ALL_SLOTS(contract)` Propagation ([static_footprint_analyzer.hpp](../category/execution/ethereum/static_footprint_analyzer.hpp), [static_footprint_analyzer.cpp](../category/execution/ethereum/static_footprint_analyzer.cpp)):**
   - Replaced Stage-1 loop poison (`INF`) with bounded `ALL_SLOTS(contract)` widening + loop-selector preservation + relaxed `dispatch_subcall`, and separated `all_keccak_dirty_accts` from `all_storage_dirty_accts` (exempting flat slots `< 65536` and preimage-free standard EIP-1967 / EIP-1822 / ZeppelinOS proxy slots from unknown keccak mapping writes while still tracking exact writes via `dirty_slots`).
   - Strict block-`18,000,000` code-snapshot offline build (`static_summaries_v7_18m_snap.bin`, **`3.5 GiB`**, `NO --db`): `1,030,739` contracts, **`17,062,810 / 18,394,534` (`92.76%`)** `template_finite` selectors, **`2,265,377`** bounded wildcard selectors.
3. **Pillar 3 — Generic Concrete-Calldata Abstract Partial Evaluator (`AbstractPE`, `--static-mode v7`):**
   - Bitmask abstract domain (`AbsVal{val, mask, is_keccak_top}`) over compiler IR with `O(1)` `pc_to_bid` jumpdest lookup, forward in-place stepping + bounded concrete back-edge unrolling (`<= 6`), stack-aware pure-revert lookahead pruning (`--via-ir` custom errors), pure precompiles (`0x01..0x04`), Solidity 0.8 `ret_len == 0` `RETURNDATACOPY` return capture, sound intra-frame and downward across-frame `SSTORE`→`SLOAD` / `TSTORE`→`TLOAD` value forwarding (`lockedBy` / reentrancy locks / Permit2), per-tx `failed_pe_calls` memoization, and a sound per-block hopeless-selector circuit breaker (`fail >= 6 && ok * 8 < fail`).
   - Also caught and fixed a latent `self_multicall_arg_idx` soundness bug exposed by EIP-2535 Diamond proxies (`0xac9650d8`): `address(this).delegatecall(slice)` now routes back through `dispatch_subcall(DelegateCall, fctx.self_addr, ...)` instead of invoking the `MulticallFacet` directly (`6 / 1.29M` violations → **`0`**).

### 6.2 Verification Gate

- **Unit & Differential Tests:** **`815 / 815` passing** across all 4 suites (`226` [parallel_commit_test.cpp](../category/execution/ethereum/parallel_commit_test.cpp) — including `38` new cross-trait revision instantiations of `StaticV7CommandVmRouterLockedByTickLoopAndCallbackDifferential` and `StaticV7DiamondProxyAndStaticCallReturnCaptureDifferential` — `80` `execute_block_test`, `140` `execute_transaction_test`, `369` `state_tracer_test`).
- **Live Mainnet Soundness Gate (`BUNDLE=10 @ 8t`, `18,000,001 .. 18,010,000`, `1,289,242` txs):** `1,000 / 1,000` superblocks passed exact Ethereum mainnet `state_root` and per-sub-block `gas_used` with **`soundness_violations = 0`** (`predicted = 846,026 / 1,289,242 = 65.62%`, `pe = 112,874`, `wcard = 72,755`, `fallbacks = 4 / 1,000`).
- **All `8 / 8` clean `blkdiscard`-trimmed `v7` runs** passed with zero soundness violations and 100% exact Ethereum mainnet state roots.

### 6.3 Clean `blkdiscard`-Trimmed `10,000`-Block `v7` Benchmark Suite (`18,000,001 .. 18,010,000`)

| Bundle / Threads | Mode | Predicted | `inst` (s) | Fallbacks | Wall (s) | vs. Serial Wall | `txe` (s) | vs. Serial `txe` | `cmt` (s) | `tot` (s) | Retry `rt%` | Warm `W9k` `txe` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`1blk` @ 4t** (`140` txs) | `serial` (`base_relaxed`) | — | — | — | `368.42s` | — | `211.13s` | — | `88.94s` | `322.54s` | `16.38%` | `188.58s` |
| **`1blk` @ 4t** | `v6` (2-run mean) | `58.1%` | `~6s` | — | `369.84s` | `-0.39%` | `213.13s` | `-0.94%` | `89.54s` | `324.51s` | `16.70%` | `190.47s` |
| **`1blk` @ 4t** | **`v7`** (`pe=164,699`, `wcard=87,769`) | **`72.17%`** (`+14.1pp`) | `89.67s` | `1 / 10k` | `429.50s` | `-14.22%` | `270.22s` | `-21.87%` | `89.99s` | `382.48s` | `16.73%` | `240.95s` |
| **`BUNDLE=10` @ 4t** | `serial` | — | — | — | `347.36s` | — | `203.88s` | — | `67.39s` | `290.20s` | `27.25%` | `182.74s` |
| **`BUNDLE=10` @ 4t** | `v6` (old) | `56.21%` | `6.31s` | `653 / 1k` | `352.93s` | `-1.58%` | `210.79s` | `-3.28%` | `67.23s` | `296.90s` | `27.30%` | `188.23s` |
| **`BUNDLE=10` @ 4t** | **`v7`** (`pe=102,956`, `wcard=67,871`) | **`64.52%`** (`+8.3pp`) | `68.97s` | `4 / 1k` | `400.48s` | `-13.26%` | `259.36s` | `-21.39%` | `66.95s` | `344.81s` | `27.27%` | `230.65s` |
| **`BUNDLE=10` @ 4t** | `100%` oracle (BAL) | `100.0%` | `0.00s` | `0` | **`285.30s`** | **`+21.75%`** | **`145.99s`** | **`+39.66%`** | `65.42s` | **`229.94s`** | **`24.21%`** | **`129.65s`** |
| **`BUNDLE=10` @ 8t** | `serial` | — | — | — | `327.20s` | — | `192.92s` | — | `65.84s` | `270.57s` | `32.66%` | `171.60s` |
| **`BUNDLE=10` @ 8t** | `v6` (old) | `56.40%` | `6.65s` | `718 / 1k` | `335.85s` | `-2.58%` | `201.40s` | `-4.21%` | `67.32s` | `280.52s` | `32.71%` | `178.75s` |
| **`BUNDLE=10` @ 8t** | **`v7`** (`pe=112,815`, `wcard=72,735`) | **`65.62%`** (`+9.2pp`) | `68.67s` | `4 / 1k` | `384.89s` | `-14.99%` | `249.00s` | `-22.52%` | `68.32s` | `329.21s` | `32.70%` | `219.90s` |
| **`BUNDLE=10` @ 8t** | `100%` oracle (BAL) | `100.0%` | `0.00s` | `0` | **`274.15s`** | **`+19.35%`** | **`140.80s`** | **`+37.02%`** | `65.90s` | **`218.50s`** | **`28.77%`** | **`124.46s`** |
| **`BUNDLE=50` @ 4t** | `serial` | — | — | — | `316.21s` | — | `195.81s` | — | `51.56s` | `265.40s` | `28.50%` | `175.37s` |
| **`BUNDLE=50` @ 4t** | `v6` (old) | `53.53%` | `6.92s` | `199 / 200` | `325.07s` | `-2.72%` | `204.85s` | `-4.41%` | `51.46s` | `274.28s` | `28.51%` | `182.66s` |
| **`BUNDLE=50` @ 4t** | **`v7`** (`pe=92,678`, `wcard=60,801`) | **`61.62%`** (`+8.1pp`) | `56.93s` | `4 / 200` | `375.13s` | `-15.71%` | `252.81s` | `-22.55%` | `52.40s` | `323.75s` | `28.48%` | `225.02s` |
| **`BUNDLE=50` @ 4t** | `100%` oracle (BAL) | `100.0%` | `0.00s` | `0` | **`254.96s`** | **`+24.02%`** | **`135.77s`** | **`+44.22%`** | `51.06s` | **`204.68s`** | **`23.53%`** | **`120.73s`** |
| **`BUNDLE=50` @ 8t** | `serial` | — | — | — | `302.19s` | — | `189.12s` | — | `51.95s` | `252.25s` | `35.62%` | `168.30s` |
| **`BUNDLE=50` @ 8t** | `v6` (old, whole-block fallback) | `53.59%` | `6.65s` | `199 / 200` | `314.96s` | `-4.05%` | `199.14s` | `-5.03%` | `53.07s` | `263.60s` | `35.64%` | `176.60s` |
| **`BUNDLE=50` @ 8t** | **`v6 + Pillar 1`** (`demoted=2,848`) | `54.73%` | `5.47s` | **`4 / 200`** | `310.26s` | `-2.60%` | `195.74s` | `-3.38%` | `51.83s` | `258.99s` | `35.62%` | `173.52s` |
| **`BUNDLE=50` @ 8t** | **`v7`** (`pe=95,434`, `wcard=62,016`) | **`62.00%`** (`+8.4pp`) | `56.47s` | `4 / 200` | `360.10s` | `-16.08%` | `244.18s` | `-22.55%` | `52.87s` | `308.63s` | `35.62%` | `216.35s` |
| **`BUNDLE=50` @ 8t** | **`v7 + dyn`** (`promoted=173,793`) | **`75.48%` eff.** | `56.58s` | `4 / 200` | `357.84s` | `-15.55%` | `243.17s` | `-22.23%` | `52.50s` | `307.34s` | **`35.61%`** | `215.24s` |
| **`BUNDLE=50` @ 8t** | `100%` oracle (BAL) | `100.0%` | `0.00s` | `0` | **`239.07s`** | **`+26.40%`** | **`124.13s`** | **`+52.36%`** | `52.86s` | **`188.10s`** | **`27.41%`** | **`109.81s`** |

### 6.4 Conclusive Analysis: Why Static Analysis Hits a Structural Wall for Parallel Commit

1. **Pillar 1 Worked Exactly As Designed (`v6 old → v6 + Pillar 1`):** Eliminated `98.0%` of `BUNDLE=50` fallbacks (`199/200 → 4/200`), saving `-4.70s` wall (`314.96s → 310.26s`) and `-3.40s` `txe` (`199.14s → 195.74s`).
2. **Pillar 2 + Pillar 3 (`v7`) Substantially Lifted Pure Static Coverage:** Single-block coverage jumped **`58.1% → 72.17%` (`+14.1 pp`)**, `BUNDLE=10` jumped **`56.4% → 65.62%` (`+9.2 pp`)**, `BUNDLE=50` jumped **`53.6% → 62.00%` (`+8.4 pp`)** (and **`75.48%`** effective non-barrier txs with `--dynamic-promotion`), cutting `analysis_inf` by `38%–50%` with zero soundness violations.
3. **The Barrier-Spacing Law ($1 / p_{\text{inf}}$):** Even at `75.48%` combined non-barrier coverage (`v7 + dyn`), the remaining `24.52%` complex DeFi/AMM/MEV transactions (whose target pools and tick walks depend on runtime `SLOAD(reserves)` / `sqrtPriceX96` math) insert a global commit barrier every **`4.08` transactions**. That pins `imm_unblocked` at **`0.02%`** (vs. **`22.51%`** for `oracle`) and leaves retries completely unchanged (**`35.61%`** vs. serial **`35.62%`**, whereas `oracle` drops to **`27.41%`**).
4. **The Analysis-Cost Wall:** `AbstractPE` adds `56.5–89.7s` of single-threaded `inst_time` across 10k blocks (and in `BUNDLE=50`, worker fibers park on `wait_for_commit_ready()` once the first `512` speculative txs finish, putting `inst_time` directly on the critical path). Crucially, **even subtracting 100% of `inst_time`** (`243.17s - 56.58s = 186.6s` vs. serial `189.12s`, `rt% = 35.61%`), static analysis still cannot unlock the `+52%` `txe` parallel-retry speedup without near-100% upfront footprints (EIP-7928 BALs or proposer-supplied access lists).
5. **Where `v7` & Pillar 1 Remain Independently Valuable:**
   - **Pillar 1 (`O(touched_addrs)` guard indexing + per-tx demotion)** is a low-overhead, zero-violation primitive for guarded speculative execution or BAL validation.
   - **Pillar 2 + Pillar 3 (`v7` analyzer)** provides **`72.2%` zero-violation static footprint recall** on Ethereum mainnet — directly applicable to **speculative async NVMe/TrieDb state pre-warming** or **conflict-aware tx-pool scheduling / block building**, where missing `~28%` of complex txs degrades recall gracefully instead of introducing commit barriers.

---

## 7. Reproducibility & Key Modified Files

### Build & Test Commands

```bash
CC=gcc-15 CXX=g++-15 CMAKE_TOOLCHAIN_FILE=category/core/toolchains/gcc-avx2.cmake \
  ./scripts/configure.sh && ./scripts/build.sh

# Unit & differential verification suites (815 tests total):
./build/test/ethereum_test/parallel_commit_test
./build/test/ethereum_test/execute_block_test
./build/test/ethereum_test/execute_transaction_test
./build/test/ethereum_test/state_tracer_test
```

### Key CLI Flags (`cmd/monad`)

- `--parallel-commit`: Enable `ParallelCommitSystem`.
- `--superblock-bundle K`: Bundle `K` (`1..256`) consecutive Ethereum blocks into one superblock with exact per-sub-block gas & end-of-superblock state-root verification.
- `--build-static-summaries <out.bin> --code-snapshot <snapshots>/18000000/code --static-mode <phase1|phase1-routers|v7>`: Build offline `MSUM_V08` bytecode summary store strictly from a pre-block code snapshot.
- `--static-summaries <in.bin> --static-mode <phase1|phase1-routers|v7>`: Run live static footprint instantiation during block execution.
- `--footprints-in <ideal.bin>` / `--footprints-out <ideal.bin>`: Replay or record zero-copy `mmap` `MFP_RW04` oracle footprints (EIP-7928 BAL ceiling proxy).
- `--dynamic-promotion`: Opt-in post-speculation footprint promotion for `INF` transactions.
- `--verify-live-footprints`: Cross-check every predicted finite footprint against live committed `State` and assert `soundness_violations == 0`.

### Symmetric NVMe Reset Discipline (Before Each Timed Run)

```bash
/usr/sbin/blkdiscard /dev/nvme1n1p1
./build/category/mpt/monad-mpt --storage /dev/triedb --restore <archive>/18000000.archive --yes
# Drop OS page cache on archive, summary, and oracle files (POSIX_FADV_DONTNEED) + sync && sleep 10
```

### Key Source Files

- [parallel_commit_system.hpp](../category/execution/ethereum/parallel_commit_system.hpp) / [parallel_commit_system.cpp](../category/execution/ethereum/parallel_commit_system.cpp) — 4-tag `(R, W)` DAG, lock-free wait latch, deferred DAG init, Pillar 1 per-address guard index & per-tx demotion.
- [static_footprint_analyzer.hpp](../category/execution/ethereum/static_footprint_analyzer.hpp) / [static_footprint_analyzer.cpp](../category/execution/ethereum/static_footprint_analyzer.cpp) — `v1`–`v7` generic EVM static analyzer (`MSUM_V08`, `ALL_SLOTS`, 3-valued bit-vectors, guarded subcalls, `AbstractPE`).
- [execute_block.cpp](../category/execution/ethereum/execute_block.cpp) / [execute_transaction.cpp](../category/execution/ethereum/execute_transaction.cpp) — Pipelined speculative execution, deferred multi-beneficiary fee sync, superblock withdrawal DAG nodes.
- [block_state.hpp](../category/execution/ethereum/state2/block_state.hpp) / [block_state.cpp](../category/execution/ethereum/state2/block_state.cpp) — Deferred multi-beneficiary fee accumulator and concurrent storage-only `const_accessor` merges.
- [runloop_ethereum.cpp](../category/execution/runloop/runloop_ethereum.cpp) / [trie.cpp](../category/mpt/trie.cpp) / [main.cpp](../cmd/monad/main.cpp) — `--superblock-bundle` harness and CLI entrypoints.
- [parallel_commit_test.cpp](../category/execution/ethereum/parallel_commit_test.cpp) — `226` unit & cross-trait EVM differential tests covering `M1`, `M1.5`, `v1`–`v7`, Diamond proxies, and superblocks.
