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

#include "event.hpp"

#include <category/core/assert.h>
#include <category/core/basic_formatter.hpp>
#include <category/core/cli/help_formatter.hpp>
#include <category/core/config.hpp>
#include <category/core/event/owned_event_ring.hpp>
#include <category/core/fiber/priority_pool.hpp>
#include <category/core/likely.h>
#include <category/core/log.hpp>
#include <category/core/monad_exception.hpp>
#include <category/core/procfs/statm.h>
#include <category/core/seeded_fast_hash.hpp>
#include <category/execution/ethereum/block_hash_buffer.hpp>
#include <category/execution/ethereum/block_hash_buffer/util.hpp>
#include <category/execution/ethereum/chain/chain_config.h>
#include <category/execution/ethereum/chain/genesis_state.hpp>
#include <category/execution/ethereum/core/fmt/bytes_fmt.hpp>
#include <category/execution/ethereum/core/log_level_map.hpp>
#include <category/execution/ethereum/core/rlp/block_rlp.hpp>
#include <category/execution/ethereum/db/block_db.hpp>
#include <category/execution/ethereum/db/state_machine_init.hpp>
#include <category/execution/ethereum/db/trie_db.hpp>
#include <category/execution/ethereum/db/util.hpp>
#include <category/execution/ethereum/event/exec_event_ctypes.h>
#include <category/execution/ethereum/event/exec_event_recorder.hpp>
#include <category/execution/ethereum/parallel_commit_system.hpp>
#include <category/execution/ethereum/precompiles.hpp>
#include <category/execution/ethereum/state2/block_state.hpp>
#include <category/execution/ethereum/static_footprint_analyzer.hpp>
#include <category/execution/ethereum/trace/call_tracer.hpp>
#include <category/execution/ethereum/trace/event_trace.hpp>
#include <category/execution/monad/chain/chain_factory.hpp>
#include <category/execution/monad/chain/monad_chain.hpp>
#include <category/execution/monad/db/state_machine_init.hpp>
#include <category/execution/runloop/runloop_ethereum.hpp>
#include <category/execution/runloop/runloop_monad.hpp>
#include <category/execution/runloop/runloop_monad_ethblocks.hpp>
#include <category/mpt/ondisk_db_config.hpp>
#include <category/statesync/statesync_server_network.hpp>
#include <category/statesync/statesync_thread.hpp>
#include <category/vm/evm/traits.hpp>
#include <category/vm/vm.hpp>

#include <CLI/CLI.hpp>

#include <boost/outcome/try.hpp>

#include <nlohmann/json.hpp>

#include <quill/std/FilesystemPath.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <filesystem>
#include <limits>
#include <optional>
#include <signal.h>
#include <stdexcept>
#include <string>
#include <sys/sysinfo.h>
#include <unistd.h>

MONAD_NAMESPACE_BEGIN

extern quill::Logger *event_tracer;

MONAD_NAMESPACE_END

sig_atomic_t volatile stop;

MONAD_ANONYMOUS_NAMESPACE_BEGIN

void signal_handler(int)
{
    stop = 1;
}

std::terminate_handler cxx_runtime_terminate_handler;

extern "C" void monad_stack_backtrace_capture_and_print(
    char *buffer, size_t size, int fd, unsigned indent,
    bool print_async_unsafe_info);

void backtrace_terminate_handler()
{
    char buffer[16384];
    monad_stack_backtrace_capture_and_print(
        buffer,
        sizeof(buffer),
        STDERR_FILENO,
        /*indent*/ 3,
        /*print_async_unsafe_info*/ true);

    // Now that we've printed the trace, delegate the actual termination to the
    // handler originally installed by the C++ runtime support library
    cxx_runtime_terminate_handler();
}

// Return `true` iff the ripemd account exists and is an empty account. This
// is the only state where YP K.1 can affect observable behavior, via EIP-161
// later destroying the ripemd account.
bool ripemd_account_exists_and_is_empty(Db &db)
{
    auto acct = db.read_account(ripemd_address);
    return acct && is_empty(*acct);
}

MONAD_ANONYMOUS_NAMESPACE_END

using namespace monad;
namespace fs = std::filesystem;

int main(int const argc, char const *argv[])
try {
    cxx_runtime_terminate_handler = std::get_terminate();
    std::set_terminate(backtrace_terminate_handler);

    CLI::App cli{
        "Run the Monad execution engine against a block database.", "monad"};
    monad::cli::HelpFormatter{GIT_COMMIT_HASH}.install(cli);
    cli.option_defaults()->always_capture_default();

    monad_chain_config chain_config;
    fs::path block_db_path;
    uint64_t nblocks = std::numeric_limits<uint64_t>::max();
    unsigned nthreads = 4;
    unsigned nfibers = 256;
    bool no_compaction = false;
    bool trace_calls = false;
    bool as_eth_blocks = false;
    std::chrono::seconds block_db_timeout = std::chrono::seconds::zero();
    std::string exec_event_ring_config;
    std::unique_ptr<OwnedEventRing> exec_event_ring;
    std::optional<ExecutionEventRecorder> opt_exec_recorder;
    unsigned sq_thread_cpu = static_cast<unsigned>(get_nprocs() - 1);
    bool disable_sq_thread_cpu = false;
    std::optional<unsigned> ro_sq_thread_cpu;
    fs::path dbname_path;
    fs::path db_stats_file;
    fs::path snapshot;
    fs::path dump_snapshot;
    std::string statesync;
    fs::path chain_rlp_path;
    bool parallel_commit = false;
    bool exec_gate = false;
    fs::path ideal_footprints_path;
    fs::path record_footprints_path;
    fs::path build_static_summaries_path;
    fs::path code_snapshot_path;
    fs::path static_summaries_path;
    fs::path verify_static_footprints_path;
    bool verify_live_footprints = false;
    bool dynamic_promotion = false;
    uint64_t superblock_bundle = 1;
    StaticAnalysisMode static_mode = StaticAnalysisMode::Phase1Routers;
    auto log_level = quill::LogLevel::Info;

    std::unordered_map<std::string, monad_chain_config> const CHAIN_CONFIG_MAP =
        {{"ethereum_mainnet", CHAIN_CONFIG_ETHEREUM_MAINNET},
         {"monad_devnet", CHAIN_CONFIG_MONAD_DEVNET},
         {"monad_testnet", CHAIN_CONFIG_MONAD_TESTNET},
         {"monad_mainnet", CHAIN_CONFIG_MONAD_MAINNET},
         {"hive_net", CHAIN_CONFIG_HIVE_NET}};

    cli.add_option("--chain", chain_config, "select which chain config to run")
        ->transform(CLI::CheckedTransformer(CHAIN_CONFIG_MAP, CLI::ignore_case))
        ->required();
    cli.add_option("--block-db,--block_db", block_db_path, "block_db directory")
        ->required();
    cli.add_option("--nblocks", nblocks, "number of blocks to execute");
    cli.add_option("--log-level,--log_level", log_level, "level of logging")
        ->transform(CLI::CheckedTransformer(log_level_map, CLI::ignore_case));
    cli.add_option("--nthreads", nthreads, "number of threads");
    cli.add_option("--nfibers", nfibers, "number of fibers");
    cli.add_flag("--no-compaction", no_compaction, "disable compaction");
    cli.add_option(
        "--sq-thread-cpu,--sq_thread_cpu",
        sq_thread_cpu,
        "sq_thread_cpu field in io_uring_params, to specify the cpu set "
        "kernel poll thread is bound to in SQPOLL mode");
    cli.add_flag(
        "--disable-sq-thread-cpu,--disable_sq_thread_cpu",
        disable_sq_thread_cpu,
        "disable SQPOLL for the rw db (skip the kernel io_uring poll "
        "thread); --sq-thread-cpu is ignored when set");
    cli.add_option(
        "--ro-sq-thread-cpu,--ro_sq_thread_cpu",
        ro_sq_thread_cpu,
        "sq_thread_cpu for the read only db (optional, disables SQPOLL if not "
        "specified)");
    CLI::Option *const db_option = cli.add_option(
        "--db",
        dbname_path,
        "A previously created database path. If no value is passed, the "
        "replay will run with an in-memory triedb");
    cli.add_option(
           "--db-stats-file,--db_stats_file",
           db_stats_file,
           "Path of a file to publish triedb update counters into, for a "
           "metrics scraper in another process to read. Must be on a "
           "filesystem shared with that process; a tmpfs avoids writing it "
           "back to disk")
        ->needs(db_option);
    cli.add_option(
        "--dump-snapshot,--dump_snapshot",
        dump_snapshot,
        "directory to dump state to at the end of run");
    cli.add_flag(
        "--trace-calls,--trace_calls", trace_calls, "enable call tracing");
    auto *const as_eth_blocks_flag = cli.add_flag(
        "--as-eth-blocks,--as_eth_blocks",
        as_eth_blocks,
        "ingest monad blocks in evm format");
    cli.add_option(
           "--block-db-timeout,--block_db_timeout",
           block_db_timeout,
           "timeout in seconds for reading blocks from blockdb (0 = no retry)")
        ->needs(as_eth_blocks_flag);
    cli.add_option("--chain-rlp", chain_rlp_path, "path to chain rlp file");
    cli.add_flag(
        "--parallel-commit,--parallel_commit",
        parallel_commit,
        "enable parallel out-of-order transaction commits");
    cli.add_flag(
        "--exec-gate,--exec_gate",
        exec_gate,
        "gate speculative fiber execution on hard RAW conflict edges");
    cli.add_option(
        "--ideal-footprints,--ideal_footprints",
        ideal_footprints_path,
        "path to recorded ideal (R_i, W_i) transaction footprints file");
    cli.add_option(
        "--record-footprints,--record_footprints",
        record_footprints_path,
        "record exact sequential (R_i, W_i) transaction footprints to file");
    cli.add_option(
        "--build-static-summaries,--build_static_summaries",
        build_static_summaries_path,
        "offline mode: analyze contracts from --code-snapshot and/or --db and "
        "write static summary file, then exit");
    cli.add_option(
        "--code-snapshot,--code_snapshot",
        code_snapshot_path,
        "path to binary snapshot `code` file for --build-static-summaries");
    cli.add_option(
        "--static-summaries,--static_summaries",
        static_summaries_path,
        "path to precomputed static contract summaries file");
    std::unordered_map<std::string, StaticAnalysisMode> const STATIC_MODE_MAP =
        {{"phase1", StaticAnalysisMode::Phase1Base},
         {"phase1-routers", StaticAnalysisMode::Phase1Routers},
         {"phase1_routers", StaticAnalysisMode::Phase1Routers},
         {"v7", StaticAnalysisMode::V7},
         {"pe", StaticAnalysisMode::V7}};
    cli.add_option(
           "--static-mode,--static_mode",
           static_mode,
           "Static analysis mode: phase1, phase1-routers, or v7 (bounded-callee "
           "ALL_SLOTS + concrete-calldata abstract PE)")
        ->transform(CLI::CheckedTransformer(STATIC_MODE_MAP, CLI::ignore_case));
    cli.add_option(
        "--verify-static-footprints,--verify_static_footprints",
        verify_static_footprints_path,
        "verify static footprints against ideal footprints file");
    cli.add_flag(
        "--verify-live-footprints,--verify_live_footprints",
        verify_live_footprints,
        "verify static footprints directly against committed State at commit "
        "time");
    cli.add_flag(
        "--dynamic-promotion,--dynamic_promotion",
        dynamic_promotion,
        "enable dynamic speculative promotion of unpredicted txs");
    cli.add_option(
           "--superblock-bundle,--superblock_bundle",
           superblock_bundle,
           "bundle K consecutive Ethereum blocks into one superblock (1..256)")
        ->check(CLI::Range(uint64_t{1}, uint64_t{256}));
    auto *const group =
        cli.add_option_group("load", "methods to initialize the db");
    group
        ->add_option(
            "--snapshot", snapshot, "snapshot file path to load db from")
        ->check([](std::string const &s) -> std::string {
            fs::path const path{s};
            if (!fs::is_regular_file(path / "accounts")) {
                return "missing accounts";
            }
            if (!fs::is_regular_file(path / "code")) {
                return "missing code";
            }
            return "";
        });
    group->add_option(
        "--statesync", statesync, "socket for statesync communication");
    group->require_option(0, 1);
    CLI::Option const *const exec_event_ring_option =
        cli.add_option(
               "--exec-event-ring",
               exec_event_ring_config,
               "execution event ring configuration string")
            ->expected(0, 1)
            ->type_name("<ring-name-or-path>[:<descriptor-shift>:<buf-shift>]")
            ->check([](std::string const &s) {
                if (auto const r = try_parse_event_ring_config(s); !r) {
                    return r.error();
                }
                return std::string{};
            });
#ifdef ENABLE_EVENT_TRACING
    fs::path trace_log = fs::absolute("trace");
    cli.add_option(
        "--trace-log,--trace_log", trace_log, "path to output trace file");
#endif

    try {
        cli.parse(argc, argv);
    }
    catch (CLI::ParseError const &e) {
        return cli.exit(e);
    }

    init_root_logger(log_level);
    LOG_INFO("running with commit '{}'", GIT_COMMIT_HASH);

    auto const hash_seed = set_hash_seed();
    LOG_INFO("execution: hashtable seed: {}", hash_seed);

    // Initialize the event system if --exec-event-ring is specified
    if (exec_event_ring_option->count() > 0) {
        if (empty(exec_event_ring_config)) {
            // --exec-event-ring was specified with no argument; this means
            // to use the default file name, which will be interpreted
            // relative a directory computed by monad_hugetlbfs_open_dir_fd
            exec_event_ring_config = MONAD_EVENT_DEFAULT_EXEC_FILE_NAME;
        }
        auto config = try_parse_event_ring_config(exec_event_ring_config);
        MONAD_ASSERT(config, "not validated by CLI11?");
        if (init_execution_event_ring(std::move(*config), exec_event_ring) !=
            0) {
            // We don't log the return code; it's reported in the extensive
            // diagnostic logs emitted by init_execution_event_ring on failure
            LOG_ERROR(
                "cannot continue without execution event ring `{}`",
                exec_event_ring_config);
            return 1;
        }

        if (auto ex_recorder = ExecutionEventRecorder::from_event_ring(
                exec_event_ring->get_event_ring())) {
            opt_exec_recorder = std::move(*ex_recorder);
        }
        else {
            LOG_ERROR(
                "event library error -- {}", monad_event_ring_get_last_error());
            return 1;
        }
    }
    ExecutionEventRecorder *const exec_recorder =
        opt_exec_recorder ? std::addressof(*opt_exec_recorder) : nullptr;

#ifdef ENABLE_EVENT_TRACING
    event_tracer = create_event_tracer(trace_log);
#endif

    MONAD_ASSERT(init_trusted_setup());

    auto const db_in_memory = dbname_path.empty();
    [[maybe_unused]] auto const load_start_time =
        std::chrono::steady_clock::now();

    std::optional<monad_statesync_server_network> net;
    if (!statesync.empty()) {
        net.emplace(statesync.c_str());
    }

    auto chain = make_chain(chain_config);

    // The on-disk Db ctor reads the persisted state_machine_kind from
    // db_metadata and constructs the StateMachine via the registry. The
    // in-memory path has no metadata to read from and constructs the SM
    // inline.
    register_ethereum_state_machines();
    register_monad_state_machines();

    mpt::Db raw_db = [&] {
        if (!db_in_memory) {
            return mpt::Db{mpt::OnDiskDbConfig{
                .append = true,
                .compaction = !no_compaction,
                .rewind_to_latest_finalized = true,
                .rd_buffers = 8192,
                .wr_buffers = 32,
                .uring_entries = 128,
                .sq_thread_cpu = disable_sq_thread_cpu
                                     ? std::optional<unsigned>{}
                                     : std::optional<unsigned>{sq_thread_cpu},
                .dbname_path = dbname_path,
                .stats_file_path =
                    db_stats_file.empty()
                        ? std::optional<fs::path>{}
                        : std::optional<fs::path>{db_stats_file}}};
        }
        // In memory db: initialize state machine based on chain revision
        auto const *const monad_chain =
            dynamic_cast<MonadChain const *>(chain.get());
        GenesisState const genesis_state = chain->get_genesis_state();
        if (monad_chain != nullptr &&
            mip_8_active(monad_chain->get_monad_revision(
                genesis_state.header.timestamp))) {
            return mpt::Db{std::make_unique<MonadInMemoryMachine>()};
        }
        else {
            return mpt::Db{std::make_unique<InMemoryMachine>()};
        }
    }();

    TrieDb triedb{
        raw_db,
        /*enable_multiblock_cache=*/true};

    // Only the primary timeline is opened. A secondary timeline left over
    // from the dual-db migration is ignored by every runloop.

    // Note: in memory db block number is always zero
    uint64_t const init_block_num = [&] {
        if (!snapshot.empty()) {
            if (triedb.get_root() != nullptr) {
                throw std::runtime_error(
                    "can not load checkpoint into non-empty database");
            }
            LOG_INFO("Loading from binary checkpoint in {}", snapshot);
            std::ifstream accounts(snapshot / "accounts");
            std::ifstream code(snapshot / "code");
            auto const n = std::stoul(snapshot.stem());
            auto root = load_from_binary(raw_db, accounts, code, n);
            // load the eth header for snapshot
            BlockDb block_db{block_db_path};
            Block block;
            MONAD_ASSERT_PRINTF(
                block_db.get(n, block), "FATAL: Could not load block %lu", n);
            root = load_header(std::move(root), raw_db, block.header);
            triedb.reset_root(std::move(root), n);
        }
        else if (triedb.get_root() == nullptr) {
            MONAD_ASSERT(statesync.empty());
            LOG_INFO("loading from genesis");
            GenesisState const genesis_state = chain->get_genesis_state();
            load_genesis_state(genesis_state, triedb);
        }
        return triedb.get_block_number();
    }();

    std::unique_ptr<monad::StateSyncServer> sync_server;
    if (!statesync.empty()) {
        // Requires a page-encoded primary (asserted by the server context).
        // The server traversal expands each page leaf into slot-format
        // upserts, so the wire protocol is unchanged.
        sync_server = monad::make_statesync_server(monad::StateSyncServerConfig{
            .triedb = &triedb,
            .network = &net.value(),
            .ro_sq_thread_cpu = ro_sq_thread_cpu,
            .dbname_path = dbname_path});
    }

    LOG_INFO(
        "Finished initializing db at block = {}, last finalized block = {}, "
        "last verified block = {}, state root = {}, time elapsed "
        "= {}",
        init_block_num,
        raw_db.get_latest_finalized_version(),
        raw_db.get_latest_verified_version(),
        triedb.state_root(),
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - load_start_time));

    uint64_t const start_block_num = init_block_num + 1;

    if (!build_static_summaries_path.empty()) {
        (void)build_static_summary_file(
            build_static_summaries_path,
            code_snapshot_path,
            db_in_memory ? nullptr : &triedb,
            nthreads,
            static_mode);
        return EXIT_SUCCESS;
    }

    LOG_INFO(
        "Running with block_db = {}, start block number = {}, "
        "number blocks = {}",
        block_db_path,
        start_block_num,
        nblocks);

    fiber::PriorityPool priority_pool{nthreads, nfibers};

    if (parallel_commit && !record_footprints_path.empty()) {
        LOG_ERROR(
            "--parallel-commit and --record-footprints are mutually exclusive");
        return EXIT_FAILURE;
    }

    std::unique_ptr<IdealFootprintReader> footprint_reader;
    if (!ideal_footprints_path.empty()) {
        LOG_INFO(
            "Loading ideal footprints from {}...", ideal_footprints_path);
        footprint_reader =
            std::make_unique<IdealFootprintReader>(ideal_footprints_path);
        LOG_INFO(
            "Loaded ideal footprints: start_block = {}, num_blocks = {}",
            footprint_reader->start_block(),
            footprint_reader->num_blocks());
    }

    std::unique_ptr<IdealFootprintWriter> footprint_writer;
    if (!record_footprints_path.empty()) {
        LOG_INFO(
            "Recording ideal footprints to {}...", record_footprints_path);
        footprint_writer =
            std::make_unique<IdealFootprintWriter>(record_footprints_path);
    }

    std::unique_ptr<StaticSummaryStore> static_summary_store;
    if (!static_summaries_path.empty()) {
        LOG_INFO(
            "Loading static contract summaries from {}...",
            static_summaries_path);
        static_summary_store =
            std::make_unique<StaticSummaryStore>(static_summaries_path);
        if (static_mode == StaticAnalysisMode::V7) {
            static_summary_store->set_mode(StaticAnalysisMode::V7);
        }
        LOG_INFO(
            "Loaded {} static contract summaries",
            static_summary_store->size());
    }

    std::unique_ptr<IdealFootprintReader> verify_footprint_reader;
    if (!verify_static_footprints_path.empty()) {
        LOG_INFO(
            "Loading ground-truth ideal footprints for soundness check from "
            "{}...",
            verify_static_footprints_path);
        verify_footprint_reader =
            std::make_unique<IdealFootprintReader>(verify_static_footprints_path);
    }

    StaticFootprintStats static_fp_stats{};
    parallel_commit_runtime_config().reset_stats();
    ScopedParallelCommitConfig const par_commit_scope{
        parallel_commit,
        footprint_reader.get(),
        footprint_writer.get(),
        {},
        exec_gate,
        static_summary_store.get(),
        verify_footprint_reader.get(),
        static_summary_store != nullptr ? &static_fp_stats : nullptr,
        verify_live_footprints,
        dynamic_promotion};

    auto const start_time = std::chrono::steady_clock::now();

    BlockHashBufferFinalized block_hash_buffer;
    bool initialized_headers_from_triedb = false;

    if (!db_in_memory) {
        mpt::AsyncIOContext io_ctx{mpt::ReadOnlyOnDiskDbConfig{
            .sq_thread_cpu = ro_sq_thread_cpu, .dbname_path = dbname_path}};
        mpt::Db rodb{io_ctx, monad::mpt::timeline_id::primary};
        initialized_headers_from_triedb = init_block_hash_buffer_from_triedb(
            rodb, start_block_num, block_hash_buffer);
    }
    if (!initialized_headers_from_triedb) {
        BlockDb block_db{block_db_path};
        MONAD_ASSERT(
            chain_config == CHAIN_CONFIG_ETHEREUM_MAINNET ||
            chain_config == CHAIN_CONFIG_HIVE_NET);
        MONAD_ASSERT(init_block_hash_buffer_from_blockdb(
            block_db, start_block_num, block_hash_buffer));
    }

    if (isatty(STDIN_FILENO)) {
        // When stdin is connected to a terminal, we're running interactively
        signal(SIGINT, signal_handler);
    }
    signal(SIGTERM, signal_handler);
    stop = 0;

    uint64_t block_num = start_block_num;
    uint64_t const end_block_num =
        (std::numeric_limits<uint64_t>::max() - block_num + 1) <= nblocks
            ? std::numeric_limits<uint64_t>::max()
            : block_num + nblocks - 1;

    // If call tracing is enabled, we need to correspondingly disable native
    // compilation: the compiler does not expose the full fidelity of error exit
    // codes that are required to serve RPC responses that include call traces.
    vm::VM vm{trace_calls ? vm::VM::InterpreterOnly : vm::VM::Dual};

    Db &db = sync_server ? static_cast<Db &>(*sync_server->ctx)
                         : static_cast<Db &>(triedb);
    // Due to YP K.1, Deletion of an Account Despite Out-of-gas, Monad does
    // not generally support the ripemd account existing as an empty account.
    // This is because compiled native code may revert a basic block before
    // entry, and so can early revert a basic block without touching the
    // ripemd account. Therefore assert that the ripemd account is in a valid
    // state, where YP K.1 cannot affect observable behavior:
    MONAD_ASSERT(!ripemd_account_exists_and_is_empty(db));
    auto const result = [&] {
        switch (chain_config) {
        case CHAIN_CONFIG_ETHEREUM_MAINNET:
            return runloop_ethereum(
                *chain,
                block_db_path,
                db,
                vm,
                block_hash_buffer,
                priority_pool,
                block_num,
                end_block_num,
                stop,
                trace_calls,
                exec_recorder,
                {},
                superblock_bundle);
        case CHAIN_CONFIG_HIVE_NET:
            return runloop_ethereum(
                *chain,
                block_db_path,
                db,
                vm,
                block_hash_buffer,
                priority_pool,
                block_num,
                end_block_num,
                stop,
                trace_calls,
                exec_recorder,
                chain_rlp_path,
                superblock_bundle);
        case CHAIN_CONFIG_MONAD_DEVNET:
        case CHAIN_CONFIG_MONAD_TESTNET:
        case CHAIN_CONFIG_MONAD_MAINNET: {
            if (as_eth_blocks) {
                return runloop_monad_ethblocks(
                    dynamic_cast<MonadChain const &>(*chain),
                    block_db_path,
                    db,
                    vm,
                    block_hash_buffer,
                    priority_pool,
                    block_num,
                    end_block_num,
                    stop,
                    trace_calls,
                    block_db_timeout,
                    exec_recorder);
            }
            else {
                return runloop_monad(
                    dynamic_cast<MonadChain const &>(*chain),
                    block_db_path,
                    raw_db,
                    db,
                    vm,
                    block_hash_buffer,
                    priority_pool,
                    block_num,
                    end_block_num,
                    stop,
                    trace_calls,
                    exec_recorder);
            }
        }
        }
        MONAD_ABORT_PRINTF("Unsupported chain");
    }();

    if (MONAD_UNLIKELY(result.has_error())) {
        LOG_ERROR(
            "block {} failed with: {}",
            block_num,
            result.assume_error().message().c_str());
    }
    else {
        auto const elapsed_ns =
            std::chrono::duration_cast<std::chrono::nanoseconds>(
                std::chrono::steady_clock::now() - start_time);
        [[maybe_unused]] auto const elapsed =
            std::chrono::duration_cast<std::chrono::seconds>(elapsed_ns);
        [[maybe_unused]] double const elapsed_sec =
            std::max(1e-9, static_cast<double>(elapsed_ns.count()) * 1e-9);
        [[maybe_unused]] double const exact_tps =
            static_cast<double>(result.assume_value().first) / elapsed_sec;
        [[maybe_unused]] double const exact_gps_m =
            static_cast<double>(result.assume_value().second) /
            (1e6 * elapsed_sec);
        LOG_INFO(
            "Finish running, finish(stopped) block number = {}, "
            "number of blocks run = {}, time_elapsed = {} ({:.3f}s), "
            "num transactions = {}, "
            "tps = {} (exact {:.2f}), gps = {} M (exact {:.2f} M)"
            "{}{}{}",
            block_num,
            nblocks,
            elapsed,
            elapsed_sec,
            result.assume_value().first,
            result.assume_value().first /
                std::max(1UL, static_cast<uint64_t>(elapsed.count())),
            exact_tps,
            result.assume_value().second /
                (1'000'000 *
                 std::max(1UL, static_cast<uint64_t>(elapsed.count()))),
            exact_gps_m,
            parallel_commit_runtime_config().format_stats(),
            vm.print_compiler_stats(),
            vm.print_total_counts());
    }

    if (footprint_writer != nullptr) {
        footprint_writer->flush_header();
    }

    sync_server.reset();

    if (!dump_snapshot.empty()) {
        LOG_INFO("Dump db of block: {}", block_num);
        mpt::AsyncIOContext io_ctx(mpt::ReadOnlyOnDiskDbConfig{
            .sq_thread_cpu = ro_sq_thread_cpu,
            .dbname_path = dbname_path,
            .concurrent_read_io_limit = 128});
        mpt::Db db{io_ctx};
        TrieDb ro_db{db, false};
        write_to_file(ro_db.to_json(), dump_snapshot, block_num);
    }
    if (static_fp_stats.soundness_violations.load() > 0) {
        LOG_ERROR(
            "Static footprint soundness check failed with {} violation(s)",
            static_fp_stats.soundness_violations.load());
        return EXIT_FAILURE;
    }
    return result.has_error() ? EXIT_FAILURE : EXIT_SUCCESS;
}
catch (monad::MonadException const &e) {
    LOG_ERROR("MonadException: {}", e.message());
    e.print();
    return EXIT_FAILURE;
}
