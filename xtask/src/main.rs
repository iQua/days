use std::path::Path;
use std::process::Command;

use xtask::{
    AllowedDevDependency, AllowedFeatureGate, AllowedTableScanner, audit_boundary_metadata,
    audit_scalar_table_access, audit_semantic_feature_gates, audit_table_scans,
};

const LEGACY_DEV_DEPENDENCIES: &[AllowedDevDependency] = &[AllowedDevDependency {
    package: "days-validation",
    dependency: "days-legacy",
    purpose: "test-only executor/legacy trajectory, fixture, and corpus comparisons",
}];

const BACKEND_FEATURE_GATES: &[AllowedFeatureGate] = &[
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"feature = "viz""#,
        count: 1,
        purpose: "Public channel and CPU tap entry points",
    },
    AllowedFeatureGate {
        path: "cpu.rs",
        predicate: r#"feature = "viz""#,
        count: 64,
        purpose: "CPU worker and merge specializations, exact drain counters, window requests and Finish samples, observation entry point and tests",
    },
    AllowedFeatureGate {
        path: "cpu/partitioned.rs",
        predicate: r#"feature = "viz""#,
        count: 14,
        purpose: "CPU partition worker counters, local and sent minima, message tally and rank-zero publication. Partition wakes request no window",
    },
    AllowedFeatureGate {
        path: "cpu.rs",
        predicate: r#"not(feature = "viz")"#,
        count: 1,
        purpose: "Use the original CPU dispatch call directly without visualization",
    },
    AllowedFeatureGate {
        path: "scalar.rs",
        predicate: r#"feature = "viz""#,
        count: 10,
        purpose: "Specialize switch admission (regular and credit) with the ECN hook and keep its queue lookup inline. Expose read-only gauges for CPU workers",
    },
    AllowedFeatureGate {
        path: "fel.rs",
        predicate: r#"feature = "viz""#,
        count: 1,
        purpose: "Keep the event pop inlined in the specialized CPU drains",
    },
    AllowedFeatureGate {
        path: "fel.rs",
        predicate: r#"not(feature = "viz")"#,
        count: 1,
        purpose: "Keep the ordinary inline hint in builds without the CPU observer",
    },
    AllowedFeatureGate {
        path: "partition/mod.rs",
        predicate: r#"feature = "viz""#,
        count: 1,
        purpose: "Preserve the ordinary partition entry point in a visualization build",
    },
    AllowedFeatureGate {
        path: "partition/mod.rs",
        predicate: r#"not(feature = "viz")"#,
        count: 1,
        purpose: "Export the original partition driver directly without visualization",
    },
    AllowedFeatureGate {
        path: "partition/run.rs",
        predicate: r#"feature = "viz""#,
        count: 15,
        purpose: "CPU observer admission, rank collector handoff, attempt outcome and production tests",
    },
    AllowedFeatureGate {
        path: "partition/run.rs",
        predicate: r#"not(feature = "viz")"#,
        count: 1,
        purpose: "Use the original singleton CPU call without visualization",
    },
    AllowedFeatureGate {
        path: "partition/run.rs",
        predicate: r#"all(feature = "viz", feature = "cuda")"#,
        count: 1,
        purpose: "CPU tap setup excludes device ranks when a build also supports CUDA",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"feature = "cuda""#,
        count: 2,
        purpose: "CUDA module and public API exist only when the CUDA toolchain backend is built",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"all(feature = "metal", target_vendor = "apple")"#,
        count: 2,
        purpose: "Metal modules and public APIs require the Apple Metal toolchain",
    },
    AllowedFeatureGate {
        path: "cuda.rs",
        predicate: r#"feature = "cuda-test-hooks""#,
        count: 54,
        purpose: "CUDA-only actual graph capture handle recording, fault injection, capacity, and worklist-compaction hooks, the P14 round-kernel override that forces either `days_round` build (the config field, its default, and its one read), the FAB-B test-only credit validation hook (the config field, its default, and its one read while the public device refusal remains active), the P14 round-3 one-module-per-run probes (the launched-kernel record on the timing and the run and its two fills, the three handle-identity helpers that build it, the module-contents probe, and the mixed-array record probe), the P14 round-4 live-round-module count: its atomic import, the per-device counter and its initialisation, each loaded module's entry (the field, its registration, the entry type and its two impls), and the count at graph capture on the timing and the run with its read and two fills, the P14 cuda-host per-thread run-step probe (its record body and its take), the P16 H4 RESUME-scan counters (their params word, the reset at run start, the counter rows appended at upload, and their read at readback), and the P17 merge audit (its params word and its rows' read at readback; its reset and upload share the RESUME-scan blocks), and the re-export of the P18 device frame-packing and import-order probes",
    },
    AllowedFeatureGate {
        path: "cuda.rs",
        predicate: r#"not(feature = "cuda-test-hooks")"#,
        count: 1,
        purpose: "the production CUDA path always runs public validation including the FAB-B credit refusal",
    },
    AllowedFeatureGate {
        path: "metal.rs",
        predicate: r#"feature = "viz""#,
        count: 15,
        purpose: "Direct Metal observation, pipeline selection, retry and wave completion",
    },
    AllowedFeatureGate {
        path: "metal.rs",
        predicate: r#"not(feature = "viz")"#,
        count: 8,
        purpose: "Preserve the original Metal driver and library when compiled out",
    },
    AllowedFeatureGate {
        path: "viz.rs",
        predicate: r#"all(feature = "metal", target_vendor = "apple")"#,
        count: 2,
        purpose: "Direct Metal observation API and publisher on Apple targets",
    },
    AllowedFeatureGate {
        path: "viz/feed.rs",
        predicate: r#"all(feature = "metal", target_vendor = "apple")"#,
        count: 1,
        purpose: "Build the Metal publisher next to the shared observer and its recovery state",
    },
    AllowedFeatureGate {
        path: "metal.rs",
        predicate: r#"feature = "metal-test-hooks""#,
        count: 25,
        purpose: "Metal-only panic, fault-injection, T21 occupancy, and worklist-compaction hooks, the P14 round-kernel override that forces either `days_round` pipeline (the config field, its default, and its one read), and the FAB-B test-only credit validation hook (the config field, its default, and its one read while the public device refusal remains active)",
    },
    AllowedFeatureGate {
        path: "metal.rs",
        predicate: r#"not(feature = "metal-test-hooks")"#,
        count: 2,
        purpose: "the production Metal source omits T21's test-only dominant-arena occupancy writes and physical metadata tails, and always runs public validation including the FAB-B credit refusal",
    },
    AllowedFeatureGate {
        path: "cuda.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 9,
        purpose: "CUDA host-plan equality hook, P14 Lane B's mechanism-plane word probe, the P14 cuda-host PFC-state scan probe and P18 stage 2b's partition-plan report (its type, its reader and the one-partition identity check) are enabled by the standard test feature",
    },
    AllowedFeatureGate {
        path: "cuda/partitioned.rs",
        predicate: r#"feature = "cuda-test-hooks""#,
        count: 2,
        purpose: "the partition graph's captured merge handle assertion and the module selector for exchange visit counters and device frame-packing and import-order probes",
    },
    AllowedFeatureGate {
        path: "partition/run.rs",
        predicate: r#"feature = "cuda""#,
        count: 32,
        purpose: "P18 stage 2b's CUDA partition kind in the partitioned driver: the kind's variant, the CUDA error, the k = 1 device run, one runner per device grouping the partitions on it, the device retry state the device partitions share, aggregation of their observed channel faults and its restart step, the device retry trace on the result and on a device error after restarts; a build without the CUDA backend keeps stage 2a's CPU kind",
    },
    AllowedFeatureGate {
        path: "partition/protocol.rs",
        predicate: r#"feature = "cuda""#,
        count: 2,
        purpose: "P18 stage 2b: a device partition's capacity fault in the round protocol, and its rank in the fault order",
    },
    AllowedFeatureGate {
        path: "device_pfc.rs",
        predicate: r#"all(feature = "cuda", feature = "planner-test-hooks")"#,
        count: 3,
        purpose: "the P14 cuda-host PFC-state scan probe, compiled exactly where its CUDA planner hook is: a per-thread scan counter (empty in every other build), its increment in the two whole-fabric PFC scans, and its read-and-reset for the hook",
    },
    AllowedFeatureGate {
        path: "device_pfc.rs",
        predicate: r#"any(feature = "cuda-test-hooks", all(feature = "metal-test-hooks", target_vendor = "apple"))"#,
        count: 5,
        purpose: "the P16 H4 RESUME-scan counters shared by the two device test-hook builds, whose kernels alone count: the words per LP, the counts type, the per-thread last-run counts, their recording at readback and their take",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"any(feature = "cuda-test-hooks", all(feature = "metal-test-hooks", target_vendor = "apple"))"#,
        count: 3,
        purpose: "the P16 H4 RESUME-scan counters, and the P17 merge-audit module and its rows, are compiled and exported only with a device test-hook build",
    },
    AllowedFeatureGate {
        path: "metal.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 5,
        purpose: "Metal host-plan equality hook and P14 Lane B's mechanism-plane word probe are enabled by the standard test feature",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"any(test, feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 3,
        purpose: "T20l fix 2's readback-compaction sizing module, P14 Lane B's DCQCN device-row codecs (`device_mechanism`) and P16 G1's stage-region codec (`device_stage`) compile only for the crate's own unit tests and the two device backends that use them",
    },
    AllowedFeatureGate {
        path: "device_capacity.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 3,
        purpose: "the thread-local readback length, its recorder and its accessor verify channel tracking dormancy in standard tests",
    },
    AllowedFeatureGate {
        path: "device_capacity.rs",
        predicate: r#"any(test, feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 21,
        purpose: "shared device-arena cap, per-entity retry, and T20l warm-start replay helpers compile only for tests and device backends",
    },
    AllowedFeatureGate {
        path: "device_capacity.rs",
        predicate: r#"any(test, feature = "cuda")"#,
        count: 1,
        purpose: "only partitioned CUDA combines observed channel faults from peer devices",
    },
    AllowedFeatureGate {
        path: "device_event_record.rs",
        predicate: r#"any(test, feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 5,
        purpose: "O2.12 compact event-record classes and codecs compile only for unit tests and the two device backends that store those records",
    },
    AllowedFeatureGate {
        path: "tcp_ledger.rs",
        predicate: r#"any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 1,
        purpose: "O2.12 device readback retains non-TCP orphan packet descriptors only for the two device backends that reconstruct compact records",
    },
    AllowedFeatureGate {
        path: "tcp_ledger_ring.rs",
        predicate: r#"any(test, feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 3,
        purpose: "T20i ledger-ring metadata indices and occupancy readback exist only for tests and device backends; T20l fix 2 moved the readback's own ring walk onto the device, so `ledger_record_slot` narrowed to `cfg(test)` and left this group",
    },
    AllowedFeatureGate {
        path: "device_sizing.rs",
        predicate: r#"any(test, all(feature = "planner-test-hooks", feature = "cuda"), all(feature = "planner-test-hooks", feature = "metal", target_vendor = "apple"))"#,
        count: 1,
        purpose: "exact production-layout reports exist only for the crate's own unit test and the two device planner probes (`cuda::size_cuda_plan_for_testing`, `metal::size_metal_plan_for_testing`), which are `planner-test-hooks` items inside `cuda` / `metal` modules",
    },
    AllowedFeatureGate {
        path: "device_scheduler.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "suppress dead-code warnings when neither device toolchain backend is built",
    },
    AllowedFeatureGate {
        path: "device_credit.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "FAB-B credit region codec packs and restores device planes; without a device backend only its sizing helpers are used, so suppress dead-code warnings",
    },
    AllowedFeatureGate {
        path: "device_pfc.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "P14 Lane B's PFC region codec packs and restores device planes; without a device backend only its sizing helpers are used, so suppress dead-code warnings",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 3,
        purpose: "shared planner lookup tables exist only when a device planner is built; P14's `RoundKernel` selection type is exported only with a device backend, the only builds with two `days_round` builds to select between; P18's shared plane construction (all-zero plane lengths, c2a) exists only for the two device planners",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"all(feature = "metal-test-hooks", target_vendor = "apple")"#,
        count: 1,
        purpose: "Metal capacity and dominant-arena test hooks require dedicated test tools and Apple Metal",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"all(feature = "cuda", feature = "planner-test-hooks")"#,
        count: 2,
        purpose: "CUDA full-plan equality hook requires the backend and standard test helpers",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"all(feature = "metal", feature = "planner-test-hooks", target_vendor = "apple")"#,
        count: 2,
        purpose: "Metal full-plan equality hook requires standard test helpers and Apple Metal",
    },
    AllowedFeatureGate {
        path: "planner_capacity.rs",
        predicate: r#"any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 5,
        purpose: "both device planners use the one-byte minimum possible TCP tail segment",
    },
    AllowedFeatureGate {
        path: "planner_capacity.rs",
        predicate: r#"feature = "cuda""#,
        count: 4,
        purpose: "CUDA-only synthetic one-byte TCP planner regression",
    },
    AllowedFeatureGate {
        path: "planner_capacity.rs",
        predicate: r#"any(test, feature = "planner-test-hooks")"#,
        count: 21,
        purpose: "legacy quadratic helpers exist only for unit and standard full-plan equality tests. T21 added two: the retained `planning_horizon_ns` field and its literal, which is an INPUT the legacy ledger-bound arm recomputes from and the precomputed table has already baked in, so a production build must not carry it. P14 Lane B added the legacy arm of `dcqcn_generator`, and P15 lane R4 the legacy arm of `roce_generator`",
    },
    AllowedFeatureGate {
        path: "planner_capacity.rs",
        predicate: r#"all(feature = "planner-test-hooks", any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "the precomputed-versus-legacy planner equality check has no host consumer: its only callers are `cuda::assert_cuda_planner_bit_equal_for_testing` and `metal::assert_metal_planner_bit_equal_for_testing`, so it carries no `test` arm",
    },
    AllowedFeatureGate {
        path: "planner_capacity.rs",
        predicate: r#"any(debug_assertions, test, feature = "planner-test-hooks")"#,
        count: 1,
        purpose: "legacy minimum scan supports sampled debug checks and equality tests",
    },
    AllowedFeatureGate {
        path: "validate.rs",
        predicate: r#"any(feature = "cuda-test-hooks", all(feature = "metal-test-hooks", target_vendor = "apple"))"#,
        count: 1,
        purpose: "FAB-B test-only device credit validation helper while the public Metal and CUDA credit refusal remains active",
    },
    AllowedFeatureGate {
        path: "validate.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 9,
        purpose: "pre-index validator scans, their two equality hooks and the stage-lookup probe exist only for standard tests, as does P16 H4's generator-pass probe (its per-thread counter, its increments in `staged_generators` and in P16 H3's `scan_generators` and `generators_ascend`, and its take)",
    },
    AllowedFeatureGate {
        path: "scalar.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 14,
        purpose: "the stage-scan counting run, the stage-index equality hook, the P16 PFC service probe (its counts field, the counts type, its two increments, and the counting run), and the P18 control-insert scan counter (its per-thread counts, the counts type, its recording function and take, and in `enqueue_source_packet` the inspected count, its increment and its recording) exist only for standard tests",
    },
    AllowedFeatureGate {
        path: "stage_index.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 18,
        purpose: "the stage-scan probe's counters (empty in production builds), the probed tables' read counters and their counting in iterators, the pre-index stage scans and their per-host equality check exist only for standard tests",
    },
    AllowedFeatureGate {
        path: "stage_index.rs",
        predicate: r#"not(feature = "planner-test-hooks")"#,
        count: 4,
        purpose: "without the test hooks a counted iterator carries a zero-sized marker instead of its read counter, and a compile-time check pins the probe to zero size and the probed table, counted iterator and host slot to the size of what they wrap",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 5,
        purpose: "the channel high-water readback length, validator flow-index equality hook, the P16 H1 per-host stage-width probe, the P18 CPU batch-buffer counters and the P18 control-insert scan counter are exported only for standard tests",
    },
    AllowedFeatureGate {
        path: "cpu.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 11,
        purpose: "the P18 CPU batch-buffer counters exist only for standard tests: the counters, their increment, their take, and the two counted events (a fresh batch buffer, a dropped returned buffer); and the P18 stage 2a post-import audit of a partition's workers: the `Finished` reply's per-round minima (the field and its two fills), the worker's partition flag and minima list, and the per-round read after the merge",
    },
    AllowedFeatureGate {
        path: "cpu/partitioned.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 2,
        purpose: "the P18 stage 2a post-import audit: a partition runner reads its workers' per-round post-merge minima from their `Finished` replies (the pattern field and the fold into the round records)",
    },
    AllowedFeatureGate {
        path: "phase_marks.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 3,
        purpose: "P18 diet-host's per-thread phase hook (its slot, the call in `mark` and its setter) exists only for memory-accounting tests and probes; in production builds `mark` is empty",
    },
    AllowedFeatureGate {
        path: "stage_sizing.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 1,
        purpose: "the P16 H1 per-host stage-width probe (ruling R11's width rule, read by `tests/p16_stage_streams.rs`) exists only for standard tests",
    },
];

/// Functions of `executor/src/scalar.rs` on the collective and compute stage path: stage release
/// and progress, and the TCP transport and compute timer that carry a stage's bytes and time.
/// Each runs per event on a host holding up to 2(n - 1) stage generators, so each must reach the
/// host's tables through the counted stage view (`audit_scalar_table_access`).
const STAGE_PATH_FUNCTIONS: &[&str] = &[
    "complete_local_successors",
    "record_inbound_progress",
    "host_packet_arrival",
    "activate_ready_collectives",
    "activate_wrapped_stage",
    "start_compute_stage",
    "host_compute_timer",
    "push_stage_progress",
    "host_tcp_initial_send",
    "host_tcp_data_arrival",
    "host_tcp_ack_arrival",
    "host_pacing_timer",
    "prepare_tcp_attempts",
    "install_tcp_attempts",
    // P15: DCQCN and RoCE queue-pair transitions, keyed through the same counted view; a host can
    // hold many queue pairs. (P16 removed the DCQCN control timer: the controller has no events.)
    "host_dcqcn_cnp_arrival",
    "host_roce_pacing_timer",
    "host_roce_feedback_arrival",
    "host_roce_timeout",
    // P15 lane R3: collective stages over RoCE queue pairs. A data arrival advances the stages
    // waiting on its pair's Go-back-N frontier; a release re-anchors and arms the pair.
    "host_roce_data_arrival",
    "start_roce_stage",
    // P15 host-link PFC: a RESUME restarts its class's pause-parked queue pairs, read by
    // generator position from the host's parked list through the same counted view.
    "host_pfc_remote_arrival",
    // FAB-B hop-by-hop credit flow control: a credit return restarts credit-parked queue pairs
    // by generator position from the host's parked list through the same counted view.
    "host_credit_return_arrival",
    // P16 H2: a stage notify's sender timer completes its local successors, and its arrival
    // advances the stages waiting on it, through the same counted view.
    "host_notify_timer",
    "host_notify_arrival",
];

/// The only functions of `executor/src/scalar.rs` that may scan a host's generator or TCP-receiver
/// table (`audit_scalar_table_access`, default-deny). None is on the stage path; every other
/// function reads those tables by key through the stage index.
const SCALAR_TABLE_SCANNERS: &[AllowedTableScanner] = &[
    AllowedTableScanner {
        scope: "host_remote_arrival",
        reason: "non-TCP feedback for constant and rate generators; TCP stage segments and ACKs dispatch to their own handlers first",
    },
    AllowedTableScanner {
        scope: "host_retransmission_timeout",
        reason: "runs per timeout firing and matches by timer identity, not flow; keying it needs a timer map refreshed at every active_timer store",
    },
    AllowedTableScanner {
        scope: "host_dcqcn_pacing_timer",
        reason: "DCQCN only; DCQCN flows cannot be stages (collectives lower only over TCP)",
    },
];

/// `executor/src/cpu.rs` runs the same transitions through `scalar::TransitionState`; its own
/// host-table reads are pool setup and a unit test. Default-deny keeps a CPU-only helper from
/// reintroducing a per-event scan.
const CPU_TABLE_SCANNERS: &[AllowedTableScanner] = &[
    AllowedTableScanner {
        scope: "route_offered_load",
        reason: "image-only load estimate for the static route-load partition, computed once when the worker pool is built",
    },
    AllowedTableScanner {
        scope: "route_load_estimator_uses_only_declared_routes_and_generator_rates",
        reason: "unit test that installs a fixture generator table",
    },
    AllowedTableScanner {
        scope: "queue_pair_tokens",
        reason: "once per CPU run when the image holds a timer token, at pool build: maps every RoCE queue pair's two tokens to its source LP, so token import is keyed",
    },
];

/// `executor/src/stage_index.rs` derives the index from the tables and keeps the retired scans as
/// test oracles; a lookup helper added there must be keyed like the rest.
const STAGE_INDEX_TABLE_SCANNERS: &[AllowedTableScanner] = &[
    AllowedTableScanner {
        scope: "build",
        reason: "derives a host's index once, when the transition state is constructed, not per event",
    },
    AllowedTableScanner {
        scope: "first_ready_by_scan",
        reason: "debug-build oracle of the indexed activation choice (debug_assert_eq! only)",
    },
    AllowedTableScanner {
        scope: "legacy_scans",
        reason: "the retired scans, compiled only for the test hooks, as the equality gate's oracle",
    },
    AllowedTableScanner {
        scope: "check_host_index",
        reason: "the equality gate's per-host checker, compiled only for the test hooks",
    },
];

const WIDTH_VIA_LOAD_FULL_TESTS: &[&str] = &[
    "width_via_load_full_load_10_holds_runtime_contract",
    "width_via_load_full_load_30_holds_runtime_contract",
    "width_via_load_full_load_50_holds_runtime_contract",
    "width_via_load_full_load_70_holds_runtime_contract",
    "width_via_load_full_load_90_holds_runtime_contract",
];

fn main() {
    let mut arguments = std::env::args().skip(1);
    let command = match (arguments.next(), arguments.next()) {
        (Some(command), None) => command,
        _ => {
            print_usage();
            std::process::exit(2);
        }
    };

    let workspace = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask must be a direct workspace member");

    match command.as_str() {
        "audit" => run_audits(workspace),
        "width-via-load-full" => run_width_via_load_full(workspace),
        _ => {
            print_usage();
            std::process::exit(2);
        }
    }
}

fn print_usage() {
    eprintln!("usage: cargo xtask <audit|width-via-load-full>");
}

fn run_audits(workspace: &Path) {
    let output = Command::new("cargo")
        .args(["metadata", "--format-version", "1", "--all-features"])
        .current_dir(workspace)
        .output()
        .expect("failed to execute cargo metadata");
    if !output.status.success() {
        eprintln!(
            "cargo metadata failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
        std::process::exit(1);
    }

    let metadata = String::from_utf8(output.stdout).expect("cargo metadata must be UTF-8 JSON");
    let mut failures = Vec::new();
    if let Err(error) = audit_boundary_metadata(&metadata, LEGACY_DEV_DEPENDENCIES) {
        failures.push(format!("legacy boundary audit failed:\n{error}"));
    }
    if let Err(error) =
        audit_semantic_feature_gates(&workspace.join("executor/src"), BACKEND_FEATURE_GATES)
    {
        failures.push(format!("semantic feature-gate audit failed:\n{error}"));
    }
    if let Err(error) = audit_scalar_table_access(
        &workspace.join("executor/src/scalar.rs"),
        STAGE_PATH_FUNCTIONS,
        SCALAR_TABLE_SCANNERS,
    ) {
        failures.push(format!("scalar.rs table-access audit failed:\n{error}"));
    }
    for (file, allow_list) in [
        ("executor/src/cpu.rs", CPU_TABLE_SCANNERS),
        ("executor/src/stage_index.rs", STAGE_INDEX_TABLE_SCANNERS),
    ] {
        if let Err(error) = audit_table_scans(&workspace.join(file), allow_list) {
            failures.push(format!("host-table scan audit of {file} failed:\n{error}"));
        }
    }

    if failures.is_empty() {
        println!("legacy boundary audit: PASS");
        println!("semantic feature-gate audit: PASS");
        println!("scalar.rs table-access audit (stage-path view, host-table scans): PASS");
        println!("host-table scan audit (cpu.rs, stage_index.rs): PASS");
    } else {
        eprintln!("{}", failures.join("\n\n"));
        std::process::exit(1);
    }
}

fn run_width_via_load_full(workspace: &Path) {
    let status = Command::new("cargo")
        .args([
            "nextest",
            "run",
            "--package",
            "days-validation",
            "--features",
            "metal",
            "--test",
            "width_via_load_full",
            "--test-threads",
            "5",
        ])
        .args(WIDTH_VIA_LOAD_FULL_TESTS)
        .current_dir(workspace)
        .status()
        .unwrap_or_else(|error| {
            eprintln!(
                "failed to execute cargo-nextest ({error}); install it with `cargo install cargo-nextest --locked`"
            );
            std::process::exit(1);
        });

    if !status.success() {
        std::process::exit(status.code().unwrap_or(1));
    }
}
