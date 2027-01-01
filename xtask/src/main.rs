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
        count: 1,
        purpose: "Entry point of a run with the tap of the viewer",
    },
    AllowedFeatureGate {
        path: "cpu/pool.rs",
        predicate: r#"feature = "viz""#,
        count: 15,
        purpose: "The tap of the viewer beside the channels of a worker and of the coordinator: exact drain counters, window requests, samples and the end of a round",
    },
    AllowedFeatureGate {
        path: "cpu/pool.rs",
        predicate: r#"not(feature = "viz")"#,
        count: 10,
        purpose: "Empty stand-ins for the types of the tap, so that a build without visualization carries nothing",
    },
    AllowedFeatureGate {
        path: "cpu/pool.rs",
        predicate: r#"all(test, not(feature = "viz"))"#,
        count: 1,
        purpose: "Check that plain workers skip optional port dispatch and reply checks without the viewer",
    },
    AllowedFeatureGate {
        path: "cpu/rounds.rs",
        predicate: r#"feature = "viz""#,
        count: 6,
        purpose: "The viewer's wrapper of a process in the drain, and the hooks of a worker for its tap and its samples",
    },
    AllowedFeatureGate {
        path: "cpu/partitioned.rs",
        predicate: r#"feature = "viz""#,
        count: 4,
        purpose: "Rank-zero publication of the rounds of a partition. Partition wakes request no window",
    },
    AllowedFeatureGate {
        path: "cpu/partitioned.rs",
        predicate: r#"not(feature = "viz")"#,
        count: 1,
        purpose: "The unused tap parameter of a build without visualization",
    },
    AllowedFeatureGate {
        path: "scalar.rs",
        predicate: r#"feature = "viz""#,
        count: 3,
        purpose: "Dispatch observed arrivals and expose read-only gauges for CPU workers",
    },
    AllowedFeatureGate {
        path: "scalar.rs",
        predicate: r#"all(test, not(feature = "viz"))"#,
        count: 2,
        purpose: "Define per-thread test counters and count all dispatches and those with port options enabled",
    },
    AllowedFeatureGate {
        path: "scalar/sack.rs",
        predicate: r#"all(test, not(feature = "viz"))"#,
        count: 2,
        purpose: "Count packet kind and host table checks for reply rows in the plain worker test",
    },
    AllowedFeatureGate {
        path: "scalar/host.rs",
        predicate: r#"feature = "viz""#,
        count: 2,
        purpose: "Observe PFC frames received at a host",
    },
    AllowedFeatureGate {
        path: "scalar/switch.rs",
        predicate: r#"feature = "viz""#,
        count: 6,
        purpose: "Observe PFC frames and ECN marks at a switch egress",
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
        count: 2,
        purpose: "Call the multicore engine without a tap when visualization is compiled out",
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
        count: 49,
        purpose: "CUDA test hooks force either days_round kernel, inject capacity faults and panics, and record run steps, captured kernel handles and live module counts. They also probe memory selection, worklist compaction, merges, frame packing and import order",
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
        count: 21,
        purpose: "Metal test hooks force either days_round pipeline, inject a panic after execution, exercise worklist compaction and record peak occupancy of streams, remote staging and queues",
    },
    AllowedFeatureGate {
        path: "metal.rs",
        predicate: r#"not(feature = "metal-test-hooks")"#,
        count: 1,
        purpose: "Without Metal test hooks the kernel source omits arena occupancy tracking, RESUME scan counts and the merge audit",
    },
    AllowedFeatureGate {
        path: "cuda.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 9,
        purpose: "CUDA planner test hooks compare full plans, report plan sizes, mechanism plane word counts and partition layouts, count whole-fabric PFC scans and check that a single partition matches the full plan",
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
        count: 34,
        purpose: "CUDA builds support a single device partition or one runner per device for grouped partitions. Device partitions combine channel faults, share retry state and report retry traces on success or device error. The error for a plan that does not fit on its device, and its message, exist only with devices",
    },
    AllowedFeatureGate {
        path: "partition/protocol.rs",
        predicate: r#"feature = "cuda""#,
        count: 2,
        purpose: "CUDA builds include device capacity faults in the round protocol and order them by rank and partition after CPU channel faults",
    },
    AllowedFeatureGate {
        path: "device_pfc.rs",
        predicate: r#"any(test, all(feature = "cuda", feature = "planner-test-hooks"))"#,
        count: 3,
        purpose: "The default plan unit test and CUDA planner test hooks count whole-fabric PFC scans in a thread-local counter that resets on read",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"any(feature = "cuda-test-hooks", all(feature = "metal-test-hooks", target_vendor = "apple"))"#,
        count: 2,
        purpose: "CUDA and Apple Metal test hooks expose merge audit rows",
    },
    AllowedFeatureGate {
        path: "metal.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 5,
        purpose: "Metal planner test hooks compare full plans and report plan sizes and mechanism plane word counts",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"any(test, feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 3,
        purpose: "Unit tests and device backends use compact readback sizing and the codecs for mechanism rows and collective stages",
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
        purpose: "Unit tests and device backends apply arena caps, grow per-entity capacity on retries and replay warm starts",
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
        purpose: "Unit tests and device backends classify compact event records, select their storage widths and decode them",
    },
    AllowedFeatureGate {
        path: "tcp_ledger.rs",
        predicate: r#"any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 1,
        purpose: "Device backends retain initial non-TCP orphan packet descriptors to reconstruct compact records during readback",
    },
    AllowedFeatureGate {
        path: "tcp_ledger_ring.rs",
        predicate: r#"any(test, feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 3,
        purpose: "Unit tests and device backends use ledger ring head and high-water indices and read back peak occupancy by flow",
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
        purpose: "Suppress dead-code warnings for credit packing and readback when host-only builds need just the sizing helpers",
    },
    AllowedFeatureGate {
        path: "device_bbr.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "Suppress dead-code warnings for BBR packing and readback when host-only builds need just the sizing helpers",
    },
    AllowedFeatureGate {
        path: "device_falcon.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "Suppress dead-code warnings for Falcon packing and readback when host-only builds need just the sizing helpers",
    },
    AllowedFeatureGate {
        path: "device_hpcc.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "Suppress dead-code warnings for HPCC packing and readback when host-only builds need just the sizing helpers",
    },
    AllowedFeatureGate {
        path: "device_pfc.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "Suppress dead-code warnings for PFC packing and readback when host-only builds need just the sizing helpers",
    },
    AllowedFeatureGate {
        path: "device_sack.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "Suppress dead-code warnings for SACK packing and readback when host-only builds need just the sizing helpers",
    },
    AllowedFeatureGate {
        path: "device_sack.rs",
        predicate: r#"any(test, feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 1,
        purpose: "Device uploads use TcpCapacityFloors to pack each SACK ring at its planned capacity",
    },
    AllowedFeatureGate {
        path: "device_spray.rs",
        predicate: r#"not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))"#,
        count: 1,
        purpose: "Suppress dead-code warnings for spray packing and readback when host-only builds need just the sizing helpers",
    },
    AllowedFeatureGate {
        path: "lib.rs",
        predicate: r#"any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))"#,
        count: 3,
        purpose: "Device builds share planner capacity tables and plane construction and export RoundKernel to select between the two days_round kernels",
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
        purpose: "Unit tests and planner test hooks compare precomputed capacity tables with reference scans for TCP, RoCE and Swift. The reference TCP ledger bound needs the original planning horizon",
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
        predicate: r#"feature = "planner-test-hooks""#,
        count: 10,
        purpose: "Planner test hooks compare flow and generator indexes against reference scans, check stage lookups and count generator passes per thread",
    },
    AllowedFeatureGate {
        path: "scalar.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 11,
        purpose: "Verify the Scalar stage index and expose counters for stage scans, PFC service and control packet insertion",
    },
    AllowedFeatureGate {
        path: "scalar.rs",
        predicate: r#"all(debug_assertions, any(test, feature = "planner-test-hooks"))"#,
        count: 2,
        purpose: "Debug builds of the tests check a switch queue's byte counter and class order against its contents after each switch event. No other build compiles the check, so the proofs do not extract it",
    },
    AllowedFeatureGate {
        path: "scalar/source.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 3,
        purpose: "Count queue entries inspected when inserting a host control packet",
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
        purpose: "Planner test hooks expose channel high-water readback length, validator index checks, generator pass counts, per-host stage widths, CPU batch buffer counts and control insertion scans",
    },
    AllowedFeatureGate {
        path: "cpu.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 2,
        purpose: "Planner test hooks count the packets that a logical process still holds at the end of a run without a reference to them",
    },
    AllowedFeatureGate {
        path: "cpu/end.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 1,
        purpose: "The count of these packets where the end of a run leaves them out",
    },
    AllowedFeatureGate {
        path: "phase_marks.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 3,
        purpose: "Planner test hooks let memory probes install a thread-local callback at phase boundaries. Without the hooks, mark does nothing",
    },
    AllowedFeatureGate {
        path: "stage_sizing.rs",
        predicate: r#"feature = "planner-test-hooks""#,
        count: 1,
        purpose: "the per-host stage-width probe used by `tests/stage_stream_width.rs` is available only through planner test hooks",
    },
];

/// Stage progress helpers in `scalar.rs`.
const STAGE_HELPERS: &[&str] = &["complete_local_successors", "record_inbound_progress"];

/// Host handlers on the collective and compute stage path in `scalar/host.rs`.
/// Each runs per event on a host holding up to 2(n - 1) stage generators, so each must reach the
/// host's tables through the counted stage view (`audit_scalar_table_access`).
const HOST_STAGE_HANDLERS: &[&str] = &[
    "host_packet_arrival",
    "activate_ready_collectives",
    "publish_progress",
    "ready", // `stage::Batch::ready` selects the next stage through the counted view.
    "activate_wrapped_stage",
    "start_compute_stage",
    "host_compute_timer",
    "finish_compute",
    "push_stage_progress",
    "host_tcp_initial_send",
    "start_tcp",
    "try_sack_arrival",
    "host_sack_ack",
    "tcp_data_with",
    "host_tcp_data_arrival",
    "host_tcp_ack_arrival",
    "prepare_tcp_attempts",
    "install_tcp_attempts",
    // Queue-pair transitions use keyed lookups through the counted view.
    "host_roce_feedback_arrival",
    "roce_feedback",
    "complete_pair",
    // An arrival advances collective stages waiting on the pair's Go-back-N frontier.
    // A stage release re-anchors and arms the pair.
    "host_roce_data_arrival",
    // Selective-recovery RoCE transitions (R25) use keyed lookups through the counted view.
    "host_roce_selective_feedback_arrival",
    "selective_feedback",
    "host_roce_selective_data_arrival",
    "start_roce_stage",
    // Swift queue-pair transitions use keyed lookups through the counted view.
    "host_swift_feedback_arrival",
    "host_swift_data_arrival",
    "host_swift_drain_timer",
    // HPCC queue-pair transitions use the same keyed lookups through the counted view.
    "host_hpcc_feedback_arrival",
    "hpcc_feedback",
    "host_hpcc_data_arrival",
    // A stage notification's sender timer completes its local successors. Its arrival
    // advances waiting stages through the counted view.
    "host_notify_timer",
    "finish_notify",
    "host_notify_arrival",
];

/// The functions of `scalar/host.rs` and `scalar/host/pair.rs` that may read a host's generator or
/// TCP-receiver table outside the stage view (`audit_scalar_table_access`, default-deny). Neither
/// scans one.
const SCALAR_TABLE_SCANNERS: &[AllowedTableScanner] = &[AllowedTableScanner {
    scope: "ask_card",
    reason: "reads the one generator at the place that the card chose",
}];
const PAIR_TABLE_SCANNERS: &[AllowedTableScanner] = &[AllowedTableScanner {
    scope: "build_frame",
    reason: "reads the one generator at the place that the card chose",
}];
const CARD_TABLE_SCANNERS: &[AllowedTableScanner] = &[AllowedTableScanner {
    scope: "sends",
    reason: "reads the size of the next frame of the one generator that the card chose",
}];

/// The tick and the frame of a RoCE sender in `scalar/host/pair.rs`. Both read it by its place.
const PAIR_HANDLERS: &[&str] = &["host_pair_tick", "tick", "host_frame", "frame"];

/// The timeout handlers in `scalar/host/timeout.rs`, all on the counted stage view.
const TIMEOUT_HANDLERS: &[&str] = &[
    "host_roce_timeout",
    "host_roce_selective_timeout",
    "host_swift_timeout",
    "host_hpcc_timeout",
];

/// The arrival of Falcon data in `scalar/host/falcon.rs`. It advances the stages that wait for the
/// flow, through the counted stage view.
const FALCON_HANDLERS: &[&str] = &["falcon_receive"];

/// The functions of `scalar/host/bbr.rs` that may read a host's tables. Neither scans one.
const BBR_TABLE_SCANNERS: &[AllowedTableScanner] = &[
    AllowedTableScanner {
        scope: "step",
        reason: "reads the one generator at its place and the rows of its flow by key",
    },
    AllowedTableScanner {
        scope: "bbr_endpoint",
        reason: "looks up the one row of the flow by key",
    },
];

/// The only function of `scalar/host/timeout.rs` that may scan a host's generator table.
const TIMEOUT_TABLE_SCANNERS: &[AllowedTableScanner] = &[AllowedTableScanner {
    scope: "host_tcp_timeout",
    reason: "runs per timeout firing and matches by timer identity, not flow; keying it needs a timer map refreshed at every active_timer store",
}];

/// The keyed accessor in `executor/src/scalar.rs` that reads one generator outside the stage view.
const SOURCE_ACCESSORS: &[AllowedTableScanner] = &[AllowedTableScanner {
    scope: "source_view",
    reason: "borrows the one generator at a position the stage index gave; the view it returns holds no table",
}];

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
];

/// `executor/src/cpu/start.rs` builds the processes of a run once, before the first round.
const CPU_START_TABLE_SCANNERS: &[AllowedTableScanner] = &[AllowedTableScanner {
    scope: "queue_pair_tokens",
    reason: "once per CPU run, before the first round: maps every RoCE queue pair's two tokens to its source LP, so token import is keyed",
}];

/// `executor/src/stage_index.rs` derives the index from the tables and keeps the retired scans as
/// test oracles; a lookup helper added there must be keyed like the rest.
const STAGE_INDEX_TABLE_SCANNERS: &[AllowedTableScanner] = &[
    AllowedTableScanner {
        scope: "build",
        reason: "derives a host's index once, when the transition state is constructed, not per event",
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
    for (file, stage_functions, scanners) in [
        ("executor/src/scalar.rs", STAGE_HELPERS, SOURCE_ACCESSORS),
        (
            "executor/src/scalar/host.rs",
            HOST_STAGE_HANDLERS,
            SCALAR_TABLE_SCANNERS,
        ),
        (
            "executor/src/scalar/host/pair.rs",
            PAIR_HANDLERS,
            PAIR_TABLE_SCANNERS,
        ),
        (
            "executor/src/scalar/host/timeout.rs",
            TIMEOUT_HANDLERS,
            TIMEOUT_TABLE_SCANNERS,
        ),
        (
            "executor/src/scalar/host/falcon.rs",
            FALCON_HANDLERS,
            &[][..],
        ),
        (
            "executor/src/scalar/host/bbr.rs",
            &[][..],
            BBR_TABLE_SCANNERS,
        ),
        (
            "executor/src/scalar/pfc/host.rs",
            &["snapshot", "phase_one", "publish"][..],
            &[][..],
        ),
        (
            "executor/src/scalar/pfc/reception.rs",
            &["host"][..],
            &[][..],
        ),
    ] {
        if let Err(error) =
            audit_scalar_table_access(&workspace.join(file), stage_functions, scanners)
        {
            failures.push(format!("{file} table-access audit failed:\n{error}"));
        }
    }
    for (file, allow_list) in [
        ("executor/src/scalar/switch.rs", &[][..]),
        ("executor/src/scalar/card.rs", CARD_TABLE_SCANNERS),
        ("executor/src/scalar/pfc/order.rs", &[][..]),
        ("executor/src/scalar/pfc/egress.rs", &[][..]),
        ("executor/src/cpu.rs", CPU_TABLE_SCANNERS),
        ("executor/src/cpu/start.rs", CPU_START_TABLE_SCANNERS),
        ("executor/src/cpu/rounds.rs", &[][..]),
        ("executor/src/cpu/end.rs", &[][..]),
        ("executor/src/stage_index.rs", STAGE_INDEX_TABLE_SCANNERS),
    ] {
        if let Err(error) = audit_table_scans(&workspace.join(file), allow_list) {
            failures.push(format!("host-table scan audit of {file} failed:\n{error}"));
        }
    }

    if failures.is_empty() {
        println!("legacy boundary audit: PASS");
        println!("semantic feature-gate audit: PASS");
        println!(
            "scalar table-access audit (scalar.rs, scalar/host.rs, scalar/host/pair.rs, scalar/host/timeout.rs, scalar/host/falcon.rs, scalar/host/bbr.rs, PFC host steps): PASS"
        );
        println!(
            "host-table scan audit (scalar/switch.rs, cpu.rs, cpu/start.rs, cpu/rounds.rs, cpu/end.rs, stage_index.rs): PASS"
        );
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
