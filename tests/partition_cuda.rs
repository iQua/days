//! CUDA partitions must match the CPU partitions' round records and Scalar's complete state.
//!
//! For each map, compare the CPU reference against mixed GPU and CPU placements, multiple
//! partitions sharing one device, and partitions spread across devices when available.
//! Check frontiers, horizons, event counts and frame fingerprints round by round. When all
//! partitions report their minimum pending time after import, the least must equal the frontier.
//!
//! Concurrent runs acquire their device guards in ascending ordinal order.
#![cfg(feature = "cuda")]

use std::path::Path;

use days::scenario::compile_config;
use days_executor::partition::{
    PartitionError, PartitionKind, PartitionMap, PartitionPolicy, PartitionedConfig,
    PartitionedResult, PartitionedRun, run_partitioned,
};
use days_executor::{
    CpuConfig, CudaConfig, ObservationMode, RunResult, SimulationImage, cuda_device_count,
    cuda_device_plans, run_scalar_with_observations,
};

const RAIL_MINI_ROCE: &str = "configs/rail/rail_mini_roce.toml";

const FIXTURES: &[&str] = &[
    "configs/benchmarks/baseline/fattree_k4_f8_st.toml",
    "configs/leanguard/tcp_reno.toml",
    "configs/leanguard/pfc_switch.toml",
    "configs/roce_fixed_rate/roce_fixed_rate_mixed.toml",
    "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml",
    RAIL_MINI_ROCE,
    "configs/rail/rail_mini_tcp_allgather.toml",
    "configs/collective_rendezvous.toml",
];

const MAPS: &[PartitionPolicy] = &[
    PartitionPolicy::Lpt,
    PartitionPolicy::SeededRandom(0x5eed),
    PartitionPolicy::RailAligned,
];

fn lower(relative: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(relative);
    compile_config(&path).unwrap_or_else(|error| panic!("{relative} must lower: {error}"))
}

fn cpu() -> PartitionKind {
    PartitionKind::Cpu {
        config: CpuConfig {
            workers: 1,
            spin_before_park: 0,
            ..CpuConfig::default()
        },
    }
}

fn gpu(device: usize) -> PartitionKind {
    PartitionKind::Cuda {
        config: CudaConfig {
            device_index: device,
            ..CudaConfig::default()
        },
    }
}

fn run(
    image: &SimulationImage,
    kinds: Vec<PartitionKind>,
    policy: PartitionPolicy,
    mode: ObservationMode,
) -> PartitionedRun {
    let config = PartitionedConfig {
        kinds,
        policy,
        hint: None,
        round_records: true,
        timing: false,
        cross_channel_capacity: None,
    };
    run_partitioned(image, None, &config, mode).unwrap_or_else(|error| {
        panic!(
            "{:?} {policy:?} failed: {error}",
            config.kinds.iter().map(label).collect::<Vec<_>>()
        )
    })
}

fn label(kind: &PartitionKind) -> String {
    match kind {
        PartitionKind::Cpu { .. } => "cpu".into(),
        PartitionKind::Cuda { config } => format!("gpu{}", config.device_index),
    }
}

fn result(image: &SimulationImage, run: &PartitionedRun) -> RunResult {
    run.result
        .clone()
        .into_run_result(image)
        .expect("slices concatenate")
}

/// Test hooks count both traversals of the outbound channels (discovery and payload copy)
/// independently against the sent segments, and the imports against the received segments.
#[cfg(feature = "cuda-test-hooks")]
#[test]
fn exchange_visits_only_the_rounds_touched_channels() {
    let image = lower(FIXTURES[0]);
    let run = run(
        &image,
        vec![gpu(0); 2],
        PartitionPolicy::Lpt,
        ObservationMode::Summary,
    );
    let cut = image
        .channels
        .iter()
        .filter(|c| run.map.owner(c.source.0 as usize) != run.map.owner(c.target.0 as usize))
        .count() as u64;
    assert!(
        run.rounds.iter().any(|round| {
            let touched: u64 = round.frames.iter().map(|frame| frame.segments).sum();
            touched > 0 && touched * 8 <= cut
        }),
        "exercise a nonempty round that touches at most an eighth of the cut"
    );
}

#[test]
fn cuda_partition_clocks_are_opt_in_and_preserve_state() {
    let image = lower("configs/leanguard/pfc_switch.toml");
    let mode = ObservationMode::Summary;
    let scalar = run_scalar_with_observations(&image, None, mode).expect("Scalar runs");
    let fingerprint = PartitionedResult::Whole(Box::new(scalar))
        .fingerprint(&image)
        .unwrap();
    let devices = cuda_device_count().expect("CUDA devices");
    assert!(devices > 0);
    for partitions in [2, 3] {
        for devices in 1..=devices.min(2) {
            let mut config = PartitionedConfig {
                kinds: (0..partitions)
                    .map(|partition| gpu(partition % devices))
                    .collect(),
                policy: PartitionPolicy::Lpt,
                hint: None,
                round_records: false,
                timing: false,
                cross_channel_capacity: None,
            };
            let off = run_partitioned(&image, None, &config, mode).expect("untimed CUDA runs");
            assert_eq!(off.totals.partition_clocks.capacity(), 0);
            assert_eq!(off.result.fingerprint(&image).unwrap(), fingerprint);
            assert!(
                off.totals.cross_records > 0,
                "LPT fixture exchanges records"
            );

            if partitions == 2 {
                // Untimed LPT totals for two partitions on either one or two devices.
                assert_eq!(off.totals.rounds, 36);
                assert_eq!(off.totals.events, 278);
                assert_eq!(off.totals.cross_records, 52);
                assert_eq!(off.totals.capacity_restarts, 0);
                assert_eq!(off.totals.seeded_events, [1, 2]);
                assert_eq!(off.totals.relaunches, 0);
            }
            config.timing = true;
            let mut on = run_partitioned(&image, None, &config, mode).expect("timed CUDA runs");
            assert_eq!(on.result.fingerprint(&image).unwrap(), fingerprint);
            let clocks = std::mem::take(&mut on.totals.partition_clocks);
            assert_eq!(off.totals, on.totals);
            assert_eq!(clocks.len(), partitions);
            for (device, first) in clocks[..devices].iter().enumerate() {
                let mut runner_host_ns = 0;
                for clock in clocks.iter().skip(device).step_by(devices) {
                    assert!(clock.loop_wall_ns > 0);
                    assert_eq!(clock.loop_wall_ns, first.loop_wall_ns);
                    assert!(clock.graph_device_ns.unwrap() > 0);
                    assert!(clock.exchange_host_ns > 0);
                    let frame_copy_ns = clock.frame_copy_ns.unwrap();
                    assert!(frame_copy_ns > 0);
                    runner_host_ns +=
                        clock.exchange_host_ns + clock.exchange_wait_ns + frame_copy_ns;
                }
                assert!(runner_host_ns <= first.loop_wall_ns);
            }
        }
    }
}

/// The device kinds of `k` partitions to check: GPU+CPU both ways, GPU+GPU on one device, and,
/// with more devices, GPU+GPU across them.
fn device_kinds(partitions: usize) -> Vec<Vec<PartitionKind>> {
    let devices = cuda_device_count().expect("a CUDA device");
    let mut kinds = match partitions {
        2 => vec![
            vec![gpu(0), cpu()],
            vec![cpu(), gpu(0)],
            vec![gpu(0), gpu(0)],
        ],
        _ => vec![
            vec![gpu(0), cpu(), gpu(0)],
            vec![cpu(), gpu(0), cpu()],
            vec![gpu(0), gpu(0), gpu(0)],
        ],
    };
    if devices > 1 {
        kinds.push(
            (0..partitions)
                .map(|partition| gpu(partition % devices))
                .collect(),
        );
    }
    kinds
}

/// Compares `run`'s rounds with the CPU+CPU reference's, frame for frame, and names the first
/// difference.
fn assert_rounds_equal(
    label: &str,
    reference: &PartitionedRun,
    run: &PartitionedRun,
    audited: bool,
) {
    assert_eq!(
        reference.rounds.len(),
        run.rounds.len(),
        "{label}: round record count"
    );
    assert_eq!(
        run.rounds.len() as u64,
        run.totals.rounds,
        "{label}: round records match total rounds"
    );
    for (expected, actual) in reference.rounds.iter().zip(&run.rounds) {
        assert_eq!(
            (expected.frontier_ns, expected.exclusive_horizon_ns),
            (actual.frontier_ns, actual.exclusive_horizon_ns),
            "{label}: round {} horizon",
            expected.round
        );
        for (left, right) in expected.frames.iter().zip(&actual.frames) {
            assert_eq!(
                left, right,
                "{label}: round {} frame {} -> {}",
                expected.round, left.source, left.target
            );
        }
        assert_eq!(
            expected.frames.len(),
            actual.frames.len(),
            "{label}: round {} frames",
            expected.round
        );
        assert_eq!(
            expected.events, actual.events,
            "{label}: round {} events",
            expected.round
        );
        // A CPU partition reports its post-import minimum under test hooks only.
        if audited {
            assert_eq!(
                actual.post_import_minimum_ns,
                Some(actual.frontier_ns),
                "{label}: round {} post-import audit",
                actual.round
            );
        }
    }
    assert_eq!(
        reference.totals.rounds, run.totals.rounds,
        "{label}: rounds"
    );
    assert_eq!(
        reference.totals.events, run.totals.events,
        "{label}: events"
    );
    assert_eq!(
        reference.totals.cross_records, run.totals.cross_records,
        "{label}: cross records"
    );
    assert_eq!(
        reference.totals.seeded_events, run.totals.seeded_events,
        "{label}: seeded events"
    );
}

fn check_fixture(image: &SimulationImage, fixture: &str, partitions_list: &[usize]) {
    let mut scalar = run_scalar_with_observations(image, None, ObservationMode::Full)
        .unwrap_or_else(|error| panic!("{fixture}: Scalar failed: {error}"));
    scalar.diagnostics = None;
    for &partitions in partitions_list {
        for policy in MAPS {
            let reference = run(
                image,
                vec![cpu(); partitions],
                *policy,
                ObservationMode::Full,
            );
            for kinds in device_kinds(partitions) {
                let label = format!(
                    "{fixture} k = {partitions} {policy:?} {:?}",
                    kinds.iter().map(label).collect::<Vec<_>>()
                );
                let audited = cfg!(feature = "test")
                    || kinds
                        .iter()
                        .all(|kind| matches!(kind, PartitionKind::Cuda { .. }));
                let run = run(image, kinds, *policy, ObservationMode::Full);
                assert_rounds_equal(&label, &reference, &run, audited);
                assert!(
                    result(image, &run) == scalar,
                    "{label}: differs from Scalar"
                );
            }
        }
    }
}

#[test]
fn device_partitions_equal_the_cpu_kind_frame_for_frame_and_scalar() {
    for fixture in FIXTURES {
        let image = lower(fixture);
        check_fixture(&image, fixture, &[2, 3]);
    }
}

/// A checkpoint seeds queues, in-service packets, in-flight events and TCP ledgers into the
/// partitions' plans. A checkpoint is a `RunResult` and holds no partition content, so a k = 2
/// checkpoint taken on GPU+CPU partitions resumes on one device (k = 1), on every device kind at
/// k = 2 and k = 3, and on CPU+CPU partitions, to Scalar's state.
#[test]
fn device_partitions_resume_a_checkpoint() {
    for fixture in FIXTURES {
        let image = lower(fixture);
        let half = image.stop_time_ns / 4;
        let config = PartitionedConfig {
            kinds: vec![gpu(0), cpu()],
            policy: MAPS[1],
            hint: None,
            round_records: false,
            timing: false,
            cross_channel_capacity: None,
        };
        let checkpoint = run_partitioned(&image, Some(half), &config, ObservationMode::Summary)
            .unwrap_or_else(|error| panic!("{fixture}: checkpoint failed: {error}"));
        let checkpoint = result(&image, &checkpoint);
        let expected =
            run_scalar_with_observations(&image, Some(half), ObservationMode::Summary).unwrap();
        assert!(checkpoint == expected, "{fixture}: the checkpoint differs");
        let mut resumed = image.clone();
        resumed.host_states.clone_from(&checkpoint.host_states);
        resumed.switch_states.clone_from(&checkpoint.switch_states);
        resumed
            .initial_packets
            .clone_from(&checkpoint.resident_packets);
        resumed
            .initial_events
            .clone_from(&checkpoint.pending_events);
        let mut whole = run_scalar_with_observations(&resumed, None, ObservationMode::Full)
            .expect("Scalar resumes");
        whole.diagnostics = None;
        let one_device = run(&resumed, vec![gpu(0)], MAPS[0], ObservationMode::Full);
        assert!(
            result(&resumed, &one_device) == whole,
            "{fixture}: resumed at k = 1 on a device"
        );
        check_fixture(&resumed, fixture, &[2, 3]);
    }
}

/// One transition per LP per launch: a device round needs several launches, so the relaunch path
/// (the graph launched again unarmed) runs, and changes nothing.
#[test]
fn relaunched_device_rounds_change_nothing() {
    for fixture in [FIXTURES[0], FIXTURES[1], FIXTURES[5]] {
        let image = lower(fixture);
        let mut scalar = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        scalar.diagnostics = None;
        let reference = run(&image, vec![cpu(); 2], MAPS[1], ObservationMode::Full);
        let stepped = |device| PartitionKind::Cuda {
            config: CudaConfig {
                device_index: device,
                max_transitions_per_lp_per_round: 1,
                ..CudaConfig::default()
            },
        };
        for kinds in [vec![stepped(0), cpu()], vec![stepped(0), stepped(0)]] {
            let label = format!(
                "{fixture} {:?}",
                kinds.iter().map(label).collect::<Vec<_>>()
            );
            let run = run(&image, kinds, MAPS[1], ObservationMode::Full);
            assert!(run.totals.relaunches > 0, "{label}: no relaunch");
            assert_rounds_equal(&label, &reference, &run, cfg!(feature = "test"));
            assert!(
                result(&image, &run) == scalar,
                "{label}: differs from Scalar"
            );
        }
    }
}

/// Starting each device channel ring at one record forces a capacity fault. The retry
/// raises the affected capacity floor and restarts every partition from the window start.
/// The final state must still match Scalar.
#[test]
fn a_device_capacity_fault_restarts_every_partition_and_changes_nothing() {
    for fixture in [FIXTURES[0], RAIL_MINI_ROCE] {
        let image = lower(fixture);
        let mut scalar = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        scalar.diagnostics = None;
        let tight = |device| PartitionKind::Cuda {
            config: CudaConfig {
                device_index: device,
                max_channel_events_per_stream: Some(1),
                max_capacity_retries: 1_000,
                ..CudaConfig::default()
            },
        };
        let [gpu_cpu, gpu_gpu] = [vec![tight(0), cpu()], vec![tight(0), tight(0)]].map(|kinds| {
            let run = run(
                &image,
                kinds,
                PartitionPolicy::SeededRandom(0x5eed),
                ObservationMode::Full,
            );
            assert!(run.totals.capacity_restarts > 0, "{fixture}: no restart");
            assert_eq!(
                run.totals.capacity_restarts as usize,
                run.device_retry_trace.len(),
                "{fixture}: one retry record per restart"
            );
            assert!(
                result(&image, &run) == scalar,
                "{fixture}: differs after restarts"
            );
            run.totals.capacity_restarts
        });
        if fixture == RAIL_MINI_ROCE {
            // Collecting the receiver's simultaneous import faults grows their rings together.
            let counts = format!(
                "{fixture} restarts: GPU 0 + CPU {gpu_cpu} (limit 10), GPU 0 + GPU 0 {gpu_gpu} (limit 21)"
            );
            eprintln!("{counts}");
            assert!(gpu_cpu <= 10 && gpu_gpu <= 21, "{counts}");
        }
    }
}

/// The reported peak of the event heaps is the smallest cap that needs no restart.
#[test]
fn the_reported_heap_peak_is_the_capacity_that_the_run_needs() {
    let mut restarted = 0;
    for fixture in FIXTURES {
        let image = lower(fixture);
        let with = |cap: Option<usize>| {
            let mut config = CudaConfig {
                max_capacity_retries: 1_000,
                ..CudaConfig::default()
            };
            config.capacity_caps.fallback_fel_events_per_lp = cap;
            let run = run(
                &image,
                vec![PartitionKind::Cuda { config }; 2],
                PartitionPolicy::Lpt,
                ObservationMode::Summary,
            );
            let memory = run.totals.partition_memory;
            let peak = memory.iter().map(|m| m.heap_peak).max().unwrap() as usize;
            (peak, run.totals.capacity_restarts)
        };
        let (peak, _) = with(None);
        // A cap leaves room for the events that the image starts with.
        let mut initial = vec![0; image.nodes.len()];
        for event in &image.initial_events {
            initial[event.target.0 as usize] += 1;
        }
        let initial = initial.into_iter().max().unwrap();
        eprintln!("{fixture}: heap peak {peak}, initial {initial}");
        assert_eq!(with(Some(peak)), (peak, 0), "{fixture}");
        if peak > initial {
            assert!(with(Some(peak - 1)).1 > 0, "{fixture}: peak {peak}");
            restarted += 1;
        }
    }
    assert!(restarted > 0, "no fixture fills a heap during its run");
}

/// A run whose larger plan after a restart does not fit names the device and the restart.
#[test]
fn a_restart_that_does_not_fit_is_named() {
    let image = lower(RAIL_MINI_ROCE);
    let mut config = CudaConfig {
        max_channel_events_per_stream: Some(1),
        max_capacity_retries: 1_000,
        ..CudaConfig::default()
    };
    let map = PartitionMap::compute(&image, 2, PartitionPolicy::RailAligned, None).unwrap();
    let mode = ObservationMode::Summary;
    let plans = cuda_device_plans(&image, None, config, mode, &map, &[0, 0]).unwrap();
    config.max_device_bytes = plans.iter().map(|plan| plan.planned_bytes).max();
    let partitioned = PartitionedConfig {
        kinds: vec![PartitionKind::Cuda { config }; 2],
        policy: PartitionPolicy::RailAligned,
        hint: None,
        round_records: false,
        timing: false,
        cross_channel_capacity: None,
    };
    let error = run_partitioned(&image, None, &partitioned, mode).expect_err("the plan grows");
    let PartitionError::DeviceMemory { ref restarts, .. } = error else {
        panic!("{error}");
    };
    assert!(!restarts.is_empty());
    assert!(
        error
            .to_string()
            .contains("; the run started again with larger arenas after ["),
        "{error}"
    );
}

/// An injected zero-capacity arena faults on every attempt that uses it. Once retries
/// run out, the partitioned error must match a single device's error, including the
/// lowest-numbered failing LP's fault and the full retry trace.
#[cfg(feature = "cuda-test-hooks")]
#[test]
fn device_partitions_report_a_single_devices_error() {
    let devices = cuda_device_count().expect("a CUDA device");
    let mut compared = 0;
    for fixture in [FIXTURES[0], FIXTURES[1]] {
        let image = lower(fixture);
        for (arena, mode) in [
            (
                days_executor::CudaArena::ServiceStream,
                ObservationMode::Summary,
            ),
            (
                days_executor::CudaArena::GeneratorStream,
                ObservationMode::Summary,
            ),
            (days_executor::CudaArena::Departures, ObservationMode::Full),
            (days_executor::CudaArena::Arrivals, ObservationMode::Full),
        ] {
            let injected = |device| CudaConfig {
                device_index: device,
                max_capacity_retries: 3,
                fault_injection: Some(arena),
                ..CudaConfig::default()
            };
            // An arena the fixture never uses does not fault.
            let Err(single) =
                days_executor::run_cuda_with_observations(&image, None, injected(0), mode)
            else {
                continue;
            };
            compared += 1;
            let mut kinds = vec![
                vec![
                    PartitionKind::Cuda {
                        config: injected(0)
                    };
                    2
                ],
                vec![
                    PartitionKind::Cuda {
                        config: injected(0)
                    };
                    3
                ],
            ];
            if devices > 1 {
                kinds.push(
                    (0..3)
                        .map(|partition| PartitionKind::Cuda {
                            config: injected(partition % devices),
                        })
                        .collect(),
                );
            }
            for kinds in kinds {
                let config = PartitionedConfig {
                    kinds,
                    policy: MAPS[1],
                    hint: None,
                    round_records: false,
                    timing: false,
                    cross_channel_capacity: None,
                };
                let error = run_partitioned(&image, None, &config, mode)
                    .expect_err("the injected arena faults");
                assert_eq!(
                    error,
                    days_executor::partition::PartitionError::Cuda(single.clone()),
                    "{fixture} {arena:?} k = {}",
                    config.kinds.len()
                );
            }
        }
    }
    assert!(compared >= 4, "only {compared} injected arenas faulted");
}

/// The base import publishes an LP's newly active channel rings in ascending channel order,
/// including when the partition receives the higher channel id from an earlier peer.
#[cfg(feature = "cuda-test-hooks")]
#[test]
fn two_peer_imports_publish_in_channel_order() {
    use days_executor::partition::{Frame, PartitionMap};
    use days_executor::{EventKind, event_phase};

    let image = lower("configs/leanguard/pfc_switch.toml");
    let (low, high) = image
        .channels
        .iter()
        .enumerate()
        .find_map(|(low, a)| {
            (low + 1..image.channels.len()).find_map(|high| {
                let b = &image.channels[high];
                (a.target == b.target && a.source != b.source).then_some((low, high))
            })
        })
        .expect("two producers send into the same LP");
    let node = image.channels[low].target;
    let mut owners = vec![2; image.nodes.len()];
    let arrival_phase = u64::from(event_phase(EventKind::RemoteArrival));
    let frames = [high, low].map(|channel| {
        let source = image.channels[channel].source;
        let peer = usize::from(channel == low);
        owners[source.0 as usize] = peer;
        // One data packet per ring. The event keys include their distinct producer ids.
        let mut words = vec![1, 0, peer as u64, 2, 1, 1, 100, 0, channel as u64, 1];
        words.extend([
            100,
            arrival_phase,
            source.0,
            0,
            channel as u64,
            0,
            64,
            0,
            0,
            0,
            0,
        ]);
        Frame::parse(words).expect("valid peer frame")
    });
    let map = PartitionMap::from_owners(owners, 3).expect("two peers and one receiver");
    let published =
        days_executor::cuda::imported_channels_on_device_for_testing(&image, &map, node, &frames)
            .expect("device import succeeds");
    assert_eq!(
        published,
        [low as u64, high as u64],
        "device publication order"
    );
}

/// Export packs the golden frame word for word from the producer's shadow rings.
/// It skips a cross channel that wrote nothing this round.
#[cfg(feature = "cuda-test-hooks")]
#[test]
fn the_device_export_packs_the_golden_frame() {
    use days_executor::partition::Frame;
    use days_executor::{EventKind, event_phase};

    const ARRIVAL_PHASE: u64 = event_phase(EventKind::RemoteArrival) as u64;
    /// Golden frame from `executor/src/partition/frame.rs` for round 7, partition 1 to 2.
    /// Channel 3 contributes two records and channel 12 contributes one.
    const GOLDEN: [u64; 45] = [
        1,
        7,
        1,
        2,
        2,
        3,
        10000,
        0,
        3,
        2,
        10000,
        ARRIVAL_PHASE,
        5,
        0,
        1000,
        0,
        64,
        9223372036854775808,
        0,
        0,
        0,
        10001,
        ARRIVAL_PHASE,
        5,
        1,
        1001,
        1,
        65,
        1,
        0,
        0,
        0,
        12,
        1,
        10002,
        ARRIVAL_PHASE,
        5,
        2,
        1002,
        2,
        66,
        9223372036854775810,
        9000,
        1234,
        1,
    ];
    let segments = vec![
        (3, GOLDEN[10..32].to_vec()),
        (7, Vec::new()),
        (12, GOLDEN[34..45].to_vec()),
    ];
    let words = days_executor::cuda::pack_frame_on_device_for_testing(0, 7, 1, 2, &segments)
        .expect("the device packs the frame");
    assert_eq!(words, GOLDEN);
    let frame = Frame::parse(words).expect("the golden frame parses");
    assert_eq!(frame.words(), GOLDEN);
    let fnv = frame
        .words()
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
        });
    assert_eq!(fnv, 0x15fb_2f16_1e89_adb7);
    assert_eq!(frame.fnv1a64(), 0x15fb_2f16_1e89_adb7);
    let empty =
        days_executor::cuda::pack_frame_on_device_for_testing(0, 4, 0, 1, &[(5, Vec::new())])
            .expect("the device packs an empty frame");
    assert_eq!(empty, [1, 4, 0, 1, 0, 0, u64::MAX, 0]);
    assert_eq!(
        Frame::parse(empty).expect("empty frame parses").words(),
        [1, 4, 0, 1, 0, 0, u64::MAX, 0]
    );
}

/// A run that needs more rounds than `max_rounds` allows fails with the single device's error on
/// every device kind: `RoundLimitExceeded` for the plan's round capacity, and, after capacity
/// restarts (one-record rings), the same error inside `RetryFailed` with the restarts' trace.
#[test]
fn a_device_round_limit_reports_the_single_devices_error() {
    use days_executor::CudaError;
    use days_executor::partition::PartitionError;
    let devices = cuda_device_count().expect("a CUDA device");
    let image = lower(FIXTURES[0]);
    let limited = |device: usize, rounds: usize, tight: bool| CudaConfig {
        device_index: device,
        max_rounds: Some(rounds),
        max_channel_events_per_stream: tight.then_some(1),
        max_capacity_retries: 1_000,
        ..CudaConfig::default()
    };
    let needed = days_executor::run_cuda_with_observations(
        &image,
        None,
        CudaConfig::default(),
        ObservationMode::Summary,
    )
    .expect("the unlimited run succeeds")
    .rounds as usize;
    for (rounds, tight) in [
        (needed / 2, false),
        (needed, false),
        (needed + 1, false),
        (needed / 2, true),
    ] {
        let single = days_executor::run_cuda_with_observations(
            &image,
            None,
            limited(0, rounds, tight),
            ObservationMode::Summary,
        );
        let mut all = vec![
            vec![
                PartitionKind::Cuda {
                    config: limited(0, rounds, tight)
                };
                2
            ],
            vec![
                PartitionKind::Cuda {
                    config: limited(0, rounds, tight),
                },
                cpu(),
            ],
        ];
        if devices > 1 {
            all.push(vec![
                PartitionKind::Cuda {
                    config: limited(0, rounds, tight),
                },
                PartitionKind::Cuda {
                    config: limited(1, rounds, tight),
                },
            ]);
        }
        for kinds in all {
            let label = format!(
                "max_rounds {rounds} tight {tight} {:?}",
                kinds.iter().map(label).collect::<Vec<_>>()
            );
            let config = PartitionedConfig {
                kinds,
                policy: MAPS[0],
                hint: None,
                round_records: false,
                timing: false,
                cross_channel_capacity: None,
            };
            let partitioned = run_partitioned(&image, None, &config, ObservationMode::Summary);
            match (&single, partitioned) {
                (Ok(single), Ok(run)) => {
                    assert_eq!(run.totals.rounds, single.rounds, "{label}: rounds");
                }
                (Err(single @ CudaError::RoundLimitExceeded { .. }), Err(error)) => {
                    assert_eq!(error, PartitionError::Cuda(single.clone()), "{label}");
                }
                (
                    Err(CudaError::RetryFailed { error: single, .. }),
                    Err(PartitionError::Cuda(CudaError::RetryFailed {
                        error,
                        capacity_retry_trace,
                    })),
                ) => {
                    assert!(
                        matches!(**single, CudaError::RoundLimitExceeded { .. }),
                        "{label}: one device {single:?}"
                    );
                    assert_eq!(error, single.clone(), "{label}");
                    assert!(!capacity_retry_trace.is_empty(), "{label}: the trace");
                }
                (single, partitioned) => {
                    panic!("{label}: one device {single:?}, partitioned {partitioned:?}")
                }
            }
        }
    }
}

/// All device partitions share capacity floors across retries. A retry must never raise
/// the same arena, stream and flow at the same planned capacity twice. With separate floors,
/// one-record rings on this rail fixture produced 4 to 24 repeated increases.
#[test]
fn the_shared_device_retry_state_raises_each_floor_once() {
    let devices = cuda_device_count().expect("a CUDA device");
    let image = lower("configs/rail/rail_mini_tcp_allgather.toml");
    let tight = |device: usize| PartitionKind::Cuda {
        config: CudaConfig {
            device_index: device,
            max_channel_events_per_stream: Some(1),
            max_capacity_retries: 1_000,
            ..CudaConfig::default()
        },
    };
    let mut all = vec![vec![tight(0), tight(0)], vec![tight(0), tight(0), tight(0)]];
    if devices > 1 {
        all.push(vec![tight(0), tight(1)]);
    }
    for kinds in all {
        for policy in MAPS {
            let label = format!(
                "{policy:?} {:?}",
                kinds.iter().map(label).collect::<Vec<_>>()
            );
            let run = run(&image, kinds.clone(), *policy, ObservationMode::Summary);
            let mut raised = run
                .device_retry_trace
                .iter()
                .map(|record| (record.arena, record.stream, record.flow, record.capacity))
                .collect::<Vec<_>>();
            let restarts = raised.len();
            assert!(restarts > 0, "{label}: no restart");
            raised.sort_by_key(|key| format!("{key:?}"));
            raised.dedup();
            assert_eq!(
                raised.len(),
                restarts,
                "{label}: a retry raised one floor twice"
            );
        }
    }
}
