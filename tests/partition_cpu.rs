//! CPU partitions must reproduce Scalar's full result, including the diagnostics used by
//! LeanGuard. Compare one to three partitions with one or two workers each. Multiple
//! partitions exercise LPT, seeded random and rail-aligned placement.
//!
//! Check the streamed fingerprint and the assembled result against Scalar. Round and event
//! counts must match the direct CPU run. Also exercise event seeding, frame ordering,
//! checkpoint migration, capacity retries, placement hints and worker failures.
//!
//! See `tests/partition_windows.rs` for the larger AICB and htsim scenarios.

use std::path::Path;

use days::scenario::compile_config;
use days_executor::partition::{
    PartitionError, PartitionHint, PartitionMap, PartitionPolicy, PartitionedConfig,
    PartitionedResult, PartitionedRun, run_partitioned,
};
use days_executor::{
    CpuConfig, CpuFaultInjection, CpuFaultKind, CpuPinning, ExecutionError, NodeKind,
    ObservationMode, RunResult, SimulationImage, run_cpu_with_observations,
    run_scalar_with_observations,
};

/// Small fixtures over the mechanisms the codec must carry: the CUDA identity fixture (UDP on a
/// k = 4 fat tree), TCP Reno with losses and timeouts, PFC pause frames, RoCE queue pairs with and
/// without congestion control and with Go-back-N recovery, and the rail fabric's collectives with
/// same-server stage notifies. The last one is a collective that waits for clear-to-send.
const FIXTURES: &[&str] = &[
    "configs/benchmarks/baseline/fattree_k4_f8_st.toml",
    "configs/leanguard/tcp_reno.toml",
    "configs/leanguard/pfc_switch.toml",
    "configs/roce_fixed_rate/roce_fixed_rate_mixed.toml",
    "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml",
    "configs/rail/rail_mini_roce.toml",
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

/// A pool that parks at once: no result depends on the spin, and the suite's many threads do not
/// poll on a small CI runner.
fn cpu(workers: usize) -> CpuConfig {
    CpuConfig {
        workers,
        spin_before_park: 0,
        ..CpuConfig::default()
    }
}

fn config(partitions: usize, policy: PartitionPolicy, workers: usize) -> PartitionedConfig {
    let mut config = PartitionedConfig::cpu(partitions, policy, cpu(workers));
    config.round_records = true;
    config
}

fn run(
    image: &SimulationImage,
    horizon: Option<u64>,
    config: &PartitionedConfig,
    mode: ObservationMode,
) -> PartitionedRun {
    run_partitioned(image, horizon, config, mode).unwrap_or_else(|error| {
        panic!(
            "k = {} {:?} failed: {error}",
            config.kinds.len(),
            config.policy
        )
    })
}

fn result(image: &SimulationImage, run: &PartitionedRun) -> RunResult {
    run.result
        .clone()
        .into_run_result(image)
        .expect("slices concatenate")
}

/// FNV-1a-64 and length of the pretty `Debug` text, the CLI's complete-state fingerprint.
fn text_fingerprint(text: &str) -> (u64, u64) {
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    (hash, text.len() as u64)
}

#[test]
fn cpu_partitions_refuse_worker_pinning_even_for_one_partition() {
    let image = lower(FIXTURES[0]);
    let mut workers = cpu(2);
    for count in [1, 2] {
        workers.pin_workers = CpuPinning::Auto;
        let config = PartitionedConfig::cpu(count, PartitionPolicy::Lpt, workers);
        run(&image, None, &config, ObservationMode::Summary);
        workers.pin_workers = CpuPinning::Always;
        let config = PartitionedConfig::cpu(count, PartitionPolicy::Lpt, workers);
        let error = run_partitioned(&image, None, &config, ObservationMode::Summary).unwrap_err();
        assert!(matches!(
            error,
            PartitionError::Execution(ExecutionError::InvalidCpuConfig(message))
                if message.contains("pinning") && message.contains("partitions")
        ));
    }
}

#[test]
fn cpu_partition_clocks_are_opt_in_and_preserve_state() {
    let image = lower("configs/leanguard/pfc_switch.toml");
    let mode = ObservationMode::Summary;
    let scalar = run_scalar_with_observations(&image, None, mode).expect("Scalar runs");
    let fingerprint = text_fingerprint(&format!("{scalar:#?}"));

    for partitions in [2, 3] {
        let mut config = PartitionedConfig::cpu(partitions, PartitionPolicy::Lpt, cpu(1));
        assert!(!config.timing);
        let off = run(&image, None, &config, mode);
        assert_eq!(off.totals.partition_clocks.capacity(), 0);
        assert_eq!(off.result.fingerprint(&image).unwrap(), fingerprint);
        assert!(
            off.totals.cross_records > 0,
            "LPT fixture exchanges records"
        );
        if partitions == 2 {
            // Frozen totals for two LPT partitions with timing disabled.
            assert_eq!(off.totals.rounds, 36);
            assert_eq!(off.totals.events, 278);
            assert_eq!(off.totals.cross_records, 52);
            assert_eq!(off.totals.capacity_restarts, 0);
            assert_eq!(off.totals.seeded_events, [1, 2]);
            assert_eq!(off.totals.relaunches, 0);
        }

        config.timing = true;
        let mut on = run(&image, None, &config, mode);
        assert_eq!(on.result.fingerprint(&image).unwrap(), fingerprint);
        let clocks = std::mem::take(&mut on.totals.partition_clocks);
        assert_eq!(off.totals, on.totals);
        assert_eq!(clocks.len(), partitions);
        for clock in clocks {
            assert!(clock.loop_wall_ns > 0);
            assert!(clock.exchange_host_ns > 0);
            assert!(clock.exchange_host_ns + clock.exchange_wait_ns <= clock.loop_wall_ns);
            assert_eq!(clock.graph_device_ns, None);
            assert_eq!(clock.frame_copy_ns, None);
        }
    }
}

#[test]
fn cpu_partitions_equal_scalar_on_every_fixture_map_and_count() {
    for fixture in FIXTURES {
        let image = lower(fixture);
        let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .unwrap_or_else(|error| panic!("{fixture}: Scalar failed: {error}"));
        let reference = run_cpu_with_observations(&image, None, cpu(1), ObservationMode::Full)
            .unwrap_or_else(|error| panic!("{fixture}: CPU failed: {error}"));
        assert!(
            reference.result == scalar,
            "{fixture}: CPU differs from Scalar"
        );
        let scalar_text = format!("{scalar:#?}");
        for partitions in 1..=3 {
            for policy in MAPS {
                for workers in [1, 2] {
                    let label = format!("{fixture} k = {partitions} {policy:?} w = {workers}");
                    let config = config(partitions, *policy, workers);
                    let run = run(&image, None, &config, ObservationMode::Full);
                    assert_eq!(
                        run.totals.rounds, reference.totals.rounds,
                        "{label}: rounds"
                    );
                    assert_eq!(
                        run.totals.events, reference.totals.events,
                        "{label}: events"
                    );
                    assert_eq!(
                        run.result.fingerprint(&image).expect("fingerprint"),
                        text_fingerprint(&scalar_text),
                        "{label}: streamed fingerprint"
                    );
                    let result = result(&image, &run);
                    assert!(result == scalar, "{label}: differs from Scalar");
                    if partitions > 1 {
                        assert!(matches!(run.result, PartitionedResult::Sliced(_)));
                    }
                }
            }
        }
    }
}

/// The streamed text is the concatenation's own `{:#?}` text, byte for byte, not only its hash.
#[test]
fn streamed_slice_text_is_byte_equal_to_the_concatenation() {
    let image = lower(FIXTURES[2]);
    let run = run(&image, None, &config(3, MAPS[1], 1), ObservationMode::Full);
    let PartitionedResult::Sliced(slices) = &run.result else {
        panic!("k = 3 is sliced");
    };
    let mut streamed = String::new();
    days_executor::partition::write_slices_debug(
        image.host_states.len(),
        image.switch_states.len(),
        slices,
        &mut streamed,
    )
    .expect("renders");
    let whole = result(&image, &run);
    assert_eq!(streamed, format!("{whole:#?}"));
}

/// After importing the preceding round's frames, the earliest pending event across all
/// partitions must agree with the cached frontier for the new round.
#[cfg(feature = "test")]
#[test]
fn the_post_import_minimum_is_every_rounds_frontier() {
    for fixture in FIXTURES {
        let image = lower(fixture);
        for partitions in 1..=3 {
            let run = run(
                &image,
                None,
                &config(partitions, MAPS[1], 2),
                ObservationMode::Summary,
            );
            if partitions == 1 {
                continue;
            }
            assert_eq!(run.rounds.len() as u64, run.totals.rounds);
            for round in &run.rounds {
                assert_eq!(
                    round.post_import_minimum_ns,
                    Some(round.frontier_ns),
                    "{fixture} k = {partitions} round {}",
                    round.round
                );
            }
        }
    }
}

#[test]
fn every_image_event_is_seeded_exactly_once_across_partitions() {
    let image = lower(FIXTURES[0]);
    for partitions in 2..=3 {
        for policy in MAPS {
            let run = run(
                &image,
                None,
                &config(partitions, *policy, 1),
                ObservationMode::Summary,
            );
            let map = PartitionMap::compute(&image, partitions, *policy, None).unwrap();
            assert_eq!(run.map, map);
            assert_eq!(run.totals.seeded_events.len(), partitions);
            for (partition, &seeded) in run.totals.seeded_events.iter().enumerate() {
                let owned = image
                    .initial_events
                    .iter()
                    .filter(|event| map.owner(event.target.0 as usize) == partition)
                    .count() as u64;
                assert_eq!(seeded, owned);
            }
            assert_eq!(
                run.totals.seeded_events.iter().sum::<u64>(),
                image.initial_events.len() as u64
            );
        }
    }
}

/// Frames are a pure function of the round's emissions: one map gives the same frames, byte for
/// byte, whatever the workers per partition; and some records do cross.
#[test]
fn frame_fnvs_are_equal_for_one_map_across_worker_counts() {
    for fixture in [FIXTURES[0], FIXTURES[3], FIXTURES[5]] {
        let image = lower(fixture);
        for partitions in 2..=3 {
            for policy in MAPS {
                let frames = |workers| {
                    run(
                        &image,
                        None,
                        &config(partitions, *policy, workers),
                        ObservationMode::Summary,
                    )
                    .rounds
                    .into_iter()
                    .map(|round| round.frames)
                    .collect::<Vec<_>>()
                };
                let one = frames(1);
                assert_eq!(one, frames(3), "{fixture} k = {partitions} {policy:?}");
                let records: u64 = one.iter().flatten().map(|frame| frame.records).sum();
                assert!(
                    records > 0,
                    "{fixture} k = {partitions} {policy:?}: nothing crossed"
                );
                assert!(
                    one.iter()
                        .all(|frames| frames.len() == partitions * (partitions - 1))
                );
            }
        }
    }
}

fn checkpoint_image(original: &SimulationImage, checkpoint: &RunResult) -> SimulationImage {
    let mut image = original.clone();
    image.host_states.clone_from(&checkpoint.host_states);
    image.switch_states.clone_from(&checkpoint.switch_states);
    image
        .initial_packets
        .clone_from(&checkpoint.resident_packets);
    image.initial_events.clone_from(&checkpoint.pending_events);
    image
}

/// A checkpoint is a `RunResult` and holds no partition content, so a run checkpointed at k = 2
/// resumes at k = 1 and at k = 3 (and on Scalar) to the same state.
#[test]
fn a_k2_checkpoint_resumes_at_k1_and_k3() {
    for fixture in [FIXTURES[0], FIXTURES[1], FIXTURES[4], FIXTURES[5]] {
        let image = lower(fixture);
        let half = image.stop_time_ns / 2;
        let checkpoint = result(
            &image,
            &run(
                &image,
                Some(half),
                &config(2, MAPS[1], 2),
                ObservationMode::Summary,
            ),
        );
        let scalar_prefix =
            run_scalar_with_observations(&image, Some(half), ObservationMode::Summary).unwrap();
        assert!(
            checkpoint == scalar_prefix,
            "{fixture}: the k = 2 checkpoint"
        );
        let resumed = checkpoint_image(&image, &checkpoint);
        let expected =
            run_scalar_with_observations(&resumed, None, ObservationMode::Summary).unwrap();
        for partitions in [1, 3] {
            for policy in MAPS {
                let run = run(
                    &resumed,
                    None,
                    &config(partitions, *policy, 1),
                    ObservationMode::Summary,
                );
                assert!(
                    result(&resumed, &run) == expected,
                    "{fixture}: resumed at k = {partitions} {policy:?}"
                );
            }
        }
    }
}

/// A channel capacity fault raises that channel's floor and restarts every partition
/// from the beginning of the window. The retried run must still match Scalar.
#[test]
fn capacity_faults_restart_every_partition_and_change_nothing() {
    for (fixture, capacity) in [(FIXTURES[0], 0), (FIXTURES[5], 0), (FIXTURES[6], 0)] {
        let image = lower(fixture);
        let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        for partitions in 2..=3 {
            let mut config = config(partitions, MAPS[1], 2);
            config.cross_channel_capacity = Some(capacity);
            let run = run(&image, None, &config, ObservationMode::Full);
            println!(
                "{fixture} k = {partitions} capacity {capacity}: {} restarts",
                run.totals.capacity_restarts
            );
            assert!(
                run.totals.capacity_restarts > 0,
                "{fixture} k = {partitions}: no restart"
            );
            assert!(result(&image, &run) == scalar, "{fixture} k = {partitions}");
        }
    }
}

/// A hint pins LPs and holds no simulated state: results do not move.
#[test]
fn a_hint_changes_no_result() {
    let image = lower(FIXTURES[3]);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    let mut config = config(3, PartitionPolicy::Lpt, 1);
    config.hint = Some(PartitionHint {
        partition: 2,
        lps: image
            .nodes
            .iter()
            .filter(|node| node.kind == NodeKind::Switch)
            .map(|node| node.id)
            .take(2)
            .collect(),
    });
    let run = run(&image, None, &config, ObservationMode::Summary);
    assert!(result(&image, &run) == scalar);
}

/// A worker failure in one partition fails the whole run, which returns the failure instead of
/// hanging; configurations the partitioned pool cannot run are refused.
#[test]
fn failures_stop_every_partition_and_bad_configurations_are_refused() {
    let image = lower(FIXTURES[0]);
    for partitions in 2..=3 {
        let mut config = config(partitions, MAPS[0], 2);
        let PartitionedConfigKind(kinds) = PartitionedConfigKind::with_fault(&config, 1);
        config.kinds = kinds;
        let error = run_partitioned(&image, None, &config, ObservationMode::Summary)
            .expect_err("an injected failure fails the run");
        assert!(
            matches!(
                error,
                PartitionError::Execution(ExecutionError::WorkerFailed { round: 3, .. })
            ),
            "k = {partitions}: {error:?}"
        );
    }
    let empty = PartitionedConfig::cpu(0, MAPS[0], cpu(1));
    assert!(run_partitioned(&image, None, &empty, ObservationMode::Summary).is_err());
}

/// A failure is reported as itself whichever partition fails, never as the lost channel a peer
/// sees once the failing runner is gone: twenty runs at k = 3 with the failure in the last
/// partition, whose peers can try to send to it after it has stopped.
#[test]
fn a_failure_is_reported_as_itself_and_not_as_a_lost_channel() {
    let image = lower(FIXTURES[0]);
    for _ in 0..20 {
        let mut config = config(3, MAPS[0], 1);
        let PartitionedConfigKind(kinds) = PartitionedConfigKind::with_fault(&config, 2);
        config.kinds = kinds;
        let error = run_partitioned(&image, None, &config, ObservationMode::Summary)
            .expect_err("an injected failure fails the run");
        assert!(
            matches!(
                error,
                PartitionError::Execution(ExecutionError::WorkerFailed { round: 3, .. })
            ),
            "{error:?}"
        );
    }
}

/// The kinds of `config` with a failure injected into partition `partition`'s worker 0 at round 3.
struct PartitionedConfigKind(Vec<days_executor::partition::PartitionKind>);

impl PartitionedConfigKind {
    fn with_fault(config: &PartitionedConfig, partition: usize) -> Self {
        let mut kinds = config.kinds.clone();
        // Irrefutable without the CUDA feature, refutable with it (`PartitionKind::Cuda`).
        #[allow(irrefutable_let_patterns)]
        let days_executor::partition::PartitionKind::Cpu { config: cpu } = kinds[partition] else {
            unreachable!("the CPU suite's partitions are CPU partitions");
        };
        kinds[partition] = days_executor::partition::PartitionKind::Cpu {
            config: CpuConfig {
                fault_injection: Some(CpuFaultInjection {
                    worker: 0,
                    round: 3,
                    after_events: 0,
                    kind: CpuFaultKind::Failure,
                }),
                ..cpu
            },
        };
        Self(kinds)
    }
}
