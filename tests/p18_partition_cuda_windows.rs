//! P18 stage 2b: device partitions on the larger stage-2 fixtures, against the Scalar oracle and
//! against CPU+CPU partitions of the same map (`days-gpu/evidence/P17/partition/design.md` §7
//! stage 2), and M8 for the device kind.
//!
//! The fixtures are stage 2a's (`p18_partition_windows.rs`): b4 25 to 29 ms resumed from a CPU
//! checkpoint, the M2s window (`DAYS_AICB_M2S`), and the htsim twins (`DAYS_HTSIM_TWINS`): dp1 to
//! 30 ms, dp8 to 10 ms, a2a to its end. Each runs at k = 2 and 3 under the LPT, seeded random and
//! rail-aligned maps, as CPU+CPU (two workers per partition) and on every device kind of
//! [`device_kinds`]; every device run must have the CPU+CPU run's rounds, horizons, events and
//! frames (FNV for FNV), and its complete state must equal Scalar's. Each device run prints a
//! `record=p18_partition_cuda_gate` line and one `record=p18_partition_cuda_m8` line per frame
//! direction.
//!
//! Run in release, one test at a time:
//! `cargo test --release --features cuda --test p18_partition_cuda_windows -- --ignored
//! --test-threads=1 --nocapture`.
#![cfg(feature = "cuda")]

#[path = "support/aicb.rs"]
mod aicb;

use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::partition::{
    PartitionError, PartitionKind, PartitionPolicy, PartitionedConfig, PartitionedRun,
    run_partitioned,
};
use days_executor::{
    CpuConfig, CudaConfig, CudaError, ObservationMode, RunResult, SimulationImage,
    cuda_device_count, run_cpu_with_observations, run_scalar_with_observations,
};

const MAPS: &[(&str, PartitionPolicy)] = &[
    ("lpt", PartitionPolicy::Lpt),
    ("random", PartitionPolicy::SeededRandom(0x5eed)),
    ("rail", PartitionPolicy::RailAligned),
];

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

/// `image` resumed at `start` from an eight-worker CPU checkpoint.
fn resumed_at(image: &SimulationImage, start: u64) -> SimulationImage {
    let cpu = CpuConfig {
        workers: 8,
        ..CpuConfig::default()
    };
    let prefix = run_cpu_with_observations(image, Some(start), cpu, ObservationMode::Summary)
        .expect("the checkpoint prefix runs");
    checkpoint_image(image, &prefix.result)
}

fn cpu() -> PartitionKind {
    PartitionKind::Cpu {
        config: CpuConfig {
            workers: 2,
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

fn label(kinds: &[PartitionKind]) -> String {
    kinds
        .iter()
        .map(|kind| match kind {
            PartitionKind::Cpu { .. } => "cpu".to_owned(),
            PartitionKind::Cuda { config } => format!("gpu{}", config.device_index),
        })
        .collect::<Vec<_>>()
        .join("+")
}

/// GPU+CPU, GPU+GPU on one device, and GPU+GPU across devices when there are several.
fn device_kinds(partitions: usize) -> Vec<Vec<PartitionKind>> {
    let devices = cuda_device_count().expect("a CUDA device");
    let mut kinds = vec![
        std::iter::once(gpu(0))
            .chain(std::iter::repeat_n(cpu(), partitions - 1))
            .collect::<Vec<_>>(),
        vec![gpu(0); partitions],
    ];
    if devices > 1 {
        kinds.push(
            (0..partitions)
                .map(|partition| gpu(partition % devices))
                .collect(),
        );
    }
    kinds
}

/// The run, or `None` when a device cannot hold its partitions' plans (an A4500 holds one M2s
/// partition of two, not both): the refusal is printed and the kind skipped.
fn partitioned(
    image: &SimulationImage,
    horizon: Option<u64>,
    kinds: Vec<PartitionKind>,
    policy: PartitionPolicy,
) -> Option<PartitionedRun> {
    let label = label(&kinds);
    let config = PartitionedConfig {
        kinds,
        policy,
        hint: None,
        round_records: true,
        timing: false,
        cross_channel_capacity: None,
    };
    match run_partitioned(image, horizon, &config, ObservationMode::Summary) {
        Ok(run) => Some(run),
        Err(PartitionError::Cuda(CudaError::DeviceMemoryExceeded {
            planned_bytes,
            limit_bytes,
        })) => {
            println!(
                "record=p18_partition_cuda_refused kinds={label} map={policy:?} \
                 planned_bytes={planned_bytes} limit_bytes={limit_bytes}"
            );
            None
        }
        Err(error) => panic!("{label} {policy:?}: {error}"),
    }
}

/// The identity gate and M8 for one fixture.
fn gate(name: &str, image: &SimulationImage, horizon: Option<u64>) {
    let scalar = run_scalar_with_observations(image, horizon, ObservationMode::Summary)
        .unwrap_or_else(|error| panic!("{name}: Scalar failed: {error}"));
    let mut executed = 0_usize;
    let mut skipped = 0_usize;
    for partitions in 2..=3 {
        for (map, policy) in MAPS {
            let reference = partitioned(image, horizon, vec![cpu(); partitions], *policy)
                .expect("CPU partitions need no device");
            for kinds in device_kinds(partitions) {
                let label = format!("{name} k = {partitions} {map} {}", label(&kinds));
                let audited = cfg!(feature = "test")
                    || kinds
                        .iter()
                        .all(|kind| matches!(kind, PartitionKind::Cuda { .. }));
                let Some(run) = partitioned(image, horizon, kinds.clone(), *policy) else {
                    skipped += 1;
                    continue;
                };
                executed += 1;
                assert_eq!(
                    run.totals.rounds, reference.totals.rounds,
                    "{label}: rounds"
                );
                assert_eq!(
                    run.totals.events, reference.totals.events,
                    "{label}: events"
                );
                assert_eq!(
                    run.rounds.len(),
                    reference.rounds.len(),
                    "{label}: round record count"
                );
                assert_eq!(
                    run.rounds.len() as u64,
                    run.totals.rounds,
                    "{label}: round records match total rounds"
                );
                for (expected, actual) in reference.rounds.iter().zip(&run.rounds) {
                    assert!(
                        expected.frontier_ns == actual.frontier_ns
                            && expected.exclusive_horizon_ns == actual.exclusive_horizon_ns
                            && expected.events == actual.events
                            && expected.frames == actual.frames,
                        "{label}: round {} differs from CPU+CPU",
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
                for source in 0..partitions {
                    for target in (0..partitions).filter(|target| *target != source) {
                        let mut counts = run
                            .rounds
                            .iter()
                            .map(|round| {
                                round
                                    .frames
                                    .iter()
                                    .filter(|frame| {
                                        frame.source == source && frame.target == target
                                    })
                                    .map(|frame| frame.records)
                                    .sum::<u64>()
                            })
                            .collect::<Vec<_>>();
                        let total: u64 = counts.iter().sum();
                        counts.sort_unstable();
                        let quantile = |q: usize| counts[(counts.len() - 1) * q / 100];
                        println!(
                            "record=p18_partition_cuda_m8 fixture={name} k={partitions} map={map} \
                             kinds={} source={source} target={target} rounds={} records={total} \
                             mean_x1000={} p50={} max={}",
                            self::label(&kinds),
                            counts.len(),
                            total * 1000 / counts.len().max(1) as u64,
                            quantile(50),
                            counts.last().copied().unwrap_or(0),
                        );
                    }
                }
                println!(
                    "record=p18_partition_cuda_gate fixture={name} k={partitions} map={map} \
                     kinds={} rounds={} events={} cross_records={} restarts={}",
                    self::label(&kinds),
                    run.totals.rounds,
                    run.totals.events,
                    run.totals.cross_records,
                    run.totals.capacity_restarts,
                );
                assert!(
                    run.result.into_run_result(image).unwrap() == scalar,
                    "{label}: differs from Scalar"
                );
            }
        }
    }
    println!(
        "record=p18_partition_cuda_summary fixture={name} executed={executed} skipped={skipped}"
    );
    assert!(
        executed > 0,
        "{name}: zero CUDA partition configurations executed ({skipped} skipped)"
    );
}

#[test]
#[ignore = "P18 stage 2b release gate"]
fn b4_window_device_partitions_equal_scalar() {
    let image = resumed_at(&aicb::lower("b4-simai.toml"), 25_000_000);
    gate("b4-25-29ms", &image, Some(29_000_000));
}

/// Each partition's stock b4 plan, including its compact flow tables and channel directory.
/// The host component probe independently accounts for the production bytes. The test-hook
/// module adds three export/import counters to the control plane before admission.
#[cfg(feature = "cuda-test-hooks")]
#[test]
fn b4_partition_admission_uses_one_channel_directory() {
    let image = resumed_at(&aicb::lower("b4-simai.toml"), 25_000_000);
    assert_eq!(image.channels.len(), 640);
    for (policy, production_bytes) in [
        (PartitionPolicy::RailAligned, 26_735_424),
        (PartitionPolicy::Lpt, 39_754_584),
    ] {
        let expected_bytes = production_bytes + 3 * size_of::<u64>();
        for partition in 0..2 {
            let mut kinds = vec![cpu(); 2];
            kinds[partition] = PartitionKind::Cuda {
                config: CudaConfig {
                    max_device_bytes: Some(1),
                    capacity_caps: days::STOCK_CAPACITY_CAPS,
                    ..CudaConfig::default()
                },
            };
            let config = PartitionedConfig {
                kinds,
                policy,
                hint: None,
                round_records: false,
                timing: false,
                cross_channel_capacity: None,
            };
            let error =
                run_partitioned(&image, Some(29_000_000), &config, ObservationMode::Summary)
                    .expect_err("the one-byte limit must refuse the plan");
            assert_eq!(
                error,
                PartitionError::Cuda(CudaError::DeviceMemoryExceeded {
                    planned_bytes: expected_bytes,
                    limit_bytes: 1,
                }),
                "{policy:?} partition {partition}"
            );
        }
    }
}

#[test]
#[ignore = "P18 stage 2b release gate; set DAYS_AICB_M2S"]
fn m2s_window_device_partitions_equal_scalar() {
    let source = std::env::var_os("DAYS_AICB_M2S").expect("DAYS_AICB_M2S names the M2s trace");
    let directory = tempfile::TempDir::new().expect("temp dir");
    for file in ["m2s-simai.toml", "SimAI.conf"] {
        std::fs::copy(aicb::fixture(file), directory.path().join(file)).expect("copy");
    }
    std::fs::copy(Path::new(&source), directory.path().join("m2s_tp2ep32.txt")).expect("copy");
    let image = compile_config(directory.path().join("m2s-simai.toml")).expect("M2s lowers");
    const START: u64 = 3_267_228;
    let image = resumed_at(&image, START);
    gate("m2s-w0", &image, Some(START + 4_000_000));
}

fn twin(name: &str) -> SimulationImage {
    let directory =
        std::env::var_os("DAYS_HTSIM_TWINS").expect("DAYS_HTSIM_TWINS names the twins directory");
    let path = PathBuf::from(directory).join(name);
    compile_config(&path).unwrap_or_else(|error| panic!("{name} must lower: {error}"))
}

#[test]
#[ignore = "P18 stage 2b release gate; set DAYS_HTSIM_TWINS"]
fn htsim_twin_device_partitions_equal_scalar() {
    gate("dp1-30ms", &twin("dp16rs-b4-1ring.toml"), Some(30_000_000));
    gate("dp8-10ms", &twin("dp16rs-b4-8rings.toml"), Some(10_000_000));
    gate("a2a", &twin("a2a-ep32-m2s.toml"), None);
}
