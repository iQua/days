//! Compare CUDA and CPU partitions over the windows in `partition_windows.rs`.
//! Resume GPT-13B from a CPU checkpoint at 25 ms and run to 29 ms. For the 128-GPU
//! MoE trace (`DAYS_AICB_MOE_128_GBS64`), resume at 3,267,228 ns and run for 4 ms.
//! Run the htsim twins (`DAYS_HTSIM_TWINS`) to 30 ms for one ring, 10 ms for
//! eight rings and completion for the all-to-all.
//!
//! For two and three partitions, use LPT, seeded random and rail-aligned maps. Compare each
//! admitted placement from [`device_kinds`] with CPU partitions using two workers each.
//! Round frontiers, horizons, events and frame fingerprints must agree, and complete state
//! must match Scalar. Each run prints totals and record counts by frame direction.
//!
//! Run the ignored cases serially with
//! `cargo test --release --features cuda --test partition_cuda_windows -- --ignored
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
    CpuConfig, CudaConfig, ObservationMode, RunResult, SimulationImage, cuda_device_count,
    run_cpu_with_observations, run_scalar_with_observations,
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

/// Report a device memory refusal and skip that placement. For example, an A4500
/// can hold one of the two 128-GPU MoE partitions. Other errors fail the test.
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
        Err(PartitionError::DeviceMemory {
            device,
            planned_bytes,
            limit_bytes,
            ..
        }) => {
            println!(
                "record=partition_cuda_refused kinds={label} map={policy:?} device={device} \
                 planned_bytes={planned_bytes} limit_bytes={limit_bytes}"
            );
            None
        }
        Err(error) => panic!("{label} {policy:?}: {error}"),
    }
}

/// Check round and state equality and report frame traffic for each ordered partition pair.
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
                            "record=partition_cuda_crossing_records fixture={name} k={partitions} map={map} \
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
                    "record=partition_cuda_gate fixture={name} k={partitions} map={map} \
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
    println!("record=partition_cuda_summary fixture={name} executed={executed} skipped={skipped}");
    assert!(
        executed > 0,
        "{name}: zero CUDA partition configurations executed ({skipped} skipped)"
    );
}

#[test]
#[ignore = "compare GPT-13B device partitions in release mode"]
fn gpt13b_window_device_partitions_equal_scalar() {
    let image = resumed_at(&aicb::lower("gpt13b-simai.toml"), 25_000_000);
    gate("b4-25-29ms", &image, Some(29_000_000));
}

/// Each GPT-13B partition uses stock capacity caps, compact flow tables and one channel directory.
/// The host component probe independently accounts for the production bytes. The test-hook
/// module adds three export/import counters to the control plane before admission.
#[cfg(feature = "cuda-test-hooks")]
#[test]
fn gpt13b_partition_admission_uses_one_channel_directory() {
    let image = resumed_at(&aicb::lower("gpt13b-simai.toml"), 25_000_000);
    assert_eq!(image.channels.len(), 640);
    for (policy, production_bytes) in [
        (PartitionPolicy::RailAligned, 41_212_736),
        (PartitionPolicy::Lpt, 54_231_896),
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
                PartitionError::DeviceMemory {
                    device: 0,
                    planned_bytes: expected_bytes,
                    limit_bytes: 1,
                    restarts: Vec::new(),
                },
                "{policy:?} partition {partition}"
            );
        }
    }
}

#[test]
#[ignore = "requires DAYS_AICB_MOE_128_GBS64 in release mode"]
fn moe_128_gbs64_window_device_partitions_equal_scalar() {
    let source = std::env::var_os("DAYS_AICB_MOE_128_GBS64")
        .expect("DAYS_AICB_MOE_128_GBS64 names the 128-GPU MoE trace");
    let directory = tempfile::TempDir::new().expect("temp dir");
    for file in ["moe-w128-tp2-ep32-gbs64-simai.toml", "SimAI.conf"] {
        std::fs::copy(aicb::fixture(file), directory.path().join(file)).expect("copy");
    }
    std::fs::copy(Path::new(&source), directory.path().join("m2s_tp2ep32.txt")).expect("copy");
    let image = compile_config(directory.path().join("moe-w128-tp2-ep32-gbs64-simai.toml"))
        .expect("128-rank MoE GBS64 scenario lowers");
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
#[ignore = "requires DAYS_HTSIM_TWINS in release mode"]
fn htsim_twin_device_partitions_equal_scalar() {
    gate("dp1-30ms", &twin("dp16rs-b4-1ring.toml"), Some(30_000_000));
    gate("dp8-10ms", &twin("dp16rs-b4-8rings.toml"), Some(10_000_000));
    gate("a2a", &twin("a2a-ep32-m2s.toml"), None);
}
