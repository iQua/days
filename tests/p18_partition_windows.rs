//! P18 stage 2a: CPU+CPU partitions on the larger stage-2 fixtures, against the Scalar oracle
//! (`days-gpu/evidence/P17/partition/design.md` §7 stage 2), and M8: the cross-partition
//! records per round of each map.
//!
//! - **b4** (committed): the whole run (0.4 s), and the window 25 to 29 ms resumed from a CPU
//!   checkpoint at 25 ms.
//! - **M2s** (`DAYS_AICB_M2S` names days-gpu `evidence/P17/profile/tooling/scenarios/
//!   m2s_tp2ep32.txt`): the window from the first compute segment's end (3,267,228 ns) to 4 ms
//!   later, resumed from a checkpoint there.
//! - **htsim twins** (`DAYS_HTSIM_TWINS` names days-gpu `evidence/P16/speed/htsim/twins`): dp1 to
//!   30 ms, dp8 to 10 ms, a2a to its end.
//!
//! Each runs on Scalar and at k = 1, 2 and 3 under the LPT, seeded random and rail-aligned maps, two
//! workers per
//! partition, in summary observation: every result equals Scalar's, and the round and event
//! counts equal the k = 1 (CPU) run's. Each k > 1 run prints one `record=p18_partition_m8` line
//! per frame direction. Run in release, one test at a time:
//! `cargo test --release --features test --test p18_partition_windows -- --ignored --test-threads=1 --nocapture`.

#[path = "support/aicb.rs"]
mod aicb;

use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::partition::{
    PartitionPolicy, PartitionedConfig, PartitionedRun, run_partitioned,
};
use days_executor::{
    CpuConfig, ObservationMode, RunResult, SimulationImage, run_cpu_with_observations,
    run_scalar_with_observations,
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

fn partitioned(
    image: &SimulationImage,
    horizon: Option<u64>,
    partitions: usize,
    policy: PartitionPolicy,
) -> PartitionedRun {
    let mut config = PartitionedConfig::cpu(
        partitions,
        policy,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
    );
    config.round_records = partitions > 1;
    run_partitioned(image, horizon, &config, ObservationMode::Summary)
        .unwrap_or_else(|error| panic!("k = {partitions} {policy:?}: {error}"))
}

/// The identity gate and M8 for one fixture.
fn gate(name: &str, image: &SimulationImage, horizon: Option<u64>) {
    let scalar = run_scalar_with_observations(image, horizon, ObservationMode::Summary)
        .unwrap_or_else(|error| panic!("{name}: Scalar failed: {error}"));
    let reference = partitioned(image, horizon, 1, PartitionPolicy::Lpt);
    let (rounds, events) = (reference.totals.rounds, reference.totals.events);
    assert!(
        reference.result.into_run_result(image).unwrap() == scalar,
        "{name}: k = 1 differs from Scalar"
    );
    println!("record=p18_partition_gate fixture={name} k=1 rounds={rounds} events={events}");
    for partitions in 2..=3 {
        for (map, policy) in MAPS {
            let run = partitioned(image, horizon, partitions, *policy);
            assert_eq!(run.totals.rounds, rounds, "{name} k = {partitions} {map}");
            assert_eq!(run.totals.events, events, "{name} k = {partitions} {map}");
            for source in 0..partitions {
                for target in (0..partitions).filter(|target| *target != source) {
                    let mut counts = run
                        .rounds
                        .iter()
                        .map(|round| {
                            round
                                .frames
                                .iter()
                                .filter(|frame| frame.source == source && frame.target == target)
                                .map(|frame| frame.records)
                                .sum::<u64>()
                        })
                        .collect::<Vec<_>>();
                    let total: u64 = counts.iter().sum();
                    let active = counts.iter().filter(|count| **count > 0).count();
                    counts.sort_unstable();
                    let quantile = |q: usize| counts[(counts.len() - 1) * q / 100];
                    println!(
                        "record=p18_partition_m8 fixture={name} k={partitions} map={map} \
                         source={source} target={target} rounds={} records={total} \
                         rounds_with_records={active} mean_x1000={} p50={} p99={} max={}",
                        counts.len(),
                        total * 1000 / counts.len().max(1) as u64,
                        quantile(50),
                        quantile(99),
                        counts.last().copied().unwrap_or(0),
                    );
                }
            }
            println!(
                "record=p18_partition_gate fixture={name} k={partitions} map={map} rounds={} \
                 events={} cross_records={} lps={:?}",
                run.totals.rounds,
                run.totals.events,
                run.totals.cross_records,
                (0..partitions)
                    .map(|partition| run.map.owned_count(partition))
                    .collect::<Vec<_>>(),
            );
            assert!(
                run.result.into_run_result(image).unwrap() == scalar,
                "{name}: k = {partitions} {map} differs from Scalar"
            );
        }
    }
}

#[test]
#[ignore = "P18 stage 2a release gate"]
fn b4_window_partitions_equal_scalar() {
    let image = resumed_at(&aicb::lower("b4-simai.toml"), 25_000_000);
    gate("b4-25-29ms", &image, Some(29_000_000));
}

#[test]
#[ignore = "P18 stage 2a release gate: b4's whole 0.4 s"]
fn b4_full_partitions_equal_scalar() {
    gate("b4-full", &aicb::lower("b4-simai.toml"), None);
}

#[test]
#[ignore = "P18 stage 2a release gate; set DAYS_AICB_M2S"]
fn m2s_window_partitions_equal_scalar() {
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
#[ignore = "P18 stage 2a release gate; set DAYS_HTSIM_TWINS"]
fn htsim_twin_partitions_equal_scalar() {
    gate("dp1-30ms", &twin("dp16rs-b4-1ring.toml"), Some(30_000_000));
    gate("dp8-10ms", &twin("dp16rs-b4-8rings.toml"), Some(10_000_000));
    gate("a2a", &twin("a2a-ep32-m2s.toml"), None);
}
