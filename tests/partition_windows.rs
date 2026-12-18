//! Compare CPU partitions with Scalar in Summary mode, using two workers per partition.
//! The single-partition run sets the reference round and event counts. Runs with two and
//! three partitions must match those counts under LPT, seeded random and rail-aligned
//! placement. Each prints one `record=partition_crossing_records` line per ordered partition pair.
//!
//! - Run the committed `gpt13b-simai.toml` for 0.4 s and resume a 25 ms checkpoint to 29 ms.
//! - Set `DAYS_AICB_MOE_128_GBS64` to the 128-GPU MoE trace file with tensor parallelism 2,
//!   expert parallelism 32 and global batch size 64. Resume at the end of the first compute
//!   segment (3,267,228 ns) and run for another 4 ms.
//! - Set `DAYS_HTSIM_TWINS` to the directory of htsim scenarios. Run the single ring
//!   to 30 ms, the eight rings to 10 ms and the all-to-all to completion.
//!
//! Run the cases serially with
//! `cargo test --release --features test --test partition_windows -- --ignored --test-threads=1 --nocapture`.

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

/// Compare results and summarize the number of records sent per round in each direction.
fn gate(name: &str, image: &SimulationImage, horizon: Option<u64>) {
    let scalar = run_scalar_with_observations(image, horizon, ObservationMode::Summary)
        .unwrap_or_else(|error| panic!("{name}: Scalar failed: {error}"));
    let reference = partitioned(image, horizon, 1, PartitionPolicy::Lpt);
    let (rounds, events) = (reference.totals.rounds, reference.totals.events);
    assert!(
        reference.result.into_run_result(image).unwrap() == scalar,
        "{name}: k = 1 differs from Scalar"
    );
    println!("record=partition_gate fixture={name} k=1 rounds={rounds} events={events}");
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
                        "record=partition_crossing_records fixture={name} k={partitions} map={map} \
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
                "record=partition_gate fixture={name} k={partitions} map={map} rounds={} \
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
#[ignore = "compare GPT-13B CPU partitions in release mode"]
fn gpt13b_window_partitions_equal_scalar() {
    let image = resumed_at(&aicb::lower("gpt13b-simai.toml"), 25_000_000);
    gate("b4-25-29ms", &image, Some(29_000_000));
}

#[test]
#[ignore = "run the full 0.4 s GPT-13B simulation in release mode"]
fn gpt13b_full_partitions_equal_scalar() {
    gate("b4-full", &aicb::lower("gpt13b-simai.toml"), None);
}

#[test]
#[ignore = "requires DAYS_AICB_MOE_128_GBS64 in release mode"]
fn moe_128_gbs64_window_partitions_equal_scalar() {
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
fn htsim_twin_partitions_equal_scalar() {
    gate("dp1-30ms", &twin("dp16rs-b4-1ring.toml"), Some(30_000_000));
    gate("dp8-10ms", &twin("dp16rs-b4-8rings.toml"), Some(10_000_000));
    gate("a2a", &twin("a2a-ep32-m2s.toml"), None);
}
