//! The parallel digest of the complete state: one value for every engine, thread count and number
//! of partitions, and another value for any changed field.

use std::num::NonZeroUsize;

use days::scenario::compile_config;
use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
use days_executor::{
    CpuConfig, ObservationMode, RunResult, run_cpu_with_observations, run_scalar, state_digest,
};

type Change = (&'static str, fn(&mut RunResult));

fn digest(result: &RunResult, threads: usize) -> u64 {
    state_digest(result, NonZeroUsize::new(threads).unwrap())
}

#[test]
fn every_engine_and_partition_count_gives_one_digest() {
    let image = compile_config("tests/fixtures/aicb/reduced-moe-simai.toml").unwrap();
    let scalar = run_scalar(&image, None).unwrap();
    let expected = digest(&scalar, 1);
    for threads in [2, 7, 64] {
        assert_eq!(digest(&scalar, threads), expected, "{threads} threads");
    }
    let cpu = CpuConfig {
        workers: 2,
        ..CpuConfig::default()
    };
    let mode = ObservationMode::Summary;
    let run = run_cpu_with_observations(&image, None, cpu, mode).unwrap();
    assert_eq!(digest(&run.result, 3), expected, "CPU");
    for partitions in [2, 3] {
        let config = PartitionedConfig::cpu(partitions, PartitionPolicy::RailAligned, cpu);
        let run = run_partitioned(&image, None, &config, mode).unwrap();
        let result = run.result.into_run_result(&image).unwrap();
        assert_eq!(digest(&result, 3), expected, "{partitions} partitions");
    }
}

/// A run that stops early has packets and events in flight. Changing one field of one host, switch,
/// packet or event, or the order of two hosts, changes the digest.
#[test]
fn one_changed_field_changes_the_digest() {
    let image = compile_config("tests/fixtures/aicb/reduced-moe-simai.toml").unwrap();
    let middle = image.stop_time_ns.min(200_000);
    let result = run_scalar(&image, Some(middle)).unwrap();
    assert!(!result.resident_packets.is_empty() && !result.pending_events.is_empty());
    let expected = digest(&result, 4);
    let changes: [Change; 9] = [
        ("host", |r| r.host_states[5].received_packets += 1),
        ("generator", |r| {
            r.host_states[5].generators[0].bytes_emitted += 1
        }),
        ("receiver", |r| {
            let receivers = r.host_states[5].roce_receivers.as_mut().unwrap();
            receivers[0].flow.0 += 1;
        }),
        ("switch", |r| {
            r.switch_states.last_mut().unwrap().arrived_packets += 1
        }),
        ("summary", |r| r.summary.departed_bytes += 1),
        ("packet", |r| r.resident_packets[0].size_bytes += 1),
        ("event", |r| r.pending_events[0].key.time_ns += 1),
        ("order", |r| r.host_states.swap(0, 1)),
        ("length", |r| r.pending_events.truncate(1)),
    ];
    for (name, change) in changes {
        let mut changed = result.clone();
        change(&mut changed);
        assert_ne!(digest(&changed, 4), expected, "{name}");
    }
}
