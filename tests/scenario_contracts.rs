//! Check topology and traffic refusals and round records for a single CPU partition.

use std::fs;
use std::path::Path;

use days::scenario::compile_config;
use days::topos::build::build_graph_with_profile_from_str;
use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
use days_executor::{CpuConfig, CpuRoundRecords, ObservationMode};

fn torus_must_be_refused(dim: u64, n: u64) {
    let text =
        format!("[topology]\ncategory = \"Torus\"\n[topology.torus]\ndim = {dim}\nn = {n}\n");
    if let Ok((graph, hosts, _)) = build_graph_with_profile_from_str(&text) {
        panic!(
            "unrepresentable Torus dim={dim} n={n} silently became {} nodes and {} hosts",
            graph.node_count(),
            hosts.len()
        );
    }
}

#[test]
fn torus_rejects_dimensions_outside_one_to_three_before_narrowing() {
    torus_must_be_refused(4_294_967_297, 3);
}

#[test]
fn torus_rejects_unrepresentable_side_lengths_before_narrowing() {
    torus_must_be_refused(1, 4_294_967_299);
}

#[test]
fn torus_rejects_node_count_overflow_without_panicking() {
    torus_must_be_refused(2, 65_536);
}

fn must_reject_edit(original: &str, field: &str, replacement: &str) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("case.toml");
    fs::write(&path, original).unwrap();
    compile_config(&path).expect("the control scenario must lower");
    let edited = original.replacen(field, replacement, 1);
    assert_ne!(edited, original, "the edit must reach the fixture");
    fs::write(&path, edited).unwrap();
    assert!(
        compile_config(&path).is_err(),
        "lowering silently accepted {replacement:?}"
    );
}

#[test]
fn traffic_requires_exactly_one_termination_field() {
    must_reject_edit(
        include_str!("../configs/ci/executor_smoke.toml"),
        "size = 4096",
        "size = 4096\nduration = 0.00001",
    );
}

#[test]
fn inactive_pfc_settings_must_be_refused() {
    must_reject_edit(
        include_str!("../configs/roce_fixed_rate/roce_fixed_rate_unmarked.toml"),
        "mode = \"Pfc\"",
        "mode = \"None\"",
    );
}

#[test]
fn one_cpu_partition_keeps_one_requested_record_per_round() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/ci/executor_smoke.toml");
    let image = compile_config(path).unwrap();
    let cpu = CpuConfig {
        workers: 1,
        round_records: CpuRoundRecords::PerRound,
        ..CpuConfig::default()
    };
    let mut config = PartitionedConfig::cpu(1, PartitionPolicy::Lpt, cpu);
    config.round_records = true;
    let run = run_partitioned(&image, None, &config, ObservationMode::Summary).unwrap();
    assert!(run.totals.rounds > 0);
    assert_eq!(run.rounds.len() as u64, run.totals.rounds);
}
