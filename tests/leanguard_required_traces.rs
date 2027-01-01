//! A LeanGuard acceptance requires at least one checker to have run.

use std::fs;
use std::path::Path;

use assert_cmd::cargo::cargo_bin_cmd;
use predicates::str::contains;

fn runner(dir: &Path) -> assert_cmd::Command {
    let config = dir.join("case.toml");
    // Check-only reads the scenario's stop time, so the scenario must compile.
    let scenario = r#"
threading = "single"
log_path = "."
seed = 1
edges = [[0, 1]]
hosts = [0, 1]
duration = 0.001

[switch]
port_rate = 1000000000
capacity = 8
discipline = "FIFO"
drop = "TailDrop"

[[flow]]
flow_type = "TCP"
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.tcp]
cc_algorithm = "TCPReno"
"#;
    fs::write(&config, scenario).unwrap();
    let mut cmd = cargo_bin_cmd!("leanguard-run");
    cmd.current_dir(dir).arg("--config").arg(config);
    cmd
}

#[test]
fn check_only_refuses_a_manifest_with_no_checkable_trace() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("traces.json"),
        r#"{"version":1,"traces":["unknown.csv"]}"#,
    )
    .unwrap();
    runner(dir.path())
        .args(["--mode", "check-only"])
        .assert()
        .code(2)
        .stdout(contains("\"accept\": false"));
}

#[cfg(unix)]
#[test]
fn a_successful_generator_without_traces_cannot_certify_a_run() {
    let dir = tempfile::tempdir().unwrap();
    // The generator exits successfully and leaves the fresh directory without a trace.
    runner(dir.path())
        .args(["--engine", "legacy", "--legacy-runner", "true"])
        .assert()
        .failure()
        .stdout(contains("\"accept\": false"));
}
