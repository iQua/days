//! A LeanGuard acceptance requires at least one checker to have run.

use std::fs;
use std::path::Path;

use assert_cmd::cargo::cargo_bin_cmd;
use predicates::str::contains;

fn runner(dir: &Path) -> assert_cmd::Command {
    let config = dir.join("case.toml");
    fs::write(&config, "threading = \"single\"\nlog_path = \".\"\n").unwrap();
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
