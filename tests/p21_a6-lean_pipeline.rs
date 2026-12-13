//! P21 A6 red reproductions against the existing Lean binaries, Scalar writers and CLIs.

use std::fs;
use std::os::unix::fs::PermissionsExt;

use assert_cmd::{Command, cargo::cargo_bin_cmd};
use days::scenario::compile_config;
use days_executor::{
    CaptureRequest, ObservationMode, aqm_transitions_csv, collective_transitions_csv,
    dcqcn_cnp_arrivals_csv, dcqcn_transitions_csv, fifo_transitions_csv,
    run_scalar_with_certificate_capture, run_scalar_with_observations, sp_transitions_csv,
    taildrop_transitions_csv,
};
use tempfile::tempdir;

#[test]
fn taildrop_should_certify_a_non_fifo_switch_queue() {
    let image = compile_config("configs/leanguard/sched_drr.toml").unwrap();
    let (result, capture) =
        run_scalar_with_certificate_capture(&image, None, CaptureRequest::taildrop_only()).unwrap();
    let csv = taildrop_transitions_csv(&capture, &result, &image).unwrap();
    assert!(csv.contains(",arrival,"));
    let dir = tempdir().unwrap();
    let fifo = dir.path().join("fifo.csv");
    fs::write(&fifo, fifo_transitions_csv(&result, &image).unwrap()).unwrap();
    Command::new("lean/.lake/build/bin/days_mechanisms_check")
        .args(["taildrop", "/dev/stdin", "--fifo"])
        .arg(fifo)
        .write_stdin(csv)
        .assert()
        .success();
}

#[test]
fn sp_with_a_paused_higher_priority_class_should_certify() {
    // Flow 0 takes priority over flow 1 except when PFC pauses its class.
    let dir = tempdir().unwrap();
    let config = dir.path().join("sp.toml");
    let source = fs::read_to_string("configs/leanguard/fifo_pfc.toml")
        .unwrap()
        .replace(
            "discipline = \"FIFO\"",
            "discipline = \"SP\"\npriorities = [2, 1]",
        );
    fs::write(&config, source).unwrap();
    let image = compile_config(config).unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let csv =
        sp_transitions_csv(&result.diagnostics.unwrap().mechanism_transitions, &image).unwrap();
    assert!(csv.contains(",schedule,"));
    Command::new("lean/.lake/build/bin/days_sp_check")
        .arg("/dev/stdin")
        .write_stdin(csv)
        .assert()
        .success();
}

#[test]
fn seeded_pairs_smaller_than_the_rank_count_should_certify() {
    let image = compile_config("tests/p21_a6-lean_seeded.toml").unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let csv =
        collective_transitions_csv(&result.diagnostics.unwrap().mechanism_transitions, &image)
            .unwrap();
    assert!(csv.contains(",seeded,"));
    Command::new("lean/.lake/build/bin/days_collective_check")
        .arg("/dev/stdin")
        .write_stdin(csv)
        .assert()
        .success();
}

#[test]
fn invalid_node_slot_should_give_a_validation_error_instead_of_panicking() {
    let mut image = compile_config("configs/leanguard/sched_fifo.toml").unwrap();
    image.nodes[0].state_slot = u32::MAX;
    assert!(run_scalar_with_observations(&image, None, ObservationMode::Full).is_err());
    assert!(run_scalar_with_certificate_capture(&image, None, CaptureRequest::both()).is_err());
}

#[test]
fn simulate_and_check_must_not_accept_without_a_single_checker() {
    let dir = tempdir().unwrap();
    let config = dir.path().join("config.toml");
    fs::write(
        &config,
        format!("log_path = {:?}\nthreading = \"single\"\n", dir.path()),
    )
    .unwrap();
    // Simulate a successful runner which emitted no traces.
    cargo_bin_cmd!("leanguard-run")
        .args(["--engine", "legacy"])
        .arg("--config")
        .arg(config)
        .args(["--legacy-runner", "/usr/bin/true"])
        .assert()
        .failure();
}

#[test]
fn simulate_and_check_must_not_reuse_a_previous_runs_trace() {
    let dir = tempdir().unwrap();
    let config = dir.path().join("config.toml");
    fs::write(
        &config,
        format!("log_path = {:?}\nthreading = \"single\"\n", dir.path()),
    )
    .unwrap();
    fs::copy(
        "lean/fixtures/legacy/aqm/taildrop_accept.csv",
        dir.path().join("aqm_events.csv"),
    )
    .unwrap();
    // This invocation writes nothing. Only the old run has a certificate.
    cargo_bin_cmd!("leanguard-run")
        .args(["--engine", "legacy"])
        .arg("--config")
        .arg(config)
        .args(["--legacy-runner", "/usr/bin/true"])
        .assert()
        .failure();
}

#[test]
fn minimize_must_not_replace_a_checker_failure_with_a_simulator_error() {
    let dir = tempdir().unwrap();
    let config = dir.path().join("config.toml");
    fs::write(&config, "duration = 1.0\n").unwrap();
    fs::write(dir.path().join("run_summary.json"),
        r#"{"accept":false,"days":"ok","checker_results":[{"checker":"legacy_aqm_check","status":"reject","stderr":"REJECT: line 12: invalid TailDrop decision"}]}"#).unwrap();
    let result = cargo_bin_cmd!("leanguard-testgen")
        .args(["--legacy-runner", "/usr/bin/false", "minimize"])
        .arg(dir.path())
        .args(["--max-iters", "1"])
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(
        fs::read_to_string(config).unwrap(),
        "duration = 1.0\n",
        "{}",
        String::from_utf8_lossy(&result.stdout)
    );
}

#[test]
fn testgen_replay_should_request_checker_coverpoints() {
    let dir = tempdir().unwrap();
    let case = dir.path().join("example");
    let logs = case.join("logs");
    fs::create_dir_all(&logs).unwrap();
    fs::write(case.join("config.toml"), "threading = \"single\"\n").unwrap();
    let runner = dir.path().join("emit-aqm");
    let fixture = fs::canonicalize("lean/fixtures/legacy/aqm/taildrop_accept.csv").unwrap();
    fs::write(
        &runner,
        format!(
            "#!/bin/sh\ncp {:?} {:?}\n",
            fixture,
            logs.join("aqm_events.csv")
        ),
    )
    .unwrap();
    fs::set_permissions(&runner, fs::Permissions::from_mode(0o755)).unwrap();
    cargo_bin_cmd!("leanguard-testgen")
        .arg("--corpus-root")
        .arg(dir.path())
        .arg("--legacy-runner")
        .arg(runner)
        .arg("replay")
        .arg(&case)
        .assert()
        .success();
    let summary = fs::read_to_string(case.join("run_summary.json")).unwrap();
    let run: serde_json::Value = serde_json::from_str(&summary).unwrap();
    assert_eq!(run["accept"], true);
    assert_eq!(run["checker_results"][0]["checker"], "legacy_aqm_check");
    assert!(
        run["coverage"]["union"]
            .as_array()
            .is_some_and(|v| v.iter().any(|point| point == "taildrop_enqueue")),
        "{summary}"
    );
}

#[test]
fn fresh_aqm_producer_trace_emits_coverage_and_rejects_mutation() {
    let image = compile_config("configs/leanguard/aqm_roce_acks_ramp.toml").unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let diagnostics = result.diagnostics.as_ref().unwrap();
    let csv = aqm_transitions_csv(
        &diagnostics.aqm_transitions,
        &result.observed_packets,
        image.seed,
    )
    .unwrap();
    let dir = tempdir().unwrap();
    let csv_path = dir.path().join("aqm.csv");
    let cov_path = dir.path().join("aqm_cov.json");
    fs::write(&csv_path, &csv).unwrap();

    Command::new("lean/.lake/build/bin/days_aqm_check")
        .arg("--coverage-out")
        .arg(&cov_path)
        .arg(&csv_path)
        .assert()
        .success()
        .stdout("ACCEPT\n");
    let report: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&cov_path).unwrap()).unwrap();
    assert_eq!(report["checker"], "days_aqm_check");
    assert_eq!(report["accept"], true);
    let rows = csv.lines().count() - 1;
    assert_eq!(report["stats"]["rows"], rows);
    assert_eq!(report["stats"]["processed_rows"], rows);
    let cover: Vec<&str> = report["cover"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    for expected in [
        "below_kmin",
        "inside_ramp_mark",
        "inside_ramp_pass",
        "at_or_above_kmax",
        "byte_cap_drop",
        "non_data_at_or_above_kmin",
        "ce_already_set",
        "multihop_payload",
    ] {
        assert!(cover.contains(&expected), "missing {expected} in {cover:?}");
    }

    let mutated = csv.replacen(",mark\n", ",enqueue\n", 1);
    assert_ne!(mutated, csv);
    let bad_path = dir.path().join("aqm_bad.csv");
    let bad_cov = dir.path().join("aqm_bad_cov.json");
    fs::write(&bad_path, mutated).unwrap();
    Command::new("lean/.lake/build/bin/days_aqm_check")
        .arg("--coverage-out")
        .arg(&bad_cov)
        .arg(&bad_path)
        .assert()
        .code(1);
    let bad_report: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&bad_cov).unwrap()).unwrap();
    assert_eq!(bad_report["checker"], "days_aqm_check");
    assert_eq!(bad_report["accept"], false);
    assert!(bad_report["error"].as_str().is_some_and(|e| !e.is_empty()));
}

#[test]
fn fresh_dcqcn_producer_trace_emits_coverage_in_single_and_trace_modes() {
    let image = compile_config("configs/p14/dcqcn_t26.toml").unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let diagnostics = result.diagnostics.as_ref().unwrap();
    let dcqcn_csv = dcqcn_transitions_csv(&diagnostics.mechanism_transitions).unwrap();
    let cnp_csv = dcqcn_cnp_arrivals_csv(&result.arrivals, &result.observed_packets);
    let dir = tempdir().unwrap();
    let dcqcn_path = dir.path().join("dcqcn.csv");
    let cnp_path = dir.path().join("cnp.csv");
    fs::write(&dcqcn_path, &dcqcn_csv).unwrap();
    fs::write(&cnp_path, &cnp_csv).unwrap();
    let rows = dcqcn_csv.lines().count() - 1;

    let single_cov = dir.path().join("dcqcn_single.json");
    Command::new("lean/.lake/build/bin/days_dcqcn_check")
        .arg("--coverage-out")
        .arg(&single_cov)
        .arg(&dcqcn_path)
        .assert()
        .success()
        .stdout("ACCEPT\n");
    let single: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&single_cov).unwrap()).unwrap();
    assert_eq!(single["checker"], "days_dcqcn_check");
    assert_eq!(single["accept"], true);
    assert_eq!(single["stats"]["rows"], rows);
    assert_eq!(single["stats"]["processed_rows"], rows);

    let trace_cov = dir.path().join("dcqcn_trace.json");
    Command::new("lean/.lake/build/bin/days_dcqcn_check")
        .arg("trace")
        .arg(&dcqcn_path)
        .arg(&cnp_path)
        .arg("--coverage-out")
        .arg(&trace_cov)
        .assert()
        .success()
        .stdout("ACCEPT\n");
    let traced: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&trace_cov).unwrap()).unwrap();
    assert_eq!(traced, single);
    let cover: Vec<&str> = traced["cover"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    for expected in [
        "first_feedback_arm",
        "feedback_decrease_opened",
        "alpha_increase",
        "alpha_decay",
        "decrease_cut",
        "decrease_keeps_target",
        "freeze_armed",
        "tick_idle",
        "tick_rate_update",
    ] {
        assert!(cover.contains(&expected), "missing {expected} in {cover:?}");
    }

    let mutated = dcqcn_csv.replacen(",feedback,", ",tick,", 1);
    assert_ne!(mutated, dcqcn_csv);
    let bad_path = dir.path().join("dcqcn_bad.csv");
    let bad_cov = dir.path().join("dcqcn_bad.json");
    fs::write(&bad_path, mutated).unwrap();
    Command::new("lean/.lake/build/bin/days_dcqcn_check")
        .arg("--coverage-out")
        .arg(&bad_cov)
        .arg(&bad_path)
        .assert()
        .code(1);
    let bad_report: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&bad_cov).unwrap()).unwrap();
    assert_eq!(bad_report["checker"], "days_dcqcn_check");
    assert_eq!(bad_report["accept"], false);
    assert!(bad_report["error"].as_str().is_some_and(|e| !e.is_empty()));
}
