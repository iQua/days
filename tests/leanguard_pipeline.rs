//! Check Scalar certificates with the Lean binaries and exercise LeanGuard's
//! handling of missing traces, checker failures and coverage reports.

use std::fs;
use std::os::unix::fs::PermissionsExt;

use assert_cmd::{Command, cargo::cargo_bin_cmd};
use days::scenario::compile_config;
use days_executor::{
    CaptureRequest, ObservationMode, aqm_transitions_csv, collective_transitions_csv,
    dcqcn_transitions_csv, drr_transitions_csv, fifo_transitions_csv, pfc_transitions_csv,
    run_scalar_with_certificate_capture, run_scalar_with_observations, sp_transitions_csv,
    taildrop_transitions_csv, wfq_transitions_csv, wrr_transitions_csv,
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
fn two_adaptive_ports_require_one_pause_and_one_resume() {
    let image = compile_config("tests/adaptive/pfc.toml").unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let csv = pfc_transitions_csv(&result.diagnostics.unwrap().mechanism_transitions).unwrap();
    let rows = |kind: &str| csv.lines().filter(|line| line.contains(kind)).count();
    assert_eq!(rows(",control,"), 2);
    assert_eq!(rows(",pause,") + rows(",resume,"), 6);
    let check = |text: &str| {
        Command::new("lean/.lake/build/bin/days_mechanisms_check")
            .args(["pfc", "/dev/stdin"])
            .write_stdin(text)
            .assert()
    };
    check(&csv).success();
    let missing = csv
        .lines()
        .filter(|row| !(row.contains(",control,") && row.contains(",resume,")))
        .collect::<Vec<_>>()
        .join("\n");
    check(&missing)
        .failure()
        .stderr(predicates::str::contains("missing PFC control delivery"));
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
    let image = compile_config("tests/fixtures/leanguard_seeded_collective.toml").unwrap();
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
        .args([
            "--engine",
            "legacy",
            "--legacy-runner",
            "/usr/bin/false",
            "minimize",
        ])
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
        .args(["--engine", "legacy"])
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
fn fresh_dcqcn_queue_pair_trace_emits_controller_coverage() {
    let image = compile_config("configs/leanguard/testgen/dcqcn_single_flow.toml").unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let diagnostics = result.diagnostics.as_ref().unwrap();
    let dcqcn_csv = dcqcn_transitions_csv(&diagnostics.mechanism_transitions).unwrap();
    let dir = tempdir().unwrap();
    let dcqcn_path = dir.path().join("dcqcn.csv");
    fs::write(&dcqcn_path, &dcqcn_csv).unwrap();
    let rows = dcqcn_csv.lines().count() - 1;

    let coverage_path = dir.path().join("dcqcn_single.json");
    Command::new("lean/.lake/build/bin/days_dcqcn_check")
        .arg("--coverage-out")
        .arg(&coverage_path)
        .arg(&dcqcn_path)
        .assert()
        .success()
        .stdout("ACCEPT\n");
    let report: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&coverage_path).unwrap()).unwrap();
    assert_eq!(report["checker"], "days_dcqcn_check");
    assert_eq!(report["accept"], true);
    assert_eq!(report["stats"]["rows"], rows);
    assert_eq!(report["stats"]["processed_rows"], rows);

    let cover: Vec<&str> = report["cover"]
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
        "advance_rate_update",
    ] {
        assert!(cover.contains(&expected), "missing {expected} in {cover:?}");
    }

    let mutated = dcqcn_csv.replacen(",feedback,", ",advance,", 1);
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

#[test]
fn mechanism_checkers_emit_coverage_on_fresh_producer_traces() {
    let dir = tempdir().unwrap();

    let run_cov = |args: &[&str], csv: &str, name: &str, expected_code: i32| -> serde_json::Value {
        let out = dir.path().join(format!("{name}.coverage.json"));
        let mut cmd = Command::new("lean/.lake/build/bin/days_mechanisms_check");
        cmd.args(args)
            .arg("--coverage-out")
            .arg(&out)
            .write_stdin(csv.to_owned())
            .assert()
            .code(expected_code);
        serde_json::from_str(&fs::read_to_string(out).unwrap()).unwrap()
    };

    // PFC fresh trace.
    let pfc_img = compile_config("configs/leanguard/pfc_switch.toml").unwrap();
    let pfc_res = run_scalar_with_observations(&pfc_img, None, ObservationMode::Full).unwrap();
    let pfc_csv = pfc_transitions_csv(&pfc_res.diagnostics.unwrap().mechanism_transitions).unwrap();
    let cov = run_cov(&["pfc", "/dev/stdin"], &pfc_csv, "pfc", 0);
    assert_eq!(cov["checker"], "days_mechanisms_check:pfc");
    assert_eq!(cov["accept"], true);
    assert_eq!(cov["stats"]["rows"], cov["stats"]["processed_rows"]);
    let points: Vec<&str> = cov["cover"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(points.contains(&"pause_assert"));
    assert!(points.contains(&"resume_assert"));
    assert!(points.contains(&"control_pause"));
    assert!(points.contains(&"control_resume"));

    // DRR fresh trace (including a multi-wrap scenario where packet size exceeds quantum).
    let drr_cfg = dir.path().join("drr_multi_wrap.toml");
    let drr_src = fs::read_to_string("configs/leanguard/sched_drr.toml")
        .unwrap()
        .replace(
            "pkt_size_dist = { type = \"Uniform\", low = 1000, high = 1000 }",
            "pkt_size_dist = { type = \"Uniform\", low = 2000, high = 2000 }",
        );
    fs::write(&drr_cfg, drr_src).unwrap();
    let drr_img = compile_config(&drr_cfg).unwrap();
    let drr_res = run_scalar_with_observations(&drr_img, None, ObservationMode::Full).unwrap();
    let drr_csv = drr_transitions_csv(&drr_res.diagnostics.unwrap().mechanism_transitions).unwrap();
    let cov = run_cov(&["drr", "/dev/stdin"], &drr_csv, "drr", 0);
    assert_eq!(cov["checker"], "days_mechanisms_check:drr");
    assert_eq!(cov["accept"], true);
    assert_eq!(cov["stats"]["rows"], cov["stats"]["processed_rows"]);
    assert!(
        cov["cover"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v == "scan_wraps_multiple_times"),
        "{cov}"
    );

    // WRR fresh trace.
    let wrr_img = compile_config("configs/leanguard/sched_wrr.toml").unwrap();
    let wrr_res = run_scalar_with_observations(&wrr_img, None, ObservationMode::Full).unwrap();
    let wrr_csv = wrr_transitions_csv(&wrr_res.diagnostics.unwrap().mechanism_transitions).unwrap();
    let cov = run_cov(&["wrr", "/dev/stdin"], &wrr_csv, "wrr", 0);
    assert_eq!(cov["checker"], "days_mechanisms_check:wrr");
    assert_eq!(cov["accept"], true);
    assert_eq!(cov["stats"]["rows"], cov["stats"]["processed_rows"]);
    assert_eq!(cov["cover"].as_array().unwrap().len(), 7);

    // WFQ fresh trace with PFC companion.
    let wfq_img = compile_config("configs/leanguard/wfq_pfc.toml").unwrap();
    let wfq_res = run_scalar_with_observations(&wfq_img, None, ObservationMode::Full).unwrap();
    let records = &wfq_res.diagnostics.unwrap().mechanism_transitions;
    let wfq_csv = wfq_transitions_csv(records, &wfq_img).unwrap();
    let wfq_pfc_path = dir.path().join("wfq.pfc.csv");
    fs::write(&wfq_pfc_path, pfc_transitions_csv(records).unwrap()).unwrap();
    let cov = run_cov(
        &["wfq", "/dev/stdin", wfq_pfc_path.to_str().unwrap()],
        &wfq_csv,
        "wfq_pfc",
        0,
    );
    assert_eq!(cov["checker"], "days_mechanisms_check:wfq");
    assert_eq!(cov["accept"], true);
    assert_eq!(cov["stats"]["rows"], cov["stats"]["processed_rows"]);
    assert_eq!(cov["cover"].as_array().unwrap().len(), 13);

    // Mutated trace emits reject coverage report with exit 1.
    let bad_pfc = pfc_csv.replacen(",pause,,", ",,,", 1);
    let rej = run_cov(&["pfc", "/dev/stdin"], &bad_pfc, "pfc_reject", 1);
    assert_eq!(rej["checker"], "days_mechanisms_check:pfc");
    assert_eq!(rej["accept"], false);
    assert!(rej["error"].as_str().is_some_and(|e| !e.is_empty()));

    // Unsupported mechanism rejects --coverage-out with exit 2.
    Command::new("lean/.lake/build/bin/days_mechanisms_check")
        .args([
            "fifo",
            "lean/fixtures/days/protocols/fifo_compiled_executor_accept.csv",
            "--coverage-out",
        ])
        .arg(dir.path().join("fifo.coverage.json"))
        .assert()
        .code(2);
}
