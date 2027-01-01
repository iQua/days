//! End-to-end integration tests for `leanguard-run --engine days`.
//!
//! Check single-log, companion-joined and witness-directory modes. Each checker must accept a
//! real scenario and reject a single-field CSV mutation. Also cover `--exclusive-horizon-ns`,
//! `--coverage` and refusal to write to a nonempty log directory.

use std::fs;
use std::path::{Path, PathBuf};

use assert_cmd::cargo::cargo_bin_cmd;
use serde_json::{Value, json};

fn checker_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("lean/.lake/build/bin")
}

fn repo_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(rel)
}

fn run_leanguard(args: &[&str], expected_code: i32) -> Value {
    let mut cmd = cargo_bin_cmd!("leanguard-run");
    cmd.args(args);
    let assert = cmd.assert().code(expected_code);
    let stdout = String::from_utf8_lossy(&assert.get_output().stdout);
    let summary: Value = serde_json::from_str(&stdout)
        .unwrap_or_else(|e| panic!("invalid JSON ({e}):\nstdout: {stdout}"));
    assert_eq!(summary["accept"], expected_code == 0, "{summary}");
    summary
}

fn run_days(config: &Path, log_path: &Path, extra: &[&str], expected_code: i32) -> Value {
    let checker_dir = checker_dir();
    let mut args = vec![
        "--config",
        config.to_str().unwrap(),
        "--log-path",
        log_path.to_str().unwrap(),
        "--checker-dir",
        checker_dir.to_str().unwrap(),
    ];
    args.extend_from_slice(extra);
    let summary = run_leanguard(&args, expected_code);
    for result in summary["checker_results"].as_array().unwrap() {
        assert!(
            result["argv"].as_array().is_some_and(|a| !a.is_empty()),
            "missing argv in {result}"
        );
        assert!(
            result["exit_code"].is_i64(),
            "missing exit_code in {result}"
        );
        assert!(result["stdout"].is_string(), "missing stdout in {result}");
        assert!(result["stderr"].is_string(), "missing stderr in {result}");
        assert!(
            result["runtime_ms"]
                .as_f64()
                .is_some_and(|ms| ms.is_finite() && ms >= 0.0),
            "missing or invalid runtime_ms in {result}"
        );
    }
    summary
}

fn find_checker<'a>(summary: &'a Value, name: &str) -> &'a Value {
    summary["checker_results"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["checker"] == name)
        .unwrap_or_else(|| panic!("checker `{name}` not found in {summary}"))
}

/// Replaces one cell in the first data row matching `row_pred` and returns the original text.
fn mutate_csv_field(
    path: &Path,
    column: &str,
    row_pred: impl Fn(&[&str], &dyn Fn(&str) -> usize) -> bool,
    mutate: impl FnOnce(&str) -> String,
) -> String {
    let original = fs::read_to_string(path).unwrap();
    let mut lines: Vec<String> = original.lines().map(str::to_owned).collect();
    assert!(lines.len() >= 2, "{} has no data rows", path.display());
    let header_line = lines[0].clone();
    let headers: Vec<String> = header_line.split(',').map(str::to_owned).collect();
    let col_idx = |name: &str| -> usize {
        headers
            .iter()
            .position(|h| h == name)
            .unwrap_or_else(|| panic!("column `{name}` not in {header_line}"))
    };
    let target_col = col_idx(column);
    let mut mutated = false;
    for line in lines.iter_mut().skip(1) {
        if line.trim().is_empty() {
            continue;
        }
        let cells: Vec<&str> = line.split(',').collect();
        if row_pred(&cells, &col_idx) {
            let mut owned: Vec<String> = cells.iter().map(|s| (*s).to_owned()).collect();
            let replacement = mutate(&owned[target_col]);
            assert_ne!(
                owned[target_col],
                replacement,
                "mutation did not change `{column}` in {}",
                path.display()
            );
            owned[target_col] = replacement;
            *line = owned.join(",");
            mutated = true;
            break;
        }
    }
    assert!(
        mutated,
        "no matching row to mutate `{column}` in {}",
        path.display()
    );
    let mut out = lines.join("\n");
    if original.ends_with('\n') {
        out.push('\n');
    }
    fs::write(path, out).unwrap();
    original
}

fn bump_u64(value: &str) -> String {
    (value.parse::<u64>().unwrap() + 1).to_string()
}

fn assert_accept_then_reject_on_mutation(
    config_rel: &str,
    extra: &[&str],
    expected_checker: &str,
    csv_rel: &str,
    column: &str,
    row_pred: impl Fn(&[&str], &dyn Fn(&str) -> usize) -> bool,
    mutate: impl FnOnce(&str) -> String,
) -> Value {
    let tmp = tempfile::tempdir().unwrap();
    let log_path = tmp.path().join("logs");
    let config = repo_path(config_rel);

    let accepted = run_days(&config, &log_path, extra, 0);
    assert_eq!(accepted["days"], "ok");
    assert_eq!(accepted["determinism"], "ok");
    assert_eq!(accepted["trace_discovery"]["mode"], "manifest");
    assert_eq!(
        find_checker(&accepted, expected_checker)["status"],
        "accept"
    );

    let csv_path = log_path.join(csv_rel);
    let original = mutate_csv_field(&csv_path, column, row_pred, mutate);

    let mut check_only_args = vec!["--mode", "check-only"];
    check_only_args.extend_from_slice(extra);
    let rejected = run_days(&config, &log_path, &check_only_args, 1);
    assert_eq!(rejected["days"], "skipped");
    let checker = find_checker(&rejected, expected_checker);
    assert_eq!(checker["status"], "reject", "{rejected}");
    assert_eq!(checker["exit_code"], 1, "{rejected}");
    assert!(
        checker["stderr"].as_str().unwrap().contains("REJECT:"),
        "{checker}"
    );

    fs::write(&csv_path, original).unwrap();
    accepted
}

#[test]
fn days_tcp_reno_and_cubic_accept_with_coverage_and_reject_mutation() {
    for (config, expected_cp) in [
        ("configs/leanguard/tcp_reno.toml", "reno_new_ack"),
        ("configs/leanguard/tcp_cubic.toml", "cubic_new_ack_exact"),
    ] {
        let accepted = assert_accept_then_reject_on_mutation(
            config,
            &["--coverage"],
            "days_tcp_check",
            "tcp_events.csv",
            "after_cwnd_bytes",
            |_, _| true,
            bump_u64,
        );
        let tcp = find_checker(&accepted, "days_tcp_check");
        assert!(
            tcp["coverage"]
                .as_array()
                .is_some_and(|pts| pts.iter().any(|p| p == expected_cp)),
            "{tcp}"
        );
        assert!(
            accepted["coverage"]["per_checker"]["days_tcp_check"].is_array(),
            "{accepted}"
        );
    }
}

#[test]
fn days_sp_accepts_with_coverage_and_rejects_mutation() {
    let accepted = assert_accept_then_reject_on_mutation(
        "configs/leanguard/sched_sp.toml",
        &["--coverage"],
        "days_sp_check",
        "sp_events.csv",
        "priority",
        |cells, col| cells[col("kind")] == "schedule",
        bump_u64,
    );
    let sp = find_checker(&accepted, "days_sp_check");
    assert!(
        sp["coverage"].as_array().is_some_and(|pts| !pts.is_empty()),
        "{sp}"
    );
}

#[test]
fn days_aqm_accepts_and_rejects_mutation() {
    let accepted = assert_accept_then_reject_on_mutation(
        "configs/leanguard/aqm_roce_acks.toml",
        &["--coverage"],
        "days_aqm_check",
        "aqm_events.csv",
        "ecn_after",
        |cells, col| cells[col("action")] == "mark",
        |v| if v == "1" { "0".into() } else { "1".into() },
    );
    let aqm = find_checker(&accepted, "days_aqm_check");
    assert!(
        aqm["coverage"]
            .as_array()
            .is_some_and(|pts| pts.iter().any(|p| p == "at_or_above_kmax")),
        "{aqm}"
    );
    assert!(
        aqm["stats"]["rows"].as_u64().is_some_and(|n| n > 0)
            && aqm["stats"]["processed_rows"] == aqm["stats"]["rows"],
        "{aqm}"
    );
}

#[test]
fn days_dcqcn_accepts_and_rejects_a_controller_state_mutation() {
    let tmp = tempfile::tempdir().unwrap();
    let log_path = tmp.path().join("logs");
    let config = repo_path("configs/leanguard/testgen/dcqcn_single_flow.toml");

    let accepted = run_days(&config, &log_path, &["--coverage"], 0);
    let dcqcn = find_checker(&accepted, "days_dcqcn_check");
    assert_eq!(dcqcn["status"], "accept");
    assert_eq!(
        dcqcn["argv"][1],
        log_path.join("dcqcn_events.csv").to_str().unwrap()
    );
    assert!(
        dcqcn["coverage"]
            .as_array()
            .is_some_and(|pts| pts.iter().any(|p| p == "first_feedback_arm")),
        "{dcqcn}"
    );
    assert!(
        dcqcn["stats"]["rows"].as_u64().is_some_and(|n| n > 0)
            && dcqcn["stats"]["processed_rows"] == dcqcn["stats"]["rows"],
        "{dcqcn}"
    );

    // Mutate one DCQCN transition field.
    let dcqcn_path = log_path.join("dcqcn_events.csv");
    mutate_csv_field(&dcqcn_path, "after_current_rate_bps", |_, _| true, bump_u64);
    let rejected = run_days(
        &config,
        &log_path,
        &["--mode", "check-only", "--coverage"],
        1,
    );
    assert_eq!(
        find_checker(&rejected, "days_dcqcn_check")["status"],
        "reject"
    );
}

#[test]
fn days_mechanisms_single_log_families_accept_and_reject_mutation() {
    assert_accept_then_reject_on_mutation(
        "configs/leanguard/pfc_switch.toml",
        &[],
        "days_mechanisms_check:pfc",
        "pfc_events.csv",
        "after_occupancy_bytes",
        |cells, col| cells[col("kind")] == "threshold",
        bump_u64,
    );
    assert_accept_then_reject_on_mutation(
        "configs/leanguard/sched_drr.toml",
        &[],
        "days_mechanisms_check:drr",
        "drr_events.csv",
        "selected_payload",
        |_, _| true,
        bump_u64,
    );
    assert_accept_then_reject_on_mutation(
        "configs/leanguard/sched_wrr.toml",
        &[],
        "days_mechanisms_check:wrr",
        "wrr_events.csv",
        "selected_payload",
        |_, _| true,
        bump_u64,
    );
    let wfq = assert_accept_then_reject_on_mutation(
        "configs/leanguard/wfq_pfc.toml",
        &[],
        "days_mechanisms_check:wfq",
        "wfq_events.csv",
        "after_last_updated_ns",
        |cells, col| cells[col("kind")] != "initial",
        bump_u64,
    );
    // WFQ with PFC monitor passes the PFC companion as the 4th argv element.
    assert_eq!(
        find_checker(&wfq, "days_mechanisms_check:wfq")["argv"]
            .as_array()
            .unwrap()
            .len(),
        4
    );
    assert_accept_then_reject_on_mutation(
        "configs/leanguard/sched_fifo.toml",
        &[],
        "days_mechanisms_check:fifo",
        "fifo_events.csv",
        "departure_time_ns",
        |cells, col| cells[col("kind")] == "schedule",
        bump_u64,
    );
    assert_accept_then_reject_on_mutation(
        "configs/leanguard/taildrop_tor_incast.toml",
        &[],
        "days_mechanisms_check:taildrop",
        "taildrop_events.csv",
        "disposition",
        |cells, col| cells[col("kind")] == "arrival",
        |v| {
            if v == "admit" {
                "drop".into()
            } else {
                "admit".into()
            }
        },
    );
    assert_accept_then_reject_on_mutation(
        "configs/leanguard/ecmp_fattree_short.toml",
        &[],
        "days_mechanisms_check:ecmp",
        "ecmp_events.csv",
        "egress_link",
        |cells, col| cells[col("kind")] == "tx_start",
        bump_u64,
    );
}

#[test]
fn falcon_stages_skip_only_the_collective_certificate() {
    let ring = include_str!("../configs/roce/roce_ring_allreduce_lossless.toml")
        .replace("size = 400000", "size = 80000");
    let (common, _) = ring.split_once("[collective.traffic.dcqcn]").unwrap();
    let falcon = format!(
        r#"{common}
[collective.traffic.roce]
congestion_control = "falcon"
retransmit_timeout_ns = 1000000
feedback_priority = 0

[collective.traffic.falcon]
base_target_ns = 10000
hop_ns = 0
"#
    );
    for (config, collective) in [(falcon, false), (ring, true)] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ring.toml");
        let logs = dir.path().join("logs");
        fs::write(&path, config).unwrap();
        let output = cargo_bin_cmd!("leanguard-run")
            .arg("--config")
            .arg(path)
            .arg("--log-path")
            .arg(&logs)
            .arg("--checker-dir")
            .arg(checker_dir())
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(logs.join("taildrop_events.csv").is_file(), "{stderr}");
        assert_eq!(logs.join("collective_events.csv").is_file(), collective);
        // The individual checkers have their own transport limits.
        let summary: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(summary["days"], "ok", "{summary}");
        if !collective {
            assert!(stderr.contains("Falcon"), "{stderr}");
        }
    }
}

/// Runs a file of the repository that must be accepted without `left_out`; returns stderr.
fn run_leaving_out(config: &str, left_out: &str) -> String {
    let dir = tempfile::tempdir().unwrap();
    let logs = dir.path().join("logs");
    let output = cargo_bin_cmd!("leanguard-run")
        .arg("--config")
        .arg(repo_path(config))
        .arg("--log-path")
        .arg(&logs)
        .arg("--checker-dir")
        .arg(checker_dir())
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let summary: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(summary["accept"], true, "{summary}");
    assert!(output.status.success(), "{stderr}");
    assert!(!logs.join(left_out).exists(), "{stderr}");
    assert!(logs.join("taildrop_events.csv").is_file(), "{stderr}");
    assert!(stderr.contains(left_out), "{stderr}");
    stderr
}

#[test]
fn dctcp_skips_only_the_tcp_certificate() {
    let stderr = run_leaving_out("configs/dctcp.toml", "tcp_events.csv");
    assert!(stderr.contains("DCTCP"), "{stderr}");
}

#[test]
fn clear_to_send_skips_only_the_collective_certificate() {
    let stderr = run_leaving_out(
        "configs/collective_rendezvous.toml",
        "collective_events.csv",
    );
    assert!(stderr.contains("clear-to-send"), "{stderr}");
}

#[test]
fn selective_collective_with_loss_skips_only_the_collective_certificate() {
    let tmp = tempfile::tempdir().unwrap();
    let logs = tmp.path().join("logs");
    let config = repo_path("tests/selective_collective_loss.toml");
    let summary = run_days(&config, &logs, &[], 0);
    assert!(!logs.join("collective_events.csv").exists());
    assert!(logs.join("fifo_events.csv").is_file());
    let taildrop = fs::read_to_string(logs.join("taildrop_events.csv")).unwrap();
    assert!(taildrop.contains(",drop,"));
    find_checker(&summary, "days_mechanisms_check:fifo");
    find_checker(&summary, "days_mechanisms_check:taildrop");
}

#[test]
fn days_roce_trace_and_collective_single_log_accept_and_reject_mutation() {
    assert_accept_then_reject_on_mutation(
        "configs/leanguard/taildrop_roce.toml",
        &[],
        "days_roce_check:trace",
        "roce_sender_events.csv",
        "after_snd_una",
        |cells, col| cells[col("kind")] == "ack",
        bump_u64,
    );
    assert_accept_then_reject_on_mutation(
        "configs/rail/rail_mini_tcp_allgather.toml",
        &[],
        "days_collective_check",
        "collective_events.csv",
        "after_inbound_bytes",
        |cells, col| cells[col("cause")] == "inbound_arrival",
        bump_u64,
    );
}

#[test]
fn days_witness_checkers_and_horizon_accept_and_reject_mutation() {
    let tmp = tempfile::tempdir().unwrap();
    let log_path = tmp.path().join("logs");
    let config = repo_path("configs/roce/roce_feedback_priority.toml");
    let extra = [
        "--exclusive-horizon-ns",
        "300000",
        "--witness-checker",
        "replay,roce,schema",
    ];

    let accepted = run_days(&config, &log_path, &extra, 0);
    let roce_trace = find_checker(&accepted, "days_roce_check:trace");
    let trace_argv: Vec<&str> = roce_trace["argv"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert!(
        trace_argv
            .windows(2)
            .any(|w| w == ["--horizon-ns", "300000"]),
        "{trace_argv:?}"
    );
    let run_csv = fs::read_to_string(log_path.join("witnesses/run.csv")).unwrap();
    assert!(run_csv.contains(",300000,"), "{run_csv}");

    for (checker, file, column, row_pred) in [
        (
            "days_roce_check:witnesses",
            "witnesses/roce.csv",
            "snd_una",
            (|cells: &[&str], col: &dyn Fn(&str) -> usize| cells[col("at")] == "final")
                as fn(&[&str], &dyn Fn(&str) -> usize) -> bool,
        ),
        (
            "days_mechanisms_check:replay",
            "witnesses/links.csv",
            "propagation_ns",
            |_, _| true,
        ),
        (
            "days_witness_schema",
            "witnesses/run.csv",
            "dispatches",
            |_, _| true,
        ),
    ] {
        assert_eq!(find_checker(&accepted, checker)["status"], "accept");
        let path = log_path.join(file);
        let original = mutate_csv_field(&path, column, row_pred, bump_u64);
        let mut check_only = vec!["--mode", "check-only"];
        check_only.extend_from_slice(&extra);
        let rejected = run_days(&config, &log_path, &check_only, 1);
        assert_eq!(
            find_checker(&rejected, checker)["status"],
            "reject",
            "{rejected}"
        );
        fs::write(&path, original).unwrap();
    }

    // Collective witnesses on a mixed TCP+RoCE inbound join.
    assert_accept_then_reject_on_mutation(
        "tests/fixtures/leanguard_mixed_transport.toml",
        &["--witness-checker", "collective"],
        "days_collective_check:witnesses",
        "witnesses/groups.csv",
        "duration_ns",
        |cells, col| cells[col("group_kind")] == "compute",
        bump_u64,
    );
}

#[test]
fn days_engine_refuses_non_empty_log_path_and_invalid_cross_engine_flags() {
    let tmp = tempfile::tempdir().unwrap();
    let logs = tmp.path().join("logs");
    fs::create_dir(&logs).unwrap();
    fs::write(logs.join("stale.csv"), "keep\n").unwrap();

    // Reject a nonempty TOML `log_path` before running any checker or overwriting files.
    let config = tmp.path().join("with_log_path.toml");
    let base = fs::read_to_string(repo_path("configs/leanguard/sched_drr.toml")).unwrap();
    fs::write(
        &config,
        format!("log_path = {:?}\n{base}", logs.to_str().unwrap()),
    )
    .unwrap();
    let checker_dir = checker_dir();
    let refused = run_leanguard(
        &[
            "--engine",
            "days",
            "--config",
            config.to_str().unwrap(),
            "--checker-dir",
            checker_dir.to_str().unwrap(),
        ],
        2,
    );
    assert_eq!(refused["days"], "error");
    assert_eq!(refused["checker_results"], json!([]));
    assert!(
        refused["days_error"]
            .as_str()
            .unwrap()
            .contains("log_path must be empty"),
        "{refused}"
    );
    assert_eq!(
        fs::read_to_string(logs.join("stale.csv")).unwrap(),
        "keep\n"
    );

    // The same rule applies to the CLI override `--log-path`.
    let refused_override = run_days(
        &repo_path("configs/leanguard/sched_drr.toml"),
        &logs,
        &[],
        2,
    );
    assert_eq!(refused_override["days"], "error");
    assert!(
        refused_override["days_error"]
            .as_str()
            .unwrap()
            .contains("log_path must be empty"),
        "{refused_override}"
    );

    // Cross-engine flag refusals.
    let cfg = config.to_str().unwrap();
    for (args, expected_err) in [
        (
            vec![
                "--engine",
                "legacy",
                "--config",
                cfg,
                "--exclusive-horizon-ns",
                "100",
            ],
            "--exclusive-horizon-ns requires --engine days",
        ),
        (
            vec![
                "--engine",
                "legacy",
                "--config",
                cfg,
                "--witness-checker",
                "roce",
            ],
            "--witness-checker requires --engine days",
        ),
        (
            vec![
                "--engine",
                "legacy",
                "--config",
                cfg,
                "--log-path",
                logs.to_str().unwrap(),
            ],
            "--log-path requires --engine days",
        ),
        (
            vec!["--config", cfg, "--legacy-runner", "/usr/bin/true"],
            "--legacy-runner applies only to --engine legacy",
        ),
        (
            vec![
                "--engine",
                "days",
                "--config",
                cfg,
                "--legacy-runner",
                "/usr/bin/true",
            ],
            "--legacy-runner applies only to --engine legacy",
        ),
    ] {
        let out = run_leanguard(&args, 2);
        assert!(
            out["days_error"].as_str().unwrap().contains(expected_err),
            "{out}"
        );
    }
}

#[test]
fn days_mechanisms_spray_accepts_real_trace_and_rejects_mutation() {
    use days_executor::spray::{
        SprayEpochCache, SprayFeedbackState, feedback_penalize, feedback_select, flow_key,
        select_permute,
    };

    let seed = 42_u64;
    let key = flow_key(seed, 7, 0, 0, 3);
    let mut cache = SprayEpochCache::default();
    let mut csv = String::from(
        "kind,seed,mode,entropy_count,hold_ns,saturated_pct,fabric,param_a,param_b,flow_id,flow_key,src_sw,dst_sw,transport,time_ns,ev,ordinal,choice,rank,cursor_after,switch_path\n",
    );
    csv.push_str(&format!(
        "config,{seed},permute,0,0,0,fat_tree,6,0,,,,,,,,,,,,\n"
    ));
    csv.push_str(&format!("flow,,,,,,,,,0,{key},0,3,constant,,,,,,,\n"));
    for j in 0_u64..18 {
        let (rank, _) = select_permute(seed, key, 9, j, &mut cache).unwrap();
        let g = rank / 3;
        let c = rank % 3;
        let path = format!("0;{};{};{};3", 18 + g, 36 + g * 3 + c, 21 + g);
        csv.push_str(&format!(
            "send,,,,,,,,,0,,,,,{},0,{j},{rank},{rank},0,{path}\n",
            (j + 1) * 1000
        ));
    }

    let tmp = tempfile::tempdir().unwrap();
    let good = tmp.path().join("spray_accept.csv");
    fs::write(&good, &csv).unwrap();
    let checker = checker_dir().join("days_mechanisms_check");
    let ok = std::process::Command::new(&checker)
        .args(["spray", good.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        ok.status.success() && String::from_utf8_lossy(&ok.stdout).trim() == "ACCEPT",
        "spray checker rejected valid permute trace:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&ok.stdout),
        String::from_utf8_lossy(&ok.stderr)
    );

    // Feedback mode trace exercising penalty, skip, and all-paths-penalized saturation bypass.
    let mut fb_csv = String::from(
        "kind,seed,mode,entropy_count,hold_ns,saturated_pct,fabric,param_a,param_b,flow_id,flow_key,src_sw,dst_sw,transport,time_ns,ev,ordinal,choice,rank,cursor_after,switch_path\n",
    );
    fb_csv.push_str(&format!(
        "config,{seed},feedback,3,5000,100,rail,4,3,,,,,,,,,,,,\n"
    ));
    let fb_key = flow_key(seed, 99, 0, 0, 4);
    fb_csv.push_str(&format!(
        "flow,,,,,,,,,0,{fb_key},0,2,roce_selective,,,,,,,\n"
    ));
    let mut fb = SprayFeedbackState::new(3);
    let mut fb_cache = SprayEpochCache::default();
    let mut ord = 0_u64;
    for t in [100_u64, 200, 300, 400, 500] {
        if t == 200 {
            assert!(feedback_penalize(&mut fb, 5000, t, 0));
            fb_csv.push_str(&format!("feedback,,,,,,,,,0,,,,,{t},0,,,,,\n"));
        } else if t == 300 {
            assert!(feedback_penalize(&mut fb, 5000, t, 1));
            assert!(feedback_penalize(&mut fb, 5000, t, 2));
            fb_csv.push_str(&format!("feedback,,,,,,,,,0,,,,,{t},1,,,,,\n"));
            fb_csv.push_str(&format!("feedback,,,,,,,,,0,,,,,{t},2,,,,,\n"));
        }
        let (ev, next_ord) =
            feedback_select(seed, fb_key, 3, 100, t, ord, &mut fb, &mut fb_cache).unwrap();
        let rank = days_executor::spray::ecmp_rank(
            days_executor::spray::SprayFabricKind::Rail,
            4,
            3,
            seed,
            fb_key,
            0,
            2,
            ev,
        )
        .unwrap();
        let path = format!("0;{};2", 4 + rank);
        fb_csv.push_str(&format!(
            "send,,,,,,,,,0,,,,,{t},0,{ord},{ev},{rank},{},{path}\n",
            fb.cursor
        ));
        fb_csv.push_str(&format!(
            "reply,,,,,,,,,0,,,,,{t},,{ord},{ev},{rank},,2;{};0\n",
            4 + rank
        ));
        ord = next_ord;
    }
    let good_fb = tmp.path().join("spray_feedback_accept.csv");
    fs::write(&good_fb, &fb_csv).unwrap();
    let ok_fb = std::process::Command::new(&checker)
        .args(["spray", good_fb.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        ok_fb.status.success() && String::from_utf8_lossy(&ok_fb.stdout).trim() == "ACCEPT",
        "spray checker rejected valid feedback trace:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&ok_fb.stdout),
        String::from_utf8_lossy(&ok_fb.stderr)
    );

    // A reply names its triggering send. A different choice can hash to the
    // same spine, so both the choice and the actual switch path must match.
    for field in ["switch_path", "ordinal", "choice", "rank"] {
        fs::write(&good_fb, &fb_csv).unwrap();
        mutate_csv_field(
            &good_fb,
            field,
            |cells, col| cells[col("kind")] == "reply",
            |v| match field {
                "switch_path" => v.split(';').rev().collect::<Vec<_>>().join(";"),
                "ordinal" => "1".to_owned(),
                _ => ((v.parse::<u64>().unwrap() + 1) % 3).to_string(),
            },
        );
        let bad = std::process::Command::new(&checker)
            .arg("spray")
            .arg(&good_fb)
            .output()
            .unwrap();
        assert_eq!(bad.status.code(), Some(1), "{field}: {bad:?}");
    }

    // Mutate one choice and confirm REJECT.
    mutate_csv_field(
        &good,
        "choice",
        |cells, col| cells[col("kind")] == "send",
        |v| ((v.parse::<u64>().unwrap() + 1) % 9).to_string(),
    );
    let bad = std::process::Command::new(&checker)
        .args(["spray", good.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        bad.status.code() == Some(1) && String::from_utf8_lossy(&bad.stderr).contains("REJECT:"),
        "spray checker must reject tampered choice"
    );

    // GBN RoCE must be rejected by LeanGuard spray checker.
    let gbn_path = tmp.path().join("spray_gbn_reject.csv");
    fs::write(&gbn_path, fb_csv.replace("roce_selective", "roce_gbn")).unwrap();
    let bad_gbn = std::process::Command::new(&checker)
        .args(["spray", gbn_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        bad_gbn.status.code() == Some(1)
            && String::from_utf8_lossy(&bad_gbn.stderr).contains("REJECT:"),
        "spray checker must reject Go-Back-N RoCE"
    );
}

/// The checkers take the scenario's stop time, which no CSV records. Check-only reads it from
/// the scenario and passes it as the run that wrote the files does.
#[test]
fn check_only_passes_the_stop_time_of_the_scenario() {
    let tmp = tempfile::tempdir().unwrap();
    let log_path = tmp.path().join("logs");
    let config = repo_path("configs/leanguard/taildrop_roce.toml");
    let name = "days_roce_check:trace";
    let argv = |summary: &Value| -> Vec<String> {
        let argv = find_checker(summary, name)["argv"].as_array().unwrap();
        argv.iter()
            .map(|v| v.as_str().unwrap().to_owned())
            .collect()
    };

    let full = run_days(&config, &log_path, &[], 0);
    let checked = run_days(&config, &log_path, &["--mode", "check-only"], 0);
    assert_eq!(argv(&checked), argv(&full));

    // The same files against a scenario that stops earlier: the pacers were armed past its stop.
    let shorter = tmp.path().join("shorter.toml");
    let text = fs::read_to_string(&config).unwrap();
    assert!(text.contains("duration = 0.005"));
    fs::write(
        &shorter,
        text.replace("duration = 0.005", "duration = 0.000001"),
    )
    .unwrap();
    let rejected = run_days(&shorter, &log_path, &["--mode", "check-only"], 1);
    let checker = find_checker(&rejected, name);
    assert_eq!(checker["status"], "reject", "{rejected}");

    // The full mode's arguments with that stop time are rejected too, for the same reason.
    let mut args = argv(&full);
    *args.last_mut().unwrap() = "1000".to_owned();
    let direct = std::process::Command::new(checker_dir().join("days_roce_check"))
        .args(&args[1..])
        .output()
        .unwrap();
    assert_eq!(direct.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&direct.stderr).trim(),
        checker["stderr"].as_str().unwrap().trim()
    );
}

#[test]
fn the_help_text_counts_the_tables_of_the_witness_folder() {
    let tmp = tempfile::tempdir().unwrap();
    let log_path = tmp.path().join("logs");
    let config = repo_path("configs/leanguard/taildrop_roce.toml");
    run_days(&config, &log_path, &["--witness-checker", "schema"], 0);
    let tables = fs::read_dir(log_path.join("witnesses")).unwrap().count();

    let help = cargo_bin_cmd!("leanguard-run")
        .arg("--help")
        .assert()
        .success();
    let help = String::from_utf8_lossy(&help.get_output().stdout);
    assert!(
        help.contains(&format!("{tables}-table witness directory")),
        "{tables} files, but the help text is:\n{help}"
    );
}
