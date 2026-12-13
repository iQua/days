#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;

use assert_cmd::cargo::cargo_bin_cmd;
use serde_json::{Value, json};

fn script(path: &Path, commands: &str) {
    fs::write(path, format!("#!/bin/sh\nset -eu\n{commands}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn runner(dir: &Path) -> assert_cmd::Command {
    fs::write(
        dir.join("case.toml"),
        "log_path = 'logs'\nthreading = 'single'\n",
    )
    .unwrap();
    let mut cmd = cargo_bin_cmd!("leanguard-run");
    cmd.current_dir(dir).args([
        "--engine",
        "legacy",
        "--config",
        "case.toml",
        "--checker-dir",
        ".",
    ]);
    cmd
}

fn summary(cmd: &mut assert_cmd::Command, code: i32) -> Value {
    let result = cmd.assert().code(code);
    let run: Value = serde_json::from_slice(&result.get_output().stdout).unwrap();
    assert_eq!(run["accept"], code == 0, "{run}");
    run
}

const RECORD_CALL: &str = r#"
    printf '%s %s' "${0##*/}" "$#" >> calls
    for arg in "$@"; do printf ' [%s]' "$arg" >> calls; done
    printf '\n' >> calls
    echo ACCEPT
"#;

fn checker_names(run: &Value) -> Vec<&str> {
    run["checker_results"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| r["checker"].as_str().unwrap())
        .collect()
}

#[test]
fn leanguard_run_subprocess_uses_manifest_and_runs_checkers() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    for exe in [
        "legacy_aqm_check",
        "legacy_dcqcn_check",
        "legacy_aqm_dcqcn_check",
    ] {
        script(&dir.join(exe), RECORD_CALL);
    }
    script(
        &dir.join("emit"),
        r#"
        mkdir -p logs
        printf 'kind\nenqueue\n' > logs/aqm_events.csv
        printf 'kind\ncnp\n' > logs/dcqcn_events.csv
        printf 'kind\nschedule\n' > logs/wfq_events.csv
        echo '{"version":1,"traces":["aqm_events.csv","dcqcn_events.csv"]}' > logs/traces.json
        "#,
    );
    let run = summary(runner(dir).args(["--legacy-runner", "./emit"]), 0);
    assert_eq!(run["days"], "ok");
    assert_eq!(
        run["trace_discovery"],
        json!({"mode":"manifest","traces":["aqm_events.csv","dcqcn_events.csv"]})
    );
    assert_eq!(
        checker_names(&run),
        [
            "legacy_aqm_check",
            "legacy_dcqcn_check",
            "legacy_aqm_dcqcn_check"
        ]
    );
    assert_eq!(
        fs::read_to_string(dir.join("calls")).unwrap(),
        "legacy_aqm_check 1 [logs/aqm_events.csv]\n\
         legacy_dcqcn_check 1 [logs/dcqcn_events.csv]\n\
         legacy_aqm_dcqcn_check 2 [logs/aqm_events.csv] [logs/dcqcn_events.csv]\n"
    );
}

#[test]
fn leanguard_run_scan_fallback_discovers_executor_tcp_trace() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("logs")).unwrap();
    fs::write(dir.join("logs/tcp_events.csv"), "kind\nack\n").unwrap();
    // Unused legacy outputs may be empty and are not main certificates.
    fs::write(dir.join("logs/pfc_events.csv"), "").unwrap();
    script(&dir.join("days_tcp_check"), RECORD_CALL);
    let run = summary(runner(dir).args(["--mode", "check-only"]), 0);
    assert_eq!(
        run["trace_discovery"],
        json!({"mode":"scan_fallback","traces":["tcp_events.csv"]})
    );
    assert_eq!(checker_names(&run), ["days_tcp_check"]);
    assert_eq!(
        fs::read_to_string(dir.join("calls")).unwrap(),
        "days_tcp_check 1 [logs/tcp_events.csv]\n"
    );
}

#[test]
fn simulation_cannot_mix_fresh_rows_with_stale_traces_or_manifest() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let logs = dir.join("logs");
    fs::create_dir(&logs).unwrap();
    fs::write(
        logs.join("traces.json"),
        r#"{"version":1,"traces":["tcp_events.csv"]}"#,
    )
    .unwrap();
    fs::write(logs.join("tcp_events.csv"), "kind\nack\n").unwrap();
    fs::write(logs.join("sources.csv"), "keep-sources").unwrap();
    fs::write(logs.join("other.txt"), "keep").unwrap();
    script(&dir.join("legacy_aqm_check"), "echo ACCEPT");
    script(
        &dir.join("emit"),
        "touch ran\nprintf 'overwritten' > logs/sources.csv\nprintf 'kind\\nenqueue\\n' > logs/aqm_events.csv",
    );
    let refused = summary(runner(dir).args(["--legacy-runner", "./emit"]), 2);
    assert_eq!(refused["days"], "error");
    assert_eq!(refused["checker_results"], json!([]));
    assert!(
        refused["days_error"]
            .as_str()
            .unwrap()
            .contains("log_path must be empty")
    );
    assert!(!dir.join("ran").exists());
    assert_eq!(
        fs::read_to_string(logs.join("sources.csv")).unwrap(),
        "keep-sources"
    );
    assert_eq!(fs::read_to_string(logs.join("other.txt")).unwrap(), "keep");
    assert!(logs.join("traces.json").is_file());
    assert!(logs.join("tcp_events.csv").is_file());

    // Even a directory containing only simulator summary CSVs (no traces) is refused.
    fs::remove_file(logs.join("traces.json")).unwrap();
    fs::remove_file(logs.join("tcp_events.csv")).unwrap();
    fs::remove_file(logs.join("other.txt")).unwrap();
    let refused_summary_only = summary(runner(dir).args(["--legacy-runner", "./emit"]), 2);
    assert_eq!(refused_summary_only["days"], "error");
    assert!(!dir.join("ran").exists());
    assert_eq!(
        fs::read_to_string(logs.join("sources.csv")).unwrap(),
        "keep-sources"
    );

    // An empty existing directory succeeds and check-only replays the fresh traces.
    fs::remove_file(logs.join("sources.csv")).unwrap();
    let run = summary(runner(dir).args(["--legacy-runner", "./emit"]), 0);
    assert_eq!(
        run["trace_discovery"],
        json!({"mode":"scan_fallback","traces":["aqm_events.csv"]})
    );
    assert_eq!(run["checker_results"][0]["checker"], "legacy_aqm_check");
    let replay = summary(runner(dir).args(["--mode", "check-only"]), 0);
    assert_eq!(replay["trace_discovery"], run["trace_discovery"]);
}

fn check_during_replacement(emit: &str, coverage: bool) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("logs")).unwrap();
    fs::write(
        dir.join("logs/traces.json"),
        r#"{"version":1,"traces":["aqm_events.csv"]}"#,
    )
    .unwrap();
    fs::write(dir.join("logs/aqm_events.csv"), "kind\ninvalid\n").unwrap();
    script(&dir.join("emit"), emit);
    // Schedule the writer after discovery, before the checker opens the CSV.
    script(
        &dir.join("legacy_aqm_check"),
        r#"
        "$RUNNER" --engine legacy --config case.toml --legacy-runner ./emit > writer.json || test "$?" = 2
        if grep -qx invalid "$1"; then
            echo 'REJECT: invalid TailDrop decision'
            exit 1
        fi
        if [ "$#" = 3 ]; then
            echo '{"cover":["taildrop_enqueue"],"stats":{"rows":1,"processed_rows":1}}' > "$3"
        fi
        "#,
    );
    let mut reader = runner(dir);
    reader
        .env("RUNNER", env!("CARGO_BIN_EXE_leanguard-run"))
        .args(["--mode", "check-only"]);
    if coverage {
        reader.arg("--coverage");
    }
    let run = summary(&mut reader, 1);
    assert_eq!(
        run["checker_results"][0]["stdout"],
        "REJECT: invalid TailDrop decision\n"
    );
    let writer: Value =
        serde_json::from_slice(&fs::read(dir.join("writer.json")).unwrap()).unwrap();
    assert_eq!(writer["days"], "error");
    assert_eq!(writer["accept"], false);
}

#[test]
fn check_only_prevents_a_header_only_replacement() {
    check_during_replacement("echo kind > logs/aqm_events.csv", false);
}

#[test]
fn check_only_prevents_mixing_a_manifest_with_another_runs_rows() {
    check_during_replacement(
        r#"
        printf 'kind\nenqueue\n' > logs/aqm_events.csv
        echo '{"version":1,"traces":[]}' > logs/traces.json
        "#,
        true,
    );
}

#[test]
fn check_only_can_share_with_readers_but_refuses_an_active_writer() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("logs")).unwrap();
    fs::write(dir.join("logs/aqm_events.csv"), "kind\nenqueue\n").unwrap();
    script(&dir.join("legacy_aqm_check"), "echo ACCEPT");
    let lock = fs::File::open(dir.join("logs")).unwrap();
    lock.try_lock_shared().unwrap();
    summary(runner(dir).args(["--mode", "check-only"]), 0);
    lock.unlock().unwrap();
    lock.try_lock().unwrap();
    let run = summary(runner(dir).args(["--mode", "check-only"]), 2);
    assert_eq!(run["checker_results"], json!([]));
    assert!(run["days_error"].is_string());
}

#[test]
fn unusable_manifest_cannot_fall_back_to_an_unlisted_trace() {
    for manifest in [
        r#"{"version":1,"traces":[]}"#,
        r#"{"version":1,"traces":["unknown.csv"]}"#,
        r#"{"version":1,"traces":["tcp_events.csv"]}"#,
        r#"{"version":1,"traces":["aqm_events.csv","tcp_events.csv"]}"#,
        r#"{"version":2,"traces":["aqm_events.csv"]}"#,
        "bad json",
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        script(&dir.join("legacy_aqm_check"), "echo ACCEPT");
        script(&dir.join("days_tcp_check"), "echo ACCEPT");
        script(
            &dir.join("emit"),
            &format!(
                r#"
            mkdir -p logs
            printf 'kind\nenqueue\n' > logs/aqm_events.csv
            echo '{manifest}' > logs/traces.json
        "#
            ),
        );
        for args in [["--legacy-runner", "./emit"], ["--mode", "check-only"]] {
            let run = summary(runner(dir).args(args), 2);
            assert_eq!(run["checker_results"], json!([]));
            assert_eq!(run["trace_discovery"]["mode"], "manifest");
            assert!(run["days_error"].is_string());
        }
    }
}

#[test]
fn a_main_certificate_needs_a_data_row_even_when_the_checker_would_accept() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let logs = dir.join("logs");
    fs::create_dir(&logs).unwrap();
    script(&dir.join("legacy_aqm_check"), "echo ACCEPT");
    for manifest in [false, true] {
        if manifest {
            fs::write(
                logs.join("traces.json"),
                r#"{"version":1,"traces":["aqm_events.csv"]}"#,
            )
            .unwrap();
        }
        for csv in ["", "  \n", "\r\nkind\r\n \n"] {
            fs::write(logs.join("aqm_events.csv"), csv).unwrap();
            let run = summary(runner(dir).args(["--mode", "check-only"]), 2);
            assert_eq!(run["checker_results"], json!([]));
        }
    }
}

#[test]
fn coverage_requires_a_fresh_report_from_each_successful_checker() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("logs")).unwrap();
    fs::write(dir.join("logs/aqm_events.csv"), "kind\nenqueue\n").unwrap();
    let checker = dir.join("legacy_aqm_check");
    let args = ["--mode", "check-only", "--coverage-dir", "reports"];
    script(
        &checker,
        r#"echo '{"checker":"legacy_aqm_check","accept":true,"cover":["taildrop_enqueue"],"stats":{"rows":1,"processed_rows":1}}' > "$3""#,
    );
    let positive = summary(runner(dir).args(args), 0);
    assert_eq!(positive["coverage"]["union"], json!(["taildrop_enqueue"]));
    for command in [
        "echo ACCEPT",
        r#"echo 'broken json' > "$3""#,
        r#"echo '{"checker":"legacy_aqm_check","accept":true,"cover":["bad"],"stats":{"rows":1,"processed_rows":0}}' > "$3""#,
        r#"echo '{"checker":"days_tcp_check","accept":true,"cover":["bad"]}' > "$3""#,
        r#"echo '{"checker":"legacy_aqm_check","accept":false,"cover":["bad"]}' > "$3""#,
    ] {
        script(&checker, command);
        let run = summary(runner(dir).args(args), 1);
        assert_eq!(run["checker_results"][0]["status"], "error");
        assert!(run["coverage"].is_null());
    }
    assert_eq!(positive["checker_results"][0]["stats"]["processed_rows"], 1);
}
