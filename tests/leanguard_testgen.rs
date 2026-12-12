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

fn testgen(dir: &Path) -> assert_cmd::Command {
    let mut cmd = cargo_bin_cmd!("leanguard-testgen");
    cmd.current_dir(dir).args([
        "--corpus-root",
        "corpus",
        "--checker-dir",
        ".",
        "--legacy-runner",
        "./emit",
    ]);
    cmd
}

fn run(cmd: &mut assert_cmd::Command) -> Value {
    serde_json::from_slice(&cmd.assert().success().get_output().stdout).unwrap()
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

const EMIT: &str = r#"
    out=$(awk -F '"' '/^log_path *=/ {print $2}' "$1")
    test -n "$out"
    mkdir -p "$out"
    printf 'kind\nenqueue\n' > "$out/aqm_events.csv"
"#;

#[test]
fn fuzz_and_campaign_record_checker_points_unless_signatures_are_selected() {
    for operation in ["fuzz", "campaign", "signature", "missing"] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fs::create_dir(dir.join("corpus")).unwrap();
        fs::create_dir(dir.join("corpus/seeds")).unwrap();
        fs::copy(
            "configs/ci/leanguard_aqm.toml",
            dir.join("corpus/seeds/aqm.toml"),
        )
        .unwrap();
        script(&dir.join("emit"), EMIT);
        script(
            &dir.join("aqm_check"),
            if matches!(operation, "signature" | "missing") {
                "echo ACCEPT"
            } else {
                r#"test "$2" = --coverage-out
            echo '["taildrop_enqueue"]' > "$3""#
            },
        );
        let mut cmd = testgen(dir);
        if operation == "fuzz" {
            cmd.arg("fuzz");
        } else {
            cmd.args(["campaign", "--protocol", "aqm"]);
        }
        if operation == "signature" {
            cmd.arg("--use-trace-signature");
        }
        let result = run(cmd.args(["--budget", "1", "--rng-seed", "42"]));
        if operation == "missing" {
            assert_eq!(result["accepted"], 0, "{result}");
            assert_eq!(result["rejected"], 1);
            assert!(!dir.join("corpus/metadata/global_coverage.json").exists());
            continue;
        }
        assert_eq!(result["accepted"], 1, "{result}");
        let case = fs::read_dir(dir.join("corpus/accepted"))
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        let summary = read_json(&case.join("run_summary.json"));
        let global = read_json(&dir.join("corpus/metadata/global_coverage.json"));
        if operation == "signature" {
            assert!(
                global["observed"][0]
                    .as_str()
                    .unwrap()
                    .starts_with("trace_kind_hash:aqm_events.csv:")
            );
        } else {
            assert_eq!(global["observed"], json!(["taildrop_enqueue"]));
            let report = &summary["checker_results"][0];
            let path = report["coverage_path"].as_str().unwrap();
            assert!(dir.join(path).is_file(), "{summary}");
            assert_eq!(report["argv"][3], path);
        }
    }
}

#[test]
fn replay_refuses_an_acceptance_bit_without_checker_evidence() {
    for results in [
        json!([]),
        json!([{"checker":"aqm_check","status":"accept","coverage":[]}]),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fs::write(dir.join("config.toml"), "duration = 1.0\n").unwrap();
        script(
            &dir.join("fake"),
            &format!(
                "echo '{}'",
                json!({"accept":true,"days":"ok","checker_results":results,"trace_discovery":{"traces":["aqm_events.csv"]}})
            ),
        );
        testgen(dir)
            .args(["--leanguard-run", "./fake", "replay", "."])
            .assert()
            .failure();
    }
}
