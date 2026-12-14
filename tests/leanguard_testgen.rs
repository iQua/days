#![cfg(unix)]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

use assert_cmd::cargo::cargo_bin_cmd;
use serde_json::{Value, json};

fn script(path: &Path, commands: &str) {
    fs::write(path, format!("#!/bin/sh\nset -eu\n{commands}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn testgen(dir: &Path) -> assert_cmd::Command {
    let mut cmd = cargo_bin_cmd!("leanguard-testgen");
    cmd.current_dir(dir).args([
        "--engine",
        "legacy",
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
            &dir.join("legacy_aqm_check"),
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
        let case = only_case(dir, "accepted");
        let summary = read_json(&case.join("run_summary.json"));
        let global = read_json(&dir.join("corpus/metadata/global_coverage.json"));
        if operation == "signature" {
            assert_eq!(run(testgen(dir).arg("replay").arg(&case))["accept"], true);
            let metadata = read_json(&case_metadata(dir, &case));
            assert_eq!(metadata["coverage"]["mode"], "trace_signature");
            assert_eq!(metadata["campaign"]["use_trace_signature"], true);
            assert!(
                global["observed"][0]
                    .as_str()
                    .unwrap()
                    .starts_with("trace_kind_hash:aqm_events.csv:")
            );
        } else {
            assert_eq!(
                global["observed"],
                json!(["legacy_aqm_check::taildrop_enqueue"])
            );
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
        json!([{"checker":"legacy_aqm_check","status":"accept","coverage":[]}]),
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

#[test]
fn minimize_only_keeps_the_same_first_checker_rejection() {
    const CONFIG: &str = "duration = 1.0\nlog_path = \"case/logs\"\n";
    const REJECT: &str = "echo 'REJECT: line 2: invalid TailDrop decision' >&2; exit 1";
    for change in [
        "same",
        "check-only",
        "checker",
        "reason",
        "stage",
        "simulator",
        "stale",
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        let case = dir.join("case");
        fs::create_dir(&case).unwrap();
        fs::write(case.join("config.toml"), CONFIG).unwrap();
        let saved = json!({
            "accept": false,
            "days": if change == "check-only" { "skipped" } else { "ok" },
            "mode": if change == "check-only" { "check-only" } else { "simulate-and-check" },
            "checker_results": [{
                "checker": "legacy_aqm_check",
                "status": "reject",
                "stderr": "REJECT: line 2: invalid TailDrop decision"
            }]
        });
        fs::write(case.join("run_summary.json"), saved.to_string()).unwrap();
        let candidate = match change {
            "simulator" => "exit 1",
            "checker" => "mv \"$out/aqm_events.csv\" \"$out/tcp_events.csv\"",
            "reason" => "echo different >> \"$out/aqm_events.csv\"",
            "stage" => "echo error >> \"$out/aqm_events.csv\"",
            _ => ":",
        };
        script(
            &dir.join("emit"),
            &format!(
                r#"
            {EMIT}
            echo "$out" >> attempts
            if grep -q 'duration = 0.5' "$1"; then
                {candidate}
            fi
        "#
            ),
        );
        script(&dir.join("days_tcp_check"), REJECT);
        script(
            &dir.join("legacy_aqm_check"),
            if change == "stale" {
                "echo 'REJECT: stale failure was not reproduced' >&2; exit 1"
            } else {
                r#"
            if grep -q different "$1"; then
                echo 'REJECT: line 2: invalid RED decision' >&2
                exit 1
            fi
            echo 'REJECT: line 2: invalid TailDrop decision' >&2
            if grep -q error "$1"; then exit 2; fi
            exit 1
            "#
            },
        );
        let result = run(testgen(dir).args(["minimize", "case", "--max-iters", "1"]));
        let config = fs::read_to_string(case.join("config.toml")).unwrap();
        let attempts = fs::read_to_string(dir.join("attempts")).unwrap();
        let paths: Vec<_> = attempts.lines().collect();
        if matches!(change, "same" | "check-only") {
            assert_eq!(result["kept_changes"], 1);
            assert_eq!(
                fs::read_to_string(case.join("config.orig.toml")).unwrap(),
                CONFIG
            );
            let parsed: toml::Value = toml::from_str(&config).unwrap();
            assert_eq!(parsed["duration"].as_float(), Some(0.5));
            assert_eq!(parsed["log_path"].as_str(), Some("case/logs"));
        } else {
            assert_eq!(result["kept_changes"], 0, "{change}: {result}");
            assert_eq!(config, CONFIG);
            assert!(!case.join("config.orig.toml").exists());
        }
        if change == "stale" {
            assert_eq!(paths.len(), 1);
        } else {
            assert_eq!(paths.len(), 2, "{change}");
            assert_ne!(paths[0], paths[1]);
        }
    }
}

#[test]
fn failed_replay_replaces_both_previous_acceptance_records() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir(dir.join("case")).unwrap();
    fs::write(dir.join("case/config.toml"), "threading = 'single'\n").unwrap();
    script(&dir.join("emit"), EMIT);
    script(
        &dir.join("legacy_aqm_check"),
        r#"echo '["taildrop_enqueue"]' > "$3""#,
    );
    let replay = ["replay", "case"];
    assert_eq!(run(testgen(dir).args(replay))["accept"], true);
    let summary = dir.join("case/run_summary.json");
    let metadata = dir.join("corpus/metadata/case.json");
    assert_eq!(read_json(&summary)["accept"], true);
    assert_eq!(read_json(&metadata)["result"]["accept"], true);

    script(&dir.join("emit"), "exit 0");
    let failure = testgen(dir).args(replay).assert().failure();
    let error = String::from_utf8_lossy(&failure.get_output().stderr);
    assert!(error.starts_with("No checkable trace"), "{error}");
    let failed = read_json(&summary);
    assert_eq!(failed["accept"], false);
    assert!(
        failed["days_error"]
            .as_str()
            .unwrap()
            .contains("No checkable trace")
    );
    assert_eq!(read_json(&metadata)["result"]["accept"], false);
}

#[test]
fn a_campaign_does_not_credit_an_unrelated_checker() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::create_dir_all(dir.join("corpus/seeds")).unwrap();
    fs::copy(
        "configs/ci/leanguard_dcqcn.toml",
        dir.join("corpus/seeds/dcqcn.toml"),
    )
    .unwrap();
    script(&dir.join("emit"), EMIT);
    script(
        &dir.join("legacy_aqm_check"),
        r#"if test "$#" -ge 3; then echo '["taildrop_enqueue"]' > "$3"; fi"#,
    );
    for signature in [false, true] {
        let mut cmd = testgen(dir);
        cmd.args([
            "campaign",
            "--protocol",
            "dcqcn",
            "--budget",
            "1",
            "--rng-seed",
            "42",
        ]);
        if signature {
            cmd.arg("--use-trace-signature");
        }
        let result = run(&mut cmd);
        assert_eq!(result["accepted"], 0);
        assert_eq!(result["rejected"], 1);
        assert!(!dir.join("corpus/metadata/global_coverage.json").exists());
    }
}

#[test]
fn minimize_reruns_a_recorded_success_before_refusing_to_replace_it() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("config.toml"), "duration = 1.0\n").unwrap();
    fs::write(
        dir.join("run_summary.json"),
        r#"{"accept":true,"days":"ok"}"#,
    )
    .unwrap();
    script(&dir.join("emit"), EMIT);
    script(
        &dir.join("legacy_aqm_check"),
        "echo checked >> calls; echo REJECT >&2; exit 1",
    );
    let result = run(testgen(dir).args(["minimize", "."]));
    assert_eq!(fs::read_to_string(dir.join("calls")).unwrap(), "checked\n");
    assert_eq!(result["kept_changes"], 0);
    assert_eq!(
        fs::read_to_string(dir.join("config.toml")).unwrap(),
        "duration = 1.0\n"
    );
}

#[test]
fn an_empty_candidate_does_not_discard_an_earlier_matching_shrink() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(
        dir.join("config.toml"),
        "duration = 1.0\n[[flow_set]]\nflow_count = 4\n",
    )
    .unwrap();
    script(
        &dir.join("emit"),
        &format!("if grep -q 'flow_count = 2' \"$1\"; then exit 0; fi\n{EMIT}"),
    );
    script(
        &dir.join("legacy_aqm_check"),
        "echo 'REJECT: line 2: invalid TailDrop decision' >&2; exit 1",
    );
    let result = run(testgen(dir).args(["minimize", ".", "--max-iters", "2"]));
    assert_eq!(result["kept_changes"], 1);
    let config: toml::Value =
        toml::from_str(&fs::read_to_string(dir.join("config.toml")).unwrap()).unwrap();
    assert_eq!(config["duration"].as_float(), Some(0.5));
    assert_eq!(config["flow_set"][0]["flow_count"].as_integer(), Some(4));
}

fn only_case(dir: &Path, bucket: &str) -> PathBuf {
    let mut cases = fs::read_dir(dir.join("corpus").join(bucket)).unwrap();
    let case = cases.next().unwrap().unwrap().path();
    assert!(cases.next().is_none());
    case
}

fn case_metadata(dir: &Path, case: &Path) -> PathBuf {
    dir.join("corpus/metadata")
        .join(case.file_name().unwrap())
        .with_extension("json")
}

fn accepted_fuzz_case(dir: &Path) -> PathBuf {
    fs::create_dir_all(dir.join("corpus/seeds")).unwrap();
    fs::copy(
        "configs/ci/leanguard_aqm.toml",
        dir.join("corpus/seeds/aqm.toml"),
    )
    .unwrap();
    script(&dir.join("emit"), EMIT);
    script(
        &dir.join("legacy_aqm_check"),
        r#"echo '["taildrop_enqueue"]' > "$3""#,
    );
    let result = run(testgen(dir).args(["fuzz", "--budget", "1", "--rng-seed", "42"]));
    assert_eq!(result["accepted"], 1, "{result}");
    only_case(dir, "accepted")
}

#[test]
fn failed_replay_from_inside_a_case_invalidates_its_own_metadata() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let case = accepted_fuzz_case(dir);
    let metadata = case_metadata(dir, &case);
    assert_eq!(read_json(&metadata)["result"]["accept"], true);

    fs::write(case.join("config.toml"), "[bad\n").unwrap();
    cargo_bin_cmd!("leanguard-testgen")
        .current_dir(&case)
        .arg("--corpus-root")
        .arg(dir.join("corpus"))
        .args(["replay", "."])
        .assert()
        .failure();
    assert_eq!(read_json(&case.join("run_summary.json"))["accept"], false);
    assert_eq!(read_json(&metadata)["result"]["accept"], false);
    assert!(!dir.join("corpus/metadata/unknown.json").exists());
}

#[test]
fn failed_replay_cannot_replace_corpus_indexes() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    accepted_fuzz_case(dir);
    let metadata = dir.join("corpus/metadata");
    for id in ["global_coverage", "seeds_index"] {
        fs::create_dir(dir.join(id)).unwrap();
        let index = metadata.join(format!("{id}.json"));
        let before = fs::read(&index).ok();
        testgen(dir).args(["replay", id]).assert().failure();
        assert_eq!(fs::read(&index).ok(), before, "{id}");
        assert!(!dir.join(id).join("run_summary.json").exists());
    }
    let result = run(testgen(dir).args(["fuzz", "--budget", "1", "--rng-seed", "42"]));
    assert_eq!(result["accepted"], 1);
}

#[test]
fn replay_refuses_metadata_owned_by_a_different_case_with_the_same_name() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let case = accepted_fuzz_case(dir);
    let id = case.file_name().unwrap();
    let metadata = case_metadata(dir, &case);
    let before = fs::read(&metadata).unwrap();
    let other = dir.join(id);
    fs::create_dir(&other).unwrap();
    fs::copy(case.join("config.toml"), other.join("config.toml")).unwrap();
    testgen(dir).arg("replay").arg(&other).assert().failure();
    assert_eq!(fs::read(metadata).unwrap(), before);
    assert!(!other.join("run_summary.json").exists());
}

#[test]
fn campaign_replay_still_requires_the_target_checker() {
    for (protocol, seed) in [
        ("cubic", "configs/leanguard/tcp_reno.toml"),
        ("dcqcn", "configs/ci/leanguard_dcqcn.toml"),
    ] {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();
        fs::create_dir_all(dir.join("corpus/seeds")).unwrap();
        fs::copy(seed, dir.join("corpus/seeds/seed.toml")).unwrap();
        script(&dir.join("emit"), EMIT);
        script(
            &dir.join("legacy_aqm_check"),
            r#"echo '["taildrop_enqueue"]' > "$3""#,
        );
        let result = run(testgen(dir).args([
            "campaign",
            "--protocol",
            protocol,
            "--budget",
            "1",
            "--rng-seed",
            "42",
        ]));
        assert_eq!(result["rejected"], 1, "{result}");
        let case = only_case(dir, "rejected");
        let metadata = case_metadata(dir, &case);
        let before = read_json(&metadata);
        let error = format!("Missing campaign checker: legacy_{protocol}_check");
        let report = case.join("run_summary.json");
        assert_eq!(read_json(&report)["days_error"], error);
        testgen(dir).arg("replay").arg(&case).assert().failure();
        assert_eq!(read_json(&report)["days_error"], error);
        assert_eq!(read_json(&metadata)["result"]["accept"], false);
        assert_eq!(read_json(&metadata)["campaign"], before["campaign"]);

        script(
            &dir.join("emit"),
            &format!(
                r#"{EMIT}
            cp "$out/aqm_events.csv" "$out/{protocol}_events.csv""#
            ),
        );
        script(
            &dir.join(format!("legacy_{protocol}_check")),
            r#"echo '["target_point"]' > "$3""#,
        );
        script(
            &dir.join("legacy_aqm_dcqcn_check"),
            r#"echo '["join_point"]' > "$4""#,
        );
        assert_eq!(run(testgen(dir).arg("replay").arg(&case))["accept"], true);
        let after = read_json(&metadata);
        assert_eq!(after["result"]["accept"], true);
        for field in ["campaign", "parent", "mutations"] {
            assert_eq!(after[field], before[field]);
        }
    }
}

#[test]
fn replay_refuses_to_update_another_corpus_case() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let case = accepted_fuzz_case(dir);
    let summary = case.join("run_summary.json");
    let original = fs::read(&summary).unwrap();
    fs::write(case.join("config.toml"), "[bad\n").unwrap();
    cargo_bin_cmd!("leanguard-testgen")
        .current_dir(&case)
        .args(["replay", "."])
        .assert()
        .failure();
    assert_eq!(fs::read(summary).unwrap(), original);
}

#[test]
fn replay_from_inside_a_case_recognizes_older_relative_metadata() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let case = accepted_fuzz_case(dir);
    let metadata = case_metadata(dir, &case);
    let mut old = read_json(&metadata);
    old["paths"]["case_dir"] = json!(case.strip_prefix(dir).unwrap());
    fs::write(&metadata, old.to_string()).unwrap();
    let result = run(cargo_bin_cmd!("leanguard-testgen")
        .current_dir(&case)
        .args(["--engine", "legacy"])
        .arg("--corpus-root")
        .arg(dir.join("corpus"))
        .arg("--legacy-runner")
        .arg(dir.join("emit"))
        .arg("--checker-dir")
        .arg(dir)
        .args(["replay", "."]));
    assert_eq!(result["accept"], true);
    assert_eq!(read_json(&metadata)["parent"], old["parent"]);
}

#[test]
fn minimize_cannot_hide_a_changed_rejection_behind_a_fixed_stderr_banner() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let case = dir.join("case");
    fs::create_dir(&case).unwrap();
    fs::write(case.join("config.toml"), "duration = 1.0\n").unwrap();
    script(
        &dir.join("emit"),
        &format!(
            r#"{EMIT}
            if grep -q 'duration = 0.5' "$1"; then
                echo red >> "$out/aqm_events.csv"
            fi"#
        ),
    );
    script(
        &dir.join("legacy_aqm_check"),
        r#"echo "starting checker" >&2
        if grep -qx red "$1"; then
            echo 'REJECT: line 2: missing RED witness'
        else
            echo 'REJECT: line 2: invalid TailDrop decision'
        fi
        exit 1"#,
    );
    let replay = || {
        assert_eq!(run(testgen(dir).args(["replay", "case"]))["accept"], false);
        read_json(&case.join("run_summary.json"))["checker_results"][0].clone()
    };
    let original = replay();
    assert_eq!(original["stderr"], "starting checker\n");
    assert_eq!(
        original["stdout"],
        "REJECT: line 2: invalid TailDrop decision\n"
    );
    let result = run(testgen(dir).args(["minimize", "case", "--max-iters", "1"]));
    assert_eq!(result["iterations"], 1);
    assert_eq!(result["kept_changes"], 0, "{result}");
    assert_eq!(replay()["stdout"], original["stdout"]);
}
