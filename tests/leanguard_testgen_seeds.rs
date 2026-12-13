//! Integration tests for the curated Days testgen seed suite under
//! `configs/leanguard/testgen/` and the offline greedy set-cover script
//! `utils/setcover_corpus.py`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use assert_cmd::cargo::cargo_bin_cmd;
use days::scenario::compile_config;
use days_executor::{ObservationMode, run_scalar_with_observations};
use serde_json::Value;

fn repo_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(rel)
}

fn checker_dir() -> PathBuf {
    repo_path("lean/.lake/build/bin")
}

fn collect_seeds() -> Vec<PathBuf> {
    let dir = repo_path("configs/leanguard/testgen");
    let mut seeds: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", dir.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("toml"))
        .collect();
    seeds.sort();
    assert!(
        !seeds.is_empty(),
        "no seed TOMLs found in {}",
        dir.display()
    );
    seeds
}

#[test]
fn every_curated_days_testgen_seed_lowers_is_fast_and_accepts() {
    let seeds = collect_seeds();
    let checker_dir = checker_dir();
    let mut seen_checkers = BTreeSet::new();
    let mut saw_tcp_reno = false;
    let mut saw_tcp_cubic = false;

    for seed in &seeds {
        let content = fs::read_to_string(seed)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", seed.display()));
        let parsed: toml::Value = toml::from_str(&content)
            .unwrap_or_else(|e| panic!("invalid TOML in {}: {e}", seed.display()));

        // Every seed must lower on Days and run well under 1 s on Scalar.
        let image = compile_config(seed)
            .unwrap_or_else(|e| panic!("{} failed to lower on Days: {e}", seed.display()));
        let scalar_start = Instant::now();
        run_scalar_with_observations(&image, None, ObservationMode::Full)
            .unwrap_or_else(|e| panic!("{} failed on Scalar: {e}", seed.display()));
        let scalar_elapsed = scalar_start.elapsed();
        assert!(
            scalar_elapsed < Duration::from_secs(1),
            "{} took {:?} on Scalar (expected well under 1 s)",
            seed.display(),
            scalar_elapsed
        );

        let tmp = tempfile::tempdir().unwrap();
        let log_path = tmp.path().join("logs");
        let mut cmd = cargo_bin_cmd!("leanguard-run");
        cmd.args([
            "--engine",
            "days",
            "--config",
            seed.to_str().unwrap(),
            "--log-path",
            log_path.to_str().unwrap(),
            "--checker-dir",
            checker_dir.to_str().unwrap(),
        ]);
        let assert = cmd.assert().code(0);
        let stdout = String::from_utf8_lossy(&assert.get_output().stdout);
        let summary: Value = serde_json::from_str(&stdout)
            .unwrap_or_else(|e| panic!("invalid JSON for {} ({e}):\n{stdout}", seed.display()));

        assert_eq!(summary["accept"], true, "{}: {summary}", seed.display());
        assert_eq!(summary["days"], "ok", "{}: {summary}", seed.display());
        assert_eq!(
            summary["trace_discovery"]["mode"],
            "manifest",
            "{}: {summary}",
            seed.display()
        );

        let results = summary["checker_results"]
            .as_array()
            .unwrap_or_else(|| panic!("missing checker_results for {}", seed.display()));
        assert!(
            !results.is_empty(),
            "no checkers ran for {}",
            seed.display()
        );

        let mut seed_checkers = BTreeSet::new();
        for result in results {
            assert_eq!(result["status"], "accept", "{}: {result}", seed.display());
            let name = result["checker"].as_str().unwrap();
            seed_checkers.insert(name.to_owned());
            seen_checkers.insert(name.to_owned());
        }

        // Guard against inert all-zero `[link] mode = "Pfc"` tables on non-PFC seeds.
        let declares_pfc = parsed
            .get("link")
            .and_then(|v| v.get("mode"))
            .and_then(|v| v.as_str())
            .is_some_and(|m| m.eq_ignore_ascii_case("pfc"));
        if declares_pfc {
            assert!(
                seed_checkers.contains("days_mechanisms_check:pfc"),
                "{} declares link.mode = \"Pfc\" but emitted no pfc_events.csv",
                seed.display()
            );
        }

        if seed_checkers.contains("days_tcp_check") {
            let tcp_csv = fs::read_to_string(log_path.join("tcp_events.csv")).unwrap();
            let mut lines = tcp_csv.lines();
            let alg_col = lines
                .next()
                .unwrap()
                .split(',')
                .position(|h| h == "algorithm")
                .expect("tcp_events.csv missing algorithm column");
            for row in lines {
                match row.split(',').nth(alg_col) {
                    Some("Reno") => saw_tcp_reno = true,
                    Some("CUBIC") => saw_tcp_cubic = true,
                    _ => {}
                }
            }
        }
    }

    for required in [
        "days_dcqcn_check:trace",
        "days_aqm_check",
        "days_mechanisms_check:pfc",
        "days_mechanisms_check:drr",
        "days_mechanisms_check:wfq",
        "days_mechanisms_check:wrr",
        "days_tcp_check",
        "days_sp_check",
    ] {
        assert!(
            seen_checkers.contains(required),
            "curated seed suite did not exercise required checker `{required}` (seen: {seen_checkers:?})"
        );
    }
    assert!(saw_tcp_reno, "curated seed suite did not exercise TCP Reno");
    assert!(
        saw_tcp_cubic,
        "curated seed suite did not exercise TCP CUBIC"
    );
}

#[test]
fn setcover_corpus_unit_and_cli_tests_pass() {
    let test_script = repo_path("utils/test_setcover_corpus.py");
    let output = Command::new("python3")
        .args(["-B", "-m", "unittest", "-v"])
        .arg(&test_script)
        .output()
        .expect("python3 must be available to test utils/setcover_corpus.py");

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "setcover_corpus tests failed ({}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        output.status
    );
    assert!(
        stderr.contains("OK"),
        "expected unittest OK summary in stderr:\n{stderr}"
    );
}
