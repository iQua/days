//! End-to-end integration tests for `leanguard-testgen` driving Days (`--engine days`).
//!
//! Runs a budget-20 campaign per Days protocol (`dcqcn`, `aqm`, `pfc`, `drr`, `wfq`,
//! `wrr`, `tcp`, `cubic`, `sp`) against the real Days Scalar executor and Lean checkers,
//! verifying zero lowering failures, accepted cases, and coverpoints from `--coverage-out` JSON.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use assert_cmd::cargo::cargo_bin_cmd;
use days::scenario::compile_config;
use days::utils::testgen::{
    CampaignArgs, DAYS_PROTOCOL_REGISTRY, TargetProtocol, TestGenEngine, TestGenOptions, campaign,
    days_checker_supports_coverage, days_protocol_spec, fuzz, replay, seed_index,
};
use serde_json::Value;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn checker_dir() -> PathBuf {
    repo_root().join("lean/.lake/build/bin")
}

fn leanguard_run_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_leanguard-run"))
}

fn days_opts(corpus_root: PathBuf) -> TestGenOptions {
    TestGenOptions {
        engine: TestGenEngine::Days,
        corpus_root,
        checker_dir: checker_dir(),
        leanguard_run: Some(leanguard_run_bin()),
        legacy_runner: None,
        allow_nondeterministic: false,
    }
}

fn populate_days_seed_dir(dest: &Path) {
    fs::create_dir_all(dest).expect("create seeds dir");
    let root = repo_root();
    let seeds = [
        ("dcqcn_t26.toml", "configs/p14/dcqcn_t26.toml"),
        (
            "dcqcn_simple_zero_xoff.toml",
            "configs/p14/dcqcn_simple_zero_xoff.toml",
        ),
        ("aqm_roce_acks.toml", "configs/leanguard/aqm_roce_acks.toml"),
        (
            "taildrop_ecn_bytecap.toml",
            "configs/leanguard/taildrop_ecn_bytecap.toml",
        ),
        ("pfc_switch.toml", "configs/leanguard/pfc_switch.toml"),
        ("wfq_pfc.toml", "configs/leanguard/wfq_pfc.toml"),
        ("sched_drr.toml", "configs/leanguard/sched_drr.toml"),
        ("sched_wfq.toml", "configs/leanguard/sched_wfq.toml"),
        ("sched_wrr.toml", "configs/leanguard/sched_wrr.toml"),
        ("sched_sp.toml", "configs/leanguard/sched_sp.toml"),
        ("tcp_reno.toml", "configs/leanguard/tcp_reno.toml"),
        ("tcp_cubic.toml", "configs/leanguard/tcp_cubic.toml"),
    ];
    for (name, rel) in seeds {
        fs::copy(root.join(rel), dest.join(name))
            .unwrap_or_else(|e| panic!("failed to copy {rel}: {e}"));
    }
}

#[test]
fn days_protocol_registry_and_coverpoint_catalogs_are_complete() {
    let expected_counts: BTreeMap<&str, (TargetProtocol, &str, Option<&str>, usize)> =
        BTreeMap::from([
            (
                "dcqcn",
                (TargetProtocol::Dcqcn, "days_dcqcn_check", Some("trace"), 20),
            ),
            ("aqm", (TargetProtocol::Aqm, "days_aqm_check", None, 13)),
            (
                "pfc",
                (
                    TargetProtocol::Pfc,
                    "days_mechanisms_check",
                    Some("pfc"),
                    15,
                ),
            ),
            (
                "drr",
                (
                    TargetProtocol::Drr,
                    "days_mechanisms_check",
                    Some("drr"),
                    10,
                ),
            ),
            (
                "wfq",
                (
                    TargetProtocol::Wfq,
                    "days_mechanisms_check",
                    Some("wfq"),
                    13,
                ),
            ),
            (
                "wrr",
                (TargetProtocol::Wrr, "days_mechanisms_check", Some("wrr"), 7),
            ),
            ("tcp", (TargetProtocol::Tcp, "days_tcp_check", None, 16)),
            ("cubic", (TargetProtocol::Cubic, "days_tcp_check", None, 9)),
            ("sp", (TargetProtocol::Sp, "days_sp_check", None, 8)),
        ]);

    assert_eq!(DAYS_PROTOCOL_REGISTRY.len(), expected_counts.len());
    for (name, (proto, exe, sub, cp_count)) in expected_counts {
        assert_eq!(TargetProtocol::parse(name), Some(proto));
        let spec = days_protocol_spec(proto);
        assert_eq!(spec.name, name);
        assert_eq!(spec.checker_exe, exe);
        assert_eq!(spec.subcommand, sub);
        assert_eq!(spec.coverpoints.len(), cp_count, "{name}");
        let unique: BTreeSet<&str> = spec.coverpoints.iter().copied().collect();
        assert_eq!(unique.len(), cp_count, "duplicate coverpoints in {name}");
        let sorted: Vec<&str> = unique.into_iter().collect();
        assert_eq!(
            spec.coverpoints,
            sorted.as_slice(),
            "catalog not sorted for {name}"
        );
        for &checker_id in spec.checker_ids {
            assert!(
                days_checker_supports_coverage(checker_id),
                "{checker_id} should support coverage"
            );
        }
    }
    assert!(!days_checker_supports_coverage(
        "days_mechanisms_check:fifo"
    ));
    assert!(!days_checker_supports_coverage(
        "days_mechanisms_check:taildrop"
    ));
    assert!(!days_checker_supports_coverage("days_roce_check:trace"));
}

#[test]
fn days_cli_defaults_to_days_engine_and_counts_lowering_failures() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let dir = tmp.path();
    let seeds = dir.join("seeds_src");
    fs::create_dir_all(&seeds).unwrap();
    fs::copy(
        repo_root().join("configs/leanguard/sched_drr.toml"),
        seeds.join("sched_drr.toml"),
    )
    .unwrap();

    // Default CLI invocation omits `--engine`, exercising `--engine days` by default.
    let index_out = cargo_bin_cmd!("leanguard-testgen")
        .arg("--corpus-root")
        .arg(dir.join("corpus"))
        .arg("--checker-dir")
        .arg(checker_dir())
        .arg("--leanguard-run")
        .arg(leanguard_run_bin())
        .arg("seed-index")
        .arg(&seeds)
        .assert()
        .success()
        .get_output()
        .stdout
        .clone();
    let index_json: Value = serde_json::from_slice(&index_out).unwrap();
    assert_eq!(index_json["seeds_added"], 1);

    let fuzz_out = cargo_bin_cmd!("leanguard-testgen")
        .arg("--corpus-root")
        .arg(dir.join("corpus"))
        .arg("--checker-dir")
        .arg(checker_dir())
        .arg("--leanguard-run")
        .arg(leanguard_run_bin())
        .args(["fuzz", "--budget", "3", "--rng-seed", "7"])
        .assert()
        .success()
        .get_output()
        .stdout
        .clone();
    let fuzz_json: Value = serde_json::from_slice(&fuzz_out).unwrap();
    assert_eq!(fuzz_json["engine"], "days", "{fuzz_json}");
    assert_eq!(fuzz_json["accepted"], 3, "{fuzz_json}");
    assert_eq!(fuzz_json["lowering_failures"], 0, "{fuzz_json}");
    assert!(
        fuzz_json["coverage_union"]
            .as_array()
            .is_some_and(|arr| !arr.is_empty()),
        "{fuzz_json}"
    );

    // Passing a legacy-only config (with unknown `mi_factor` / `ecn_threshold`) to Days
    // must be counted as a lowering failure in the summary.
    let bad_corpus = dir.join("bad_corpus");
    let bad_seeds = dir.join("bad_seeds");
    fs::create_dir_all(&bad_seeds).unwrap();
    fs::copy(
        repo_root().join("configs/ci/leanguard_dcqcn.toml"),
        bad_seeds.join("legacy_dcqcn.toml"),
    )
    .unwrap();
    let bad_opts = days_opts(bad_corpus);
    seed_index(&bad_opts, &bad_seeds).unwrap();
    let bad_fuzz = fuzz(&bad_opts, 2, Some(11)).unwrap();
    assert_eq!(bad_fuzz.accepted, 0);
    assert_eq!(bad_fuzz.rejected, 2);
    assert_eq!(bad_fuzz.lowering_failures, 2);
}

#[test]
fn days_campaigns_all_protocols_accept_and_report_coverpoints() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let seeds_src = tmp.path().join("seeds_src");
    populate_days_seed_dir(&seeds_src);

    let protocols = [
        TargetProtocol::Dcqcn,
        TargetProtocol::Aqm,
        TargetProtocol::Pfc,
        TargetProtocol::Drr,
        TargetProtocol::Wfq,
        TargetProtocol::Wrr,
        TargetProtocol::Tcp,
        TargetProtocol::Cubic,
        TargetProtocol::Sp,
    ];

    for (idx, protocol) in protocols.into_iter().enumerate() {
        let corpus_root = tmp.path().join(format!("corpus_{}", protocol.as_str()));
        let opts = days_opts(corpus_root.clone());
        seed_index(&opts, &seeds_src).expect("seed-index");

        let budget = 20;
        let summary = campaign(
            &opts,
            CampaignArgs {
                protocol: protocol.as_str().to_string(),
                budget,
                rng_seed: Some(100 + idx as u64),
                goal: None,
                max_calibration_iters: None,
                seed_filter: None,
                dry_run: false,
                use_trace_signature: false,
            },
        )
        .unwrap_or_else(|e| panic!("campaign {} failed: {e}", protocol.as_str()));

        let spec = protocol.days_spec();
        eprintln!(
            "DAYS CAMPAIGN {:<5}: accepted={}/{}, rejected={}, errors={}, lowering_failures={}, protocol_cp={}/{} ({:?}), union_cp={}",
            protocol.as_str(),
            summary.accepted,
            summary.budget,
            summary.rejected,
            summary.errors,
            summary.lowering_failures,
            summary.protocol_coverpoints_hit.len(),
            summary.protocol_coverpoints_total,
            summary.protocol_coverpoints_hit,
            summary.coverage_union.len(),
        );

        assert_eq!(summary.engine, TestGenEngine::Days);
        assert_eq!(summary.attempted, budget);
        assert_eq!(
            summary.lowering_failures,
            0,
            "mutator produced a config that failed Days lowering for {}",
            protocol.as_str()
        );
        assert_eq!(
            summary.accepted,
            budget,
            "expected all {budget} cases accepted for {}, got rejected={} errors={}",
            protocol.as_str(),
            summary.rejected,
            summary.errors
        );
        assert_eq!(summary.rejected, 0);
        assert_eq!(summary.errors, 0);
        assert_eq!(summary.protocol_coverpoints_total, spec.coverpoints.len());
        assert!(
            !summary.protocol_coverpoints_hit.is_empty(),
            "expected protocol coverpoints for {}",
            protocol.as_str()
        );
        assert!(
            !summary.coverage_union.is_empty(),
            "expected coverage_union for {}",
            protocol.as_str()
        );
        for cp in &summary.protocol_coverpoints_hit {
            assert!(
                spec.coverpoints.contains(&cp.as_str()),
                "unexpected coverpoint {cp} outside {} catalog",
                protocol.as_str()
            );
            assert!(
                summary.coverage_union.contains(cp),
                "protocol coverpoint {cp} missing from coverage_union for {}",
                protocol.as_str()
            );
        }

        // Verify persisted global_coverage.json and a case's on-disk config,
        // --coverage-out JSON report, and replayability.
        let global: Value = serde_json::from_slice(
            &fs::read(corpus_root.join("metadata/global_coverage.json")).unwrap(),
        )
        .unwrap();
        let global_set: BTreeSet<String> = global["observed"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_str().unwrap().to_string())
            .collect();
        let summary_set: BTreeSet<String> = summary.coverage_union.iter().cloned().collect();
        assert_eq!(global_set, summary_set);

        let accepted_dir = corpus_root.join("accepted");
        let first_case = fs::read_dir(&accepted_dir)
            .unwrap()
            .next()
            .unwrap()
            .unwrap()
            .path();
        compile_config(first_case.join("config.toml")).unwrap_or_else(|e| {
            panic!(
                "persisted mutated config failed compile_config for {}: {e}",
                protocol.as_str()
            )
        });
        let run_summary: Value =
            serde_json::from_slice(&fs::read(first_case.join("run_summary.json")).unwrap())
                .unwrap();
        let target_result = run_summary["checker_results"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| {
                r["checker"]
                    .as_str()
                    .is_some_and(|c| spec.checker_ids.contains(&c))
            })
            .unwrap_or_else(|| {
                panic!(
                    "target checker missing in run_summary.json for {}: {run_summary}",
                    protocol.as_str()
                )
            });
        let cov_path = PathBuf::from(target_result["coverage_path"].as_str().unwrap());
        assert!(
            cov_path.is_file(),
            "missing --coverage-out JSON at {}",
            cov_path.display()
        );
        let cov_json: Value = serde_json::from_slice(&fs::read(&cov_path).unwrap()).unwrap();
        assert_eq!(cov_json["accept"], true);
        assert_eq!(
            cov_json["cover"],
            target_result["coverage"],
            "coverage JSON mismatch for {}",
            protocol.as_str()
        );

        let replayed = replay(&opts, &first_case)
            .unwrap_or_else(|e| panic!("replay failed for {}: {e}", protocol.as_str()));
        assert!(replayed.accept);
    }
}
