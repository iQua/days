//! End-to-end integration tests for `leanguard-testgen` driving Days (`--engine days`).
//!
//! Runs a budget-20 campaign per Days protocol (`dcqcn`, `aqm`, `pfc`, `drr`, `wfq`,
//! `wrr`, `tcp`, `cubic`, `sp`) against the real Days Scalar executor and Lean checkers,
//! verifying zero lowering failures, accepted cases, and coverpoints from `--coverage-out` JSON.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use assert_cmd::cargo::cargo_bin_cmd;
use days::scenario::compile_config;
use days::utils::testgen::{
    CampaignArgs, DAYS_PROTOCOL_REGISTRY, TargetProtocol, TestGenEngine, TestGenOptions,
    analyze_aqm_trace, analyze_dcqcn_trace, campaign, days_checker_supports_coverage,
    days_protocol_spec, fuzz, replay, seed_index,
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
        (
            "dcqcn_single_flow.toml",
            "configs/dcqcn/dcqcn_single_flow.toml",
        ),
        (
            "dcqcn_simple_zero_xoff.toml",
            "configs/dcqcn/dcqcn_simple_zero_xoff.toml",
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
                spec.checker_ids
                    .iter()
                    .any(|cid| summary.coverage_union.contains(&format!("{cid}::{cp}"))),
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

#[test]
fn days_trace_analyzers_extract_dcqcn_and_aqm_features_from_fresh_runs() {
    let tmp = tempfile::tempdir().expect("tempdir");

    // 1. Fresh unreliable DCQCN trace (`tick` + `feedback` rows, 45 columns).
    let dcqcn_log = tmp.path().join("dcqcn_logs");
    let dcqcn_cfg = repo_root().join("configs/leanguard/testgen/dcqcn_single_flow.toml");
    cargo_bin_cmd!("leanguard-run")
        .args([
            "--engine",
            "days",
            "--mode",
            "simulate-and-check",
            "--coverage",
        ])
        .arg("--config")
        .arg(&dcqcn_cfg)
        .arg("--log-path")
        .arg(&dcqcn_log)
        .arg("--checker-dir")
        .arg(checker_dir())
        .assert()
        .success();

    let dcqcn_summary =
        analyze_dcqcn_trace(&dcqcn_log.join("dcqcn_events.csv")).expect("analyze dcqcn_events.csv");
    assert!(dcqcn_summary.total_rows > 0);
    assert!(dcqcn_summary.feedback_rows > 0);
    assert!(dcqcn_summary.tick_rows > 0);
    assert_eq!(dcqcn_summary.advance_rows, 0);
    assert!(dcqcn_summary.min_after_alpha_q63.is_some());
    assert!(dcqcn_summary.min_after_rate_bps.is_some());
    assert!(dcqcn_summary.stages_short_of_hyper >= 2);
    assert!(
        dcqcn_summary
            .min_target_to_max_gap_bps
            .is_some_and(|g| g > 0)
    );
    assert!(dcqcn_summary.min_inc_dec_gap_ns.is_some_and(|g| g > 0));

    // 2. Fresh RoCE + AQM step trace (`advance` + `feedback` DCQCN rows, 19-column AQM rows).
    let aqm_log = tmp.path().join("aqm_logs");
    let aqm_cfg = repo_root().join("configs/leanguard/testgen/aqm_ecn_step.toml");
    cargo_bin_cmd!("leanguard-run")
        .args([
            "--engine",
            "days",
            "--mode",
            "simulate-and-check",
            "--coverage",
        ])
        .arg("--config")
        .arg(&aqm_cfg)
        .arg("--log-path")
        .arg(&aqm_log)
        .arg("--checker-dir")
        .arg(checker_dir())
        .assert()
        .success();

    let roce_dcqcn = analyze_dcqcn_trace(&aqm_log.join("dcqcn_events.csv"))
        .expect("analyze RoCE dcqcn_events.csv");
    assert!(roce_dcqcn.feedback_rows > 0);
    assert!(roce_dcqcn.advance_rows > 0);

    let aqm_summary =
        analyze_aqm_trace(&aqm_log.join("aqm_events.csv")).expect("analyze aqm_events.csv");
    assert!(aqm_summary.total_rows > 0);
    assert!(aqm_summary.data_rows > 0);
    assert!(aqm_summary.non_data_rows > 0);
    assert!(aqm_summary.is_step_mode);
    assert!(aqm_summary.max_admitted_depth_bytes.is_some());
    assert!(!aqm_summary.observed_depths.is_empty());
    assert!(
        aqm_summary
            .min_distance_to_capacity_bytes
            .is_some_and(|d| d > 0)
    );
    assert!(aqm_summary.bytes_short_of_cap_drop.is_some_and(|d| d > 0));
    assert_eq!(aqm_summary.inside_ramp_mark_rows, 0);
}

fn count_goal_hits(
    corpus_root: &Path,
    protocol: TargetProtocol,
    goal: &str,
) -> (usize, Option<usize>, usize) {
    let checker_ids = protocol.days_spec().checker_ids;
    let mut accepted_cases: Vec<PathBuf> = fs::read_dir(corpus_root.join("accepted"))
        .expect("read accepted dir")
        .map(|e| e.expect("entry").path())
        .collect();
    accepted_cases.sort();

    let mut hits = 0;
    let mut first_hit = None;
    let mut calibration_steps = 0;

    for (idx, case_dir) in accepted_cases.iter().enumerate() {
        let summary: Value =
            serde_json::from_slice(&fs::read(case_dir.join("run_summary.json")).unwrap()).unwrap();
        let hit = summary["checker_results"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|r| {
                r["checker"]
                    .as_str()
                    .is_some_and(|c| checker_ids.contains(&c))
            })
            .flat_map(|r| r["coverage"].as_array().into_iter().flatten())
            .filter_map(Value::as_str)
            .any(|cp| cp.eq_ignore_ascii_case(goal));
        if hit {
            hits += 1;
            first_hit.get_or_insert(idx + 1);
        }
        let mutations: Value =
            serde_json::from_slice(&fs::read(case_dir.join("mutations.json")).unwrap()).unwrap();
        calibration_steps += mutations
            .as_array()
            .into_iter()
            .flatten()
            .filter(|m| m["kind"] == "calibration_step")
            .count();
    }

    (hits, first_hit, calibration_steps)
}

#[test]
fn days_goal_directed_calibration_reaches_rare_targets_faster_than_random() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let budget = 8;
    let max_cal_iters = 5;

    // Five rare Days coverpoints justified by 100-case random campaigns from one basic seed:
    // - DCQCN (`dcqcn_single_flow.toml`): `target_clamped_max` (0/100), `hyper_increase` (0/100),
    //   `coincident_increase_decrease` (6/100 on seed 42, 2/100 on seed 100 with first hit at 63).
    // - AQM (`aqm_ecn_step.toml`): `at_capacity_admit` (1/100), `inside_ramp_mark` (14/100).
    let targets = [
        (
            TargetProtocol::Dcqcn,
            "configs/leanguard/testgen/dcqcn_single_flow.toml",
            "target_clamped_max",
            42_u64,
        ),
        (
            TargetProtocol::Dcqcn,
            "configs/leanguard/testgen/dcqcn_single_flow.toml",
            "hyper_increase",
            42_u64,
        ),
        (
            TargetProtocol::Dcqcn,
            "configs/leanguard/testgen/dcqcn_single_flow.toml",
            "coincident_increase_decrease",
            100_u64,
        ),
        (
            TargetProtocol::Aqm,
            "configs/leanguard/testgen/aqm_ecn_step.toml",
            "at_capacity_admit",
            42_u64,
        ),
        (
            TargetProtocol::Aqm,
            "configs/leanguard/testgen/aqm_ecn_step.toml",
            "inside_ramp_mark",
            42_u64,
        ),
    ];

    for (protocol, seed_rel, goal, rng_seed) in targets {
        let seed_dir = tmp.path().join(format!("seed_{goal}"));
        fs::create_dir_all(&seed_dir).unwrap();
        let seed_name = Path::new(seed_rel).file_name().unwrap();
        fs::copy(repo_root().join(seed_rel), seed_dir.join(seed_name)).unwrap();

        // Random baseline (`max_calibration_iters = 0`) with the same seed and budget.
        let rand_corpus = tmp.path().join(format!("rand_{goal}"));
        let rand_opts = days_opts(rand_corpus.clone());
        seed_index(&rand_opts, &seed_dir).expect("seed-index random");
        let rand_summary = campaign(
            &rand_opts,
            CampaignArgs {
                protocol: protocol.as_str().to_string(),
                budget,
                rng_seed: Some(rng_seed),
                goal: Some(goal.to_string()),
                max_calibration_iters: Some(0),
                seed_filter: None,
                dry_run: false,
                use_trace_signature: false,
            },
        )
        .unwrap_or_else(|e| panic!("random campaign for {goal} failed: {e}"));
        assert_eq!(rand_summary.lowering_failures, 0);
        assert_eq!(rand_summary.accepted, budget);
        let (rand_hits, rand_first, rand_steps) = count_goal_hits(&rand_corpus, protocol, goal);
        assert_eq!(
            rand_steps, 0,
            "random run must apply zero calibration steps"
        );

        // Calibrated campaign (`max_calibration_iters = 5`) from the exact same seed.
        let cal_corpus = tmp.path().join(format!("cal_{goal}"));
        let cal_opts = days_opts(cal_corpus.clone());
        seed_index(&cal_opts, &seed_dir).expect("seed-index calibrated");
        let cal_summary = campaign(
            &cal_opts,
            CampaignArgs {
                protocol: protocol.as_str().to_string(),
                budget,
                rng_seed: Some(rng_seed),
                goal: Some(goal.to_string()),
                max_calibration_iters: Some(max_cal_iters),
                seed_filter: None,
                dry_run: false,
                use_trace_signature: false,
            },
        )
        .unwrap_or_else(|e| panic!("calibrated campaign for {goal} failed: {e}"));
        assert_eq!(cal_summary.engine, TestGenEngine::Days);
        assert_eq!(
            cal_summary.lowering_failures, 0,
            "lowering failure on {goal}"
        );
        assert_eq!(cal_summary.accepted, budget, "unaccepted case on {goal}");
        assert_eq!(cal_summary.rejected, 0);
        assert_eq!(cal_summary.errors, 0);
        assert!(
            cal_summary
                .protocol_coverpoints_hit
                .iter()
                .any(|cp| cp == goal),
            "calibrated campaign missed {goal}: {:?}",
            cal_summary.protocol_coverpoints_hit
        );

        let (cal_hits, cal_first, cal_steps) = count_goal_hits(&cal_corpus, protocol, goal);
        eprintln!(
            "CALIBRATION {:<5} {:<28} (seed={rng_seed}): random={rand_hits}/{budget} (1st={rand_first:?}) -> calibrated={cal_hits}/{budget} (1st={cal_first:?}, steps={cal_steps})",
            protocol.as_str(),
            goal,
        );
        assert_eq!(
            rand_hits, 0,
            "expected random baseline to miss {goal} in {budget} cases (got {rand_hits})"
        );
        assert!(
            cal_hits >= budget - 1,
            "expected calibration to hit {goal} on almost every case (got {cal_hits}/{budget})"
        );
        assert_eq!(
            cal_first,
            Some(1),
            "expected calibration to hit {goal} on the first case"
        );
        assert!(
            cal_steps > 0,
            "expected calibration to record CalibrationStep mutations for {goal}"
        );
    }

    // Verify CLI invocation calibrates on default `--engine days` without `--engine legacy`.
    let cli_seeds = tmp.path().join("cli_seeds");
    fs::create_dir_all(&cli_seeds).unwrap();
    fs::copy(
        repo_root().join("configs/leanguard/testgen/aqm_ecn_step.toml"),
        cli_seeds.join("aqm_ecn_step.toml"),
    )
    .unwrap();
    let cli_corpus = tmp.path().join("cli_corpus");
    cargo_bin_cmd!("leanguard-testgen")
        .arg("--corpus-root")
        .arg(&cli_corpus)
        .arg("--checker-dir")
        .arg(checker_dir())
        .arg("--leanguard-run")
        .arg(leanguard_run_bin())
        .arg("seed-index")
        .arg(&cli_seeds)
        .assert()
        .success();
    let out = cargo_bin_cmd!("leanguard-testgen")
        .arg("--corpus-root")
        .arg(&cli_corpus)
        .arg("--checker-dir")
        .arg(checker_dir())
        .arg("--leanguard-run")
        .arg(leanguard_run_bin())
        .args([
            "campaign",
            "--protocol",
            "aqm",
            "--budget",
            "2",
            "--rng-seed",
            "42",
            "--goal",
            "at_capacity_admit",
            "--max-calibration-iters",
            "3",
        ])
        .assert()
        .success()
        .get_output()
        .stdout
        .clone();
    let cli_json: Value = serde_json::from_slice(&out).unwrap();
    assert_eq!(cli_json["engine"], "days");
    assert_eq!(cli_json["accepted"], 2);
    assert_eq!(cli_json["lowering_failures"], 0);
    assert!(
        cli_json["protocol_coverpoints_hit"]
            .as_array()
            .is_some_and(|arr| arr.iter().any(|v| v == "at_capacity_admit")),
        "CLI Days calibration missed at_capacity_admit: {cli_json}"
    );
}

#[test]
fn days_cross_checker_coverage_identity_and_setcover_replay() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let seeds_dir = tmp.path().join("seeds");
    fs::create_dir_all(&seeds_dir).unwrap();
    for rel in [
        "configs/leanguard/testgen/sched_drr.toml",
        "configs/leanguard/testgen/sched_wrr.toml",
    ] {
        let name = Path::new(rel).file_name().unwrap();
        fs::copy(repo_root().join(rel), seeds_dir.join(name)).unwrap();
    }

    let full_corpus = tmp.path().join("full");
    let full_opts = days_opts(full_corpus.clone());
    seed_index(&full_opts, &seeds_dir).expect("seed-index");
    let fuzz_summary = fuzz(&full_opts, 4, Some(10)).expect("fuzz");
    assert_eq!(fuzz_summary.accepted, 4);
    assert_eq!(fuzz_summary.lowering_failures, 0);
    assert_eq!(
        fuzz_summary.coverage_union.len(),
        16,
        "expected 16 distinct (checker, coverpoint) pairs: {:?}",
        fuzz_summary.coverage_union
    );
    assert!(
        fuzz_summary
            .coverage_union
            .iter()
            .any(|cp| cp == "days_mechanisms_check:drr::multi_class_eligible")
    );
    assert!(
        fuzz_summary
            .coverage_union
            .iter()
            .any(|cp| cp == "days_mechanisms_check:wrr::multi_class_eligible")
    );

    let small_corpus = tmp.path().join("small");
    let setcover = Command::new("python3")
        .arg(repo_root().join("utils/setcover_corpus.py"))
        .arg(&full_corpus)
        .args(["--output-corpus"])
        .arg(&small_corpus)
        .args(["--format", "json"])
        .output()
        .expect("run setcover_corpus.py");
    assert!(
        setcover.status.success(),
        "setcover_corpus.py failed: {}",
        String::from_utf8_lossy(&setcover.stderr)
    );
    let sc_json: Value = serde_json::from_slice(&setcover.stdout).unwrap();
    assert_eq!(sc_json["coverpoints_union"], 16, "{sc_json}");

    // Count distinct (checker, coverpoint) pairs from per_checker in both corpora.
    let count_pairs = |corpus: &Path| -> BTreeSet<(String, String)> {
        let mut pairs = BTreeSet::new();
        for entry in fs::read_dir(corpus.join("accepted")).unwrap() {
            let summary: Value = serde_json::from_slice(
                &fs::read(entry.unwrap().path().join("run_summary.json")).unwrap(),
            )
            .unwrap();
            if let Some(per_checker) = summary["coverage"]["per_checker"].as_object() {
                for (chk, pts) in per_checker {
                    for pt in pts.as_array().into_iter().flatten() {
                        pairs.insert((chk.clone(), pt.as_str().unwrap().to_owned()));
                    }
                }
            }
        }
        pairs
    };
    assert_eq!(count_pairs(&full_corpus).len(), 16);
    assert_eq!(count_pairs(&small_corpus), count_pairs(&full_corpus));

    // Replaying every reduced case against the reduced corpus must succeed,
    // while replaying it against the original corpus must still fail ownership.
    let small_opts = days_opts(small_corpus.clone());
    let mut selected_cases: Vec<PathBuf> = fs::read_dir(small_corpus.join("accepted"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    selected_cases.sort();
    assert!(!selected_cases.is_empty());
    for case_dir in &selected_cases {
        assert!(
            replay(&full_opts, case_dir).is_err(),
            "ownership check must still refuse replaying reduced case under full corpus"
        );
        let replayed = replay(&small_opts, case_dir)
            .unwrap_or_else(|e| panic!("replay of {} failed: {e}", case_dir.display()));
        assert!(replayed.accept);
    }
}

#[test]
fn days_pfc_fixed_headroom_by_rate_campaign_lowers_and_accepts() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let seed_dir = tmp.path().join("pfc_seed");
    fs::create_dir_all(&seed_dir).unwrap();
    let raw = fs::read_to_string(repo_root().join("configs/leanguard/testgen/pfc_switch.toml"))
        .expect("read pfc_switch.toml");
    let fixed = raw
        .lines()
        .map(|line| {
            if line.starts_with("buffer_capacity = ") {
                "headroom_by_rate = [{rate_bps = 8000000000, bytes = 4096}]"
            } else {
                line
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    fs::write(seed_dir.join("pfc_switch.toml"), fixed).unwrap();

    let corpus_root = tmp.path().join("pfc_corpus");
    let opts = days_opts(corpus_root.clone());
    seed_index(&opts, &seed_dir).expect("seed-index");
    let summary = campaign(
        &opts,
        CampaignArgs {
            protocol: "pfc".to_string(),
            budget: 4,
            rng_seed: Some(42),
            goal: None,
            max_calibration_iters: None,
            seed_filter: None,
            dry_run: false,
            use_trace_signature: false,
        },
    )
    .expect("pfc fixed-headroom campaign");

    assert_eq!(summary.attempted, 4);
    assert_eq!(summary.lowering_failures, 0, "{summary:?}");
    assert_eq!(summary.accepted, 4, "{summary:?}");
    assert_eq!(summary.rejected, 0, "{summary:?}");
    assert_eq!(summary.errors, 0, "{summary:?}");

    for entry in fs::read_dir(corpus_root.join("accepted")).unwrap() {
        let case_dir = entry.unwrap().path();
        let cfg_path = case_dir.join("config.toml");
        compile_config(&cfg_path).unwrap_or_else(|e| {
            panic!(
                "mutated fixed-headroom config {} failed lowering: {e}",
                cfg_path.display()
            )
        });
        let cfg: toml::Value = toml::from_str(&fs::read_to_string(&cfg_path).unwrap()).unwrap();
        let prop_ns = cfg
            .get("link")
            .and_then(|l| l.get("propagation_ns"))
            .and_then(toml::Value::as_integer)
            .unwrap_or(0);
        assert_eq!(
            prop_ns, 0,
            "propagation_ns must not be increased under fixed headroom_by_rate"
        );
    }
}
