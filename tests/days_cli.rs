//! End-to-end checks of the `days` binary: every host engine prints its records, the engines
//! agree on the complete-state fingerprint, and misuse is refused with an explicit error.

use assert_cmd::cargo::cargo_bin_cmd;

/// All four engines must agree on the complete state of these 16 TCP CUBIC flows.
const SMOKE: &str = "configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml";
const SMOKE_RESULT: &str = "result_bytes=102538 result_fnv1a64=b39c4c693ba3e330";

fn days(arguments: &[&str]) -> (bool, String, String) {
    let output = cargo_bin_cmd!("days")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(arguments)
        .output()
        .expect("days must launch");
    (
        output.status.success(),
        String::from_utf8(output.stdout).expect("stdout must be UTF-8"),
        String::from_utf8(output.stderr).expect("stderr must be UTF-8"),
    )
}

fn record<'a>(stdout: &'a str, name: &str) -> Vec<&'a str> {
    let prefix = format!("record={name} ");
    stdout
        .lines()
        .filter(|line| line.starts_with(&prefix))
        .collect()
}

#[test]
fn scalar_prints_its_counters_and_the_fingerprint() {
    let (ok, stdout, stderr) = days(&["configs/ci/executor_smoke.toml", "--engine", "serial"]);
    assert!(ok, "{stderr}");
    let scalar = record(&stdout, "days_serial");
    assert_eq!(scalar.len(), 1, "{stdout}");
    assert!(scalar[0].starts_with(
        "record=days_serial config=configs/ci/executor_smoke.toml stop_time_ns=10000000 \
         next_pending_ns=None pending_events=0 certified_lookahead_ns=Some(512000) events=160 \
         sourced_packets=16 sourced_bytes=8192 received_packets=16 received_bytes=8192 \
         dropped_packets=0 dropped_bytes=0 wall_ns="
    ));
    assert_eq!(record(&stdout, "days_result").len(), 1, "{stdout}");
    assert!(record(&stdout, "days_protocol").is_empty());
}

/// `--digest parallel` replaces the text fingerprint, `both` prints the two, and the engines agree.
#[test]
fn the_engines_agree_on_the_parallel_digest() {
    let digest = |arguments: &[&str]| {
        let (ok, stdout, stderr) = days(&[&[SMOKE][..], arguments].concat());
        assert!(ok, "{stderr}");
        let result = record(&stdout, "days_result")[0].to_owned();
        let at = result.find(" state_digest=").expect("the digest") + 14;
        (result[at..at + 16].to_owned(), result)
    };
    let (scalar, line) = digest(&["--engine", "serial", "--digest", "both"]);
    assert!(
        line.contains(&format!(" {SMOKE_RESULT} state_digest=")),
        "{line}"
    );
    let (cpu, line) = digest(&[
        "--engine",
        "multicore",
        "--workers",
        "2",
        "--digest",
        "parallel",
    ]);
    assert!(!line.contains("result_fnv1a64"), "{line}");
    assert_eq!(cpu, scalar);
}

#[test]
fn scalar_and_cpu_agree_on_the_complete_state_fingerprint() {
    let (ok, stdout, stderr) = days(&[SMOKE, "--engine", "serial"]);
    assert!(ok, "{stderr}");
    let scalar = record(&stdout, "days_result");
    assert_eq!(scalar.len(), 1);
    assert!(scalar[0].starts_with("record=days_result engine=serial "));
    assert!(scalar[0].contains(SMOKE_RESULT), "{}", scalar[0]);

    for workers in ["1", "2"] {
        let (ok, stdout, stderr) = days(&[
            SMOKE,
            "--engine",
            "multicore",
            "--workers",
            workers,
            "--pin-workers=never",
            "--repetitions",
            "2",
        ]);
        assert!(ok, "{stderr}");
        let cpu = record(&stdout, "days_multicore");
        assert_eq!(cpu.len(), 2, "one record per repetition:\n{stdout}");
        for (repetition, line) in cpu.iter().enumerate() {
            assert!(line.starts_with(&format!(
                "record=days_multicore config={SMOKE} repetition={repetition} mode=multicore \
                 workers={workers} pin_workers=no static_partition=route-load rounds=64 events=8464 "
            )));
        }
        let results = record(&stdout, "days_result");
        assert_eq!(results.len(), 2);
        for line in results {
            assert!(line.starts_with("record=days_result engine=multicore "));
            assert!(line.contains(SMOKE_RESULT), "{line}");
        }
    }
}

#[test]
fn cpu_defaults_to_one_worker_per_core_within_the_cpu_limit() {
    let (ok, stdout, stderr) = days(&[SMOKE, "--engine", "multicore"]);
    assert!(ok, "{stderr}");
    let cpu = record(&stdout, "days_multicore")[0];
    let expected = days_executor::cpu::physical_cores();
    assert!(expected <= std::thread::available_parallelism().unwrap().get());
    assert!(cpu.contains(&format!(" workers={expected} ")), "{cpu}");
    assert!(
        cpu.contains(" pin_workers=no ") || cpu.contains(" pin_workers=yes "),
        "{cpu}"
    );
    if !cfg!(target_os = "linux") {
        assert!(cpu.contains(" pin_workers=no "), "{cpu}");
    }
    assert!(record(&stdout, "days_result")[0].contains(SMOKE_RESULT));
    let (ok, stdout, stderr) = days(&[SMOKE, "--engine", "multicore", "--pin-workers=never"]);
    assert!(ok, "{stderr}");
    assert!(record(&stdout, "days_multicore")[0].contains(" pin_workers=no "));
}

#[test]
fn pin_workers_requires_the_cpu_engine_and_always_requires_linux() {
    for engine in ["serial", "cuda", "metal"] {
        let (ok, stdout, stderr) = days(&[SMOKE, "--engine", engine, "--pin-workers=never"]);
        assert!(!ok && stdout.is_empty());
        assert!(
            stderr.contains("--pin-workers is a multicore-engine option"),
            "{stderr}"
        );
    }
    if !cfg!(target_os = "linux") {
        let (ok, stdout, stderr) = days(&[
            SMOKE,
            "--engine",
            "multicore",
            "--workers",
            "2",
            "--pin-workers=always",
        ]);
        assert!(!ok && stdout.is_empty());
        assert!(
            stderr.contains("pinning CPU workers requires Linux"),
            "{stderr}"
        );
    }
}

#[test]
fn timings_on_one_cuda_device_explain_where_the_option_works() {
    let (ok, stdout, stderr) = days(&[SMOKE, "--engine=cuda", "--cuda-devices=0", "--timings"]);
    assert!(!ok && stdout.is_empty());
    assert!(
        stderr.contains(
            "--timings requires --engine multicore or --engine cuda with at least two devices in --cuda-devices"
        ),
        "{stderr}"
    );
}

#[test]
fn misuse_is_refused_with_an_explicit_error() {
    let (ok, _, stderr) = days(&[SMOKE, "--engine", "serial", "--workers", "2"]);
    assert!(!ok);
    assert!(stderr.contains("--workers"), "{stderr}");

    let (ok, _, stderr) = days(&[SMOKE, "--engine", "multicore", "--workers", "0"]);
    assert!(!ok);
    assert!(stderr.contains("--workers"), "{stderr}");

    let (ok, _, _) = days(&[SMOKE, "--engine", "device"]);
    assert!(!ok, "the retired `device` engine must not parse");
}

fn days_exit_code(arguments: &[&str]) -> Option<i32> {
    cargo_bin_cmd!("days")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(arguments)
        .output()
        .expect("days must launch")
        .status
        .code()
}

/// The exit-code contract: 2 for every argument or availability error (clap's own code for
/// argument errors), 1 for a failure while lowering or running, 0 for success.
#[test]
fn exit_codes_separate_argument_errors_from_run_failures() {
    let argument_errors: &[&[&str]] = &[
        &[SMOKE, "--engine", "bogus"],
        &[SMOKE],
        &[
            SMOKE,
            "--engine",
            "multicore",
            "--workers",
            "1",
            "--chunk",
            "8",
        ],
        &[
            SMOKE,
            "--engine",
            "multicore",
            "--workers",
            "2",
            "--dedicated",
            "1",
        ],
        &[
            SMOKE,
            "--engine",
            "multicore",
            "--workers",
            "2",
            "--straggler-threshold",
            "5",
        ],
        &[SMOKE, "--engine", "multicore", "--pin-workers=true"],
        &[SMOKE, "--engine", "multicore", "--pin-workers"],
        &[SMOKE, "--engine", "multicore", "--workers", "0"],
        &[
            SMOKE,
            "--engine",
            "multicore",
            "--workers",
            "1",
            "--repetitions",
            "0",
        ],
        &[SMOKE, "--engine", "serial", "--workers", "2"],
        &[
            SMOKE,
            "--engine",
            "serial",
            "--round-threads-per-block",
            "64",
        ],
        &[
            SMOKE,
            "--engine",
            "multicore",
            "--workers",
            "1",
            "--max-capacity-retries",
            "0",
        ],
        &[SMOKE, "--engine", "metal", "--repetitions", "2"],
        &[SMOKE, "--engine", "cuda", "--workers", "2"],
        &[SMOKE, "--engine", "serial", "--timings"],
        &[SMOKE, "--engine", "metal", "--timings"],
        &[SMOKE, "--engine", "cuda", "--timings"],
    ];
    for arguments in argument_errors {
        assert_eq!(
            days_exit_code(arguments),
            Some(2),
            "argument error: {arguments:?}"
        );
    }
    if !cfg!(all(feature = "metal", target_vendor = "apple")) {
        assert_eq!(days_exit_code(&[SMOKE, "--engine", "metal"]), Some(2));
    }
    if !cfg!(feature = "cuda") {
        assert_eq!(days_exit_code(&[SMOKE, "--engine", "cuda"]), Some(2));
    }

    assert_eq!(
        days_exit_code(&["configs/does_not_exist.toml", "--engine", "serial"]),
        Some(1),
        "a missing fixture is a run-time failure"
    );
    assert_eq!(
        days_exit_code(&["configs/ci/executor_smoke.toml", "--engine", "serial"]),
        Some(0)
    );
}

#[test]
fn an_unbuilt_device_engine_is_an_error_that_names_its_feature() {
    if !cfg!(all(feature = "metal", target_vendor = "apple")) {
        let (ok, stdout, stderr) = days(&[SMOKE, "--engine", "metal"]);
        assert!(!ok);
        assert!(stdout.is_empty(), "nothing may run: {stdout}");
        assert!(stderr.contains("--features metal"), "{stderr}");
    }
    if !cfg!(feature = "cuda") {
        let (ok, stdout, stderr) = days(&[SMOKE, "--engine", "cuda"]);
        assert!(!ok);
        assert!(stdout.is_empty(), "nothing may run: {stdout}");
        assert!(stderr.contains("--features cuda"), "{stderr}");
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_matches_the_scalar_fingerprint() {
    let (ok, stdout, stderr) = days(&[SMOKE, "--engine", "metal"]);
    assert!(ok, "{stderr}");
    let golden = include_str!("fixtures/days_cli/metal.txt");
    if cfg!(feature = "viz") {
        // The viewer keeps explicit completions so recording sees every event.
        assert_smoke_stdout(
            &stdout,
            &golden.replace("same_time_continuations=0", "same_time_continuations=890"),
        );
    } else {
        assert_smoke_stdout(&stdout, golden);
    }
    let protocol = record(&stdout, "days_protocol");
    assert_eq!(protocol.len(), 1, "{stdout}");
    assert!(
        protocol[0].contains(" engine=metal "),
        "every record names the engine in lowercase: {}",
        protocol[0]
    );
    assert!(
        protocol[0].ends_with(" cuda_device=none"),
        "the Metal protocol record names no CUDA device: {}",
        protocol[0]
    );
    assert_eq!(record(&stdout, "days_device").len(), 1, "{stdout}");
    let result = record(&stdout, "days_result");
    assert_eq!(result.len(), 1);
    assert!(result[0].starts_with("record=days_result engine=metal "));
    assert!(result[0].contains(SMOKE_RESULT), "{}", result[0]);
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_matches_the_scalar_fingerprint() {
    let (ok, stdout, stderr) = days(&[SMOKE, "--engine", "cuda"]);
    assert!(ok, "{stderr}");
    let golden = include_str!("fixtures/days_cli/metal.txt")
        .replace("engine=metal", "engine=cuda")
        .replace(
            "round_threads_per_block=256 cuda_device=none",
            "round_threads_per_block=64 cuda_device=0",
        );
    assert_smoke_stdout(&stdout, &golden);
    let protocol = record(&stdout, "days_protocol");
    assert_eq!(protocol.len(), 1, "{stdout}");
    assert!(
        protocol[0].contains(" engine=cuda "),
        "every record names the engine in lowercase: {}",
        protocol[0]
    );
    assert!(
        protocol[0].ends_with(" cuda_device=0"),
        "the protocol record names the default CUDA device: {}",
        protocol[0]
    );
    assert_eq!(record(&stdout, "days_device").len(), 1, "{stdout}");
    let result = record(&stdout, "days_result");
    assert_eq!(result.len(), 1);
    assert!(result[0].starts_with("record=days_result engine=cuda "));
    assert!(result[0].contains(SMOKE_RESULT), "{}", result[0]);
}

/// The `[workload.aicb]` scenario prints its manifest before the result.
/// The executor smoke scenario has no workload manifest.
#[test]
fn an_aicb_scenario_prints_its_workload_manifest() {
    let (ok, stdout, stderr) = days(&[
        "tests/fixtures/aicb/reduced-dense-simai.toml",
        "--engine",
        "serial",
        "--exclusive-horizon-ns",
        "1000",
    ]);
    assert!(ok, "{stderr}");
    assert_smoke_stdout(&stdout, include_str!("fixtures/days_cli/aicb.txt"));
    let manifest = record(&stdout, "days_workload");
    assert_eq!(manifest.len(), 1, "{stdout}");
    assert!(
        manifest[0]
            .starts_with("record=days_workload adapter=aicb trace=reduced-dense-w32-tp8-pp2.txt ")
    );
    assert!(manifest[0].contains(" fidelity=simai "), "{}", manifest[0]);
    let lines = stdout.lines().collect::<Vec<_>>();
    let position = |prefix: &str| lines.iter().position(|line| line.starts_with(prefix));
    assert!(position("record=days_workload") < position("record=days_result"));
    let (ok, stdout, stderr) = days(&["configs/ci/executor_smoke.toml", "--engine", "serial"]);
    assert!(ok, "{stderr}");
    assert!(record(&stdout, "days_workload").is_empty());
}

#[test]
fn sparse_seeded_aicb_retains_the_input_gradient_all_to_alls() {
    let (ok, stdout, stderr) = days(&[
        "tests/fixtures/aicb/sparse-moe-imbalanced.toml",
        "--engine",
        "serial",
        "--exclusive-horizon-ns",
        "1",
    ]);
    assert!(ok, "{stderr}");
    let manifest = record(&stdout, "days_workload");
    assert_eq!(manifest.len(), 1);
    assert!(
        manifest[0]
            .split_whitespace()
            .any(|field| field == "elided=0"),
        "{}",
        manifest[0]
    );
    assert_eq!(record(&stdout, "days_result").len(), 1);
}

#[test]
fn sparse_ep36_pipeline_drains_with_the_pinned_result() {
    let (ok, stdout, stderr) = days(&[
        "tests/fixtures/aicb/sparse-moe-w144-ep36-pp2.toml",
        "--engine",
        "serial",
    ]);
    assert!(ok, "{stderr}");
    let scalar = record(&stdout, "days_serial");
    assert_eq!(scalar.len(), 1);
    assert!(
        scalar[0].contains("received_packets=144 received_bytes=5184 dropped_packets=0"),
        "{stdout}"
    );
    let result = record(&stdout, "days_result");
    assert_eq!(result.len(), 1);
    // The fingerprint includes the PFC frame bounds. On sparse EP36 cells the
    // 60-byte reverse ACKs are larger than the 36-byte forward transfers.
    assert!(
        result[0]
            .contains("result_bytes=6217085 result_fnv1a64=8af67c2d84dd08ae pending_events=0 "),
        "{stdout}"
    );
}

// Captured on b3d7118. Only clocks, their derived statistics and the number of
// owner batches merged before the next wake depend on host scheduling.
fn assert_smoke_stdout(stdout: &str, golden: &str) {
    let mut expected = golden.to_owned();
    for token in golden.split_ascii_whitespace() {
        let Some((key, format)) = token.split_once('=') else {
            continue;
        };
        if !format.starts_with('{') {
            continue;
        }
        let value = stdout
            .split_ascii_whitespace()
            .filter_map(|field| field.split_once('='))
            .find(|(name, _)| *name == key)
            .unwrap()
            .1;
        let rendered = match format {
            "{int}" => value.parse::<u128>().unwrap().to_string(),
            "{3}" => format!("{:.3}", value.parse::<f64>().unwrap()),
            "{6}" => format!("{:.6}", value.parse::<f64>().unwrap()),
            _ => panic!("{format}"),
        };
        expected = expected.replace(&format!(" {token}"), &format!(" {key}={rendered}"));
    }
    assert_eq!(stdout, expected);
}

const SCALAR_STDOUT: &str = include_str!("fixtures/days_cli/scalar.txt");
const CPU_STDOUT: &str = include_str!("fixtures/days_cli/cpu.txt");

#[test]
fn smoke_stdout_matches_main() {
    for (args, golden) in [
        (&[SMOKE, "--engine", "serial"][..], SCALAR_STDOUT),
        (
            &[
                SMOKE,
                "--engine",
                "multicore",
                "--workers",
                "2",
                "--pin-workers=never",
            ][..],
            CPU_STDOUT,
        ),
    ] {
        let (ok, stdout, stderr) = days(args);
        assert!(ok, "{stderr}");
        assert_smoke_stdout(&stdout, golden);
    }
}

#[test]
fn output_saves_the_fingerprinted_bytes_and_every_record() {
    let root = tempfile::tempdir().unwrap();
    let mut states = Vec::new();
    for (engine, extra, repetitions) in [
        ("serial", &[][..], 1),
        (
            "multicore",
            &["--workers", "2", "--repetitions", "2"][..],
            2,
        ),
    ] {
        let dir = root.path().join("results").join(engine);
        let mut args = vec![SMOKE, "--engine", engine, "--output", dir.to_str().unwrap()];
        args.extend(extra);
        let (ok, stdout, stderr) = days(&args);
        assert!(ok, "{stderr}");
        let state = std::fs::read(dir.join("state.txt")).unwrap();
        let hash = state.iter().fold(0xcbf29ce484222325_u64, |hash, &byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x100000001b3)
        });
        let fingerprint = format!("result_bytes={} result_fnv1a64={hash:016x}", state.len());
        assert_eq!(fingerprint, SMOKE_RESULT);
        assert_eq!(stdout.matches(&fingerprint).count(), repetitions);
        assert!(state.starts_with(b"RunResult {\n"));
        states.push(state);

        let summary: serde_json::Value =
            serde_json::from_slice(&std::fs::read(dir.join("summary.json")).unwrap()).unwrap();
        assert_eq!(summary["scenario"], SMOKE);
        assert_eq!(
            summary["scenario_sha256"],
            "e640043f30db1cb378a9789cd4d43ca8b44c3659250f1140f2717c63852c9cf5"
        );
        assert_eq!(summary["engine"], engine);
        assert_eq!(summary["options"], serde_json::json!(args));
        assert!(summary.get("git_revision").is_some());
        assert!(
            summary["finished_unix_ns"].as_u64().unwrap()
                >= summary["started_unix_ns"].as_u64().unwrap()
        );
        let records = summary["records"].as_array().unwrap();
        assert_eq!(records.len(), repetitions * 2);
        for (saved, line) in records.iter().zip(stdout.lines()) {
            for field in line.split_ascii_whitespace() {
                let (key, value) = field.split_once('=').unwrap();
                assert_eq!(saved[key], value, "{field}");
            }
        }
    }
    assert_eq!(states[0], states[1]);
}

#[test]
fn output_requires_force_for_a_nonempty_directory_and_preserves_other_files() {
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("scenario with spaces x=y.toml");
    std::fs::copy(SMOKE, &config).unwrap();
    let mut args = vec![
        config.to_str().unwrap(),
        "--engine",
        "serial",
        "--output",
        dir.path().to_str().unwrap(),
    ];
    let (ok, stdout, stderr) = days(&args);
    assert!(
        !ok && stdout.is_empty() && stderr.contains("--force"),
        "{stderr}"
    );
    assert!(!dir.path().join("state.txt").exists());
    args.push("--force");
    for _ in 0..2 {
        let (ok, _, stderr) = days(&args);
        assert!(ok, "{stderr}");
        let summary: serde_json::Value =
            serde_json::from_slice(&std::fs::read(dir.path().join("summary.json")).unwrap())
                .unwrap();
        assert_eq!(summary["records"][0]["config"], args[0]);
        assert_eq!(
            std::fs::read(&config).unwrap(),
            std::fs::read(SMOKE).unwrap()
        );
    }
    assert_eq!(
        days_exit_code(&[SMOKE, "--engine", "serial", "--force"]),
        Some(2)
    );
}

#[test]
fn quiet_suppresses_every_human_line_without_changing_records_or_artifacts() {
    for (flag, engine, extra, golden) in [
        ("-q", "serial", &[][..], SCALAR_STDOUT),
        (
            "--quiet",
            "multicore",
            &["--workers", "2", "--pin-workers=never"][..],
            CPU_STDOUT,
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let mut args = vec![
            SMOKE,
            "--engine",
            engine,
            flag,
            "--output",
            dir.path().to_str().unwrap(),
        ];
        args.extend(extra);
        let (ok, stdout, stderr) = days(&args);
        assert!(ok, "{stderr}");
        assert!(stderr.is_empty(), "{stderr}");
        assert_smoke_stdout(&stdout, golden);
        assert_eq!(
            std::fs::metadata(dir.path().join("state.txt"))
                .unwrap()
                .len(),
            102538
        );
    }
}

#[test]
fn piped_stderr_has_phases_counts_and_the_result_location_without_a_bar() {
    let (ok, _, stderr) = days(&[SMOKE, "--engine", "multicore", "--workers", "2"]);
    assert!(ok, "{stderr}");
    assert!(
        !stderr.contains(['\x1b', '\r', '%']) && !stderr.contains("ETA"),
        "{stderr}"
    );
    let mut rest = stderr.as_str();
    for expected in [
        &format!("Reading {SMOKE}"),
        "Compiled 16 hosts",
        "20 switches",
        "96 directed links",
        "16 flows",
        "TCP CUBIC",
        "certified lookahead 1001 ns",
        "Multicore · 2 workers",
        "route-load",
        "Running",
        "8464 events",
        "0 pending",
        "Sourced",
        "512 packets",
        "384000 bytes",
        "Received",
        "256 packets",
        "373760 bytes",
        "Dropped",
        "0 packets",
        "0 bytes",
        "Compiled in",
        "ran in",
        "simulated s/wall s",
        "102538 bytes",
        "b39c4c693ba3e330",
    ] {
        rest = rest
            .split_once(expected)
            .unwrap_or_else(|| panic!("missing {expected} in {stderr}"))
            .1;
    }
    assert!(stderr.ends_with("add --output DIR to save the complete state and a summary\n"));
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().to_str().unwrap();
    let (ok, _, stderr) = days(&[
        SMOKE,
        "--engine",
        "serial",
        "--exclusive-horizon-ns",
        "0",
        "--output",
        path,
    ]);
    assert!(ok, "{stderr}");
    assert!(
        stderr.contains("0 events") && !stderr.contains("NaN"),
        "{stderr}"
    );
    assert!(stderr.contains("Serial · 1 thread"), "{stderr}");
    assert!(stderr.lines().last().unwrap().contains(path), "{stderr}");
    assert!(!stderr.contains("add --output"));
}

#[test]
fn cpu_progress_tracks_completed_rounds_on_the_driver() {
    use days_executor::{
        CpuConfig, CpuRoundRecords, Progress, cpu::run_cpu_with_progress, run_cpu, run_scalar,
    };
    use std::cell::Cell;
    use std::thread;

    struct Recorder {
        driver: thread::ThreadId,
        polls: Cell<u64>,
        updates: Vec<(u64, u128)>,
    }
    impl Progress for Recorder {
        fn ready(&self) -> bool {
            assert_eq!(self.driver, thread::current().id());
            self.polls.set(self.polls.get() + 1);
            self.polls.get().is_multiple_of(2)
        }

        fn update(&mut self, simulated_ns: u64, events: u128) {
            assert_eq!(self.driver, thread::current().id());
            self.updates.push((simulated_ns, events));
        }
    }

    let image = days::scenario::compile_config(SMOKE).unwrap();
    let oracle = run_scalar(&image, None).unwrap();
    let config = CpuConfig {
        workers: 2,
        ..CpuConfig::default()
    };
    let reference = run_cpu(
        &image,
        None,
        CpuConfig {
            round_records: CpuRoundRecords::PerRound,
            ..config
        },
    )
    .unwrap();
    let mut progress = Recorder {
        driver: thread::current().id(),
        polls: Cell::new(0),
        updates: Vec::new(),
    };
    let run = run_cpu_with_progress(
        &image,
        None,
        config,
        days_executor::ObservationMode::Summary,
        Some(&mut progress),
    )
    .unwrap();
    assert_eq!(run.result, oracle);
    assert_eq!(progress.polls.get(), run.totals.rounds);
    assert_eq!(progress.updates.len() as u64, run.totals.rounds / 2);
    let mut events = 0_u128;
    for (index, round) in reference.rounds().iter().enumerate() {
        events += u128::from(round.semantic.events_processed);
        if index % 2 == 1 {
            let horizon = round
                .semantic
                .exclusive_horizon_ns
                .min(u128::from(image.stop_time_ns));
            assert_eq!(progress.updates[index / 2], (horizon as u64, events));
        }
    }
    assert_eq!(events, run.totals.events);
    assert!(progress.updates.windows(2).all(|w| w[0].0 <= w[1].0));
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
#[test]
fn device_progress_samples_only_ready_waves_without_changing_the_result() {
    use days_executor::{ObservationMode, Progress};
    use std::cell::Cell;

    #[derive(Default)]
    struct Samples {
        polls: Cell<u64>,
        values: Vec<(u64, u128)>,
    }

    impl Progress for Samples {
        fn ready(&self) -> bool {
            let poll = self.polls.get();
            self.polls.set(poll + 1);
            poll > 0
        }

        fn update(&mut self, simulated_ns: u64, events: u128) {
            self.values.push((simulated_ns, events));
        }
    }

    let image = days::scenario::compile_config(SMOKE).unwrap();
    let expected = days_executor::run_scalar(&image, None).unwrap();
    let check = |samples: Samples, waves: u64, events: u64| {
        assert_eq!(samples.polls.get(), waves);
        assert_eq!(samples.values.len() as u64, waves - 1);
        assert!(
            samples
                .values
                .windows(2)
                .all(|w| w[0].0 <= w[1].0 && w[0].1 <= w[1].1)
        );
        let &(time, count) = samples.values.last().unwrap();
        assert!(time > 0 && time <= image.stop_time_ns);
        assert_eq!(count, u128::from(events));
    };

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let mut samples = Samples::default();
        let run = days_executor::MetalExecutor::new()
            .unwrap()
            .run_with_progress(
                &image,
                None,
                days_executor::MetalConfig {
                    max_transitions_per_lp_per_round: 1,
                    ..Default::default()
                },
                ObservationMode::Summary,
                &Default::default(),
                Some(&mut samples),
            )
            .unwrap();
        assert_eq!(run.result, expected);
        check(samples, run.wave_boundary_syncs, run.transitions);
    }

    #[cfg(feature = "cuda")]
    {
        let mut samples = Samples::default();
        let run = days_executor::CudaExecutor::new()
            .unwrap()
            .run_with_progress(
                &image,
                None,
                days_executor::CudaConfig {
                    max_transitions_per_lp_per_round: 1,
                    ..Default::default()
                },
                ObservationMode::Summary,
                &Default::default(),
                Some(&mut samples),
            )
            .unwrap();
        assert_eq!(run.result, expected);
        check(samples, run.wave_boundary_syncs, run.transitions);
    }
}

#[test]
fn scalar_progress_is_bounded_by_dispatch_batches() {
    use days_executor::scalar::{run_scalar_with_event_count, run_scalar_with_progress};
    #[derive(Default)]
    struct Samples(Vec<(u64, u128)>);
    impl days_executor::Progress for Samples {
        fn update(&mut self, time_ns: u64, events: u128) {
            self.0.push((time_ns, events));
        }
    }

    let image =
        days::scenario::compile_config("configs/benchmarks/tcp/fattree_k16_tcp_cubic_f1024.toml")
            .unwrap();
    let mut samples = Samples::default();
    let expected = run_scalar_with_event_count(&image, None).unwrap();
    let actual = run_scalar_with_progress(
        &image,
        None,
        days_executor::ObservationMode::Summary,
        Some(&mut samples),
    )
    .unwrap();
    assert_eq!(actual, expected);
    assert!(samples.0.len() > 1);
    assert_eq!(samples.0.len() as u128, actual.1 / 65536);
    for (index, &(time, events)) in samples.0.iter().enumerate() {
        assert_eq!(events, (index as u128 + 1) * 65536);
        assert!(time > 0 && time <= image.stop_time_ns);
    }
    assert!(samples.0.windows(2).all(|pair| pair[0].0 <= pair[1].0));
}

#[cfg(target_os = "macos")]
#[test]
fn terminal_progress_leaves_stdout_and_saved_state_alone() {
    let dir = tempfile::tempdir().unwrap();
    let stdout = dir.path().join("stdout");
    let saved = dir.path().join("saved");
    let result = std::process::Command::new("/usr/bin/script")
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("TERM", "xterm-256color")
        .env("RECORDS", &stdout)
        .args([
            "-q",
            "/dev/null",
            "/bin/sh",
            "-c",
            r#"stty rows 24 cols 120; exec "$@" >"$RECORDS""#,
            "sh",
            env!("CARGO_BIN_EXE_days"),
            SMOKE,
            "--engine",
            "serial",
            "--output",
        ])
        .arg(&saved)
        .output()
        .unwrap();
    let terminal = String::from_utf8_lossy(&result.stdout);
    assert!(result.status.success(), "{terminal}");
    for field in ["100%", "sim", "events/s", "ETA"] {
        assert!(terminal.contains(field), "missing {field} in {terminal}");
    }
    assert_smoke_stdout(&std::fs::read_to_string(stdout).unwrap(), SCALAR_STDOUT);
    assert_eq!(
        std::fs::metadata(saved.join("state.txt")).unwrap().len(),
        102538
    );
}

fn full_run(engine: &str, dir: &std::path::Path, fixture: &str) -> serde_json::Value {
    let mut args = vec![
        fixture,
        "--engine",
        engine,
        "--observe",
        "full",
        "--output",
        dir.to_str().unwrap(),
    ];
    if engine == "multicore" {
        args.extend(["--workers", "2", "--repetitions", "2"]);
    }
    let (ok, stdout, stderr) = days(&args);
    assert!(ok, "{stderr}");
    assert!(!stdout.contains(SMOKE_RESULT));
    assert!(
        stderr
            .lines()
            .last()
            .unwrap()
            .contains("/docs/reference/output")
    );
    let summary: serde_json::Value =
        serde_json::from_slice(&std::fs::read(dir.join("summary.json")).unwrap()).unwrap();
    assert_eq!(summary["observation_mode"], "Full");
    for (name, info) in summary["files"].as_object().unwrap() {
        let path = dir.join(name);
        let bytes = std::fs::metadata(&path).unwrap().len();
        assert_eq!(info["bytes"], bytes);
        let rows = csv::Reader::from_path(path)
            .unwrap()
            .records()
            .inspect(|r| assert!(r.is_ok(), "{r:?}"))
            .count();
        assert_eq!(info["records"], rows);
        assert!(
            stderr.contains(&format!("{name}  {rows} records, {bytes} bytes")),
            "{stderr}"
        );
    }
    summary
}

#[test]
fn full_exports_identical_host_files_with_routed_hops() {
    assert_eq!(
        days_exit_code(&[SMOKE, "--engine", "serial", "--observe", "full"]),
        Some(2)
    );
    let dir = tempfile::tempdir().unwrap();
    let scalar = dir.path().join("scalar");
    let cpu = dir.path().join("cpu");
    let first = full_run("serial", &scalar, SMOKE);
    let second = full_run("multicore", &cpu, SMOKE);
    assert_eq!(first["files"], second["files"]);
    assert_eq!(first["files"]["departures.csv"]["records"], 2816);
    assert_eq!(first["files"]["arrivals.csv"]["records"], 2816);
    assert_eq!(first["files"]["packets.csv"]["records"], 512);
    assert_eq!(first["files"]["tcp.csv"]["records"], 256);
    assert!(first["files"]["fifo.csv"]["records"].as_u64().unwrap() > 0);
    for name in first["files"]
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .chain(["state.txt"])
    {
        assert_eq!(
            std::fs::read(scalar.join(name)).unwrap(),
            std::fs::read(cpu.join(name)).unwrap(),
            "{name}"
        );
    }
    let image = days::scenario::compile_config(SMOKE).unwrap();
    let mut reference = days_executor::run_scalar_with_observations(
        &image,
        None,
        days_executor::ObservationMode::Full,
    )
    .unwrap();
    let diagnostics = reference.diagnostics.take().unwrap();
    assert_eq!(
        std::fs::read_to_string(scalar.join("tcp.csv")).unwrap(),
        days_executor::tcp_transitions_csv(&diagnostics.tcp_transitions).unwrap()
    );
    assert_eq!(
        std::fs::read_to_string(scalar.join("state.txt")).unwrap(),
        format!("{reference:#?}")
    );
    let mut packets = csv::Reader::from_path(scalar.join("packets.csv")).unwrap();
    let mut links = 0;
    for row in packets.records() {
        let row = row.unwrap();
        let flow = &image.flows[row[1].parse::<usize>().unwrap()];
        let route = match &row[2] {
            "tcp_data" => &flow.route,
            "tcp_ack" => &flow.reverse_route,
            kind => panic!("unexpected {kind}"),
        };
        assert_eq!(row[5].parse::<usize>().unwrap(), route.len());
        assert_eq!(
            &row[4],
            route
                .iter()
                .map(|id| id.0.to_string())
                .collect::<Vec<_>>()
                .join(";")
        );
        links += route.len();
    }
    assert_eq!(links, 2816);
}

/// The route of a packet ends at the last link that a switch has chosen for it.
#[test]
fn full_exports_only_the_links_that_switches_have_chosen() {
    let dir = tempfile::tempdir().unwrap();
    let [scalar, cpu] = ["scalar", "cpu"].map(|name| dir.path().join(name));
    let example = "configs/adaptive_fattree.toml";
    let first = full_run("serial", &scalar, example);
    assert_eq!(
        first["files"],
        full_run("multicore", &cpu, example)["files"]
    );
    let read = |name: &str| {
        assert_eq!(
            std::fs::read(scalar.join(name)).unwrap(),
            std::fs::read(cpu.join(name)).unwrap(),
            "{name}"
        );
        let mut file = csv::Reader::from_path(scalar.join(name)).unwrap();
        file.records().map(Result::unwrap).collect::<Vec<_>>()
    };
    let image = days::scenario::compile_config(example).unwrap();
    let mut routes = std::collections::BTreeMap::new();
    for row in read("packets.csv") {
        let route: Vec<usize> = row[4]
            .split(';')
            .map(|link| link.parse().unwrap())
            .collect();
        routes.insert(row[0].to_owned(), (route, row[5].parse::<usize>().unwrap()));
    }
    let mut drops = 0;
    let mut hops = std::collections::BTreeMap::<String, usize>::new();
    for row in read("arrivals.csv") {
        let (route, taken) = &routes[&row[0]];
        let hop = hops.entry(row[0].to_owned()).or_default();
        assert_eq!(row[4], route[*hop].to_string());
        *hop += 1;
        let node = image.links[route[*hop - 1]].target;
        assert_eq!(row[3], node.0.to_string());
        match &row[2] {
            "dropped" => {
                drops += 1;
                assert_eq!((*hop, *hop + 1), (*taken, route.len()));
                assert_eq!(image.links[route[*hop]].source, node);
            }
            "admitted" => assert_eq!(image.links[route[*hop]].source, node),
            _ => assert_eq!((*hop, *hop), (*taken, route.len())),
        }
    }
    assert!(drops > 0);
}

#[test]
fn full_keeps_queue_transport_and_congestion_records() {
    for (name, required) in [
        ("leanguard/fifo_pfc", &["pfc.csv", "fifo.csv"][..]),
        ("leanguard/sched_drr", &["drr.csv"][..]),
        ("leanguard/sched_wrr", &["wrr.csv"][..]),
        ("leanguard/sched_wfq", &["wfq.csv"][..]),
        ("leanguard/sched_sp", &["sp.csv"][..]),
        (
            "leanguard/aqm_roce_acks",
            &["aqm.csv", "roce_sender.csv", "roce_receiver.csv"][..],
        ),
        (
            "leanguard/testgen/dcqcn_single_flow",
            &["dcqcn.csv", "roce_sender.csv", "roce_receiver.csv"][..],
        ),
        ("rail/rail_mini_tcp_allgather", &["collective.csv"][..]),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let summary = full_run("serial", dir.path(), &format!("configs/{name}.toml"));
        for file in required {
            assert!(
                summary["files"][file]["records"].as_u64().unwrap_or(0) > 0,
                "{name} {file}"
            );
        }
    }
}

#[test]
fn mixed_inbound_join_reports_the_unavailable_projection_and_keeps_other_files() {
    let dir = tempfile::tempdir().unwrap();
    let summary = full_run(
        "scalar",
        dir.path(),
        "tests/fixtures/leanguard_mixed_transport.toml",
    );
    assert!(
        summary["omitted"]["collective.csv"]
            .as_str()
            .unwrap()
            .contains("different transports")
    );
    assert!(!dir.path().join("collective.csv").exists());
    for file in ["state.txt", "tcp.csv", "roce_sender.csv", "arrivals.csv"] {
        assert!(dir.path().join(file).is_file());
    }
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
#[test]
fn full_device_state_and_packet_files_match_scalar() {
    let dir = tempfile::tempdir().unwrap();
    let scalar = dir.path().join("scalar");
    full_run("serial", &scalar, SMOKE);
    for engine in [
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        "metal",
        #[cfg(feature = "cuda")]
        "cuda",
    ] {
        let device = dir.path().join(engine);
        let summary = full_run(engine, &device, SMOKE);
        assert_eq!(summary["records"][0]["observation_mode"], "Full");
        for name in ["state.txt", "packets.csv", "arrivals.csv", "departures.csv"] {
            assert_eq!(
                std::fs::read(scalar.join(name)).unwrap(),
                std::fs::read(device.join(name)).unwrap(),
                "{name}"
            );
        }
    }
}

#[test]
fn a_directory_in_place_of_a_csv_does_not_replace_the_old_state() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::create_dir(dir.path().join("fifo.csv")).unwrap();
    let state = dir.path().join("state.txt");
    std::fs::write(&state, "original").unwrap();
    let (ok, _, stderr) = days(&[
        SMOKE,
        "--engine",
        "serial",
        "--observe",
        "full",
        "--force",
        "--output",
        dir.path().to_str().unwrap(),
    ]);
    assert!(!ok, "{stderr}");
    assert_eq!(std::fs::read_to_string(state).unwrap().len(), 8);
}

/// `scalar` and `cpu` are the names these engines had. They stay accepted, and everything the
/// program prints or saves says the new names.
#[test]
fn the_old_engine_names_still_run_and_print_the_new_ones() {
    for (old, new) in [("scalar", "serial"), ("cpu", "multicore")] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().to_str().unwrap();
        let (ok, stdout, stderr) = days(&[SMOKE, "--engine", old, "--output", path]);
        assert!(ok, "{stderr}");
        assert_eq!(record(&stdout, &format!("days_{new}")).len(), 1, "{stdout}");
        assert!(record(&stdout, &format!("days_{old}")).is_empty());
        let result = record(&stdout, "days_result")[0];
        assert!(
            result.starts_with(&format!("record=days_result engine={new} ")),
            "{result}"
        );
        assert!(result.contains(SMOKE_RESULT), "{result}");
        let summary: serde_json::Value =
            serde_json::from_slice(&std::fs::read(dir.path().join("summary.json")).unwrap())
                .unwrap();
        assert_eq!(summary["engine"], new);
    }
    let (ok, _, stderr) = days(&[SMOKE, "--engine", "cpu", "--max-capacity-retries", "0"]);
    assert!(!ok);
    assert!(
        stderr.contains("does not apply to --engine multicore"),
        "{stderr}"
    );
}

#[test]
fn help_and_the_parse_error_list_the_four_engine_names() {
    let values = "[possible values: serial, multicore, metal, cuda]";
    let (ok, stdout, stderr) = days(&["--help"]);
    assert!(ok, "{stderr}");
    assert!(stdout.contains(values), "{stdout}");
    assert!(
        stdout.contains("Default 64 for CUDA and 256 for Metal"),
        "{stdout}"
    );
    for old in ["scalar", "Scalar", "CPU engine", "CPU:"] {
        assert!(!stdout.contains(old), "`{old}` in:\n{stdout}");
    }
    let (ok, _, stderr) = days(&[SMOKE, "--engine", "bogus"]);
    assert!(!ok);
    assert!(stderr.contains(values), "{stderr}");
}

/// The text of a scenario with one edit.
fn edited(path: &str, from: &str, to: &str) -> String {
    let scenario = std::fs::read_to_string(path).unwrap();
    assert!(scenario.contains(from), "{path} has no {from:?}");
    scenario.replacen(from, to, 1)
}

/// The compiler refuses `scenario` with these words.
fn assert_refusal(scenario: &str, words: &[&str]) -> String {
    let (ok, stdout, stderr) = run_text(scenario);
    assert!(!ok && stdout.is_empty(), "{stdout}");
    for word in words {
        assert!(stderr.contains(word), "`{word}` not in: {stderr}");
    }
    stderr
}

/// Runs the scenario in `scenario` on the serial engine.
fn run_text(scenario: &str) -> (bool, String, String) {
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("scenario.toml");
    std::fs::write(&config, scenario).unwrap();
    days(&[config.to_str().unwrap(), "--engine", "serial"])
}

const NO_CONTROL: &str = "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml";

#[test]
fn a_roce_flow_without_a_controller_table_is_offered_every_other_controller() {
    assert_refusal(
        &edited(NO_CONTROL, "congestion_control = \"none\"\n", ""),
        &["`\"swift\"`", "`\"hpcc\"`", "`\"nscc\"`", "`\"falcon\"`"],
    );
}

#[test]
fn a_paper_form_dcqcn_key_is_refused_with_the_address_of_its_page() {
    assert_refusal(
        &edited(
            NO_CONTROL,
            "congestion_control = \"none\"\nretransmit_timeout_ns = 200000\n",
            "retransmit_timeout_ns = 200000\n\n[flow.traffic.dcqcn]\nmax_rate_gbps = 1\nrtt_ns = 1000\n",
        ),
        &[
            "unsupported paper-form DCQCN key `rtt_ns`",
            "https://days.sh/docs/transport/dcqcn",
        ],
    );
}

/// A receive buffer that cannot hold one packet refuses it for ever.
#[test]
fn a_receive_buffer_smaller_than_a_packet_is_refused() {
    const SWIFT: &str = "configs/roce/swift_example.toml";
    let stderr = assert_refusal(
        &edited(SWIFT, "rx_bytes = 16000", "rx_bytes = 999"),
        &["Swift `rx_bytes`", "1000 bytes"],
    );
    assert!(
        stderr
            .lines()
            .any(|line| line.starts_with("error: failed to compile ")),
        "{stderr}"
    );
    let (ok, _, stderr) = run_text(&edited(SWIFT, "rx_bytes = 16000", "rx_bytes = 1000"));
    assert!(ok, "{stderr}");
    assert_refusal(
        &edited(
            "configs/roce/falcon.toml",
            "min_tlp_ns = 20_000\n",
            "min_tlp_ns = 20_000\nrx_bytes = 3999\n",
        ),
        &["Falcon `rx_bytes`", "4000 bytes"],
    );
}

/// `SP` takes its classes from `priorities`. With `weights` alone it would run as FIFO.
#[test]
fn sp_with_weights_and_without_priorities_is_refused() {
    let with = |lines: &str| edited(NO_CONTROL, "discipline = \"FIFO\"\n", lines);
    assert_refusal(
        &with("discipline = \"SP\"\nweights = [1, 2]\n"),
        &["`switch.priorities`", "`switch.weights`"],
    );
    for accepted in [
        "discipline = \"SP\"\n",
        "discipline = \"SP\"\nweights = [1, 2]\npriorities = [1, 2]\n",
        "discipline = \"FIFO\"\nweights = [1, 2]\n",
    ] {
        let (ok, _, stderr) = run_text(&with(accepted));
        assert!(ok, "{accepted}: {stderr}");
    }
}

#[test]
fn refusals_say_what_the_scenario_contains() {
    let sprayed = edited(
        "tests/sprayed_pair.toml",
        "recovery = \"selective\"\nreorder_packets = 32\nretry_limit = 16\n",
        "",
    );
    let stderr = assert_refusal(&sprayed, &["requires selective recovery"]);
    assert!(!stderr.contains("R25"), "{stderr}");

    let plb = std::fs::read_to_string("configs/roce/plb.toml").unwrap();
    let other_network = format!(
        "seed = 42\nduration = 0.001\nedges = [[0, 5]]\nhosts = [0, 5]\n[switch]{}",
        plb.split_once("[switch]").unwrap().1
    );
    let stderr = assert_refusal(&other_network, &["PLB requires a canonical fat tree"]);
    assert!(!stderr.contains("Spray"), "{stderr}");

    assert_refusal(
        &edited(
            SMOKE,
            "cc_algorithm = \"CUBIC\"\n",
            "cc_algorithm = \"CUBIC\"\necn = true\n",
        ),
        &["Reno and CUBIC have no ECN in Days", "DCTCP"],
    );
}

/// `--force` leaves the results of this run alone in the folder, and every other file.
#[test]
fn force_removes_the_result_files_that_the_new_run_does_not_write() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().to_str().unwrap();
    let (ok, _, stderr) = days(&[
        SMOKE,
        "--engine",
        "serial",
        "--observe",
        "full",
        "--output",
        path,
    ]);
    assert!(ok, "{stderr}");
    // Every name of a result file, and names that are not.
    let stale = [
        "aqm.csv",
        "arrivals.csv",
        "collective.csv",
        "dcqcn.csv",
        "departures.csv",
        "drr.csv",
        "fifo.csv",
        "packets.csv",
        "pfc.csv",
        "roce_receiver.csv",
        "roce_sender.csv",
        "sp.csv",
        "tcp.csv",
        "wfq.csv",
        "wrr.csv",
    ];
    for name in stale {
        std::fs::write(dir.path().join(name), "old\n").unwrap();
    }
    let others = ["notes.txt", "mine.csv", "tcp.csv.bak"];
    for name in others {
        std::fs::write(dir.path().join(name), "mine\n").unwrap();
    }
    std::fs::create_dir(dir.path().join("plots")).unwrap();
    let names = || {
        let mut names: Vec<_> = std::fs::read_dir(dir.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        names
    };
    let (ok, _, stderr) = days(&[SMOKE, "--engine", "serial", "--output", path, "--force"]);
    assert!(ok, "{stderr}");
    assert_eq!(
        names(),
        [
            "mine.csv",
            "notes.txt",
            "plots",
            "state.txt",
            "summary.json",
            "tcp.csv.bak"
        ]
    );
    for name in others {
        assert_eq!(
            std::fs::read_to_string(dir.path().join(name)).unwrap(),
            "mine\n"
        );
    }
}
