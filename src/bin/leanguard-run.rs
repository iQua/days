#[path = "leanguard-run/plb.rs"]
mod plb;

use clap::{Parser, ValueEnum};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::io::{self, BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use days::scenario::{
    EcmpManifestPolicy, LoweringWitnesses, compile_config, compile_config_with_witnesses,
};
use days::utils::trace_manifest::{self, TraceManifestV1};
use days_executor::{
    CaptureRequest, CollectiveTraceError, MechanismTransitionRecord, NodeKind, ObservationMode,
    ProducerWitnesses, RunResult, ScalarCertificateCapture, SchedulerKind, SimulationImage,
    TailDropEventRecord, aqm_transitions_csv, collective_transitions_csv, dcqcn_transitions_csv,
    drr_transitions_csv, ecmp_transitions_csv, fifo_transitions_csv, pfc_transitions_csv,
    roce_receiver_transitions_csv, roce_sender_transitions_csv,
    run_scalar_with_certificate_capture, run_scalar_with_observations, run_scalar_with_witnesses,
    sp_transitions_csv, taildrop_transitions_csv, tcp_transitions_csv, wfq_transitions_csv,
    wrr_transitions_csv,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum Engine {
    Legacy,
    Days,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, ValueEnum)]
enum WitnessChecker {
    Replay,
    Roce,
    Collective,
    Schema,
    All,
}

#[derive(Debug, Clone, Copy, ValueEnum)]
enum Mode {
    SimulateAndCheck,
    CheckOnly,
}

#[derive(Parser, Debug)]
#[command(name = "leanguard-run")]
struct Cli {
    #[arg(long)]
    config: PathBuf,

    /// Simulator and checker family: in-process Days (default) or frozen legacy Days.
    #[arg(long, value_enum, default_value_t = Engine::Days)]
    engine: Engine,

    #[arg(long, value_enum, default_value_t = Mode::SimulateAndCheck)]
    mode: Mode,

    #[arg(long, default_value = "lean/.lake/build/bin")]
    checker_dir: PathBuf,

    #[arg(long, default_value_t = false)]
    allow_nondeterministic: bool,

    /// Path to the separately built legacy engine used for trace generation.
    #[arg(long)]
    legacy_runner: Option<PathBuf>,

    /// Override `log_path` from the config (`--engine days` only).
    #[arg(long)]
    log_path: Option<PathBuf>,

    /// Optional exclusive horizon in nanoseconds (`--engine days` only).
    #[arg(long)]
    exclusive_horizon_ns: Option<u64>,

    /// Emit the 29-table witness directory and run the named witness checker(s)
    /// (`--engine days` only; repeatable or comma-separated).
    #[arg(long = "witness-checker", value_enum, value_delimiter = ',')]
    witness_checkers: Vec<WitnessChecker>,

    #[arg(long, default_value_t = false)]
    coverage: bool,

    #[arg(long)]
    coverage_dir: Option<PathBuf>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "snake_case")]
enum CheckerStatus {
    Accept,
    Reject,
    Error,
    MissingChecker,
}

#[derive(Debug, Clone, Serialize)]
struct CheckerResult {
    checker: String,
    argv: Vec<String>,
    status: CheckerStatus,
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    runtime_ms: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    coverage_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    coverage: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stats: Option<CoverageStats>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
struct CoverageStats {
    rows: u64,
    processed_rows: u64,
}

#[derive(Debug, Clone, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum DaysStatus {
    Ok,
    Panic,
    Error,
    Skipped,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "snake_case")]
enum TraceDiscoveryMode {
    Manifest,
    ScanFallback,
}

#[derive(Debug, Clone, Serialize)]
struct TraceDiscoverySummary {
    mode: TraceDiscoveryMode,
    traces: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "snake_case")]
enum DeterminismStatus {
    Ok,
    RefusedMultipleThreading,
    UnknownMissingThreading,
}

#[derive(Debug, Clone, Serialize)]
struct RunSummaryV1 {
    version: u32,
    mode: String,
    config_path: String,
    log_path: String,
    determinism: DeterminismStatus,
    days: DaysStatus,
    days_error: Option<String>,
    trace_discovery: TraceDiscoverySummary,
    checker_results: Vec<CheckerResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    coverage: Option<CoverageSummary>,
    accept: bool,
}

#[derive(Debug, Clone, Serialize)]
struct CoverageSummary {
    union: Vec<String>,
    per_checker: BTreeMap<String, Vec<String>>,
}

fn main() {
    let cli = Cli::parse();

    let mut summary = RunSummaryV1 {
        version: 1,
        mode: match cli.mode {
            Mode::SimulateAndCheck => "simulate-and-check".to_string(),
            Mode::CheckOnly => "check-only".to_string(),
        },
        config_path: cli.config.display().to_string(),
        log_path: String::new(),
        determinism: DeterminismStatus::Ok,
        days: DaysStatus::Skipped,
        days_error: None,
        trace_discovery: TraceDiscoverySummary {
            mode: TraceDiscoveryMode::ScanFallback,
            traces: Vec::new(),
        },
        checker_results: Vec::new(),
        coverage: None,
        accept: false,
    };

    if let Err(error) = validate_cli_options(&cli) {
        if matches!(cli.mode, Mode::SimulateAndCheck) {
            summary.days = DaysStatus::Error;
        }
        summary.days_error = Some(error);
        emit_and_exit(summary, 2);
    }

    let config_content = match fs::read_to_string(&cli.config) {
        Ok(c) => c,
        Err(e) => {
            summary.days = DaysStatus::Error;
            summary.days_error = Some(format!("Failed to read config: {e}"));
            emit_and_exit(summary, 2);
        }
    };

    let config_toml: toml::Value = match toml::from_str(&config_content) {
        Ok(v) => v,
        Err(e) => {
            summary.days = DaysStatus::Error;
            summary.days_error = Some(format!("Failed to parse config TOML: {e}"));
            emit_and_exit(summary, 2);
        }
    };

    if cli.engine == Engine::Legacy {
        let threading = config_toml
            .get("threading")
            .and_then(|v| v.as_str())
            .map(|s| s.to_string());

        if matches!(cli.mode, Mode::SimulateAndCheck) {
            match threading.as_deref() {
                Some("multiple") if !cli.allow_nondeterministic => {
                    summary.determinism = DeterminismStatus::RefusedMultipleThreading;
                    summary.days = DaysStatus::Error;
                    summary.days_error = Some(
                        "Refused to run with threading=\"multiple\" without --allow-nondeterministic"
                            .to_string(),
                    );
                    emit_and_exit(summary, 2);
                }
                None => {
                    summary.determinism = DeterminismStatus::UnknownMissingThreading;
                }
                _ => {}
            }
        } else if threading.is_none() {
            summary.determinism = DeterminismStatus::UnknownMissingThreading;
        }
    }

    let log_path = match (&cli.log_path, cli.engine) {
        (Some(path), Engine::Days) => path.clone(),
        _ => PathBuf::from(
            config_toml
                .get("log_path")
                .and_then(|v| v.as_str())
                .unwrap_or("./output"),
        ),
    };
    summary.log_path = log_path.display().to_string();
    // Checkers reopen CSVs by name. Hold the directory lock from before
    // discovery until every checker has finished reading the selected files.
    let _run_lock = match prepare_outputs(&log_path, cli.mode) {
        Ok(lock) => lock,
        Err(e) => {
            if matches!(cli.mode, Mode::SimulateAndCheck) {
                summary.days = DaysStatus::Error;
            }
            summary.days_error = Some(format!("Cannot prepare {}: {e}", log_path.display()));
            emit_and_exit(summary, 2);
        }
    };
    let coverage_enabled = cli.coverage || cli.coverage_dir.is_some();
    let coverage_dir = if coverage_enabled {
        let dir = cli
            .coverage_dir
            .clone()
            .unwrap_or_else(|| log_path.join("coverage"));
        // Even check-only runs can share a coverage root. Never read a
        // report written by another invocation.
        let run_dir = dir.join(format!("run-{:016x}", rand::random::<u64>()));
        if let Err(e) = fs::create_dir_all(&dir).and_then(|_| fs::create_dir(&run_dir)) {
            summary.days = DaysStatus::Error;
            summary.days_error = Some(format!("Failed to create coverage dir: {e}"));
            emit_and_exit(summary, 2);
        }
        Some(run_dir)
    } else {
        None
    };

    let witness_checkers = expand_witness_checkers(&cli.witness_checkers);
    let mut days_stop_time_ns = None;

    match cli.engine {
        Engine::Legacy => {
            let required_features_hint = required_features_hint(&config_toml);

            if matches!(cli.mode, Mode::SimulateAndCheck) {
                let legacy_runner = resolve_legacy_runner(cli.legacy_runner.as_deref());
                match Command::new(&legacy_runner)
                    .arg(&summary.config_path)
                    .output()
                {
                    Ok(output) if output.status.success() => {
                        summary.days = DaysStatus::Ok;
                    }
                    Ok(output) if output.status.code() == Some(101) => {
                        summary.days = DaysStatus::Panic;
                        summary.days_error = Some("Days panicked".to_string());
                    }
                    Ok(output) => {
                        summary.days = DaysStatus::Error;
                        let stderr = String::from_utf8_lossy(&output.stderr).trim().to_owned();
                        summary.days_error = Some(if stderr.is_empty() {
                            format!("legacy runner exited with status {}", output.status)
                        } else {
                            stderr
                        });
                    }
                    Err(error) => {
                        summary.days = DaysStatus::Error;
                        summary.days_error = Some(format!(
                            "failed to execute legacy runner `{}`: {error}",
                            legacy_runner.display()
                        ));
                    }
                }
            } else {
                summary.days = DaysStatus::Skipped;
            }

            if matches!(cli.mode, Mode::SimulateAndCheck) && summary.days != DaysStatus::Ok {
                if summary.days_error.is_some() && !required_features_hint.is_empty() {
                    summary.days_error = Some(format!(
                        "{}\nHint: you may need to build days-legacy with {}",
                        summary.days_error.take().unwrap(),
                        required_features_hint
                    ));
                }

                summary.trace_discovery = TraceDiscoverySummary {
                    mode: TraceDiscoveryMode::ScanFallback,
                    traces: Vec::new(),
                };
                summary.checker_results = Vec::new();
                summary.accept = false;
                emit_and_exit(summary, 1);
            }
        }
        Engine::Days => {
            // The checkers take the scenario's stop time, which no CSV records. Check-only
            // reads it from the scenario, without running it.
            let simulate = matches!(cli.mode, Mode::SimulateAndCheck);
            let stop_time_ns = if simulate {
                run_days_and_emit(
                    &cli.config,
                    &config_toml,
                    &log_path,
                    cli.exclusive_horizon_ns,
                    &witness_checkers,
                )
            } else {
                compile_config(&cli.config)
                    .map(|image| image.stop_time_ns)
                    .map_err(|e| format!("Failed to compile config: {e}"))
            };
            match stop_time_ns {
                Ok(stop_time_ns) => {
                    summary.days = if simulate {
                        DaysStatus::Ok
                    } else {
                        DaysStatus::Skipped
                    };
                    days_stop_time_ns = Some(stop_time_ns);
                }
                Err(error) => {
                    summary.days = DaysStatus::Error;
                    summary.days_error = Some(error);
                    summary.trace_discovery = TraceDiscoverySummary {
                        mode: TraceDiscoveryMode::ScanFallback,
                        traces: Vec::new(),
                    };
                    summary.checker_results = Vec::new();
                    summary.accept = false;
                    emit_and_exit(summary, 1);
                }
            }
        }
    }

    let invocations = match cli.engine {
        Engine::Legacy => discover_legacy_traces(&log_path, &mut summary.trace_discovery),
        Engine::Days => discover_days_traces(
            &log_path,
            &mut summary.trace_discovery,
            cli.exclusive_horizon_ns,
            days_stop_time_ns,
            &witness_checkers,
        ),
    };
    let invocations = match invocations {
        Ok(invocations) => invocations,
        Err(error) => {
            summary.days_error = Some(error);
            emit_and_exit(summary, 2);
        }
    };
    if invocations.is_empty() {
        summary.days_error = Some(format!(
            "No checkable trace CSVs under {}",
            log_path.display()
        ));
        emit_and_exit(summary, 2);
    }
    for inv in invocations {
        summary
            .checker_results
            .push(run_checker(&cli.checker_dir, inv, coverage_dir.as_deref()));
    }

    summary.coverage = aggregate_coverage(&summary.checker_results);

    summary.accept = !summary.checker_results.is_empty()
        && summary
            .checker_results
            .iter()
            .all(|r| matches!(r.status, CheckerStatus::Accept));

    let exit_code = if summary.accept { 0 } else { 1 };
    emit_and_exit(summary, exit_code);
}

fn validate_cli_options(cli: &Cli) -> Result<(), String> {
    match cli.engine {
        Engine::Legacy => {
            if cli.log_path.is_some() {
                return Err("--log-path requires --engine days".to_string());
            }
            if cli.exclusive_horizon_ns.is_some() {
                return Err("--exclusive-horizon-ns requires --engine days".to_string());
            }
            if !cli.witness_checkers.is_empty() {
                return Err("--witness-checker requires --engine days".to_string());
            }
        }
        Engine::Days => {
            if cli.legacy_runner.is_some() {
                return Err("--legacy-runner applies only to --engine legacy".to_string());
            }
        }
    }
    Ok(())
}

fn expand_witness_checkers(requested: &[WitnessChecker]) -> Vec<WitnessChecker> {
    if requested.contains(&WitnessChecker::All) {
        return vec![
            WitnessChecker::Replay,
            WitnessChecker::Roce,
            WitnessChecker::Collective,
            WitnessChecker::Schema,
        ];
    }
    let mut checkers: Vec<WitnessChecker> = requested.to_vec();
    checkers.sort();
    checkers.dedup();
    checkers
}

fn needs_lowering_witnesses(
    config_toml: &toml::Value,
    witness_checkers: &[WitnessChecker],
) -> bool {
    if !witness_checkers.is_empty() {
        return true;
    }
    if config_toml
        .get("routing")
        .and_then(|r| r.get("policy"))
        .and_then(|p| p.as_str())
        .is_some_and(|p| matches!(p, "FatTreeEcmp" | "SimAiEcmp"))
    {
        let traffic = ["flow", "flow_set", "collective", "collective_set"];
        if traffic
            .iter()
            .filter_map(|key| config_toml.get(key)?.as_array())
            .flatten()
            .any(|flow| {
                flow.get("traffic")
                    .is_some_and(|t| t.get("falcon").is_some())
            })
        {
            eprintln!(
                "The fixed ECMP manifest does not describe Falcon flows. Running without it."
            );
            return false;
        }
        if ["flow", "flow_set"].iter().any(|key| {
            config_toml
                .get(key)
                .and_then(|v| v.as_array())
                .is_some_and(|flows| {
                    flows.iter().any(|f| {
                        f.get("traffic")
                            .and_then(|t| t.get("swift"))
                            .and_then(|s| s.get("plb"))
                            .is_some()
                    })
                })
        }) {
            eprintln!(
                "PLB labels vary per packet. Checking PLB paths without a fixed ECMP manifest."
            );
            return false;
        }
        return true;
    }
    config_toml.get("workload").is_some()
}

fn run_days_and_emit(
    config_path: &Path,
    config_toml: &toml::Value,
    log_path: &Path,
    exclusive_horizon_ns: Option<u64>,
    witness_checkers: &[WitnessChecker],
) -> Result<u64, String> {
    let (image, lowering) = if needs_lowering_witnesses(config_toml, witness_checkers) {
        let (image, lowering) = compile_config_with_witnesses(config_path)
            .map_err(|e| format!("Failed to compile config: {e}"))?;
        (image, Some(lowering))
    } else {
        let image =
            compile_config(config_path).map_err(|e| format!("Failed to compile config: {e}"))?;
        (image, None)
    };

    // TailDrop's certificate describes a single queue. The low queue and
    // the high FIFO share the wire only in the trimming model.
    let want_taildrop = if image.trim_config().is_some() {
        eprintln!(
            "switch.trim has two queues per port. The single-queue TailDrop and SP certificates are unavailable."
        );
        false
    } else {
        image.nodes.iter().any(|node| node.kind == NodeKind::Switch)
    };
    let want_ecmp = image.has_plb()
        || lowering
            .as_ref()
            .is_some_and(|l| l.routing.policy != EcmpManifestPolicy::ShortestPath);
    let capture_request = CaptureRequest {
        taildrop: want_taildrop,
        ecmp: want_ecmp,
    };

    let (result, capture, witnesses) = if !witness_checkers.is_empty() {
        let (result, witnesses) = run_scalar_with_witnesses(&image, exclusive_horizon_ns)
            .map_err(|e| format!("Days serial witness capture failed: {e}"))?;
        let capture = if want_taildrop || want_ecmp {
            let (_, capture) =
                run_scalar_with_certificate_capture(&image, exclusive_horizon_ns, capture_request)
                    .map_err(|e| format!("Days serial certificate capture failed: {e}"))?;
            Some(capture)
        } else {
            None
        };
        (result, capture, Some(witnesses))
    } else if want_taildrop || want_ecmp {
        let (result, capture) =
            run_scalar_with_certificate_capture(&image, exclusive_horizon_ns, capture_request)
                .map_err(|e| format!("Days serial certificate capture failed: {e}"))?;
        (result, Some(capture), None)
    } else {
        let result =
            run_scalar_with_observations(&image, exclusive_horizon_ns, ObservationMode::Full)
                .map_err(|e| format!("Days serial run failed: {e}"))?;
        (result, None, None)
    };

    emit_days_outputs(
        log_path,
        &image,
        &result,
        capture.as_ref(),
        lowering.as_ref(),
        witnesses.as_ref(),
        witness_checkers.contains(&WitnessChecker::Collective),
    )?;
    Ok(image.stop_time_ns)
}

fn write_csv(path: PathBuf, content: &str) -> Result<(), String> {
    fs::write(&path, content).map_err(|e| format!("Failed to write {}: {e}", path.display()))
}

fn emit_primary(
    log_path: &Path,
    primary_traces: &mut Vec<String>,
    name: &str,
    csv: &str,
) -> Result<bool, String> {
    if !has_csv_data_row(csv) {
        return Ok(false);
    }
    write_csv(log_path.join(name), csv)?;
    primary_traces.push(name.to_string());
    Ok(true)
}

fn fmt_cert<E: std::fmt::Display>(
    label: &str,
    result: Result<String, E>,
) -> Result<String, String> {
    result.map_err(|e| format!("Failed to format {label} certificate: {e}"))
}

fn emit_days_outputs(
    log_path: &Path,
    image: &SimulationImage,
    result: &RunResult,
    capture: Option<&ScalarCertificateCapture>,
    lowering: Option<&LoweringWitnesses>,
    witnesses: Option<&ProducerWitnesses>,
    has_collective_witness_checker: bool,
) -> Result<(), String> {
    let diagnostics = result
        .diagnostics
        .as_ref()
        .ok_or_else(|| "Days serial run did not return Full diagnostics".to_string())?;
    let records = &diagnostics.mechanism_transitions;
    let mut primary = Vec::new();

    // TCP rows describe ACKs consumed and timeouts fired. A SACK sender uses
    // another rule. Never publish a partial certificate for a mixed run.
    for host in &result.host_states {
        let Some(table) = host.tcp_receivers.sack() else {
            continue;
        };
        for g in &host.generators {
            if let days_executor::FlowGeneratorKind::Tcp(tcp) = g.kind {
                if table.senders.contains_key(&g.flow)
                    && (g.feedback.arrivals != 0 || tcp.timer_generation > 1)
                {
                    if table.bbr_sender(g.flow).is_some() {
                        return Err("LeanGuard's TCP certificate does not support BBR".into());
                    }
                    return Err("LeanGuard's TCP certificate does not support SACK recovery".into());
                }
            }
        }
    }
    let tcp_csv = fmt_cert("TCP", tcp_transitions_csv(&diagnostics.tcp_transitions))?;
    let mut generators = image.host_states.iter().flat_map(|host| &host.generators);
    if generators.any(|g| {
        matches!(g.kind, days_executor::FlowGeneratorKind::Tcp(tcp)
            if matches!(tcp.control, days_executor::TcpCongestionControl::Dctcp(..)))
    }) {
        eprintln!("The TCP certificate does not describe DCTCP. Skipping tcp_events.csv.");
    } else {
        emit_primary(log_path, &mut primary, "tcp_events.csv", &tcp_csv)?;
    }

    let aqm_csv = fmt_cert(
        "AQM",
        aqm_transitions_csv(
            &diagnostics.aqm_transitions,
            &result.observed_packets,
            image.seed,
        ),
    )?;
    emit_primary(log_path, &mut primary, "aqm_events.csv", &aqm_csv)?;

    let roce_sender_csv = fmt_cert("RoCE sender", roce_sender_transitions_csv(records))?;
    let has_roce_sender = has_csv_data_row(&roce_sender_csv);
    let roce_receiver_csv = fmt_cert("RoCE receiver", roce_receiver_transitions_csv(records))?;

    let dcqcn_csv = fmt_cert("DCQCN", dcqcn_transitions_csv(records))?;
    if !emit_primary(log_path, &mut primary, "dcqcn_events.csv", &dcqcn_csv)? && has_roce_sender {
        write_csv(log_path.join("dcqcn_companion.csv"), &dcqcn_csv)?;
    }

    let pfc_csv = fmt_cert("PFC", pfc_transitions_csv(records))?;
    let has_pfc_monitor = image
        .switch_states
        .iter()
        .flat_map(|s| &s.queues)
        .any(|q| q.pfc_state().is_some());
    if !emit_primary(log_path, &mut primary, "pfc_events.csv", &pfc_csv)? && has_pfc_monitor {
        write_csv(log_path.join("pfc_companion.csv"), &pfc_csv)?;
    }

    for (name, csv) in [
        (
            "drr_events.csv",
            fmt_cert("DRR", drr_transitions_csv(records))?,
        ),
        (
            "wrr_events.csv",
            fmt_cert("WRR", wrr_transitions_csv(records))?,
        ),
        (
            "wfq_events.csv",
            fmt_cert("WFQ", wfq_transitions_csv(records, image))?,
        ),
    ] {
        emit_primary(log_path, &mut primary, name, &csv)?;
    }
    // A busy high FIFO would look like idle time with eligible SP data waiting.
    if image.trim_config().is_none() {
        let sp_csv = fmt_cert("SP", sp_transitions_csv(records, image))?;
        emit_primary(log_path, &mut primary, "sp_events.csv", &sp_csv)?;
    }

    let has_fifo_queues = image
        .switch_states
        .iter()
        .flat_map(|s| &s.queues)
        .any(|q| matches!(q.scheduler, SchedulerKind::Fifo) && q.egress_link.is_some());
    let has_fifo_records = records
        .iter()
        .any(|r| matches!(r, MechanismTransitionRecord::Fifo(_)));
    let has_taildrop_arrivals = capture.is_some_and(|c| {
        c.taildrop_events
            .iter()
            .any(|e| matches!(e, TailDropEventRecord::Arrival { .. }))
    });

    if (has_fifo_queues && has_fifo_records) || has_taildrop_arrivals {
        let fifo_csv = fmt_cert("FIFO", fifo_transitions_csv(result, image))?;
        if has_fifo_queues {
            emit_primary(log_path, &mut primary, "fifo_events.csv", &fifo_csv)?;
        } else {
            write_csv(log_path.join("taildrop_fifo.csv"), &fifo_csv)?;
        }
    }

    if let Some(capture) = capture.filter(|_| has_taildrop_arrivals) {
        let taildrop_csv = fmt_cert("TailDrop", taildrop_transitions_csv(capture, result, image))?;
        emit_primary(log_path, &mut primary, "taildrop_events.csv", &taildrop_csv)?;
    }

    if image.has_plb() {
        let plb_csv = plb::certificate(image, result, capture.ok_or("missing PLB paths")?)?;
        emit_primary(log_path, &mut primary, "plb_events.csv", &plb_csv)?;
    }

    if let (Some(capture), Some(lowering)) = (capture, lowering) {
        if lowering.routing.policy != EcmpManifestPolicy::ShortestPath
            && !capture.ecmp_tx_starts.is_empty()
        {
            let ecmp_csv = fmt_cert("ECMP", ecmp_transitions_csv(capture, result))?;
            if emit_primary(log_path, &mut primary, "ecmp_events.csv", &ecmp_csv)? {
                write_csv(
                    log_path.join("ecmp_manifest.csv"),
                    &lowering.routing.to_csv(),
                )?;
            }
        }
    }

    emit_primary(
        log_path,
        &mut primary,
        "roce_sender_events.csv",
        &roce_sender_csv,
    )?;
    emit_primary(
        log_path,
        &mut primary,
        "roce_receiver_events.csv",
        &roce_receiver_csv,
    )?;

    let mut stages = image
        .host_states
        .iter()
        .flat_map(|host| host.stages.iter().flatten());
    if stages.any(|stage| {
        matches!(stage.role, days_executor::StageRole::Collective(identity)
            if identity.rendezvous.is_some())
    }) {
        eprintln!(
            "The collective certificate does not describe clear-to-send. Skipping collective_events.csv."
        );
    } else if image.host_states.iter().any(|host| {
        host.generators.iter().zip(&host.stages).any(|(g, stage)| {
            stage.is_some()
                && (matches!(g.kind, days_executor::FlowGeneratorKind::Falcon(_))
                    || host.selective_sender(g.flow).is_some())
        })
    }) {
        eprintln!(
            "The collective certificate does not describe Falcon or selective RoCE recovery. Skipping collective_events.csv."
        );
    } else {
        match collective_transitions_csv(records, image) {
            Ok(csv) => {
                emit_primary(log_path, &mut primary, "collective_events.csv", &csv)?;
            }
            Err(CollectiveTraceError::MixedInboundTransports { .. })
                if has_collective_witness_checker => {}
            Err(e @ CollectiveTraceError::MixedInboundTransports { .. }) => {
                return Err(format!(
                    "Failed to format collective certificate: {e} (pass --witness-checker collective for mixed inbound transports)"
                ));
            }
            Err(e) => return Err(format!("Failed to format collective certificate: {e}")),
        }
    }

    trace_manifest::write_manifest_v1(log_path, primary)?;

    if let (Some(lowering), Some(witnesses)) = (lowering, witnesses) {
        let witness_dir = log_path.join("witnesses");
        fs::create_dir_all(&witness_dir).map_err(|e| {
            format!(
                "Failed to create witness directory {}: {e}",
                witness_dir.display()
            )
        })?;
        for (name, csv) in [
            ("routing", lowering.routing.to_csv()),
            ("groups", lowering.groups_csv.clone()),
            ("messages", lowering.stages_csv.clone()),
            ("rail", lowering.rail_csv.clone()),
        ] {
            write_csv(witness_dir.join(format!("{name}.csv")), &csv)?;
        }
        for (name, csv) in witnesses.tables() {
            write_csv(witness_dir.join(format!("{name}.csv")), csv)?;
        }
        if !witnesses.transport.sack.is_empty() {
            write_csv(witness_dir.join("sack.csv"), &witnesses.transport.sack)?;
        }
        for (name, csv) in [
            ("tcp_events", tcp_csv.as_str()),
            ("dcqcn", dcqcn_csv.as_str()),
            ("roce_sender", roce_sender_csv.as_str()),
            ("roce_receiver", roce_receiver_csv.as_str()),
            ("pfc", pfc_csv.as_str()),
        ] {
            write_csv(witness_dir.join(format!("{name}.csv")), csv)?;
        }
    }

    Ok(())
}

fn has_csv_data_row(csv: &str) -> bool {
    csv.lines()
        .filter(|line| !line.trim().is_empty())
        .nth(1)
        .is_some()
}

fn resolve_legacy_runner(configured: Option<&Path>) -> PathBuf {
    if let Some(path) = configured {
        return path.to_owned();
    }
    if let Some(path) = std::env::var_os("DAYS_LEGACY_RUNNER") {
        return PathBuf::from(path);
    }

    let executable_name = if cfg!(windows) {
        "days-legacy.exe"
    } else {
        "days-legacy"
    };
    std::env::current_exe()
        .ok()
        .and_then(|path| path.parent().map(|parent| parent.join(executable_name)))
        .unwrap_or_else(|| PathBuf::from(executable_name))
}

fn emit_and_exit(summary: RunSummaryV1, exit_code: i32) -> ! {
    let content = serde_json::to_string_pretty(&summary).unwrap_or_else(|e| {
        format!(
            "{{\"version\":1,\"accept\":false,\"days\":\"error\",\"days_error\":\"failed to serialize JSON: {e}\"}}"
        )
    });
    println!("{content}");
    std::process::exit(exit_code);
}

const LEGACY_TRACES: [(&str, &str); 7] = [
    ("pfc_events.csv", "legacy_pfc_check"),
    ("aqm_events.csv", "legacy_aqm_check"),
    ("dcqcn_events.csv", "legacy_dcqcn_check"),
    ("wfq_events.csv", "legacy_wfq_check"),
    ("drr_events.csv", "legacy_drr_check"),
    ("cubic_events.csv", "legacy_cubic_check"),
    ("tcp_events.csv", "days_tcp_check"),
];

const DAYS_TRACES: [&str; 15] = [
    "plb_events.csv",
    "tcp_events.csv",
    "aqm_events.csv",
    "dcqcn_events.csv",
    "pfc_events.csv",
    "drr_events.csv",
    "wrr_events.csv",
    "wfq_events.csv",
    "sp_events.csv",
    "fifo_events.csv",
    "taildrop_events.csv",
    "ecmp_events.csv",
    "roce_sender_events.csv",
    "roce_receiver_events.csv",
    "collective_events.csv",
];

fn prepare_outputs(log_path: &Path, mode: Mode) -> io::Result<fs::File> {
    if matches!(mode, Mode::CheckOnly) {
        let lock = fs::File::open(log_path)?;
        lock.try_lock_shared()?;
        return Ok(lock);
    }

    fs::create_dir_all(log_path)?;
    let lock = fs::File::open(log_path)?;
    lock.try_lock()?;

    // Refuse any non-empty directory so simulate-and-check can neither overwrite
    // existing files nor mix fresh traces with stale ones.
    if fs::read_dir(log_path)?.next().transpose()?.is_some() {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "log_path must be empty for simulate-and-check",
        ));
    }
    Ok(lock)
}

struct CheckerInvocation {
    name: &'static str,
    exe: &'static str,
    args: Vec<OsString>,
    supports_coverage: bool,
}

impl CheckerInvocation {
    fn new(name: &'static str, exe: &'static str, args: Vec<OsString>) -> Self {
        Self {
            name,
            exe,
            args,
            supports_coverage: false,
        }
    }

    fn with_coverage(mut self) -> Self {
        self.supports_coverage = true;
        self
    }
}

fn load_manifest(
    log_path: &Path,
    discovery: &mut TraceDiscoverySummary,
) -> Result<Option<TraceManifestV1>, String> {
    let path = trace_manifest::manifest_path(log_path);
    match fs::symlink_metadata(&path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("Cannot inspect {}: {e}", path.display())),
        Ok(meta) => {
            discovery.mode = TraceDiscoveryMode::Manifest;
            if !meta.is_file() {
                return Err(format!("Expected a file at {}", path.display()));
            }
            let content = fs::read_to_string(&path)
                .map_err(|e| format!("Cannot read {}: {e}", path.display()))?;
            let manifest: TraceManifestV1 = serde_json::from_str(&content)
                .map_err(|e| format!("Invalid trace manifest {}: {e}", path.display()))?;
            if manifest.version != 1 {
                return Err(format!(
                    "Unsupported trace manifest version {}",
                    manifest.version
                ));
            }
            Ok(Some(manifest))
        }
    }
}

fn collect_present_traces<'a>(
    log_path: &Path,
    candidates: &[&'a str],
    discovery: &mut TraceDiscoverySummary,
) -> Result<Vec<&'a str>, String> {
    let manifest = load_manifest(log_path, discovery)?;
    let mut present = Vec::new();
    for &name in candidates {
        if manifest
            .as_ref()
            .is_some_and(|m| !m.traces.iter().any(|t| t == name))
        {
            continue;
        }
        let path = log_path.join(name);
        let meta = match fs::symlink_metadata(&path) {
            Err(e) if manifest.is_none() && e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("Cannot inspect {}: {e}", path.display())),
            Ok(meta) => meta,
        };
        if !meta.is_file() {
            return Err(format!("Expected a trace file at {}", path.display()));
        }
        // Legacy creates zero-byte files even for disabled protocols. Only
        // explicitly listed traces and populated scan results are mains.
        if manifest.is_none() && meta.len() == 0 {
            continue;
        }
        match has_data_row(&path) {
            Ok(true) => {
                discovery.traces.push(name.to_string());
                present.push(name);
            }
            Ok(false) => return Err(format!("No data rows in {}", path.display())),
            Err(e) => return Err(format!("Cannot read {}: {e}", path.display())),
        }
    }
    Ok(present)
}

fn discover_legacy_traces(
    log_path: &Path,
    discovery: &mut TraceDiscoverySummary,
) -> Result<Vec<CheckerInvocation>, String> {
    let names: Vec<&str> = LEGACY_TRACES.iter().map(|(name, _)| *name).collect();
    let present = collect_present_traces(log_path, &names, discovery)?;
    let mut invocations = Vec::new();
    for name in &present {
        let exe = LEGACY_TRACES
            .iter()
            .find_map(|(trace, exe)| (*trace == *name).then_some(*exe))
            .unwrap();
        invocations.push(
            CheckerInvocation::new(exe, exe, vec![log_path.join(name).into_os_string()])
                .with_coverage(),
        );
        if *name == "dcqcn_events.csv" && present.contains(&"aqm_events.csv") {
            invocations.push(
                CheckerInvocation::new(
                    "legacy_aqm_dcqcn_check",
                    "legacy_aqm_dcqcn_check",
                    vec![
                        log_path.join("aqm_events.csv").into_os_string(),
                        log_path.join(name).into_os_string(),
                    ],
                )
                .with_coverage(),
            );
        }
    }
    Ok(invocations)
}

fn existing_file(path: PathBuf) -> Option<PathBuf> {
    fs::symlink_metadata(&path)
        .ok()
        .filter(|meta| meta.is_file())
        .map(|_| path)
}

fn discover_days_traces(
    log_path: &Path,
    discovery: &mut TraceDiscoverySummary,
    exclusive_horizon_ns: Option<u64>,
    stop_time_ns: Option<u64>,
    witness_checkers: &[WitnessChecker],
) -> Result<Vec<CheckerInvocation>, String> {
    let present: BTreeSet<&str> = collect_present_traces(log_path, &DAYS_TRACES, discovery)?
        .into_iter()
        .collect();
    let companion = |primary: &str, fallback: &str| {
        if present.contains(primary) {
            Some(log_path.join(primary))
        } else {
            existing_file(log_path.join(fallback))
        }
    };
    let pfc = companion("pfc_events.csv", "pfc_companion.csv");
    let dcqcn = companion("dcqcn_events.csv", "dcqcn_companion.csv");
    let fifo = companion("fifo_events.csv", "taildrop_fifo.csv");
    let ecmp_manifest = existing_file(log_path.join("ecmp_manifest.csv"));

    let mut invocations = Vec::new();
    let arg = |file: &str| log_path.join(file).into_os_string();
    let need = |opt: Option<PathBuf>, what: &str, owner: &str| {
        opt.ok_or_else(|| format!("Missing {what} for {}", log_path.join(owner).display()))
    };

    for (file, exe) in [
        ("tcp_events.csv", "days_tcp_check"),
        ("aqm_events.csv", "days_aqm_check"),
        ("dcqcn_events.csv", "days_dcqcn_check"),
    ] {
        if present.contains(file) {
            invocations.push(CheckerInvocation::new(exe, exe, vec![arg(file)]).with_coverage());
        }
    }
    for (file, mode, name, with_pfc, supports_coverage) in [
        (
            "plb_events.csv",
            "plb",
            "days_mechanisms_check:plb",
            false,
            false,
        ),
        (
            "pfc_events.csv",
            "pfc",
            "days_mechanisms_check:pfc",
            false,
            true,
        ),
        (
            "drr_events.csv",
            "drr",
            "days_mechanisms_check:drr",
            false,
            true,
        ),
        (
            "wrr_events.csv",
            "wrr",
            "days_mechanisms_check:wrr",
            false,
            true,
        ),
        (
            "wfq_events.csv",
            "wfq",
            "days_mechanisms_check:wfq",
            true,
            true,
        ),
        (
            "fifo_events.csv",
            "fifo",
            "days_mechanisms_check:fifo",
            true,
            false,
        ),
    ] {
        if present.contains(file) {
            let mut args = vec![mode.into(), arg(file)];
            if with_pfc {
                if let Some(pfc) = &pfc {
                    args.push(pfc.clone().into());
                }
            }
            let inv = CheckerInvocation::new(name, "days_mechanisms_check", args);
            invocations.push(if supports_coverage {
                inv.with_coverage()
            } else {
                inv
            });
        }
    }
    if present.contains("sp_events.csv") {
        invocations.push(
            CheckerInvocation::new("days_sp_check", "days_sp_check", vec![arg("sp_events.csv")])
                .with_coverage(),
        );
    }
    if present.contains("taildrop_events.csv") {
        let fifo = need(fifo, "FIFO companion", "taildrop_events.csv")?;
        let mut args = vec![
            "taildrop".into(),
            arg("taildrop_events.csv"),
            "--fifo".into(),
            fifo.into(),
        ];
        if let Some(pfc) = &pfc {
            args.push("--pfc".into());
            args.push(pfc.clone().into());
        }
        invocations.push(CheckerInvocation::new(
            "days_mechanisms_check:taildrop",
            "days_mechanisms_check",
            args,
        ));
    }
    if present.contains("ecmp_events.csv") {
        let manifest = need(ecmp_manifest, "ecmp_manifest.csv", "ecmp_events.csv")?;
        invocations.push(CheckerInvocation::new(
            "days_mechanisms_check:ecmp",
            "days_mechanisms_check",
            vec!["ecmp".into(), arg("ecmp_events.csv"), manifest.into()],
        ));
    }
    let has_roce_sender = present.contains("roce_sender_events.csv");
    let has_roce_receiver = present.contains("roce_receiver_events.csv");
    if has_roce_sender {
        let dcqcn = need(dcqcn, "DCQCN companion", "roce_sender_events.csv")?;
        let (mode, name) = if has_roce_receiver {
            ("trace", "days_roce_check:trace")
        } else {
            ("sender", "days_roce_check:sender")
        };
        let mut args = vec![mode.into(), arg("roce_sender_events.csv")];
        if has_roce_receiver {
            args.push(arg("roce_receiver_events.csv"));
        }
        args.push(dcqcn.into());
        if let Some(horizon) = exclusive_horizon_ns {
            args.extend(["--horizon-ns".into(), horizon.to_string().into()]);
        }
        if has_roce_receiver && present.contains("collective_events.csv") {
            args.extend(["--collective".into(), arg("collective_events.csv")]);
        }
        if let Some(stop) = stop_time_ns {
            args.push(stop.to_string().into());
        }
        invocations.push(CheckerInvocation::new(name, "days_roce_check", args));
    } else if has_roce_receiver {
        invocations.push(CheckerInvocation::new(
            "days_roce_check:receiver",
            "days_roce_check",
            vec!["receiver".into(), arg("roce_receiver_events.csv")],
        ));
    }
    if present.contains("collective_events.csv") {
        invocations.push(CheckerInvocation::new(
            "days_collective_check",
            "days_collective_check",
            vec![arg("collective_events.csv")],
        ));
    }

    if !witness_checkers.is_empty() {
        let witness_dir = log_path.join("witnesses");
        let meta = fs::symlink_metadata(&witness_dir)
            .map_err(|e| format!("Cannot inspect {}: {e}", witness_dir.display()))?;
        if !meta.is_dir() {
            return Err(format!(
                "Expected witness directory at {}",
                witness_dir.display()
            ));
        }
        discovery.traces.push("witnesses".to_string());
        for checker in witness_checkers {
            match checker {
                WitnessChecker::Replay => {
                    let routing =
                        existing_file(witness_dir.join("routing.csv")).ok_or_else(|| {
                            format!(
                                "Missing routing manifest at {}",
                                witness_dir.join("routing.csv").display()
                            )
                        })?;
                    invocations.push(CheckerInvocation::new(
                        "days_mechanisms_check:replay",
                        "days_mechanisms_check",
                        vec!["replay".into(), routing.into(), witness_dir.clone().into()],
                    ));
                }
                WitnessChecker::Roce => invocations.push(CheckerInvocation::new(
                    "days_roce_check:witnesses",
                    "days_roce_check",
                    vec!["witnesses".into(), witness_dir.clone().into()],
                )),
                WitnessChecker::Collective => invocations.push(CheckerInvocation::new(
                    "days_collective_check:witnesses",
                    "days_collective_check",
                    vec!["witnesses".into(), witness_dir.clone().into()],
                )),
                WitnessChecker::Schema => invocations.push(CheckerInvocation::new(
                    "days_witness_schema",
                    "days_witness_schema",
                    vec![witness_dir.clone().into()],
                )),
                WitnessChecker::All => {}
            }
        }
    }

    Ok(invocations)
}

// Like the Lean CSV readers, skip blank lines. Leave schema and row
// validation to the checker, and stop as soon as the first row is present.
fn has_data_row(path: &Path) -> io::Result<bool> {
    let mut header = false;
    for line in BufReader::with_capacity(512, fs::File::open(path)?).lines() {
        if !line?.trim().is_empty() {
            if header {
                return Ok(true);
            }
            header = true;
        }
    }
    Ok(false)
}

fn run_checker(
    checker_dir: &Path,
    inv: CheckerInvocation,
    coverage_dir: Option<&Path>,
) -> CheckerResult {
    let CheckerInvocation {
        name,
        exe,
        args,
        supports_coverage,
    } = inv;

    let exe_path = checker_dir.join(exe);
    let mut argv = std::iter::once(exe_path.display().to_string())
        .chain(args.iter().map(|a| a.to_string_lossy().into_owned()))
        .collect::<Vec<_>>();
    let coverage_path = coverage_dir
        .filter(|_| supports_coverage)
        .map(|dir| dir.join(format!("{}_coverage.json", name.replace(':', "_"))));
    if let Some(path) = &coverage_path {
        argv.push("--coverage-out".to_string());
        argv.push(path.display().to_string());
    }
    let mut result = CheckerResult {
        checker: name.to_string(),
        argv,
        status: CheckerStatus::Error,
        exit_code: None,
        stdout: String::new(),
        stderr: String::new(),
        runtime_ms: None,
        coverage_path: coverage_path.as_ref().map(|p| p.display().to_string()),
        coverage: None,
        stats: None,
    };
    if !exe_path.exists() {
        result.status = CheckerStatus::MissingChecker;
        result.stderr = format!("Missing checker binary: {}", exe_path.display());
        return result;
    }

    let mut cmd = Command::new(&exe_path);
    cmd.args(args);
    if let Some(path) = &coverage_path {
        cmd.arg("--coverage-out").arg(path);
    }
    let started = Instant::now();
    let output = match cmd.output() {
        Ok(output) => output,
        Err(e) => {
            result.stderr = format!("Failed to execute checker: {e}");
            return result;
        }
    };
    result.runtime_ms = Some(started.elapsed().as_secs_f64() * 1000.0);
    result.stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    result.stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    result.exit_code = output.status.code();
    result.status = match result.exit_code {
        Some(0) => CheckerStatus::Accept,
        Some(1) => CheckerStatus::Reject,
        _ => CheckerStatus::Error,
    };
    if let Some(path) = coverage_path {
        let accepted = output.status.success();
        match read_coverage_points(&path, name, exe, accepted) {
            Some((points, stats)) => {
                result.coverage = Some(points);
                result.stats = stats;
            }
            None if accepted => {
                result.status = CheckerStatus::Error;
                result.stderr.push_str(&format!(
                    "Missing or invalid coverage report: {}",
                    path.display()
                ));
            }
            // Preserve the original checker diagnostic on failure.
            None => {}
        }
    }
    result
}

fn read_coverage_points(
    path: &Path,
    checker_id: &str,
    exe: &str,
    accepted: bool,
) -> Option<(Vec<String>, Option<CoverageStats>)> {
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum CoverageFile {
        Points(Vec<String>),
        Report {
            checker: Option<String>,
            accept: Option<bool>,
            cover: Vec<String>,
            stats: Option<CoverageStats>,
        },
    }

    let content = fs::read_to_string(path).ok()?;
    let (mut points, stats) = match serde_json::from_str(&content).ok()? {
        CoverageFile::Points(points) => (points, None),
        CoverageFile::Report {
            checker,
            accept,
            cover,
            stats,
        } => {
            if checker.is_some_and(|name| name != checker_id && name != exe)
                || accept.is_some_and(|status| status != accepted)
                || (accepted
                    && stats
                        .as_ref()
                        .is_some_and(|s| s.processed_rows == 0 || s.rows != s.processed_rows))
            {
                return None;
            }
            (cover, stats)
        }
    };
    points.retain(|p| !p.trim().is_empty());
    points.sort();
    points.dedup();
    Some((points, stats))
}

fn aggregate_coverage(results: &[CheckerResult]) -> Option<CoverageSummary> {
    let mut union = BTreeSet::new();
    let mut per_checker = BTreeMap::new();

    for result in results {
        if let Some(coverage) = &result.coverage {
            if coverage.is_empty() {
                continue;
            }
            union.extend(coverage.iter().cloned());
            per_checker.insert(result.checker.clone(), coverage.clone());
        }
    }

    if union.is_empty() {
        return None;
    }

    Some(CoverageSummary {
        union: union.into_iter().collect(),
        per_checker,
    })
}

fn required_features_hint(config: &toml::Value) -> String {
    let mut features = Vec::new();

    if config
        .get("flow")
        .and_then(|v| v.as_array())
        .is_some_and(|flows| {
            flows.iter().any(|flow| {
                flow.get("flow_type")
                    .and_then(|v| v.as_str())
                    .is_some_and(|t| t.eq_ignore_ascii_case("dcqcn"))
            })
        })
    {
        features.push("dcqcn");
    }

    if config
        .get("flow_set")
        .and_then(|v| v.as_array())
        .is_some_and(|flows| {
            flows.iter().any(|flow| {
                flow.get("flow_type")
                    .and_then(|v| v.as_str())
                    .is_some_and(|t| t.eq_ignore_ascii_case("dcqcn"))
            })
        })
    {
        features.push("dcqcn");
    }

    if config
        .get("link")
        .and_then(|v| v.get("mode"))
        .and_then(|v| v.as_str())
        .is_some_and(|m| m.eq_ignore_ascii_case("pfc"))
    {
        features.push("l2_pfc");
    }

    if features.is_empty() {
        return String::new();
    }

    features.sort();
    features.dedup();

    format!("`--features {}`", features.join(","))
}

#[cfg(test)]
mod tests {
    use super::read_coverage_points;

    #[test]
    fn coverage_report_object_extracts_sorted_unique_coverpoints() {
        let directory = tempfile::tempdir().expect("tempdir");
        let path = directory.path().join("coverage.json");
        std::fs::write(
            &path,
            r#"{"checker":"days_tcp_check","accept":true,"cover":["reno_timeout","reno_new_ack","reno_timeout"],"stats":{"rows":3,"processed_rows":3}}"#,
        )
        .expect("write coverage report");

        assert_eq!(
            read_coverage_points(&path, "days_tcp_check", "days_tcp_check", true)
                .map(|(points, _)| points),
            Some(vec!["reno_new_ack".to_string(), "reno_timeout".to_string()])
        );
    }
}

#[cfg(test)]
#[test]
fn tcp_certificate_requires_the_cumulative_ack_rule() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("input.toml");
    let run = |text: &str| {
        fs::write(&path, text).unwrap();
        run_days_and_emit(&path, &toml::from_str(text).unwrap(), dir.path(), None, &[])
    };
    let example = include_str!("../../configs/tcp_sack.toml");
    let message = run(example).unwrap_err();
    assert!(
        message.contains("TCP") && message.contains("SACK"),
        "{message}"
    );
    let bbr = example.replacen("\"Reno\"", "\"BBR\"", 1);
    let message = run(&bbr).unwrap_err();
    assert!(
        message.contains("TCP") && message.contains("BBR"),
        "{message}"
    );
    run(&example.replace("sack = true", "")).unwrap();
    assert!(dir.path().join("tcp_events.csv").exists());
}

#[cfg(test)]
#[test]
fn only_the_plb_certificate_refuses_falcon() {
    let run = |text: &str| {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("input.toml");
        fs::write(&path, text).unwrap();
        let config = toml::from_str(text).unwrap();
        run_days_and_emit(&path, &config, dir.path(), None, &[])?;
        assert!(dir.path().join("taildrop_events.csv").exists());
        Ok::<_, String>(dir.path().join("plb_events.csv").exists())
    };
    let message = run(include_str!("../../tests/falcon/plb.toml")).unwrap_err();
    assert!(
        message.contains("PLB") && message.contains("Falcon"),
        "{message}"
    );
    assert!(!run(include_str!("../../configs/roce/falcon.toml")).unwrap());
    assert!(run(include_str!("../../configs/roce/plb.toml")).unwrap());
}
