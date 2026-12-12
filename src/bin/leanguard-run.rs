use clap::{Parser, ValueEnum};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::Command;

use days::utils::trace_manifest::{self, TraceManifestV1};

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

    #[arg(long, value_enum, default_value_t = Mode::SimulateAndCheck)]
    mode: Mode,

    #[arg(long, default_value = "lean/.lake/build/bin")]
    checker_dir: PathBuf,

    #[arg(long, default_value_t = false)]
    allow_nondeterministic: bool,

    /// Path to the separately built legacy engine used for trace generation.
    #[arg(long)]
    legacy_runner: Option<PathBuf>,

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

    let log_path = config_toml
        .get("log_path")
        .and_then(|v| v.as_str())
        .unwrap_or("./output");
    summary.log_path = log_path.to_string();
    let log_path = PathBuf::from(log_path);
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

    let invocations = match discover_traces(&log_path, &mut summary.trace_discovery) {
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

const TRACES: [(&str, &str); 7] = [
    ("pfc_events.csv", "legacy_pfc_check"),
    ("aqm_events.csv", "legacy_aqm_check"),
    ("dcqcn_events.csv", "legacy_dcqcn_check"),
    ("wfq_events.csv", "legacy_wfq_check"),
    ("drr_events.csv", "legacy_drr_check"),
    ("cubic_events.csv", "legacy_cubic_check"),
    ("tcp_events.csv", "days_tcp_check"),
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

    // log_path can be ".". Only move files this runner might discover.
    // Preserve old evidence without trusting timestamps or deleting user data.
    let mut previous = None;
    for name in TRACES
        .iter()
        .map(|&(name, _)| name)
        .chain([trace_manifest::TRACE_MANIFEST_FILENAME])
    {
        let path = log_path.join(name);
        match fs::symlink_metadata(&path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e),
            Ok(meta) if meta.is_dir() => {
                return Err(io::Error::other(format!(
                    "{} is a directory",
                    path.display()
                )));
            }
            Ok(_) => {}
        }
        if previous.is_none() {
            let dir = log_path.join(format!(
                ".leanguard-previous-{:016x}",
                rand::random::<u64>()
            ));
            fs::create_dir(&dir)?;
            previous = Some(dir);
        }
        fs::rename(&path, previous.as_ref().unwrap().join(name))?;
    }
    Ok(lock)
}

struct CheckerInvocation {
    exe: &'static str,
    args: Vec<PathBuf>,
}

fn discover_traces(
    log_path: &Path,
    discovery: &mut TraceDiscoverySummary,
) -> Result<Vec<CheckerInvocation>, String> {
    let path = trace_manifest::manifest_path(log_path);
    let manifest = match fs::symlink_metadata(&path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(format!("Cannot inspect {}: {e}", path.display())),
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
            Some(manifest)
        }
    };

    let mut invocations = Vec::new();
    for (name, exe) in TRACES {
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
            Ok(true) => discovery.traces.push(name.to_string()),
            Ok(false) => return Err(format!("No data rows in {}", path.display())),
            Err(e) => return Err(format!("Cannot read {}: {e}", path.display())),
        }
        invocations.push(CheckerInvocation {
            exe,
            args: vec![path],
        });
        if name == "dcqcn_events.csv" && discovery.traces.iter().any(|t| t == "aqm_events.csv") {
            invocations.push(CheckerInvocation {
                exe: "legacy_aqm_dcqcn_check",
                args: vec![log_path.join("aqm_events.csv"), log_path.join(name)],
            });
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
    let CheckerInvocation { exe, args } = inv;

    let exe_path = checker_dir.join(exe);
    let mut argv = std::iter::once(exe_path.display().to_string())
        .chain(args.iter().map(|p| p.display().to_string()))
        .collect::<Vec<_>>();
    let coverage_path = coverage_dir.map(|dir| dir.join(format!("{exe}_coverage.json")));
    if let Some(path) = &coverage_path {
        argv.push("--coverage-out".to_string());
        argv.push(path.display().to_string());
    }
    let mut result = CheckerResult {
        checker: exe.to_string(),
        argv,
        status: CheckerStatus::Error,
        exit_code: None,
        stdout: String::new(),
        stderr: String::new(),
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
    let output = match cmd.output() {
        Ok(output) => output,
        Err(e) => {
            result.stderr = format!("Failed to execute checker: {e}");
            return result;
        }
    };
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
        match read_coverage_points(&path, exe, accepted) {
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
            if checker.is_some_and(|name| name != exe)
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
            read_coverage_points(&path, "days_tcp_check", true).map(|(points, _)| points),
            Some(vec!["reno_new_ack".to_string(), "reno_timeout".to_string()])
        );
    }
}
