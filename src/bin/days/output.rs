//! Optional run artifacts. Only the short machine records are retained in memory.
use std::collections::BTreeMap;
use std::fmt::{self, Debug, Write as _};
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::time::SystemTime;

use serde_json::json;
use tempfile::NamedTempFile;

use super::{Cli, FNV1A64_OFFSET_BASIS, FNV1A64_PRIME, Fingerprint};

/// The names of the files that `--observe full` can write beside `state.txt` and `summary.json`.
const CSV_FILES: [&str; 15] = [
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

impl Fingerprint {
    const EMPTY: Self = Self {
        bytes: 0,
        fnv1a64: FNV1A64_OFFSET_BASIS,
    };

    fn append(&mut self, bytes: &[u8]) -> fmt::Result {
        self.bytes = self
            .bytes
            .checked_add(bytes.len() as u64)
            .ok_or(fmt::Error)?;
        self.fnv1a64 = bytes.iter().fold(self.fnv1a64, |hash, &byte| {
            (hash ^ u64::from(byte)).wrapping_mul(FNV1A64_PRIME)
        });
        Ok(())
    }
}

// Keep hash-only runs on the direct formatter path, without an I/O adapter.
impl fmt::Write for Fingerprint {
    fn write_str(&mut self, value: &str) -> fmt::Result {
        self.append(value.as_bytes())
    }
}

struct FingerprintWriter<W> {
    sink: W,
    hash: Fingerprint,
}

impl<W: Write> Write for FingerprintWriter<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.sink.write_all(bytes)?;
        self.hash
            .append(bytes)
            .map_err(|_| io::Error::other("state length exceeds u64"))?;
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.sink.flush()
    }
}

fn render(value: &impl Debug, sink: impl Write) -> io::Result<Fingerprint> {
    let mut writer = FingerprintWriter {
        sink,
        hash: Fingerprint::EMPTY,
    };
    write!(writer, "{value:#?}")?;
    writer.flush()?;
    Ok(writer.hash)
}

pub(super) fn fingerprint(value: &impl Debug) -> Fingerprint {
    let mut hash = Fingerprint::EMPTY;
    write!(hash, "{value:#?}").expect("debug serialization length must fit in u64");
    hash
}

struct CsvFile {
    file: NamedTempFile,
    records: usize,
    bytes: u64,
}

pub(super) struct Output<'a> {
    pub(super) cli: &'a Cli,
    started: Option<SystemTime>,
    records: Vec<BTreeMap<String, String>>,
    state: Option<NamedTempFile>,
    csvs: BTreeMap<&'static str, CsvFile>,
    omitted: BTreeMap<&'static str, String>,
}

impl<'a> Output<'a> {
    pub fn new(cli: &'a Cli) -> Result<Self, String> {
        if let Some(dir) = &cli.output {
            std::fs::create_dir_all(dir)
                .map_err(|e| format!("cannot create {}: {e}", dir.display()))?;
            if !cli.force
                && dir
                    .read_dir()
                    .map_err(|e| format!("cannot read {}: {e}", dir.display()))?
                    .next()
                    .is_some()
            {
                return Err(format!(
                    "{} is not empty (use --force to replace results)",
                    dir.display()
                ));
            }
        }
        Ok(Self {
            cli,
            started: cli.output.as_ref().map(|_| SystemTime::now()),
            records: Vec::new(),
            state: None,
            csvs: BTreeMap::new(),
            omitted: BTreeMap::new(),
        })
    }

    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    pub fn check_snapshot(&self, path: &Path) -> Result<(), String> {
        if let (Some(dir), Some(name), Some(parent)) =
            (&self.cli.output, path.file_name(), path.parent())
        {
            let parent = if parent.as_os_str().is_empty() {
                Path::new(".")
            } else {
                parent
            };
            if dir.canonicalize().ok() == parent.canonicalize().ok()
                && ["state.txt", "summary.json"]
                    .into_iter()
                    .chain(CSV_FILES)
                    .any(|file| name.eq_ignore_ascii_case(file))
            {
                return Err(format!(
                    "--dump-capacity-warm-start conflicts with {}",
                    path.display()
                ));
            }
        }
        Ok(())
    }

    pub fn record(&mut self, line: fmt::Arguments<'_>) {
        if self.cli.output.is_none() {
            println!("{line}");
            return;
        }
        let line = line.to_string();
        println!("{line}");
        self.records.push(fields(self.cli, &line));
    }

    pub fn fingerprint(&mut self, value: &impl Debug) -> Result<Fingerprint, String> {
        let Some(dir) = &self.cli.output else {
            return Ok(fingerprint(value));
        };
        if self.state.is_some() {
            // CPU repetitions still emit their own independent fingerprints.
            return Ok(fingerprint(value));
        }
        let (file, hash) = write_state(dir, value)
            .map_err(|e| format!("failed to write {}: {e}", dir.join("state.txt").display()))?;
        self.state = Some(file);
        Ok(hash)
    }

    pub fn omit(&mut self, name: &'static str, reason: String) {
        if !self.cli.quiet {
            eprintln!("Skipping {name} because {reason}");
        }
        self.omitted.insert(name, reason);
    }

    pub fn first_result(&self) -> bool {
        self.state.is_none()
    }

    pub fn csv(
        &mut self,
        name: &'static str,
        records: usize,
        write: impl FnOnce(&mut std::fs::File) -> io::Result<()>,
    ) -> Result<(), String> {
        debug_assert!(CSV_FILES.contains(&name), "{name} is not in CSV_FILES");
        let dir = self
            .cli
            .output
            .as_ref()
            .expect("full observation requires --output");
        let stage = || -> io::Result<CsvFile> {
            let mut file = NamedTempFile::new_in(dir)?;
            write(file.as_file_mut())?;
            let bytes = file.as_file().metadata()?.len();
            Ok(CsvFile {
                file,
                records,
                bytes,
            })
        };
        let csv =
            stage().map_err(|e| format!("failed to write {}: {e}", dir.join(name).display()))?;
        self.csvs.insert(name, csv);
        Ok(())
    }

    pub fn finish(self, scenario_sha256: Option<String>, simulated_ns: u64) -> io::Result<()> {
        let Some(dir) = &self.cli.output else {
            return Ok(());
        };
        // Check the whole set before replacing any member of an earlier run.
        for name in ["state.txt", "summary.json"]
            .into_iter()
            .chain(self.csvs.keys().copied())
        {
            let path = dir.join(name);
            if path.is_dir() || (!self.cli.force && path.try_exists()?) {
                return Err(io::Error::other(format!(
                    "cannot replace {}",
                    path.display()
                )));
            }
        }
        let unix_ns = |t: SystemTime| {
            t.duration_since(SystemTime::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        };
        let mut summary = NamedTempFile::new_in(dir)?;
        let args: Vec<_> = std::env::args_os()
            .skip(1)
            .map(|arg| arg.to_string_lossy().into_owned())
            .collect();
        let mut metadata = json!({
            "scenario": self.cli.config,
            "scenario_sha256": scenario_sha256,
            "engine": self.cli.engine_name(),
            "options": args,
            "git_revision": option_env!("DAYS_GIT_REVISION"),
            "started_unix_ns": unix_ns(self.started.unwrap()),
            "finished_unix_ns": unix_ns(SystemTime::now()),
            "records": self.records,
        });
        if self.cli.observe.is_some() {
            if !self.omitted.is_empty() {
                metadata["omitted"] = json!(self.omitted);
            }
            metadata["observation_mode"] = json!("Full");
            metadata["simulated_ns"] = json!(simulated_ns);
            for (&name, csv) in &self.csvs {
                metadata["files"][name] = json!({"records": csv.records, "bytes": csv.bytes});
            }
        }
        writeln!(summary, "{metadata:#}")?;
        // Never truncate an existing file through a symlink, or publish a partial state.
        let publish = |file: NamedTempFile, name: &str| -> io::Result<()> {
            if self.cli.force {
                file.persist(dir.join(name))?;
            } else {
                file.persist_noclobber(dir.join(name))?;
            }
            Ok(())
        };
        // A file of an earlier run that this run does not write would read as its own.
        for name in CSV_FILES {
            let path = dir.join(name);
            if self.cli.force && !self.csvs.contains_key(name) && !path.is_dir() {
                match std::fs::remove_file(path) {
                    Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
                    _ => {}
                }
            }
        }
        publish(
            self.state.expect("successful run produces a result"),
            "state.txt",
        )?;
        for (name, csv) in self.csvs {
            publish(csv.file, name)?;
            if !self.cli.quiet {
                eprintln!("  {name}  {} records, {} bytes", csv.records, csv.bytes);
            }
        }
        publish(summary, "summary.json")
    }
}

fn write_state(dir: &Path, value: &impl Debug) -> io::Result<(NamedTempFile, Fingerprint)> {
    let mut file = NamedTempFile::new_in(dir)?;
    let hash = render(value, BufWriter::with_capacity(256 * 1024, &mut file))?;
    let written = file.as_file().metadata()?.len();
    if written != hash.bytes {
        return Err(io::Error::other(format!(
            "wrote {written} bytes, expected {}",
            hash.bytes
        )));
    }
    Ok((file, hash))
}

// Keep the original strings, including decimal precision, hexadecimal leading
// zeros and Debug values. Paths can themselves contain spaces and '='.
fn fields(cli: &Cli, mut line: &str) -> BTreeMap<String, String> {
    let mut values = BTreeMap::new();
    while let Some((key, rest)) = line.split_once('=') {
        let path = match key {
            "config" | "fixture" => Some(&cli.config),
            "capacity_warm_start" => cli.capacity_warm_start.as_ref(),
            "dump_capacity_warm_start" | "path" => cli.dump_capacity_warm_start.as_ref(),
            _ => None,
        };
        let end = match key {
            "capacity_caps" => rest.find(" max_capacity_retries="),
            "retry_trace" => rest.find(" same_time_continuations="),
            "trace" => rest.rfind(" trace_sha256="),
            _ => path
                .map(|p| p.to_string_lossy().len())
                .or_else(|| rest.find(' ')),
        }
        .unwrap_or(rest.len());
        let (value, tail) = rest.split_at(end);
        values.insert(key.to_owned(), value.to_owned());
        line = tail.trim_start();
    }
    values
}
