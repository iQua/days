//! Optional run artifacts. Only the short machine records are retained in memory.
use std::collections::BTreeMap;
use std::fmt::{self, Debug, Write as _};
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::time::SystemTime;

use serde_json::json;
use tempfile::NamedTempFile;

use super::{Cli, FNV1A64_OFFSET_BASIS, FNV1A64_PRIME, Fingerprint};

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

pub(super) struct Output<'a> {
    pub(super) cli: &'a Cli,
    started: Option<SystemTime>,
    records: Vec<BTreeMap<String, String>>,
    state: Option<NamedTempFile>,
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
        })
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

    pub fn finish(self, scenario_sha256: Option<String>) -> io::Result<()> {
        let Some(dir) = &self.cli.output else {
            return Ok(());
        };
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
        let metadata = json!({
            "scenario": self.cli.config,
            "scenario_sha256": scenario_sha256,
            "engine": self.cli.engine_name(),
            "options": args,
            "git_revision": option_env!("DAYS_GIT_REVISION"),
            "started_unix_ns": unix_ns(self.started.unwrap()),
            "finished_unix_ns": unix_ns(SystemTime::now()),
            "records": self.records,
        });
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
        publish(
            self.state.expect("successful run produces a result"),
            "state.txt",
        )?;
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
