pub(crate) const LIVE_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(5);

mod dictionary;
mod live;
pub mod wire;
mod witness;

#[cfg(test)]
#[path = "../../viz/golden/conformance.rs"]
mod conformance;

use std::fmt::{self, Write};
use std::io::Write as _;
use std::path::Path;

use days::scenario::compile_config_validated;
use days::topos::route::RouteWorkers;
use days_executor::{
    CpuConfig, CpuRoundRecords, ScalarRoundRun, SimulationImage, run_cpu, run_scalar_rounds,
};
use wire::{Body, Encoder, End, Header, Record, Round, Sample};

// Never append a diagnostic to binary stdout or wait for a stalled reader.
// The CLI keeps stderr nonblocking throughout the command, including errors.
pub(crate) fn diagnostic(message: fmt::Arguments<'_>) {
    let mut stderr = std::io::stderr();
    #[cfg(unix)]
    {
        use rustix::event::{PollFd, PollFlags, poll};
        use rustix::fs::{OFlags, fcntl_getfl, fstat};
        if !fcntl_getfl(&stderr).is_ok_and(|f| f.contains(OFlags::NONBLOCK)) {
            return;
        }
        let mut fds = [PollFd::new(&stderr, PollFlags::OUT)];
        if !matches!(poll(&mut fds, Some(&Default::default())), Ok(1))
            || !fds[0].revents().contains(PollFlags::OUT)
        {
            return;
        }
        if let (Ok(out), Ok(err)) = (fstat(std::io::stdout()), fstat(&stderr)) {
            if out.st_dev == err.st_dev
                && out.st_ino == err.st_ino
                && !std::io::IsTerminal::is_terminal(&stderr)
            {
                return;
            }
        }
    }
    let _ = writeln!(stderr, "{message}");
}

#[derive(Clone, Copy, Debug)]
pub enum Backend {
    Scalar,
    Cpu(usize),
    Metal,
}

pub enum Source {
    Offline(Backend),
    /// Exact per-round v1. Zero host headroom leaves the tap closed.
    Live {
        workers: usize,
        pages: usize,
        tap_headroom_bytes: usize,
    },
    /// Sampled CPU windows, DVIZ v2.
    Windows {
        workers: usize,
        pages: usize,
        tap_headroom_bytes: usize,
    },
}

struct Fingerprint {
    bytes: u64,
    hash: u64,
}

impl fmt::Write for Fingerprint {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.bytes = self.bytes.checked_add(s.len() as u64).ok_or(fmt::Error)?;
        self.hash = wire::feed(self.hash, s.as_bytes());
        Ok(())
    }
}

fn fingerprint(value: &impl fmt::Debug) -> Result<Fingerprint, String> {
    let mut fp = Fingerprint {
        bytes: 0,
        hash: wire::OFFSET,
    };
    write!(&mut fp, "{value:#?}").map_err(|_| "fingerprint length overflow")?;
    Ok(fp)
}

impl Backend {
    fn run(
        self,
        image: &SimulationImage,
        cut: Option<u64>,
    ) -> Result<(ScalarRoundRun, u32), String> {
        match self {
            Self::Scalar => run_scalar_rounds(image, cut)
                .map(|run| (run, 0))
                .map_err(|e| e.to_string()),
            Self::Cpu(workers) => {
                let config = CpuConfig {
                    workers,
                    round_records: CpuRoundRecords::PerRound,
                    ..Default::default()
                };
                let run = run_cpu(image, cut, config).map_err(|e| e.to_string())?;
                let rounds = run.rounds().iter().map(|r| r.semantic.clone()).collect();
                Ok((
                    ScalarRoundRun {
                        result: run.result,
                        rounds,
                    },
                    0,
                ))
            }
            #[cfg(all(feature = "metal", target_vendor = "apple"))]
            Self::Metal => {
                use days_executor::{MetalConfig, MetalExecutor, ObservationMode};
                let config = MetalConfig {
                    capacity_caps: days::STOCK_CAPACITY_CAPS,
                    ..Default::default()
                };
                let executor = MetalExecutor::new()
                    .map_err(|e| format!("Metal initialization failed: {e:?}"))?;
                let run = executor
                    .run_with_observations(image, cut, config, ObservationMode::Summary)
                    .map_err(|e| format!("Metal run failed: {e:?}"))?;
                // Metal provides the actual endpoint, but no per-round windows.
                // Only join Scalar windows after checking the entire result.
                let scalar = run_scalar_rounds(image, cut).map_err(|e| e.to_string())?;
                if scalar.result != run.result || scalar.rounds.len() as u64 != run.rounds {
                    return Err("Metal and round Scalar differ in Summary or round count".into());
                }
                let attempt = u32::try_from(run.capacity_retry_trace.len())
                    .map_err(|_| "attempt overflow")?;
                Ok((
                    ScalarRoundRun {
                        result: run.result,
                        rounds: scalar.rounds,
                    },
                    attempt,
                ))
            }
            #[cfg(not(all(feature = "metal", target_vendor = "apple")))]
            Self::Metal => {
                Err("Metal recording requires an Apple build with --features viz,metal".into())
            }
        }
    }
}

// Reduce complete directional rows. The witnesses already checked each link's
// byte bound, including those hidden by a mixed-unit group.
fn project(groups: &[Vec<u32>], links: Vec<Sample>) -> Result<Vec<Sample>, String> {
    if groups.is_empty() {
        return Ok(links);
    }
    groups
        .iter()
        .map(|group| {
            let mut row = Sample::default();
            for &i in group {
                let x = links[i as usize];
                row.busy = row.busy.max(x.busy);
                row.wait = row.wait.max(x.wait);
                row.paused |= x.paused;
                row.marks = row
                    .marks
                    .checked_add(x.marks)
                    .ok_or("group mark overflow")?;
                row.xoff = row.xoff.checked_add(x.xoff).ok_or("group XOFF overflow")?;
                row.xon = row.xon.checked_add(x.xon).ok_or("group XON overflow")?;
            }
            Ok(row)
        })
        .collect()
}

pub const RECORDING_LIMIT: usize = 64 << 20;

fn prepare(
    path: &Path,
    cut: Option<u64>,
    focus: Option<u64>,
    backend: Backend,
) -> Result<(days_executor::ValidatedImage, wire::Dict), String> {
    let validation = match backend {
        Backend::Metal => days_executor::Backend::Metal,
        _ => days_executor::Backend::Scalar,
    };
    let config = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
    let image = lower_snapshot(path, &config, validation)
        .map_err(|e| format!("cannot lower {}: {e}", path.display()))?;
    let end = (u128::from(image.stop_time_ns) + 1).min(cut.map_or(1u128 << 64, u128::from));
    let fp = fingerprint(&*image)?;
    let windows = if matches!(backend, Backend::Cpu(_)) {
        2
    } else {
        1
    };
    let d = dictionary::dictionary(&config, &image, windows, end, fp.bytes, fp.hash, focus)?;
    Ok((image, d))
}

impl Source {
    pub fn record(
        &self,
        path: &Path,
        cut: Option<u64>,
        focus: Option<u64>,
        run_id: u64,
    ) -> Result<Vec<u8>, String> {
        let Self::Offline(backend) = self else {
            // A CPU run has one attempt. Keep it private until the validated END.
            let mut saved =
                self.stream_into(path, cut, focus, run_id, Vec::new(), |saved, frame| {
                    if frame.len() > RECORDING_LIMIT - saved.len() {
                        return Err(std::io::ErrorKind::FileTooLarge.into());
                    }
                    let required = saved.len() + frame.len();
                    if required > saved.capacity() {
                        // The limit is a power of two. Cap growth as well as length.
                        saved
                            .try_reserve_exact(required.next_power_of_two() - saved.len())
                            .map_err(|_| std::io::ErrorKind::OutOfMemory)?;
                    }
                    saved.extend_from_slice(frame);
                    Ok(())
                })?;
            // Only the validated winner reaches this point. DVIZ flags
            // are per record, even when the writer combined several.
            let mut rest = saved.as_mut_slice();
            while !rest.is_empty() {
                rest[7] = 0;
                let len = u32::from_le_bytes(rest[8..12].try_into().unwrap()) as usize;
                rest = &mut rest[len..];
            }
            return Ok(saved);
        };
        let (image, d) = prepare(path, cut, focus, *backend)?;
        let full_event_limit = witness::full_event_limit(&image)?;
        let (run, attempt) = backend.run(&image, cut)?;
        let mut header = Header {
            flags: 0,
            attempt,
            run_id,
            seq: 0,
        };
        let mut enc = Encoder::default();
        let dict = Record {
            header,
            body: Body::Dict(d),
        };
        let mut bytes = enc.encode(&dict).map_err(|e| e.to_string())?;
        let Body::Dict(d) = &dict.body else {
            unreachable!()
        };
        let samples = witness::samples(&image, d, &run.rounds, &run.result, full_event_limit)?;
        for (metrics, links) in run.rounds.iter().zip(samples) {
            let mut row = Round {
                round: enc.prefix().resume,
                f: metrics.frontier_ns,
                h: metrics.exclusive_horizon_ns,
                events: metrics.events_processed,
                messages: metrics.messages_exchanged,
                rows: project(&d.groups, links)?,
                ..Default::default()
            };
            row.digest = row.digest_from(enc.prefix().digest);
            header.seq += 1;
            bytes.extend(
                enc.encode(&Record {
                    header,
                    body: Body::Round(row),
                })
                .map_err(|e| e.to_string())?,
            );
        }
        let fp = fingerprint(&run.result)?;
        let p = enc.prefix();
        let end = End {
            rounds: p.resume,
            events_total: p.events_total,
            messages_total: p.messages_total,
            digest: p.digest,
            result_bytes: fp.bytes,
            result_fnv: fp.hash,
        };
        header.seq += 1;
        bytes.extend(
            enc.encode(&Record {
                header,
                body: Body::End(end),
            })
            .map_err(|e| e.to_string())?,
        );
        enc.finish().map_err(|e| e.to_string())?;
        Ok(bytes)
    }
}

// The public compiler accepts only a path. Give it a private copy of the
// dictionary's exact input, even if the original is replaced during the read.
fn lower_snapshot(
    path: &Path,
    config: &str,
    backend: days_executor::Backend,
) -> Result<days_executor::ValidatedImage, Box<dyn std::error::Error>> {
    use days::scenario::compile_config_with_workload;
    use days::workload::{aicb, chakra};

    // Resolve sidecars against the original source path. Keep the snapshot
    // in the system temp directory so read-only scenario trees also work.
    let doc = toml::de::DeTable::parse(config)?;
    let workload = doc
        .get_ref()
        .get("workload")
        .and_then(|v| v.get_ref().as_table());
    let prepared = if workload.is_some_and(|w| w.contains_key("aicb")) {
        let p = aicb::prepare(path, config)?;
        Some((p.text, p.workload))
    } else if workload.is_some_and(|w| w.contains_key("chakra")) {
        let p = chakra::prepare(path, config)?;
        Some((p.text, p.workload))
    } else {
        None
    };
    let mut snapshot = tempfile::NamedTempFile::new()?;
    let workers = RouteWorkers::available();
    if let Some((text, workload)) = prepared {
        snapshot.write_all(text.as_bytes())?;
        let image = compile_config_with_workload(snapshot.path(), &workload, workers)?;
        Ok(days_executor::ValidatedImage::new(image, backend)?)
    } else {
        snapshot.write_all(config.as_bytes())?;
        Ok(compile_config_validated(snapshot.path(), workers, backend)?.0)
    }
}
