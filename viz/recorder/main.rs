//! Record committed runs, stream tentative multicore rounds or replay a recording.

#[cfg(unix)]
mod pipe;
#[path = "../../src/viz/mod.rs"]
pub mod viz;
mod websocket;

use std::fs::File;
use std::io::{self, Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream};
use std::num::{NonZeroU32, NonZeroUsize};
#[cfg(unix)]
use std::os::fd::AsFd;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use clap::{Parser, ValueEnum};
use viz::wire::{Body, Decoder};
use viz::{Backend, Source};

#[derive(Clone, Copy, Debug, ValueEnum)]
enum Engine {
    #[value(alias = "scalar")]
    Serial,
    #[value(alias = "cpu")]
    Multicore,
    Metal,
}

#[derive(clap::Args)]
struct RunOptions {
    /// Sample multicore windows about every 33 ms. Only END confirms a tentative stream.
    #[arg(long)]
    live: bool,
    /// Use exact per-round DVIZ v1 instead of sampled DVIZ v2.
    #[arg(long, requires = "live")]
    exact: bool,
    /// Residual bytes reserved for the tap after ordinary and recorder memory.
    #[arg(long, requires = "live")]
    tap_headroom_bytes: Option<usize>,
    /// Live ring size in 64-record pages (default 4), charged to tap headroom.
    #[arg(long, requires = "live")]
    tap_pages: Option<NonZeroUsize>,
    /// Worker threads of the multicore engine (default 1).
    #[arg(long, value_parser = parse_workers)]
    workers: Option<NonZeroUsize>,
    /// Optional exclusive cut in nanoseconds.
    #[arg(long)]
    exclusive_horizon_ns: Option<u64>,
    /// Group directions by tier, keeping this flow's paths as singletons.
    #[arg(long)]
    focus_flow: Option<u64>,
}

fn parse_workers(value: &str) -> std::result::Result<NonZeroUsize, &'static str> {
    let workers = value
        .parse::<NonZeroUsize>()
        .map_err(|_| "expected a positive integer")?;
    // Static CPU workers each own one outbox vector per owner. Check the
    // minimum layout before opening a listener, even if the tap is refused.
    let outboxes = workers.get().saturating_mul(workers.get());
    std::alloc::Layout::array::<Vec<()>>(outboxes).map_err(|_| "CPU worker layout is too large")?;
    Ok(workers)
}

impl RunOptions {
    fn source(&self, engine: Engine) -> Result<Source> {
        let workers = self.workers.map_or(1, NonZeroUsize::get);
        if self.workers.is_some() && !matches!(engine, Engine::Multicore) {
            return Err("--workers is only valid for the multicore engine".into());
        }
        if self.live {
            let backend = match engine {
                Engine::Multicore => Backend::Cpu(workers),
                Engine::Metal => Backend::Metal,
                Engine::Serial => {
                    return Err("--live requires the multicore or Metal backend".into());
                }
            };
            return Ok(Source::Live {
                backend,
                windows: !self.exact,
                pages: self.tap_pages.map_or(4, NonZeroUsize::get),
                tap_headroom_bytes: self.tap_headroom_bytes.unwrap_or(0),
            });
        }
        Ok(Source::Offline(match engine {
            Engine::Multicore => Backend::Cpu(workers),
            Engine::Serial => Backend::Scalar,
            Engine::Metal => Backend::Metal,
        }))
    }
}

#[derive(Parser)]
#[command(name = "days-viz", about)]
enum Command {
    /// Save a committed recording. With --live and no --out, stream binary DVIZ to stdout.
    Record {
        config: PathBuf,
        #[arg(long, required_unless_present = "live")]
        backend: Option<Engine>,
        #[arg(long, required_unless_present = "live")]
        out: Option<PathBuf>,
        /// Also write the tentative live protocol trace (requires --live and --out).
        #[arg(long, requires = "live", requires = "out")]
        trace: Option<PathBuf>,
        #[command(flatten)]
        options: RunOptions,
    },
    /// Replay a committed .dvz or start a fresh live run per loopback client.
    Serve {
        /// A recording for replay, or a TOML scenario with --live.
        file: PathBuf,
        #[arg(long, requires = "live")]
        backend: Option<Engine>,
        #[arg(long)]
        port: u16,
        /// Replay rounds per second. By default use the recorded simulation clock.
        #[arg(long, conflicts_with = "live")]
        pace: Option<NonZeroU32>,
        /// Also save the confirmed winner of each live run to this .dvz file.
        #[arg(long, requires = "live")]
        out: Option<PathBuf>,
        #[command(flatten)]
        options: RunOptions,
    },
}

fn main() -> std::process::ExitCode {
    // Keep stderr nonblocking even after a failed live command restores fd 1.
    // A producer and its diagnostics may share a single open pipe or socket.
    #[cfg(unix)]
    let stderr = io::stderr();
    #[cfg(unix)]
    let _stderr_flags = pipe::Nonblocking::new(&stderr).ok();
    if let Err(e) = run(Command::parse()) {
        viz::diagnostic(format_args!("days-viz: {e}"));
        return std::process::ExitCode::FAILURE;
    }
    std::process::ExitCode::SUCCESS
}

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn prepare_staging(
    out: &Path,
    run_id: u64,
) -> io::Result<(
    tempfile::TempPath,
    impl FnOnce(Vec<u8>) -> io::Result<usize>,
)> {
    let tmp = out.with_added_extension(format!("{run_id}.tmp"));
    // The command owns cleanup and publication, even when it has to
    // abandon a reader blocked writing to the temporary file.
    let mut file = File::create_new(&tmp)?;
    let staged = tempfile::TempPath::try_from_path(tmp)?;
    let stage = move |bytes: Vec<u8>| {
        file.write_all(&bytes)?;
        drop(file);
        Ok(bytes.len())
    };
    Ok((staged, stage))
}

fn run(cmd: Command) -> Result<()> {
    match cmd {
        Command::Record {
            config,
            backend,
            out,
            trace,
            options,
        } => {
            let backend = backend.unwrap_or(Engine::Multicore);
            let source = options.source(backend)?;
            let run_id = rand::random();
            #[cfg(unix)]
            let output = io::stdout();
            #[cfg(unix)]
            let _stdout_flags = pipe::Nonblocking::new(&output)?;
            // Bypass line buffering for both DVIZ and --out status. Neither
            // may be retried at exit after blocking flags have been restored.
            #[cfg(unix)]
            let mut stdout = File::from(output.as_fd().try_clone_to_owned()?);
            #[cfg(not(unix))]
            let mut stdout = io::stdout();
            let Some(out) = out else {
                source.stream(
                    &config,
                    options.exclusive_horizon_ns,
                    options.focus_flow,
                    run_id,
                    move |frame, deadline| {
                        #[cfg(unix)]
                        return pipe::Output(&mut stdout, deadline).write_all(frame);
                        #[cfg(not(unix))]
                        stdout.write_all(frame).and_then(|()| stdout.flush())
                    },
                )?;
                return Ok(());
            };
            let (staged, stage) = prepare_staging(&out, run_id)?;
            let bytes = if options.live {
                let (prepared, deadline) = if let Some(trace_path) = trace {
                    let trace_file = File::create(&trace_path)?;
                    #[cfg(unix)]
                    let _trace_flags = pipe::Nonblocking::new(&trace_file)?;
                    #[cfg(unix)]
                    let mut trace_out = File::from(trace_file.as_fd().try_clone_to_owned()?);
                    #[cfg(not(unix))]
                    let mut trace_out = trace_file;
                    source.stream_and_stage(
                        &config,
                        options.exclusive_horizon_ns,
                        options.focus_flow,
                        run_id,
                        move |frame, deadline| {
                            #[cfg(unix)]
                            return pipe::Output(&mut trace_out, deadline).write_all(frame);
                            #[cfg(not(unix))]
                            trace_out.write_all(frame).and_then(|()| trace_out.flush())
                        },
                        stage,
                    )?
                } else {
                    source.stage_live(
                        &config,
                        options.exclusive_horizon_ns,
                        options.focus_flow,
                        run_id,
                        stage,
                    )?
                };
                viz::remaining(deadline)?;
                prepared
            } else {
                stage(source.record(
                    &config,
                    options.exclusive_horizon_ns,
                    options.focus_flow,
                    run_id,
                )?)?
            };
            staged.persist(&out)?;
            let windows = match backend {
                Engine::Multicore => "multicore",
                Engine::Metal if options.live => "metal",
                _ => "serial",
            };
            let status = writeln!(
                stdout,
                "record=days_viz run_id={run_id} endpoint={backend:?} windows={windows} bytes={} out={}",
                bytes,
                out.display()
            );
            // A diagnostic cannot revoke an already published live file.
            if !options.live {
                status?;
            }
        }
        Command::Serve {
            file,
            backend,
            port,
            pace,
            out,
            options,
        } => {
            let mut bytes = Vec::new();
            let frames = if options.live {
                None
            } else {
                if options.workers.is_some()
                    || options.exclusive_horizon_ns.is_some()
                    || options.focus_flow.is_some()
                {
                    return Err("simulation options require serve --live".into());
                }
                File::open(&file)?
                    .take(viz::RECORDING_LIMIT as u64 + 1)
                    .read_to_end(&mut bytes)?;
                if bytes.len() > viz::RECORDING_LIMIT {
                    return Err("replay file exceeds 64 MiB".into());
                }
                Some(replay(&bytes, pace)?)
            };
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, port))?;
            viz::diagnostic(format_args!("Serving ws://{}", listener.local_addr()?));
            for client in listener.incoming() {
                let result = (|| -> Result<()> {
                    let mut socket = client?;
                    let timeout = Some(viz::LIVE_TIMEOUT);
                    socket.set_read_timeout(timeout)?;
                    socket.set_write_timeout(timeout)?;
                    socket.set_nodelay(true)?;
                    websocket::upgrade(&mut socket)?;
                    if let Some(frames) = &frames {
                        send(&mut socket, frames)?;
                    } else {
                        let mut output = socket.try_clone()?;
                        #[cfg(unix)]
                        output.set_nonblocking(true)?;
                        let source = options.source(backend.unwrap_or(Engine::Multicore))?;
                        let run_id = rand::random();
                        let emit = move |frame: &[u8], deadline: Option<Instant>| {
                            #[cfg(unix)]
                            return websocket::binary(
                                &mut pipe::Output(&mut output, deadline),
                                frame,
                            );
                            #[cfg(not(unix))]
                            websocket::binary(&mut output, frame)
                        };
                        let live_result = if let Some(out) = &out {
                            let (staged, stage) = prepare_staging(out, run_id)?;
                            source
                                .stream_and_stage(
                                    &file,
                                    options.exclusive_horizon_ns,
                                    options.focus_flow,
                                    run_id,
                                    emit,
                                    stage,
                                )
                                .and_then(|(_, deadline)| {
                                    viz::remaining(deadline).map_err(str::to_string).and_then(
                                        |_| staged.persist(out).map_err(|e| e.to_string()),
                                    )
                                })
                        } else {
                            source.stream(
                                &file,
                                options.exclusive_horizon_ns,
                                options.focus_flow,
                                run_id,
                                emit,
                            )
                        };
                        if let Err(error) = live_result {
                            // A timed-out writer must never finish the attempt later.
                            let _ = socket.shutdown(std::net::Shutdown::Both);
                            return Err(error.into());
                        }
                    }
                    websocket::close(&mut socket)?;
                    Ok(())
                })();
                if let Err(e) = result {
                    viz::diagnostic(format_args!("connection closed: {e}"));
                }
            }
        }
    }
    Ok(())
}

type Frame<'a> = (&'a [u8], Duration);

// Validate once, before opening the listener. Reuse the original slices for
// every client, including GAP/SNAPSHOT pairs and the exact winner's END.
fn replay(bytes: &[u8], pace: Option<NonZeroU32>) -> Result<Vec<Frame<'_>>> {
    let mut decoder = Decoder::default();
    let mut frames = Vec::new();
    let mut remaining = bytes;
    let mut delay = Duration::ZERO;
    let mut first = None;
    let mut provisional = false;
    decoder.push(bytes, |record| {
        // A discarded attempt can restart at an earlier frontier. A protocol
        // trace has no single replay clock and cannot be served as a recording.
        if provisional || record.header.flags != 0 {
            provisional = true;
            return;
        }
        // WINDOW gauges describe the last cut, even across coalesced samples.
        let sample = match record.body {
            Body::Round(r) => Some((r.round, u128::from(r.f))),
            Body::Window(w) => Some((w.next - 1, w.h)),
            _ => None,
        };
        if let Some((round, cut)) = sample {
            let start = *first.get_or_insert(cut);
            let ns = match pace {
                Some(hz) => u128::from(round) * 1_000_000_000 / u128::from(hz.get()),
                None => cut - start,
            };
            delay = Duration::new((ns / 1_000_000_000) as u64, (ns % 1_000_000_000) as u32);
        }
        let len = u32::from_le_bytes(remaining[8..12].try_into().unwrap()) as usize;
        let (frame, rest) = remaining.split_at(len);
        frames.push((frame, delay));
        remaining = rest;
    })?;
    decoder.finish()?;
    if provisional {
        return Err("replay requires a committed-only recording".into());
    }
    Ok(frames)
}

fn send(socket: &mut TcpStream, frames: &[Frame<'_>]) -> io::Result<()> {
    let start = Instant::now();
    for &(bytes, delay) in frames {
        if let Some(wait) = delay.checked_sub(start.elapsed()) {
            std::thread::sleep(wait);
        }
        websocket::binary(socket, bytes)?;
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn live_server_windows_replay_at_sampled_cuts_and_reject_malformed_streams() {
        let Command::Serve { file, options, .. } = Command::try_parse_from([
            "days-viz",
            "serve",
            "--live",
            "viz/recorder/pulse.toml",
            "--port",
            "0",
            "--tap-headroom-bytes",
            "1048576",
        ])
        .unwrap() else {
            unreachable!()
        };
        let source = options.source(Engine::Multicore).unwrap();
        let bytes = source.record(&file, Some(2500), None, 2).unwrap();
        let frames = replay(&bytes, None).unwrap();
        assert_eq!(&frames[1].0[..7], b"DVIZ\x02\0\x07");
        assert_eq!(frames[1].1, Duration::ZERO);
        assert_eq!(frames.last().unwrap().1.as_nanos(), 2278 - 114);
        let paced = replay(&bytes, NonZeroU32::new(100)).unwrap();
        assert_eq!(paced.last().unwrap().1.as_millis(), 40);
        assert_eq!(
            paced
                .iter()
                .flat_map(|(f, _)| f.iter().copied())
                .collect::<Vec<_>>(),
            bytes
        );
        let first = frames[0].0.len();
        let second = first + frames[1].0.len();
        // CPU backend, mixed versions or tags, sequence, noncontiguous
        // ranges, empty coverage, skipped cuts, digest, row and padding.
        for (at, value) in [
            (84, 1),
            (first + 4, 1),
            (first + 6, 2),
            (first + 24, 2),
            (second + 32, 0),
            (first + 40, 0),
            (first + 104, 1),
            (first + 112, bytes[first + 112] ^ 1),
            (first + 120, 1),
            (first + 160, 2),
            (first + 162, 1),
            (bytes.len() - 96 + 4, 1),
        ] {
            let mut bad = bytes.clone();
            bad[at] = value;
            assert!(replay(&bad, None).is_err(), "accepted mutation at {at}");
        }
    }

    #[test]
    fn replay_preserves_bytes_pace_and_committed_only_rule() {
        let path = std::path::Path::new("viz/recorder/pulse.toml");
        let mut bytes = viz::Source::Offline(viz::Backend::Scalar)
            .record(path, Some(2500), None, 1)
            .unwrap();
        let frames = replay(&bytes, None).unwrap();
        assert_eq!(frames.len(), 7);
        assert_eq!(frames[2].1.as_nanos(), 1000);
        assert_eq!(frames[3].1.as_nanos(), 1164);
        let paced = replay(&bytes, Some(100.try_into().unwrap())).unwrap();
        assert_eq!(paced[3].1.as_millis(), 20);
        assert_eq!(
            paced
                .iter()
                .flat_map(|(b, _)| b.iter().copied())
                .collect::<Vec<_>>(),
            bytes
        );
        bytes[7] = 1;
        for i in 0..5 {
            bytes[648 + i * 280 + 7] = 1;
        }
        assert!(replay(&bytes, None).is_err());
    }
}
