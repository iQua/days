//! Committed-only offline recording and loopback replay.

#[path = "../../src/viz/mod.rs"]
pub mod viz;
mod websocket;

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::net::{Ipv4Addr, TcpListener, TcpStream};
use std::num::{NonZeroU32, NonZeroUsize};
use std::path::PathBuf;
use std::time::{Duration, Instant};

use clap::{Parser, ValueEnum};
use viz::wire::{Body, Decoder};
use viz::{Backend, Source};

#[derive(Clone, Copy, Debug, ValueEnum)]
enum Engine {
    Scalar,
    Cpu,
    Metal,
}

#[derive(Parser)]
#[command(name = "days-viz", about)]
enum Command {
    /// Run an exact offline export. All observations must agree with the requested Summary.
    Record {
        config: PathBuf,
        #[arg(long)]
        backend: Engine,
        /// CPU worker count (default 1).
        #[arg(long)]
        workers: Option<NonZeroUsize>,
        #[arg(long)]
        out: PathBuf,
        /// Optional exclusive cut in nanoseconds.
        #[arg(long)]
        exclusive_horizon_ns: Option<u64>,
        /// Group directions by tier, keeping this flow's paths as singletons.
        #[arg(long)]
        focus_flow: Option<u64>,
    },
    /// Replay a committed .dvz over a binary WebSocket on 127.0.0.1.
    Serve {
        file: PathBuf,
        #[arg(long)]
        port: u16,
        /// Rounds per second. By default use the recorded simulation clock.
        #[arg(long)]
        pace: Option<NonZeroU32>,
    },
}

fn main() -> std::process::ExitCode {
    if let Err(e) = run(Command::parse()) {
        eprintln!("days-viz: {e}");
        return std::process::ExitCode::FAILURE;
    }
    std::process::ExitCode::SUCCESS
}

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn run(cmd: Command) -> Result<()> {
    match cmd {
        Command::Record {
            config,
            backend,
            workers,
            out,
            exclusive_horizon_ns,
            focus_flow,
        } => {
            let engine = match backend {
                Engine::Cpu => Backend::Cpu(workers.map_or(1, NonZeroUsize::get)),
                _ if workers.is_some() => return Err("--workers is only valid for CPU".into()),
                Engine::Scalar => Backend::Scalar,
                Engine::Metal => Backend::Metal,
            };
            let run_id = rand::random();
            let bytes = Source::Offline(engine).record(
                &config,
                exclusive_horizon_ns,
                focus_flow,
                run_id,
            )?;
            // Stage beside the destination. Never publish a partial or failed attempt.
            let tmp = out.with_added_extension(format!("{run_id}.tmp"));
            let mut file = File::create_new(&tmp)?;
            if let Err(e) = file.write_all(&bytes).and_then(|_| fs::rename(&tmp, &out)) {
                let _ = fs::remove_file(&tmp);
                return Err(e.into());
            }
            let windows = if matches!(backend, Engine::Cpu) {
                "cpu"
            } else {
                "scalar"
            };
            println!(
                "record=days_viz run_id={run_id} endpoint={backend:?} windows={windows} bytes={} out={}",
                bytes.len(),
                out.display()
            );
        }
        Command::Serve { file, port, pace } => {
            const LIMIT: u64 = 64 << 20;
            let mut bytes = Vec::new();
            File::open(file)?.take(LIMIT + 1).read_to_end(&mut bytes)?;
            if bytes.len() as u64 > LIMIT {
                return Err("replay file exceeds 64 MiB".into());
            }
            let frames = replay(&bytes, pace)?;
            let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, port))?;
            eprintln!("Serving ws://{}", listener.local_addr()?);
            for client in listener.incoming() {
                if let Err(e) = client.and_then(|s| send(s, &frames)) {
                    eprintln!("replay connection closed: {e}");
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
        if let Body::Round(r) = record.body {
            let start = *first.get_or_insert(r.f);
            let ns = match pace {
                Some(hz) => u128::from(r.round) * 1_000_000_000 / u128::from(hz.get()),
                None => u128::from(r.f - start),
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

fn send(mut socket: TcpStream, frames: &[Frame<'_>]) -> io::Result<()> {
    let timeout = Some(Duration::from_secs(5));
    socket.set_read_timeout(timeout)?;
    socket.set_write_timeout(timeout)?;
    socket.set_nodelay(true)?;
    websocket::upgrade(&mut socket)?;
    let start = Instant::now();
    for &(bytes, delay) in frames {
        if let Some(wait) = delay.checked_sub(start.elapsed()) {
            std::thread::sleep(wait);
        }
        websocket::binary(&mut socket, bytes)?;
    }
    websocket::close(&mut socket)
}
#[cfg(test)]
mod tests {
    use super::*;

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
