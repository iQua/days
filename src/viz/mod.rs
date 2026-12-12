mod dictionary;
pub mod wire;
mod witness;

#[cfg(test)]
#[path = "../../viz/golden/conformance.rs"]
mod conformance;

use std::fmt::{self, Write};
use std::path::Path;

use days::scenario::compile_config_validated;
use days::topos::route::RouteWorkers;
use days_executor::{
    CpuConfig, CpuRoundRecords, ScalarRoundRun, SimulationImage, run_cpu, run_scalar_rounds,
};
use wire::{Body, Encoder, End, Header, Record, Round, Sample};

#[derive(Clone, Copy, Debug)]
pub enum Backend {
    Scalar,
    Cpu(usize),
    Metal,
}

pub enum Source {
    Offline(Backend),
    /// Reserved for the executor observer. Live attempts cannot be saved directly.
    Live,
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

impl Source {
    pub fn record(
        &self,
        path: &Path,
        cut: Option<u64>,
        focus: Option<u64>,
        run_id: u64,
    ) -> Result<Vec<u8>, String> {
        let Self::Offline(backend) = self else {
            return Err("live observer is unavailable for offline recording".into());
        };
        let validation = match backend {
            Backend::Metal => days_executor::Backend::Metal,
            _ => days_executor::Backend::Scalar,
        };
        let config = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
        let (image, _) = compile_config_validated(path, RouteWorkers::available(), validation)
            .map_err(|e| format!("cannot lower {}: {e}", path.display()))?;
        let end = (u128::from(image.stop_time_ns) + 1).min(cut.map_or(1u128 << 64, u128::from));
        let fp = fingerprint(&*image)?;
        let windows = if matches!(backend, Backend::Cpu(_)) {
            2
        } else {
            1
        };
        let d = dictionary::dictionary(&config, &image, windows, end, fp.bytes, fp.hash, focus)?;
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
        let samples = witness::samples(&image, d, &run.rounds, &run.result)?;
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
