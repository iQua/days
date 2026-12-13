//! Bridge the single-owner CPU feed to the same v1 validator as offline recordings.
//! Only the reader thread allocates wire frames or calls the output sink.
use std::io;
use std::path::Path;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use days_executor::CpuConfig;
use days_executor::viz::{self, Record as Tap, VizObserver, VizReceiver};

use super::wire::{
    Body, Dict, Encoder, End, Gap, Header, Invalidate, Record, Round, Sample, Snapshot, State,
};
use super::{Backend, Source, prepare};

impl Source {
    /// Emit batches of whole DVIZ records, tentative until the actual Summary confirms END.
    pub fn stream(
        &self,
        path: &Path,
        cut: Option<u64>,
        focus: Option<u64>,
        run_id: u64,
        emit: impl FnMut(&[u8]) -> io::Result<()> + Send,
    ) -> Result<(), String> {
        let Self::Live {
            workers,
            pages,
            tap_headroom_bytes,
        } = *self
        else {
            return Err("streaming requires a live CPU source".into());
        };
        let (image, dict) = prepare(path, cut, focus, Backend::Cpu(workers))?;
        let config = CpuConfig {
            workers,
            ..Default::default()
        };
        // The recorder owns the dictionary. The tap budgets its own projection.
        // Refuse a clearly unfunded copy before allocating any group buffers.
        let Some(groups) = projection(&dict.groups, tap_headroom_bytes) else {
            drop(dict);
            viz::run_cpu(&image, cut, config, None).map_err(|e| e.to_string())?;
            return Err(REFUSED.into());
        };
        let (tap, rx) = VizObserver::channel(groups, pages);
        let mut tap = tap.with_host_headroom(tap_headroom_bytes);
        let timing = std::env::var_os("DAYS_VIZ_TIMING").is_some();
        std::thread::scope(|scope| {
            let writer = match std::thread::Builder::new()
                .spawn_scoped(scope, move || drain(rx, dict, run_id, timing, emit))
            {
                Ok(writer) => writer,
                Err(e) => {
                    drop(tap);
                    viz::run_cpu(&image, cut, config, None).map_err(|err| err.to_string())?;
                    return Err(format!("cannot start live writer: {e}"));
                }
            };
            if timing {
                mark("cpu_start", Instant::now());
            }
            let result = viz::run_cpu(&image, cut, config, Some(&mut tap));
            if timing {
                mark("cpu_return", Instant::now());
            }
            if let Ok(cpu) = &result {
                tap.confirm(&cpu.result);
            }
            drop(tap);
            let output = writer.join().map_err(|_| "live writer panicked")?;
            result.map_err(|e| e.to_string())?;
            output
        })
    }
}

const REFUSED: &str = "CPU tap refused before Start. Reserve ordinary memory, then supply sufficient --tap-headroom-bytes";

fn projection(groups: &[Vec<u32>], budget: usize) -> Option<Vec<Vec<u32>>> {
    let mut remaining = budget.checked_sub(std::mem::size_of_val(groups))?;
    for group in groups {
        remaining = remaining.checked_sub(std::mem::size_of_val(group.as_slice()))?;
    }
    if remaining == 0 {
        return None;
    }
    let mut copy = Vec::new();
    copy.try_reserve_exact(groups.len()).ok()?;
    for group in groups {
        let mut members = Vec::new();
        members.try_reserve_exact(group.len()).ok()?;
        members.extend_from_slice(group);
        copy.push(members);
    }
    Some(copy)
}

// Optional same-host browser diagnostics. Keep timestamps off the wire and
// backdate the first round to the logical completion recorded by the executor.
fn mark(stage: &str, instant: Instant) {
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    let ns = now.saturating_sub(instant.elapsed()).as_nanos();
    eprintln!("record=days_viz_timing stage={stage} unix_ns={ns}");
}

fn drain(
    mut rx: VizReceiver,
    dict: Dict,
    run_id: u64,
    timing: bool,
    mut emit: impl FnMut(&[u8]) -> io::Result<()>,
) -> Result<(), String> {
    let mut dict = Some(dict);
    let mut encoder = Encoder::default();
    let mut seq = 0;
    let mut pending = Vec::new();
    let mut round_bytes = 0;
    let mut batch = Vec::new();
    let mut started = Instant::now();
    // Assign sequence numbers only at handoff. INVALIDATE cancels any
    // buffered rounds without creating a hole in the transport sequence.
    let mut flush = |pending: &mut Vec<(u32, Body)>| {
        if pending.is_empty() {
            return Ok::<_, String>(());
        }
        batch.clear();
        for (attempt, body) in pending.drain(..) {
            let flags = u8::from(!matches!(body, Body::End(_)));
            let header = Header {
                flags,
                attempt,
                run_id,
                seq,
            };
            encoder
                .append(&Record { header, body }, &mut batch)
                .map_err(|e| e.to_string())?;
            seq += 1;
        }
        emit(&batch).map_err(|e| e.to_string())
    };
    loop {
        let Some(record) = rx.try_recv() else {
            flush(&mut pending)?;
            if rx.is_closed() {
                break;
            }
            rx.idle();
            continue;
        };
        if pending.is_empty() {
            started = Instant::now();
            round_bytes = 0;
        }
        match record {
            Tap::Start { attempt } => {
                pending.push((
                    *attempt,
                    Body::Dict(dict.take().ok_or("duplicate CPU start")?),
                ));
            }
            Tap::Round(r) => {
                if timing && r.round == 0 {
                    mark("first_round", r.completed);
                }
                round_bytes += 88 + 32 * r.rows.len();
                // CPU k=0. The encoder checks the tap's digest and all budgets.
                let rows = r
                    .rows
                    .iter()
                    .map(|s| Sample {
                        busy: s.busy,
                        wait: s.wait,
                        marks: s.marks,
                        xoff: s.xoff,
                        xon: s.xon,
                        paused: s.paused,
                    })
                    .collect();
                pending.push((
                    r.attempt,
                    Body::Round(Round {
                        round: r.round,
                        f: r.f,
                        h: r.h,
                        events: r.events,
                        messages: r.messages,
                        digest: r.digest,
                        rows,
                        partitions: Vec::new(),
                    }),
                ));
            }
            Tap::Gap {
                attempt,
                first,
                snapshot: s,
            } => {
                pending.push((
                    *attempt,
                    Body::Gap(Gap {
                        first: *first,
                        next: s.resume,
                        reason: 1,
                    }),
                ));
                let rows = s
                    .rows
                    .iter()
                    .map(|r| State {
                        busy_total: r.busy_total,
                        wait: r.wait,
                        paused: r.paused,
                        marks_total: r.marks_total,
                        xoff_total: r.xoff_total,
                        xon_total: r.xon_total,
                    })
                    .collect();
                pending.push((
                    *attempt,
                    Body::Snapshot(Snapshot {
                        resume: s.resume,
                        prev_h: s.prev_h,
                        events_total: s.events_total,
                        messages_total: s.messages_total,
                        digest: s.digest,
                        rows,
                    }),
                ));
            }
            Tap::Invalidate { attempt, reason } => {
                pending.clear();
                pending.push((*attempt, Body::Invalidate(Invalidate { reason: *reason })));
            }
            Tap::End {
                attempt,
                rounds,
                events_total,
                messages_total,
                digest,
                result_bytes,
                result_fnv,
            } => {
                pending.push((
                    *attempt,
                    Body::End(End {
                        rounds: *rounds,
                        events_total: *events_total,
                        messages_total: *messages_total,
                        digest: *digest,
                        result_bytes: *result_bytes,
                        result_fnv: *result_fnv,
                    }),
                ));
            }
        }
        // Send controls and the first round immediately. Coalesce only
        // ready rounds, never wait on the next round to finish a batch.
        if !matches!(record, Tap::Round(r) if r.round != 0)
            || round_bytes >= 64 << 10
            || started.elapsed() >= Duration::from_millis(2)
        {
            flush(&mut pending)?;
        }
    }
    if dict.is_some() {
        return Err(REFUSED.into());
    }
    encoder.finish().map_err(|e| e.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::viz::wire::Decoder;
    use days_executor::{CpuFaultInjection, CpuFaultKind};

    #[test]
    fn disconnect_ends_only_the_output() {
        let path = Path::new("viz/recorder/pulse.toml");
        let live = Source::Live {
            workers: 1,
            pages: 4,
            tap_headroom_bytes: 1 << 20,
        };
        let mut frames = 0;
        let error = live
            .stream(path, Some(2500), None, 7, |_| {
                frames += 1;
                if frames == 2 {
                    return Err(io::Error::new(io::ErrorKind::BrokenPipe, "reader left"));
                }
                Ok(())
            })
            .unwrap_err();
        assert_eq!(error, "reader left");
        assert_eq!(frames, 2);
        assert_eq!(
            live.record(path, Some(2500), None, 2).unwrap(),
            include_bytes!("../../viz/golden/pulse.bin")
        );
    }

    #[test]
    fn discarded_cpu_attempt_sends_invalidate_without_end() {
        let path = Path::new("viz/recorder/pulse.toml");
        let (image, dict) = prepare(path, Some(2500), None, Backend::Cpu(1)).unwrap();
        let (tap, rx) = VizObserver::channel(vec![], 4);
        let mut tap = tap.with_host_headroom(1 << 20);
        let config = CpuConfig {
            workers: 1,
            fault_injection: Some(CpuFaultInjection {
                worker: 0,
                round: 2,
                after_events: 0,
                kind: CpuFaultKind::Failure,
            }),
            ..Default::default()
        };
        assert!(viz::run_cpu(&image, Some(2500), config, Some(&mut tap)).is_err());
        drop(tap);
        let mut decoder = Decoder::default();
        let mut records = Vec::new();
        let status = drain(rx, dict, 7, false, |bytes| {
            decoder.message(bytes, |r| records.push(r)).unwrap();
            Ok(())
        });
        assert!(status.is_err() && decoder.finish().is_err());
        assert!(records.iter().all(|r| r.header.flags == 1));
        assert_eq!(records.len(), 3, "discard all unsent rounds");
        assert!(matches!(records[0].body, Body::Dict(_)));
        assert!(matches!(records[1].body, Body::Round(_)));
        assert!(matches!(
            records.last().unwrap().body,
            Body::Invalidate(Invalidate { reason: 2 })
        ));
        assert!(!records.iter().any(|r| matches!(r.body, Body::End(_))));
    }

    #[test]
    fn stalled_writer_recovers_the_final_prefix_before_end() {
        let path = Path::new("viz/recorder/pulse.toml");
        let (image, dict) = prepare(path, Some(2500), None, Backend::Cpu(1)).unwrap();
        let (tap, rx) = VizObserver::with_slots(vec![], 1);
        let mut tap = tap.with_host_headroom(1 << 20);
        let config = CpuConfig {
            workers: 1,
            ..Default::default()
        };
        let run = viz::run_cpu(&image, Some(2500), config, Some(&mut tap)).unwrap();
        tap.confirm(&run.result);
        drop(tap);
        let mut decoder = Decoder::default();
        let mut bodies = Vec::new();
        drain(rx, dict, 2, false, |bytes| {
            decoder.message(bytes, |r| bodies.push(r.body)).unwrap();
            Ok(())
        })
        .unwrap();
        decoder.finish().unwrap();
        assert!(matches!(
            bodies.as_slice(),
            [
                Body::Dict(_),
                Body::Round(_),
                Body::Gap(Gap {
                    first: 1,
                    next: 5,
                    reason: 1
                }),
                Body::Snapshot(Snapshot { resume: 5, .. }),
                Body::End(End { rounds: 5, .. })
            ]
        ));
    }
}
