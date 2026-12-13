//! Bridge the single-owner CPU feed to the same validator used on replay.
//! Only the reader thread allocates wire frames or calls the output sink.
use std::io;
use std::path::Path;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use days_executor::CpuConfig;
use days_executor::viz::{self, Record as Tap, VizObserver, VizReceiver};

use super::wire::{
    self, Body, Dict, Encoder, End, Gap, Header, Record, Round, Sample, Snapshot, State, Window,
    WindowSample,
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
        mut emit: impl FnMut(&[u8]) -> io::Result<()> + Send + 'static,
    ) -> Result<(), String> {
        self.stream_into(path, cut, focus, run_id, (), move |_, frame| emit(frame))
    }

    // A scoped thread would join unconditionally on scope exit. Give the
    // writer ownership of its destination so a stalled sink can be abandoned.
    pub(super) fn stream_into<T: Send + 'static>(
        &self,
        path: &Path,
        cut: Option<u64>,
        focus: Option<u64>,
        run_id: u64,
        mut sink: T,
        mut write: impl FnMut(&mut T, &[u8]) -> io::Result<()> + Send + 'static,
    ) -> Result<T, String> {
        let windows = matches!(self, Self::Windows { .. });
        let (Self::Live {
            workers,
            pages,
            tap_headroom_bytes,
        }
        | Self::Windows {
            workers,
            pages,
            tap_headroom_bytes,
        }) = *self
        else {
            return Err("streaming requires a live CPU source".into());
        };
        let (image, mut dict) = prepare(path, cut, focus, Backend::Cpu(workers))?;
        if windows {
            dict.select_window_routes(focus);
        }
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
        if windows {
            tap = tap.with_windows();
        }
        let timing = std::env::var_os("DAYS_VIZ_TIMING").is_some();
        let writer = match std::thread::Builder::new().spawn(move || {
            drain(rx, dict, run_id, windows, timing, |frame| {
                write(&mut sink, frame)
            })?;
            Ok::<_, WriteError>(sink)
        }) {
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
        let returned = Instant::now();
        if timing {
            mark("cpu_return", returned);
        }
        if let Ok(cpu) = &result {
            tap.confirm(&cpu.result);
        }
        drop(tap);
        let output = join_writer(writer, returned + super::LIVE_TIMEOUT);
        result.map_err(|e| e.to_string())?;
        output
    }
}

// One overall wait, even if a transport makes occasional progress or
// ignores nonblocking mode. On timeout dropping JoinHandle does not join.
fn join_writer<T>(
    writer: std::thread::JoinHandle<Result<T, WriteError>>,
    deadline: Instant,
) -> Result<T, String> {
    while !writer.is_finished() {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err("live writer timed out, incomplete stream".into());
        }
        std::thread::sleep(left.min(Duration::from_millis(1)));
    }
    writer
        .join()
        .map_err(|_| "live writer panicked")?
        .map_err(|e| e.to_string())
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
    super::diagnostic(format_args!(
        "record=days_viz_timing stage={stage} unix_ns={ns}"
    ));
}

const BATCH_TARGET: usize = 64 << 10;

// Errors stay allocation-free on the writer. Format them after the CPU returns.
#[derive(Debug, thiserror::Error)]
enum WriteError {
    #[error(transparent)]
    Wire(#[from] wire::Error),
    #[error(transparent)]
    Io(#[from] io::Error),
    #[error("{0}")]
    Feed(&'static str),
}

#[derive(Default)]
struct Batch {
    encoder: Encoder,
    bytes: Vec<u8>,
    run_id: u64,
    next: u64,
    sent: u64,
}

#[derive(Default)]
struct Buffers {
    rows: Vec<Sample>,
    states: Vec<State>,
    samples: Vec<WindowSample>,
}

impl Batch {
    // Windows go out immediately. Only v1 batches need room for both the
    // record crossing 64 KiB and an indivisible GAP + SNAPSHOT.
    fn reserve(&mut self, windows: bool, n: usize) -> Result<Buffers, wire::Error> {
        let capacity = if windows {
            Window::frame_size(n)
        } else {
            BATCH_TARGET + 52 + 96 + 80 * n
        };
        self.bytes
            .try_reserve_exact(capacity)
            .map_err(|_| wire::Error::Resource("live batch"))?;
        let mut buffers = Buffers::default();
        if windows {
            buffers.samples = wire::reserved(n)?;
        } else {
            buffers.rows = wire::reserved(n)?;
            buffers.states = wire::reserved(n)?;
        }
        Ok(buffers)
    }

    // Encode immediately, returning ownership of the row scratch to the caller.
    fn append(&mut self, attempt: u32, body: Body) -> Result<Body, wire::Error> {
        let header = Header {
            flags: u8::from(!matches!(body, Body::End(_))),
            attempt,
            run_id: self.run_id,
            seq: self.next,
        };
        let record = Record { header, body };
        self.encoder.append(&record, &mut self.bytes)?;
        self.next += 1;
        Ok(record.body)
    }

    fn invalidate(
        &mut self,
        reason: u32,
        emit: &mut impl FnMut(&[u8]) -> io::Result<()>,
    ) -> Result<(), WriteError> {
        if self.sent != 0 {
            // The DICT buffer alone is large enough for this terminal control.
            self.encoder
                .invalidate(self.sent, reason, &mut self.bytes)?;
            emit(&self.bytes)?;
        }
        Err(WriteError::Feed("CPU attempt invalidated"))
    }

    fn flush(
        &mut self,
        rx: &VizReceiver,
        emit: &mut impl FnMut(&[u8]) -> io::Result<()>,
    ) -> Result<(), WriteError> {
        // The next transport handoff must see discard even if the FIFO
        // INVALIDATE is behind pages of already completed rounds.
        if let Some((_, reason)) = rx.discarded() {
            return self.invalidate(reason, emit);
        }
        if !self.bytes.is_empty() {
            emit(&self.bytes)?;
            self.sent = self.next;
            self.bytes.clear();
        }
        Ok(())
    }
}

fn drain(
    mut rx: VizReceiver,
    dict: Dict,
    run_id: u64,
    windows: bool,
    timing: bool,
    mut emit: impl FnMut(&[u8]) -> io::Result<()>,
) -> Result<(), WriteError> {
    let mut batch = Batch {
        run_id,
        encoder: if windows {
            Encoder::windows()
        } else {
            Encoder::default()
        },
        ..Default::default()
    };
    let mut dict = Some(dict);
    let mut rows = Vec::new();
    let mut states = Vec::new();
    let mut samples = Vec::new();
    let mut started = Instant::now();
    loop {
        if let Some((_, reason)) = rx.discarded() {
            return batch.invalidate(reason, &mut emit);
        }
        let Some(record) = rx.try_recv() else {
            batch.flush(&rx, &mut emit)?;
            if rx.is_closed() {
                break;
            }
            rx.idle();
            continue;
        };
        if batch.bytes.is_empty() {
            started = Instant::now();
        }
        match record {
            Tap::Start { attempt } => {
                let d = dict.take().ok_or(WriteError::Feed("duplicate CPU start"))?;
                let n = if d.mode == 0 {
                    d.links.len()
                } else {
                    d.groups.len()
                };
                batch.append(*attempt, Body::Dict(d))?;
                batch.flush(&rx, &mut emit)?;
                let Ok(buffers) = batch.reserve(windows, n) else {
                    return batch.invalidate(rx.discarded().map_or(3, |(_, r)| r), &mut emit);
                };
                Buffers {
                    rows,
                    states,
                    samples,
                } = buffers;
                continue;
            }
            Tap::Window(w) => {
                if timing && w.first == 0 {
                    mark("first_window", w.completed);
                }
                samples.clear();
                if w.rows.len() > samples.capacity() {
                    return batch.invalidate(3, &mut emit);
                }
                samples.extend_from_slice(&w.rows);
                let window = Window {
                    first: w.first,
                    next: w.next,
                    f: w.f,
                    h: w.h,
                    events: w.events,
                    messages: w.messages,
                    skipped: w.skipped,
                    digest: w.digest,
                    rows: samples,
                };
                let Body::Window(encoded) = batch.append(w.attempt, Body::Window(window))? else {
                    unreachable!()
                };
                samples = encoded.rows;
            }
            Tap::Round(r) => {
                if timing && r.round == 0 {
                    mark("first_round", r.completed);
                }
                rows.clear();
                if r.rows.len() > rows.capacity() {
                    return batch.invalidate(3, &mut emit);
                }
                rows.extend(r.rows.iter().map(|s| Sample {
                    busy: s.busy,
                    wait: s.wait,
                    marks: s.marks,
                    xoff: s.xoff,
                    xon: s.xon,
                    paused: s.paused,
                }));
                let round = Round {
                    round: r.round,
                    f: r.f,
                    h: r.h,
                    events: r.events,
                    messages: r.messages,
                    digest: r.digest,
                    rows,
                    partitions: Vec::new(),
                };
                let Body::Round(encoded) = batch.append(r.attempt, Body::Round(round))? else {
                    unreachable!()
                };
                rows = encoded.rows;
                // Do not wait for another round. Flush on the first empty poll.
                if r.round != 0
                    && batch.bytes.len() < BATCH_TARGET
                    && started.elapsed() < Duration::from_millis(2)
                {
                    continue;
                }
            }
            Tap::Gap {
                attempt,
                first,
                snapshot: s,
            } => {
                states.clear();
                if s.rows.len() > states.capacity() {
                    return batch.invalidate(3, &mut emit);
                }
                states.extend(s.rows.iter().map(|r| State {
                    busy_total: r.busy_total,
                    wait: r.wait,
                    paused: r.paused,
                    marks_total: r.marks_total,
                    xoff_total: r.xoff_total,
                    xon_total: r.xon_total,
                }));
                batch.append(
                    *attempt,
                    Body::Gap(Gap {
                        first: *first,
                        next: s.resume,
                        reason: 1,
                    }),
                )?;
                let snapshot = Snapshot {
                    resume: s.resume,
                    prev_h: s.prev_h,
                    events_total: s.events_total,
                    messages_total: s.messages_total,
                    digest: s.digest,
                    rows: states,
                };
                let Body::Snapshot(encoded) = batch.append(*attempt, Body::Snapshot(snapshot))?
                else {
                    unreachable!()
                };
                states = encoded.rows;
            }
            Tap::Invalidate { reason, .. } => return batch.invalidate(*reason, &mut emit),
            Tap::End {
                attempt,
                rounds,
                events_total,
                messages_total,
                digest,
                result_bytes,
                result_fnv,
            } => {
                batch.append(
                    *attempt,
                    Body::End(End {
                        rounds: *rounds,
                        events_total: *events_total,
                        messages_total: *messages_total,
                        digest: *digest,
                        result_bytes: *result_bytes,
                        result_fnv: *result_fnv,
                    }),
                )?;
            }
        }
        batch.flush(&rx, &mut emit)?;
    }
    if dict.is_some() {
        return Err(WriteError::Feed(REFUSED));
    }
    Ok(batch.encoder.finish()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::viz::wire::Decoder;
    use days_executor::{CpuFaultInjection, CpuFaultKind};

    #[test]
    fn expired_deadline_never_joins_a_blocked_output() {
        // Model a destination that ignores nonblocking mode. Only this test
        // can release the writer, and it does so after the deadline returns.
        let (release, stalled) = std::sync::mpsc::sync_channel(0);
        let writer = std::thread::spawn(move || {
            stalled.recv_timeout(Duration::from_secs(2)).unwrap();
            Ok(())
        });
        let error = join_writer(writer, Instant::now()).unwrap_err();
        assert!(error.contains("incomplete"));
        release.send(()).unwrap();
    }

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
            .stream(path, Some(2500), None, 7, move |_| {
                frames += 1;
                assert!(frames <= 2, "writer continued after disconnect");
                if frames == 2 {
                    return Err(io::Error::new(io::ErrorKind::BrokenPipe, "reader left"));
                }
                Ok(())
            })
            .unwrap_err();
        assert_eq!(error, "reader left");
        assert_eq!(
            live.record(path, Some(2500), None, 2).unwrap(),
            include_bytes!("../../viz/golden/pulse.bin")
        );
    }

    #[test]
    fn discard_before_any_handoff_sends_nothing() {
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
        let status = drain(rx, dict, 7, false, false, |bytes| {
            decoder.message(bytes, |r| records.push(r)).unwrap();
            Ok(())
        });
        assert!(status.is_err() && decoder.finish().is_err());
        assert!(records.is_empty());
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
        drain(rx, dict, 2, false, false, |bytes| {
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

#[cfg(test)]
mod review;
