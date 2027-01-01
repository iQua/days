//! Bridge a live CPU or Metal feed to the same validator used on replay.
//! The reader stages END. Only the caller can publish it.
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

#[derive(Default)]
struct Stager {
    saved: Vec<u8>,
    seq: u64,
}

impl Stager {
    fn clear(&mut self) {
        self.saved.clear();
        self.seq = 0;
    }

    fn push(&mut self, mut batch: &[u8]) -> io::Result<()> {
        while !batch.is_empty() {
            let len = u32::from_le_bytes(batch[8..12].try_into().unwrap()) as usize;
            let (frame, rest) = batch.split_at(len);
            batch = rest;
            // Committed recordings keep only the winning attempt.
            if frame[6] == 6 {
                self.clear();
                continue;
            }
            if frame.len() > super::RECORDING_LIMIT - self.saved.len() {
                return Err(io::ErrorKind::FileTooLarge.into());
            }
            let required = self.saved.len() + frame.len();
            if required > self.saved.capacity() {
                // The limit is a power of two. Cap growth as well as length.
                self.saved
                    .try_reserve_exact(required.next_power_of_two() - self.saved.len())
                    .map_err(|_| io::ErrorKind::OutOfMemory)?;
            }
            let start = self.saved.len();
            self.saved.extend_from_slice(frame);
            self.saved[start + 7] = 0;
            self.saved[start + 24..start + 32].copy_from_slice(&self.seq.to_le_bytes());
            self.seq += 1;
        }
        Ok(())
    }
}

impl Source {
    /// The reader can hand off tentative records and INVALIDATE, never END.
    /// The final handoff runs here with the remainder of the output deadline.
    pub(crate) fn stream(
        &self,
        path: &Path,
        cut: Option<u64>,
        focus: Option<u64>,
        run_id: u64,
        mut emit: impl FnMut(&[u8], Option<Instant>) -> io::Result<()> + Send + 'static,
    ) -> Result<(), String> {
        let ((mut emit, end), deadline) =
            self.run_live(path, cut, focus, move |rx, dict, windows, timing| {
                let end = drain(rx, dict, run_id, windows, timing, false, |bytes| {
                    emit(bytes, None)
                })?;
                Ok((emit, end))
            })?;
        super::remaining(deadline)?;
        emit(&end, Some(deadline)).map_err(|e| e.to_string())
    }

    /// Stage a validated recording privately. A late reader can only
    /// write to the temporary file. The caller owns the rename.
    pub(crate) fn stage_live<T: Send + 'static>(
        &self,
        path: &Path,
        cut: Option<u64>,
        focus: Option<u64>,
        run_id: u64,
        stage: impl FnOnce(Vec<u8>) -> io::Result<T> + Send + 'static,
    ) -> Result<(T, Instant), String> {
        self.run_live(path, cut, focus, move |rx, dict, windows, timing| {
            let mut stager = Stager::default();
            let end = drain(rx, dict, run_id, windows, timing, true, |frame| {
                if frame.is_empty() {
                    stager.clear();
                    return Ok(());
                }
                stager.push(frame)
            })?;
            stager.push(&end)?;
            Ok(stage(stager.saved)?)
        })
    }

    /// Stream tentative records live and stage the confirmed winner from the
    /// same run. Neither live END nor the staged file is published on failure.
    pub(crate) fn stream_and_stage<T: Send + 'static>(
        &self,
        path: &Path,
        cut: Option<u64>,
        focus: Option<u64>,
        run_id: u64,
        mut emit: impl FnMut(&[u8], Option<Instant>) -> io::Result<()> + Send + 'static,
        stage: impl FnOnce(Vec<u8>) -> io::Result<T> + Send + 'static,
    ) -> Result<(T, Instant), String> {
        let ((mut emit, end, prepared), deadline) =
            self.run_live(path, cut, focus, move |rx, dict, windows, timing| {
                let mut stager = Stager::default();
                let end = drain(rx, dict, run_id, windows, timing, false, |bytes| {
                    stager.push(bytes)?;
                    emit(bytes, None)
                })?;
                stager.push(&end)?;
                let prepared = stage(stager.saved)?;
                Ok((emit, end, prepared))
            })?;
        super::remaining(deadline)?;
        emit(&end, Some(deadline)).map_err(|e| e.to_string())?;
        super::remaining(deadline)?;
        Ok((prepared, deadline))
    }

    fn run_live<T: Send + 'static>(
        &self,
        path: &Path,
        cut: Option<u64>,
        focus: Option<u64>,
        read: impl FnOnce(VizReceiver, Dict, bool, bool) -> Result<T, WriteError> + Send + 'static,
    ) -> Result<(T, Instant), String> {
        let Self::Live {
            backend,
            pages,
            tap_headroom_bytes,
            windows,
        } = *self
        else {
            return Err("streaming requires a live multicore or Metal source".into());
        };
        if matches!(backend, Backend::Scalar) {
            return Err("streaming requires a live multicore or Metal source".into());
        }
        #[cfg(not(all(feature = "metal", target_vendor = "apple")))]
        if matches!(backend, Backend::Metal) {
            return Err("Metal recording requires an Apple build with --features viz,metal".into());
        }
        let (image, mut dict) = prepare(path, cut, focus, backend, true)?;
        if windows {
            dict.select_window_routes(focus);
        }
        let run = |tap: Option<&mut VizObserver>| -> Result<days_executor::RunResult, String> {
            match backend {
                Backend::Cpu(workers) => {
                    let config = CpuConfig {
                        workers,
                        ..Default::default()
                    };
                    viz::run_cpu(&image, cut, config, tap)
                        .map(|cpu| cpu.result)
                        .map_err(|e| e.to_string())
                }
                #[cfg(all(feature = "metal", target_vendor = "apple"))]
                Backend::Metal => {
                    let config = days_executor::MetalConfig {
                        capacity_caps: days::STOCK_CAPACITY_CAPS,
                        ..Default::default()
                    };
                    viz::run_metal(&image, cut, config, tap)
                        .map(|metal| metal.result)
                        .map_err(|e| format!("Metal run failed: {e:?}"))
                }
                _ => unreachable!(),
            }
        };
        // The recorder owns the dictionary. The tap budgets its own projection.
        // Refuse a clearly unfunded copy before allocating any group buffers.
        let Some(groups) = projection(&dict.groups, tap_headroom_bytes) else {
            drop(dict);
            run(None)?;
            return Err(REFUSED.into());
        };
        let (tap, rx) = VizObserver::channel(groups, pages);
        let mut tap = tap.with_host_headroom(tap_headroom_bytes);
        if windows {
            tap = tap.with_windows();
        }
        let timing = std::env::var_os("DAYS_VIZ_TIMING").is_some();
        let writer =
            match std::thread::Builder::new().spawn(move || read(rx, dict, windows, timing)) {
                Ok(writer) => writer,
                Err(e) => {
                    drop(tap);
                    run(None)?;
                    return Err(format!("cannot start live writer: {e}"));
                }
            };
        if timing {
            mark("cpu_start", Instant::now());
        }
        let result = run(Some(&mut tap));
        if timing {
            mark("cpu_return", Instant::now());
        }
        if let Ok(summary) = &result {
            tap.confirm(summary);
        }
        // Confirmation hashes the Summary before queuing END. Only the
        // remaining output work is timed, including any queued prefix.
        let queued = Instant::now();
        let deadline = queued + super::LIVE_TIMEOUT;
        if timing {
            mark("output_start", queued);
        }
        drop(tap);
        let output = join_writer(writer, deadline);
        result?;
        Ok((output?, deadline))
    }
}

// One overall wait, even if a transport makes occasional progress or
// ignores nonblocking mode. On timeout dropping JoinHandle does not join.
fn join_writer<T>(
    writer: std::thread::JoinHandle<Result<T, WriteError>>,
    deadline: Instant,
) -> Result<T, String> {
    loop {
        let left = super::remaining(deadline)?;
        if writer.is_finished() {
            break;
        }
        std::thread::sleep(left.min(Duration::from_millis(1)));
    }
    writer
        .join()
        .map_err(|_| "live writer panicked")?
        .map_err(|e| e.to_string())
}

const REFUSED: &str = "Live tap refused before Start. Reserve ordinary memory, then supply sufficient --tap-headroom-bytes";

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
    windows: bool,
    committed: bool,
    active: Option<u32>,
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

    fn invalidate<T>(
        &mut self,
        reason: u32,
        emit: &mut impl FnMut(&[u8]) -> io::Result<()>,
    ) -> Result<T, WriteError> {
        if self.sent != 0 {
            // The DICT buffer alone is large enough for this terminal control.
            self.encoder
                .invalidate(self.sent, reason, &mut self.bytes)?;
            emit(&self.bytes)?;
        }
        Err(WriteError::Feed("live attempt invalidated"))
    }

    fn retract(
        &mut self,
        emit: &mut impl FnMut(&[u8]) -> io::Result<()>,
    ) -> Result<(), WriteError> {
        self.active = None;
        if self.committed || self.sent == 0 {
            if self.committed {
                emit(&[])?;
            }
            self.encoder = if self.windows {
                Encoder::windows()
            } else {
                Encoder::default()
            };
            self.bytes.clear();
            self.next = 0;
            self.sent = 0;
        } else {
            self.encoder.invalidate(self.sent, 1, &mut self.bytes)?;
            emit(&self.bytes)?;
            self.sent += 1;
            self.next = self.sent;
            self.bytes.clear();
        }
        Ok(())
    }

    fn discard(
        &mut self,
        rx: &VizReceiver,
        emit: &mut impl FnMut(&[u8]) -> io::Result<()>,
    ) -> Result<Option<u32>, WriteError> {
        let Some((attempt, reason)) = rx.discarded() else {
            return Ok(None);
        };
        if reason != 1 {
            return self.invalidate(reason, emit);
        }
        if self.active.is_some_and(|a| a <= attempt) {
            self.retract(emit)?;
        }
        Ok(Some(attempt))
    }

    fn flush(
        &mut self,
        rx: &VizReceiver,
        emit: &mut impl FnMut(&[u8]) -> io::Result<()>,
    ) -> Result<(), WriteError> {
        // The next transport handoff must see discard even if the FIFO
        // INVALIDATE is behind pages of already completed rounds or windows.
        self.discard(rx, emit)?;
        if !self.bytes.is_empty() {
            emit(&self.bytes)?;
            self.sent = self.next;
            self.bytes.clear();
        }
        Ok(())
    }
}

fn attempt_of(record: &Tap) -> u32 {
    match record {
        Tap::Start { attempt }
        | Tap::Gap { attempt, .. }
        | Tap::End { attempt, .. }
        | Tap::Invalidate { attempt, .. } => *attempt,
        Tap::Round(r) => r.attempt,
        Tap::Window(w) => w.attempt,
    }
}

fn drain(
    mut rx: VizReceiver,
    mut dict: Dict,
    run_id: u64,
    windows: bool,
    timing: bool,
    committed: bool,
    mut emit: impl FnMut(&[u8]) -> io::Result<()>,
) -> Result<Vec<u8>, WriteError> {
    let mut batch = Batch {
        run_id,
        windows,
        committed,
        encoder: if windows {
            Encoder::windows()
        } else {
            Encoder::default()
        },
        ..Default::default()
    };
    let mut buffers = Buffers::default();
    let mut reserved = false;
    let mut started = Instant::now();
    loop {
        let discarded = batch.discard(&rx, &mut emit)?;
        let Some(record) = rx.try_recv() else {
            batch.flush(&rx, &mut emit)?;
            if rx.is_closed() {
                break;
            }
            rx.idle();
            continue;
        };
        if discarded.is_some_and(|d| attempt_of(record) <= d) {
            continue;
        }
        if batch.bytes.is_empty() {
            started = Instant::now();
        }
        match record {
            Tap::Start { attempt } => {
                if batch.active.is_some() {
                    return Err(WriteError::Feed("duplicate live start"));
                }
                let n = if dict.mode == 0 {
                    dict.links.len()
                } else {
                    dict.groups.len()
                };
                let Body::Dict(d) = batch.append(*attempt, Body::Dict(dict))? else {
                    unreachable!()
                };
                dict = d;
                batch.active = Some(*attempt);
                batch.flush(&rx, &mut emit)?;
                if batch.active.is_some() && !reserved {
                    let Ok(b) = batch.reserve(windows, n) else {
                        let reason = rx
                            .discarded()
                            .filter(|&(_, r)| r != 1)
                            .map_or(3, |(_, r)| r);
                        return batch.invalidate(reason, &mut emit);
                    };
                    buffers = b;
                    reserved = true;
                }
                continue;
            }
            Tap::Window(w) => {
                if timing && w.first == 0 {
                    mark("first_window", w.completed);
                }
                buffers.samples.clear();
                if w.rows.len() > buffers.samples.capacity() {
                    return batch.invalidate(3, &mut emit);
                }
                buffers.samples.extend_from_slice(&w.rows);
                let window = Window {
                    first: w.first,
                    next: w.next,
                    f: w.f,
                    h: w.h,
                    events: w.events,
                    messages: w.messages,
                    skipped: w.skipped,
                    digest: w.digest,
                    rows: buffers.samples,
                };
                let Body::Window(encoded) = batch.append(w.attempt, Body::Window(window))? else {
                    unreachable!()
                };
                buffers.samples = encoded.rows;
            }
            Tap::Round(r) => {
                if timing && r.round == 0 {
                    mark("first_round", r.completed);
                }
                buffers.rows.clear();
                if r.rows.len() > buffers.rows.capacity() {
                    return batch.invalidate(3, &mut emit);
                }
                buffers.rows.extend(r.rows.iter().map(|s| Sample {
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
                    rows: buffers.rows,
                    partitions: Vec::new(),
                };
                let Body::Round(encoded) = batch.append(r.attempt, Body::Round(round))? else {
                    unreachable!()
                };
                buffers.rows = encoded.rows;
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
                buffers.states.clear();
                if s.rows.len() > buffers.states.capacity() {
                    return batch.invalidate(3, &mut emit);
                }
                buffers.states.extend(s.rows.iter().map(|r| State {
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
                    rows: buffers.states,
                };
                let Body::Snapshot(encoded) = batch.append(*attempt, Body::Snapshot(snapshot))?
                else {
                    unreachable!()
                };
                buffers.states = encoded.rows;
            }
            Tap::Invalidate { reason: 1, .. } if batch.active.is_some() => {
                batch.retract(&mut emit)?;
                continue;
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
                let attempt = *attempt;
                let end = End {
                    rounds: *rounds,
                    events_total: *events_total,
                    messages_total: *messages_total,
                    digest: *digest,
                    result_bytes: *result_bytes,
                    result_fnv: *result_fnv,
                };
                // Keep END out of the last v1 batch, even on a full backlog.
                batch.flush(&rx, &mut emit)?;
                batch.append(attempt, Body::End(end))?;
                batch.encoder.finish()?;
                return Ok(batch.bytes);
            }
        }
        batch.flush(&rx, &mut emit)?;
    }
    if !reserved {
        return Err(WriteError::Feed(REFUSED));
    }
    Err(WriteError::Feed("incomplete live stream"))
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
    fn finished_staging_cannot_win_after_expiry() {
        let writer = std::thread::spawn(|| Ok(()));
        while !writer.is_finished() {
            std::thread::yield_now();
        }
        assert!(
            join_writer(writer, Instant::now())
                .unwrap_err()
                .contains("timed out")
        );
    }

    #[test]
    fn abandoned_writer_cannot_deliver_end_after_release() {
        use std::sync::mpsc::channel;
        let path = Path::new("viz/recorder/pulse.toml");
        let (image, dict) = prepare(path, Some(2500), None, Backend::Cpu(1), true).unwrap();
        let (tap, rx) = VizObserver::channel(vec![], 4);
        let mut tap = tap.with_host_headroom(1 << 20);
        let config = CpuConfig {
            workers: 1,
            ..Default::default()
        };
        let run = viz::run_cpu(&image, Some(2500), config, Some(&mut tap)).unwrap();
        tap.confirm(&run.result);
        drop(tap);

        // END is already queued behind this blocked DICT. Even if the
        // destination recovers later the abandoned writer cannot commit it.
        let (frames, received) = channel();
        let (release, wait) = channel();
        let writer = std::thread::spawn(move || {
            drain(rx, dict, 2, false, false, false, |bytes| {
                frames.send(bytes.to_vec()).unwrap();
                if bytes[6] == 1 {
                    wait.recv_timeout(Duration::from_secs(2)).unwrap();
                }
                Ok(())
            })
        });
        let mut decoder = Decoder::default();
        let dict = received.recv_timeout(Duration::from_secs(2)).unwrap();
        decoder.message(&dict, |_| ()).unwrap();
        assert!(
            join_writer(writer, Instant::now())
                .unwrap_err()
                .contains("timed out")
        );
        release.send(()).unwrap();
        for batch in received {
            decoder
                .message(&batch, |r| assert!(!matches!(r.body, Body::End(_))))
                .unwrap();
        }
        assert!(decoder.finish().is_err());
    }

    #[test]
    fn disconnect_ends_only_the_output() {
        let path = Path::new("viz/recorder/pulse.toml");
        let live = Source::Live {
            backend: Backend::Cpu(1),
            windows: false,
            pages: 4,
            tap_headroom_bytes: 1 << 20,
        };
        let mut frames = 0;
        let error = live
            .stream(path, Some(2500), None, 7, move |_, _| {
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
        let (image, dict) = prepare(path, Some(2500), None, Backend::Cpu(1), true).unwrap();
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
        let status = drain(rx, dict, 7, false, false, false, |bytes| {
            decoder.message(bytes, |r| records.push(r)).unwrap();
            Ok(())
        });
        assert!(status.is_err() && decoder.finish().is_err());
        assert!(records.is_empty());
    }

    #[test]
    fn stalled_writer_recovers_the_final_prefix_before_end() {
        let path = Path::new("viz/recorder/pulse.toml");
        let (image, dict) = prepare(path, Some(2500), None, Backend::Cpu(1), true).unwrap();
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
        let end = drain(rx, dict, 2, false, false, false, |bytes| {
            decoder.message(bytes, |r| bodies.push(r.body)).unwrap();
            Ok(())
        })
        .unwrap();
        decoder.message(&end, |r| bodies.push(r.body)).unwrap();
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

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    #[test]
    fn metal_retry_skips_discarded_records_and_stages_only_the_winner() {
        let path = Path::new("viz/recorder/pulse.toml");
        let (image, dict) = prepare(path, Some(2500), None, Backend::Metal, true).unwrap();
        let config = days_executor::MetalConfig {
            max_channel_events_per_stream: Some(0),
            ..Default::default()
        };
        // Unread retries before the first handoff skip all discarded attempts
        // in both tentative and committed modes, for both v2 windows and v1 exact.
        for windows in [true, false] {
            for committed in [false, true] {
                let (tap, rx) = VizObserver::channel(vec![], 4);
                let mut tap = tap.with_host_headroom(1 << 20);
                if windows {
                    tap = tap.with_windows();
                }
                let run = viz::run_metal(&image, Some(2500), config, Some(&mut tap)).unwrap();
                let winner = run.capacity_retry_trace.len() as u32;
                assert!(winner >= 1);
                tap.confirm(&run.result);
                drop(tap);
                let mut bytes = Vec::new();
                let end = drain(rx, dict.clone(), 9, windows, false, committed, |chunk| {
                    if chunk.is_empty() {
                        bytes.clear();
                    } else {
                        bytes.extend_from_slice(chunk);
                    }
                    Ok(())
                })
                .unwrap();
                bytes.extend_from_slice(&end);
                let mut decoder = Decoder::default();
                let mut tags = Vec::new();
                let mut attempts = Vec::new();
                decoder
                    .push(&bytes, |r| {
                        attempts.push(r.header.attempt);
                        tags.push(match r.body {
                            Body::Dict(_) => 1u8,
                            Body::Round(_) => 2,
                            Body::Window(_) => 7,
                            Body::Invalidate(_) => 6,
                            Body::End(_) => 5,
                            _ => 0,
                        });
                    })
                    .unwrap();
                decoder.finish().unwrap();
                assert!(
                    !tags.contains(&6),
                    "discard before handoff leaked INVALIDATE: {tags:?}"
                );
                assert!(attempts.iter().all(|&a| a == winner), "{attempts:?}");
            }
        }
        // When DICT(0) is already handed off before retry, the next handoff
        // must immediately retract attempt 0 without flushing queued attempt 0
        // records, then resume with the winning attempt on both live modes.
        for windows in [true, false] {
            let (tap, rx) = VizObserver::channel(vec![], 4);
            let mut tap = tap.with_host_headroom(1 << 20);
            if windows {
                tap = tap.with_windows();
            }
            let (sent_dict, wait_dict) = std::sync::mpsc::sync_channel(0);
            let (release, wait_release) = std::sync::mpsc::sync_channel(0);
            let d = dict.clone();
            let reader = std::thread::spawn(move || {
                let mut bytes = Vec::new();
                let mut stalled = false;
                let end = drain(rx, d, 9, windows, false, false, |chunk| {
                    bytes.extend_from_slice(chunk);
                    if !stalled && chunk[6] == 1 && chunk[12..16] == [0; 4] {
                        stalled = true;
                        sent_dict.send(()).unwrap();
                        wait_release.recv_timeout(Duration::from_secs(10)).unwrap();
                    }
                    Ok(())
                })
                .unwrap();
                bytes.extend_from_slice(&end);
                bytes
            });
            let mut slow = config;
            slow.rounds_per_command_buffer = 1;
            let run = viz::run_metal(&image, Some(2500), slow, Some(&mut tap)).unwrap();
            let winner = run.capacity_retry_trace.len() as u32;
            tap.confirm(&run.result);
            drop(tap);
            // If the reader reached DICT(0) before discard, release it now and
            // require immediate INVALIDATE at seq 1 with zero stale attempt-0 rows.
            let saw_dict0 = wait_dict.recv_timeout(Duration::from_millis(50)).is_ok();
            if saw_dict0 {
                release.send(()).unwrap();
            }
            let bytes = reader.join().unwrap();
            let mut decoder = Decoder::default();
            let mut records = Vec::new();
            decoder
                .push(&bytes, |r| {
                    records.push((
                        r.header.attempt,
                        r.header.seq,
                        match r.body {
                            Body::Dict(_) => 1u8,
                            Body::Round(_) => 2,
                            Body::Gap(_) => 3,
                            Body::Snapshot(_) => 4,
                            Body::End(_) => 5,
                            Body::Invalidate(_) => 6,
                            Body::Window(_) => 7,
                        },
                    ));
                })
                .unwrap();
            decoder.finish().unwrap();
            if saw_dict0 {
                assert_eq!(records[0], (0, 0, 1));
                assert_eq!(
                    records[1],
                    (0, 1, 6),
                    "stale record before INVALIDATE: {records:?}"
                );
                assert_eq!(records[2], (winner, 2, 1));
            }
            assert_eq!(records.last().unwrap().0, winner);
            assert_eq!(records.last().unwrap().2, 5);
        }
    }

    #[test]
    fn stream_and_stage_matches_live_and_committed_and_preserves_failure_atomicity() {
        let path = Path::new("viz/recorder/pulse.toml");
        for windows in [true, false] {
            let live = Source::Live {
                backend: Backend::Cpu(2),
                windows,
                pages: 4,
                tap_headroom_bytes: 1 << 20,
            };
            let live_bytes = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let sink = live_bytes.clone();
            let (committed, _) = live
                .stream_and_stage(
                    path,
                    Some(2500),
                    None,
                    11,
                    move |frame, _| {
                        sink.lock().unwrap().extend_from_slice(frame);
                        Ok(())
                    },
                    Ok,
                )
                .unwrap();
            let live_bytes = live_bytes.lock().unwrap().clone();
            let mut live_recs = Vec::new();
            let mut live_dec = Decoder::default();
            live_dec.push(&live_bytes, |r| live_recs.push(r)).unwrap();
            live_dec.finish().unwrap();

            let mut comm_recs = Vec::new();
            let mut comm_dec = Decoder::default();
            comm_dec.push(&committed, |r| comm_recs.push(r)).unwrap();
            comm_dec.finish().unwrap();

            assert_eq!(live_recs.len(), comm_recs.len());
            for (l, c) in live_recs.iter().zip(&comm_recs) {
                assert_eq!(c.header.flags, 0);
                assert_eq!(l.header.attempt, c.header.attempt);
                assert_eq!(l.header.run_id, c.header.run_id);
                assert_eq!(l.body, c.body);
            }
        }

        // Disconnected live output must fail without invoking stage.
        let staged = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let staged_flag = staged.clone();
        let err = Source::Live {
            backend: Backend::Cpu(1),
            windows: true,
            pages: 4,
            tap_headroom_bytes: 1 << 20,
        }
        .stream_and_stage(
            path,
            Some(2500),
            None,
            12,
            |_, _| Err(io::Error::new(io::ErrorKind::BrokenPipe, "client left")),
            move |_| {
                staged_flag.store(true, std::sync::atomic::Ordering::Relaxed);
                Ok(())
            },
        )
        .unwrap_err();
        assert_eq!(err, "client left");
        assert!(!staged.load(std::sync::atomic::Ordering::Relaxed));
    }
}

#[cfg(test)]
mod review;
