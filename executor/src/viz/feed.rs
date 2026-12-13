use std::fmt::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use crossbeam::atomic::AtomicCell;

#[cfg(test)]
#[path = "stall.rs"]
mod stall;

use super::{Directions, WindowRecord, WindowSample};
use crate::partition::{PartitionedResult, slice::FnvWriter};
use crate::{LinkId, RunResult, SimulationImage};

/// A direction, or a reduction over the named directions of one group.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sample {
    pub busy: u64,
    pub wait: u64,
    pub marks: u32,
    pub xoff: u32,
    pub xon: u32,
    pub paused: u8,
}

/// Minima before the drain and over nonempty outbound frames, respectively.
/// A present time can equal u64::MAX.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Partition {
    pub local: Option<u64>,
    pub sent: Option<u64>,
    pub events: u64,
}

#[derive(Clone, Debug)]
pub struct RoundRecord {
    pub attempt: u32,
    pub round: u64,
    pub f: u64,
    pub h: u128,
    pub events: u64,
    pub messages: u64,
    pub digest: u64,
    pub rows: Vec<Sample>,
    pub partitions: Vec<Partition>,
    /// Producer-side completion and last productive drain, outside the wire digest.
    pub completed: Instant,
    pub last_drain: Instant,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct State {
    pub busy_total: u128,
    pub wait: u64,
    pub paused: u8,
    pub marks_total: u128,
    pub xoff_total: u128,
    pub xon_total: u128,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Snapshot {
    pub resume: u64,
    pub prev_h: u128,
    pub events_total: u128,
    pub messages_total: u128,
    pub digest: u64,
    pub rows: Vec<State>,
}

/// A tentative attempt. The recorder supplies the dictionary and framing.
/// A Gap carries its matching snapshot in the same handoff.
#[derive(Clone, Debug)]
pub enum Record {
    Start {
        attempt: u32,
    },
    Round(RoundRecord),
    Window(WindowRecord),
    Gap {
        attempt: u32,
        first: u64,
        snapshot: Snapshot,
    },
    End {
        attempt: u32,
        rounds: u64,
        events_total: u128,
        messages_total: u128,
        digest: u64,
        result_bytes: u64,
        result_fnv: u64,
    },
    Invalidate {
        attempt: u32,
        reason: u32,
    },
}

type Slot = AtomicCell<Option<Box<[Record; 1]>>>;
type Page = (Vec<Sample>, Vec<Partition>);

// Private to the coordinator. Only fully returned records replenish this pool.
#[derive(Default)]
struct Pool {
    rounds: Vec<Page>,
    windows: Vec<Vec<WindowSample>>,
    recovery: Option<Vec<State>>,
    reclaimed: usize,
}

// The producer publishes complete records. The reader puts each borrowed
// box back into its original slot before advancing its own release cursor.
// Neither endpoint reserves a slot in the other endpoint's visible state.
struct Ring {
    capacity: u32,
    slots: OnceLock<Vec<Slot>>,
    published: AtomicUsize,
    returned: AtomicUsize,
    // Latest discarded attempt. Zero means no discard. Otherwise the high word
    // is the attempt and the low word the nonzero v1 reason.
    discard: AtomicU64,
    closed: AtomicBool,
}

struct Cursor {
    ring: Arc<Ring>,
    next: usize,
}

impl Cursor {
    fn pair(capacity: usize) -> (Self, Self) {
        const {
            assert!(Slot::is_lock_free());
        }
        let ring = Arc::new(Ring {
            // Out-of-range capacities are refused at admission just like zero.
            capacity: u32::try_from(capacity).unwrap_or(0),
            slots: OnceLock::new(),
            published: AtomicUsize::new(0),
            returned: AtomicUsize::new(0),
            discard: AtomicU64::new(0),
            closed: AtomicBool::new(false),
        });
        (
            Self {
                ring: ring.clone(),
                next: 0,
            },
            Self { ring, next: 0 },
        )
    }

    fn discard(&self, attempt: u32, reason: u32) {
        self.ring.discard.store(
            (u64::from(attempt) << 32) | u64::from(reason),
            Ordering::Release,
        );
    }

    fn send(&mut self, record: Record) -> bool {
        if self.ring.closed.load(Ordering::Acquire) {
            return false;
        }
        let slots = self.ring.slots.get().unwrap();
        let slot = &slots[self.next];
        let mut page = slot.take().expect("producer owns an empty slot");
        page[0] = record;
        slot.store(Some(page));
        self.next = advance(self.next, slots.len());
        self.ring.published.store(self.next, Ordering::Release);
        true
    }
}

fn advance(index: usize, len: usize) -> usize {
    if index + 1 == len { 0 } else { index + 1 }
}

impl Pool {
    fn reclaim(&mut self, ring: &Ring) {
        // Take one snapshot. Never retry a read or wait for a missing credit.
        let until = ring.returned.load(Ordering::Acquire);
        let slots = ring.slots.get().unwrap();
        while self.reclaimed != until {
            let slot = &slots[self.reclaimed];
            let mut page = slot.take().expect("reader returned a complete slot");
            match std::mem::replace(&mut page[0], Record::Start { attempt: 0 }) {
                Record::Round(r) => self.rounds.push((r.rows, r.partitions)),
                Record::Window(w) => self.windows.push(w.rows),
                Record::Gap { snapshot, .. } => self.recovery = Some(snapshot.rows),
                _ => {}
            }
            slot.store(Some(page));
            self.reclaimed = advance(self.reclaimed, slots.len());
        }
    }
}

impl Drop for Cursor {
    fn drop(&mut self) {
        self.ring.closed.store(true, Ordering::Release);
    }
}

/// The single writer-side consumer of a live feed.
pub struct VizReceiver {
    inbox: Cursor,
    borrowed: Option<Box<[Record; 1]>>,
    boundary: usize,
    drained: usize,
    sleep_us: u64,
    closed: bool,
}

impl VizReceiver {
    /// Return the latest discarded attempt and reason, even with unread records
    /// queued. Check before each transport handoff. For a terminal reason (2/3),
    /// drop unsent updates and invalidate any visible attempt. For retry (1),
    /// retract any visible attempt `<= discarded`, skip remaining records up to
    /// that attempt, and continue with the replacement Start.
    /// Refusal before Start and normal completion both leave it unset.
    pub fn discarded(&self) -> Option<(u32, u32)> {
        let value = self.inbox.ring.discard.load(Ordering::Acquire);
        (value != 0).then_some(((value >> 32) as u32, value as u32))
    }

    /// Return the previous slot to the publisher and borrow the next record, if ready.
    pub fn try_recv(&mut self) -> Option<&Record> {
        let ring = &self.inbox.ring;
        if let Some(page) = self.borrowed.take() {
            let slots = ring.slots.get().unwrap();
            #[cfg(test)]
            let returning = matches!(page[0], Record::Round(_) | Record::Gap { .. });
            slots[self.inbox.next].store(Some(page));
            #[cfg(test)]
            if returning {
                stall::before_release();
            }
            self.inbox.next = advance(self.inbox.next, slots.len());
            ring.returned.store(self.inbox.next, Ordering::Release);
        }
        // Acquire all currently published slots in one batch. A merge is
        // visible immediately, even if no further round is ever produced.
        if self.inbox.next == self.boundary {
            let closed = ring.closed.load(Ordering::Acquire);
            self.boundary = ring.published.load(Ordering::Acquire);
            if self.inbox.next == self.boundary {
                self.closed = closed;
                return None;
            }
        }
        self.drained = self.drained.saturating_add(1);
        self.borrowed = ring.slots.get().unwrap()[self.inbox.next].take();
        self.borrowed.as_ref().map(|page| &page[0])
    }

    /// After an empty poll, pause only the reader. Drain all ready records with
    /// `try_recv` before calling this once. The requested sleep is at most 500 µs,
    /// leaving room for writer batching within 8 ms. OS scheduling can add delay.
    pub fn idle(&mut self) {
        let delay = self.idle_delay();
        let ring = &self.inbox.ring;
        if !ring.closed.load(Ordering::Acquire)
            && ring.published.load(Ordering::Acquire) == self.inbox.next
        {
            std::thread::sleep(delay);
        }
    }

    fn idle_delay(&mut self) -> Duration {
        let drained = std::mem::take(&mut self.drained);
        let capacity = self.inbox.ring.capacity as usize;
        // A small batch leaves ample headroom. Shorten the next wait when a
        // drain spans at least a quarter of the ring, including burst traffic.
        if drained < capacity / 16 {
            self.sleep_us = (self.sleep_us * 2).min(500);
        } else if drained >= capacity / 4 {
            self.sleep_us = (self.sleep_us / 2).max(50);
        }
        Duration::from_micros(self.sleep_us)
    }

    /// True once a poll has observed a drained, closed feed. Only End confirms success.
    pub fn is_closed(&self) -> bool {
        self.closed
    }
}

/// Single producer. Construct one channel per run, then call confirm on success.
pub struct VizObserver {
    output: Option<Cursor>,
    pub(super) headroom: usize,
    pub(crate) windows: bool,
    pool: Pool,
    groups: Vec<Vec<u32>>,
    group_of: Vec<usize>,
    links: usize,
    k: usize,
    lookahead: u64,
    end: u128,
    attempt: Option<u32>,
    prefix: Snapshot,
    gap: Option<u64>,
    scratch: Vec<Sample>,
}

fn filled<T: Default + Clone>(len: usize) -> Option<Vec<T>> {
    let mut out = Vec::new();
    out.try_reserve_exact(len).ok()?;
    out.resize(len, T::default());
    Some(out)
}

const FNV_PRIME: u64 = 0x100000001b3;

#[inline]
pub(super) fn feed(mut hash: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        hash = (hash ^ u64::from(b)).wrapping_mul(FNV_PRIME);
    }
    hash
}

impl VizObserver {
    /// Supply the residual budget with [Self::with_host_headroom] before running.
    /// Each page reserves 64 rounds. Four pages are recommended for live runs.
    /// Empty groups select individual links. Otherwise use a sorted, disjoint cover
    /// of the packet egress ordinals, in increasing order of each group's first member.
    pub fn channel(groups: Vec<Vec<u32>>, pages: usize) -> (Self, VizReceiver) {
        Self::with_slots(groups, pages.checked_mul(64).unwrap_or(0))
    }

    /// Select an exact number of round slots plus separate control and recovery space.
    /// As with [Self::channel], the initial feed budget is zero.
    pub fn with_slots(groups: Vec<Vec<u32>>, slots: usize) -> (Self, VizReceiver) {
        // Allocate only the fixed channel header. Storage depends on the
        // complete image, partition plan and group projection at run entry.
        let (output, inbox) = Cursor::pair(slots);
        (
            Self {
                output: Some(output),
                headroom: 0,
                windows: false,
                pool: Pool::default(),
                groups,
                group_of: Vec::new(),
                links: 0,
                k: 0,
                lookahead: 0,
                end: 0,
                attempt: None,
                prefix: Snapshot::default(),
                gap: None,
                scratch: Vec::new(),
            },
            VizReceiver {
                inbox,
                borrowed: None,
                boundary: 0,
                drained: 0,
                sleep_us: 50,
                closed: false,
            },
        )
    }

    /// Grant only bytes left after reserving the peak of the ordinary run,
    /// all colocated ranks and other work. CPU queues grow dynamically, so
    /// the executor cannot infer this from available host memory. Without
    /// a positive grant the feed closes before Start and CPU runs normally.
    pub fn with_host_headroom(mut self, bytes: usize) -> Self {
        self.headroom = bytes;
        self
    }

    /// Sample owners at the first safe cut, approximately 30 Hz and Finish.
    /// Each page holds 64 windows. Exact per-round collection remains the default
    /// for existing executor clients. Windows require an unpartitioned CPU or Metal run.
    pub fn with_windows(mut self) -> Self {
        self.windows = true;
        self
    }

    pub(crate) fn begin(
        &mut self,
        attempt: u32,
        links: &[LinkId],
        lookahead: u64,
        end: u128,
        k: usize,
    ) -> bool {
        if self.output.is_none() {
            return false;
        }
        if self.prepare(links, lookahead, end, k, 0).is_none() {
            self.invalidate(3);
            return false;
        }
        self.attempt = Some(attempt);
        self.send(Record::Start { attempt })
    }

    pub(crate) fn storage_for(
        &self,
        links: usize,
        k: usize,
        retries: usize,
    ) -> Option<(usize, usize)> {
        let slots = self.output.as_ref()?.ring.capacity as usize;
        let rows = if self.groups.is_empty() {
            links
        } else {
            self.groups.len()
        };
        if slots == 0 {
            return None;
        }
        u32::try_from(links).ok()?;
        u32::try_from(88 + (rows as u128 + k as u128) * 32).ok()?;
        u32::try_from(96 + rows as u128 * 80).ok()?;
        let mut bytes = super::Storage::default();
        bytes.add::<Ring>(1)?;
        bytes.add::<VizObserver>(1)?;
        bytes.add::<VizReceiver>(1)?;
        bytes.add::<Vec<u32>>(self.groups.capacity())?;
        for group in &self.groups {
            bytes.add::<u32>(group.capacity())?;
        }
        let records = slots.checked_add(5)?.checked_add(retries.checked_mul(2)?)?;
        bytes.add::<Slot>(records)?;
        bytes.add::<Record>(records)?;
        if self.windows {
            // Reserve a terminal row buffer even if the reader holds every credit.
            let count = slots.checked_add(1)?;
            bytes.add::<Vec<WindowSample>>(count)?;
            bytes.add::<WindowSample>(rows.checked_mul(count)?)?;
        } else {
            bytes.add::<Page>(slots)?;
            bytes.add::<Sample>(rows.checked_mul(slots.checked_add(1)?)?)?;
            bytes.add::<Partition>(k.checked_mul(slots)?)?;
            bytes.add::<State>(rows.checked_mul(2)?)?;
        }
        if !self.groups.is_empty() {
            bytes.add::<usize>(links)?;
        }
        Some((rows, bytes.0))
    }

    pub(crate) fn prepare(
        &mut self,
        links: &[LinkId],
        lookahead: u64,
        end: u128,
        k: usize,
        retries: usize,
    ) -> Option<u64> {
        if self.attempt.is_some() {
            return None;
        }
        let grouped = !self.groups.is_empty();
        let (rows, bytes) = self.storage_for(links.len(), k, retries)?;
        let ring = &self.output.as_ref()?.ring;
        let capacity = ring.capacity as usize;
        if bytes > self.headroom {
            return None;
        }
        if end > 1 << 64 || !links.windows(2).all(|pair| pair[0] < pair[1]) {
            return None;
        }

        let mut hash = feed(
            0xcbf29ce484222325,
            if self.windows { b"DVIZ2" } else { b"DVIZ1" },
        );
        hash = feed(hash, &lookahead.to_le_bytes());
        hash = feed(hash, &end.to_le_bytes());
        hash = feed(hash, &[u8::from(grouped)]);
        hash = feed(hash, &(rows as u32).to_le_bytes());
        if grouped {
            self.group_of = super::filled(links.len(), usize::MAX)?;
            let mut previous = None;
            for (group, members) in self.groups.iter().enumerate() {
                let first = *members.first()?;
                if previous.is_some_and(|p| p >= first)
                    || !members.windows(2).all(|pair| pair[0] < pair[1])
                {
                    return None;
                }
                previous = Some(first);
                hash = feed(hash, &u32::try_from(members.len()).ok()?.to_le_bytes());
                for &i in members {
                    if std::mem::replace(self.group_of.get_mut(i as usize)?, group) != usize::MAX {
                        return None;
                    }
                    hash = feed(hash, &links[i as usize].0.to_le_bytes());
                }
            }
            if self.group_of.contains(&usize::MAX) {
                return None;
            }
        } else {
            for link in links {
                hash = feed(hash, &1u32.to_le_bytes());
                hash = feed(hash, &link.0.to_le_bytes());
            }
        }

        self.links = links.len();
        self.k = k;
        self.lookahead = lookahead;
        self.end = end;
        self.prefix.digest = hash;
        if self.windows {
            self.pool.windows.try_reserve_exact(capacity + 1).ok()?;
            for _ in 0..=capacity {
                self.pool.windows.push(filled(rows)?);
            }
        } else {
            self.prefix.rows = filled(rows)?;
            self.scratch = filled(rows)?;
            self.pool.recovery = Some(filled(rows)?);
            self.pool.rounds.try_reserve_exact(capacity).ok()?;
            for _ in 0..capacity {
                self.pool.rounds.push((filled(rows)?, filled(k)?));
            }
        }
        // In addition to the round pages, reserve Start, an in-flight
        // recovery, terminal recovery, End and the empty cursor position.
        // Each restart can leave an Invalidate and a Start with a stalled reader.
        let records = capacity + 5 + 2 * retries; // checked by storage_for
        let mut slots = Vec::new();
        slots.try_reserve_exact(records).ok()?;
        for _ in 0..records {
            slots.push(AtomicCell::new(Some(super::boxed(Record::Start {
                attempt: 0,
            })?)));
        }
        ring.slots.set(slots).ok()?;
        self.groups = Vec::new();
        Some(hash)
    }

    fn send(&mut self, record: Record) -> bool {
        if self.output.as_mut().is_some_and(|tx| tx.send(record)) {
            return true;
        }
        self.output = None;
        self.attempt = None;
        false
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn publish(
        &mut self,
        round: u64,
        f: u64,
        h: u128,
        events: u64,
        messages: u64,
        directions: &Directions,
        partitions: &[Partition],
        completed: Instant,
        last_drain: Instant,
    ) {
        if directions.rows.len() != self.links {
            self.invalidate(3);
            return;
        }
        self.publish_rows(
            round,
            f,
            h,
            events,
            messages,
            partitions,
            completed,
            last_drain,
            |groups, rows| reduce(groups, directions, rows),
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn publish_rows(
        &mut self,
        round: u64,
        f: u64,
        h: u128,
        events: u64,
        messages: u64,
        partitions: &[Partition],
        completed: Instant,
        last_drain: Instant,
        fill: impl FnOnce(&[usize], &mut [Sample]) -> Option<()>,
    ) {
        #[cfg(test)]
        stall::before_publish(round);
        let Some(attempt) = self.attempt else { return };
        let horizon = if self.lookahead == 0 {
            self.end
        } else {
            self.end.min(u128::from(f) + u128::from(self.lookahead))
        };
        if partitions.len() != self.k
            || round != self.prefix.resume
            || u128::from(f) < self.prefix.prev_h
            || u128::from(f) >= h
            || events == 0
            || (self.lookahead == 0 && messages != 0)
            || h != horizon
            || !valid_partitions(partitions, f, h, events, messages)
        {
            self.invalidate(3);
            return;
        }

        if self.pool.rounds.is_empty() || (self.gap.is_some() && self.pool.recovery.is_none()) {
            self.pool.reclaim(&self.output.as_ref().unwrap().ring);
        }
        // A recovered prefix is the state *before* the first new displayed round.
        // Its page is returned independently of the round pages.
        if let Some(first) = self.gap {
            if !self.pool.rounds.is_empty() {
                if let Some(mut rows) = self.pool.recovery.take() {
                    rows.copy_from_slice(&self.prefix.rows);
                    let snapshot = Snapshot {
                        rows,
                        ..self.prefix
                    };
                    if !self.send(Record::Gap {
                        attempt,
                        first,
                        snapshot,
                    }) {
                        return;
                    }
                    self.gap = None;
                }
            }
        }
        let mut row = RoundRecord {
            attempt,
            round,
            f,
            h,
            events,
            messages,
            digest: 0,
            rows: std::mem::take(&mut self.scratch),
            partitions: Vec::new(),
            completed,
            last_drain,
        };
        if fill(&self.group_of, &mut row.rows).is_none() || self.prefix.add(&row).is_none() {
            self.invalidate(3);
            return;
        }
        row.digest = self.prefix.digest;
        if self.gap.is_none() {
            if let Some((rows, mut ranks)) = self.pool.rounds.pop() {
                self.scratch = rows;
                ranks.copy_from_slice(partitions);
                row.partitions = ranks;
                self.send(Record::Round(row));
                return;
            }
            self.gap = Some(round);
        }
        self.scratch = row.rows;
    }

    pub(crate) fn window_buffer(&mut self, terminal: bool) -> Option<Vec<WindowSample>> {
        let tx = self.output.as_ref()?;
        if self.pool.windows.len() <= 1 {
            self.pool.reclaim(&tx.ring);
        }
        if !terminal && self.pool.windows.len() <= 1 {
            return None;
        }
        self.pool.windows.pop()
    }

    pub(crate) fn group(&self, i: usize) -> usize {
        self.group_of.get(i).copied().unwrap_or(i)
    }

    pub(crate) fn publish_window(&mut self, mut w: WindowRecord) {
        let Some(attempt) = self.attempt else { return };
        w.attempt = attempt;
        let p = &mut self.prefix;
        w.digest = super::window_digest(
            p.digest, w.first, w.next, w.f, w.h, w.events, w.messages, w.skipped, &w.rows,
        );
        p.digest = w.digest;
        p.resume = w.next;
        p.events_total += w.events;
        p.messages_total += w.messages;
        self.send(Record::Window(w));
    }

    pub(crate) fn invalidate(&mut self, reason: u32) {
        if let (Some(attempt), Some(mut tx)) = (self.attempt.take(), self.output.take()) {
            tx.discard(attempt, reason);
            tx.send(Record::Invalidate { attempt, reason });
        }
        self.pool = Pool::default();
        self.groups = Vec::new();
        self.group_of = Vec::new();
        self.scratch = Vec::new();
        self.prefix = Snapshot::default();
    }

    /// After the executor returns successfully, stream the Summary fingerprint once.
    pub fn confirm(&mut self, result: &RunResult) {
        if self.attempt.is_none() {
            return;
        }
        if result.diagnostics.is_some()
            || !result.observed_packets.is_empty()
            || !result.departures.is_empty()
            || !result.arrivals.is_empty()
        {
            self.invalidate(3);
            return;
        }
        let mut writer = FnvWriter::new();
        self.finish(write!(writer, "{result:#?}").ok().map(|()| writer.finish()));
    }

    /// Call only after every partition has joined and the Summary has been assembled.
    pub fn confirm_partitioned(&mut self, image: &SimulationImage, result: &PartitionedResult) {
        if self.attempt.is_none() {
            return;
        }
        match result {
            PartitionedResult::Whole(whole) => self.confirm(whole),
            PartitionedResult::Sliced(slices) => {
                if slices.iter().any(|s| {
                    s.diagnostics.is_some()
                        || !s.observed_packets.is_empty()
                        || !s.departures.is_empty()
                        || !s.arrivals.is_empty()
                }) {
                    self.invalidate(3);
                    return;
                }
                self.finish(result.fingerprint(image).ok());
            }
        }
    }

    fn finish(&mut self, fingerprint: Option<(u64, u64)>) {
        let Some(attempt) = self.attempt else { return };
        let Some((result_fnv, result_bytes)) = fingerprint else {
            self.invalidate(3);
            return;
        };
        let snapshot = std::mem::take(&mut self.prefix);
        let end = Record::End {
            attempt,
            rounds: snapshot.resume,
            events_total: snapshot.events_total,
            messages_total: snapshot.messages_total,
            digest: snapshot.digest,
            result_bytes,
            result_fnv,
        };
        if let Some(first) = self.gap.take() {
            if !self.send(Record::Gap {
                attempt,
                first,
                snapshot,
            }) {
                return;
            }
        }
        self.send(end);
        self.attempt = None;
        self.output = None;
    }
}

fn valid_partitions(partitions: &[Partition], f: u64, h: u128, events: u64, messages: u64) -> bool {
    if partitions.is_empty() {
        return true;
    }
    let mut minimum = None;
    let mut total = 0u128;
    let mut senders = 0;
    for p in partitions {
        if let Some(local) = p.local {
            minimum = Some(minimum.map_or(local, |a: u64| a.min(local)));
        }
        if (p.events > 0) != p.local.is_some_and(|local| u128::from(local) < h) {
            return false;
        }
        total += u128::from(p.events);
        if let Some(sent) = p.sent {
            if partitions.len() == 1 || p.events == 0 || u128::from(sent) < h {
                return false;
            }
            senders += 1;
        }
    }
    minimum == Some(f) && total == u128::from(events) && senders <= messages
}

fn reduce(group_of: &[usize], directions: &Directions, rows: &mut [Sample]) -> Option<()> {
    if group_of.is_empty() {
        rows.copy_from_slice(&directions.rows);
        return Some(());
    }
    rows.fill(Sample::default());
    for &i in &directions.active {
        let s = &directions.rows[i];
        let group = &mut rows[group_of[i]];
        group.busy = group.busy.max(s.busy);
        group.wait = group.wait.max(s.wait);
        group.paused |= s.paused;
        group.marks = group.marks.checked_add(s.marks)?;
        group.xoff = group.xoff.checked_add(s.xoff)?;
        group.xon = group.xon.checked_add(s.xon)?;
    }
    Some(())
}

// FNV-1a over a fixed-width little-endian integer. Each high zero byte
// contributes only a multiply, so apply their product once, modulo 2^64.
#[inline]
fn field(mut hash: u64, mut value: u64, mut width: usize) -> u64 {
    const POWERS: [u64; 9] = {
        let mut powers = [1u64; 9];
        let mut i = 1;
        while i < powers.len() {
            powers[i] = powers[i - 1].wrapping_mul(FNV_PRIME);
            i += 1;
        }
        powers
    };
    while value != 0 {
        hash = (hash ^ (value & 255)).wrapping_mul(FNV_PRIME);
        value >>= 8;
        width -= 1;
    }
    hash.wrapping_mul(POWERS[width])
}

impl Snapshot {
    fn add(&mut self, r: &RoundRecord) -> Option<()> {
        self.resume = r.round.checked_add(1)?;
        self.prev_h = r.h;
        // At most u64::MAX rounds with u64 or narrower terms, so all prefix sums fit.
        self.events_total += u128::from(r.events);
        self.messages_total += u128::from(r.messages);
        let mut hash = feed(self.digest, &r.round.to_le_bytes());
        hash = feed(hash, &r.f.to_le_bytes());
        hash = feed(hash, &r.h.to_le_bytes());
        hash = feed(hash, &r.events.to_le_bytes());
        hash = feed(hash, &r.messages.to_le_bytes());
        let mut commands = 0u128;
        for (s, state) in r.rows.iter().zip(&mut self.rows) {
            if u128::from(s.busy) > r.h - u128::from(r.f) {
                return None;
            }
            state.busy_total += u128::from(s.busy);
            state.wait = s.wait;
            state.paused = s.paused;
            hash = field(hash, s.busy, 8);
            hash = field(hash, s.wait, 8);
            // The 13 remaining bytes of a quiet row are all zero. Their
            // FNV contribution is one multiply and the three sums stand.
            if s.marks | s.xoff | s.xon | u32::from(s.paused) == 0 {
                hash = hash.wrapping_mul(FNV_PRIME.wrapping_pow(13));
                continue;
            }
            commands += u128::from(s.xoff) + u128::from(s.xon);
            state.marks_total += u128::from(s.marks);
            state.xoff_total += u128::from(s.xoff);
            state.xon_total += u128::from(s.xon);
            hash = field(hash, u64::from(s.marks), 4);
            hash = field(hash, u64::from(s.xoff), 4);
            hash = field(hash, u64::from(s.xon), 4);
            hash = feed(hash, &[s.paused]);
        }
        self.digest = hash;
        (commands <= u128::from(r.messages)).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn little_endian_fields_hash_every_leading_zero() {
        for value in (0u64..=u64::from(u16::MAX)).chain([u64::MAX, 1 << 63, 1 << 32]) {
            let h = 0xcbf29ce484222325 ^ value;
            assert_eq!(field(h, value, 8), feed(h, &value.to_le_bytes()));
            let lo = value as u32;
            assert_eq!(field(h, u64::from(lo), 4), feed(h, &lo.to_le_bytes()));
        }
    }

    fn sample(busy: u64, wait: u64, marks: u32, xoff: u32, xon: u32, paused: u8) -> Sample {
        Sample {
            busy,
            wait,
            marks,
            xoff,
            xon,
            paused,
        }
    }

    fn directions(rows: &[Sample]) -> Directions {
        Directions::new(rows.to_vec(), vec![0; rows.len()]).unwrap()
    }

    // The pulse witnesses in section 7, split at the exact five CPU horizons.
    fn pulse(tap: &mut VizObserver, r: u64) {
        let (f, events, messages, a, b, c) = [
            (0, 3, 1, 114, 0, 0),
            (1000, 4, 4, 114, 64, 0),
            (1164, 2, 0, 114, 114, 0),
            (2000, 6, 6, 0, 114, 14),
            (2164, 4, 0, 0, 114, 114),
        ][r as usize];
        let mut rows = [Sample::default(); 6];
        let mark = u32::from(r == 1 || r == 3);
        let second = u32::from(r == 3);
        rows[0] = sample(a, if r == 0 { 1000 } else { 0 }, 0, mark, mark, 0);
        rows[3] = sample(b, 0, mark, second, second, 0);
        rows[4] = sample(c, 0, second, 0, 0, 0);
        let now = Instant::now();
        tap.publish(
            r,
            f,
            u128::from(f) + 114,
            events,
            messages,
            &directions(&rows),
            &[],
            now,
            now,
        );
    }

    fn pulse_feed() -> (VizObserver, VizReceiver) {
        let (tap, rx) = VizObserver::with_slots(vec![], 1);
        let mut tap = tap.with_host_headroom(1 << 20);
        assert!(tap.begin(0, &[0, 1, 2, 3, 4, 5].map(LinkId), 114, 2500, 0));
        (tap, rx)
    }

    #[test]
    fn pulse_recovery_is_an_atomic_pair_and_the_digest_covers_the_gap() {
        let (mut tap, mut rx) = pulse_feed();
        for r in 0..4 {
            pulse(&mut tap, r);
        }
        assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Round(row)) if row.round == 0 && row.digest == 0x213ea1aac0821b0e
        ));
        assert!(rx.try_recv().is_none());
        pulse(&mut tap, 4);
        tap.finish(Some((0x2a6a1f95e8eace7a, 16518)));
        let Some(Record::Gap {
            first: 1, snapshot, ..
        }) = rx.try_recv()
        else {
            panic!()
        };
        assert_eq!(
            (
                snapshot.resume,
                snapshot.prev_h,
                snapshot.events_total,
                snapshot.messages_total,
                snapshot.digest
            ),
            (4, 2114, 15, 11, 0x2a0e9bced2a096bd)
        );
        assert_eq!(
            [0, 3, 4].map(|i| snapshot.rows[i].busy_total),
            [342, 292, 14]
        );
        assert_eq!(snapshot.rows[0].wait, 0);
        assert_eq!(snapshot.rows[3].marks_total, 2);
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Round(row)) if row.round == 4 && row.digest == 0x623272bdb5dd355f
        ));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::End {
                rounds: 5,
                events_total: 19,
                messages_total: 11,
                digest: 0x623272bdb5dd355f,
                result_bytes: 16518,
                result_fnv: 0x2a6a1f95e8eace7a,
                ..
            })
        ));
        assert!(rx.try_recv().is_none() && rx.is_closed());
    }

    #[test]
    fn storage_is_bounded_and_terminal_recovery_is_reserved() {
        for rounds in [2, 20_000] {
            let (tap, mut rx) = VizObserver::with_slots(vec![], 1);
            let mut tap = tap.with_host_headroom(1 << 20);
            assert!(tap.begin(0, &[LinkId(7)], 1, rounds, 0));
            let now = Instant::now();
            for r in 0..rounds as u64 {
                tap.publish(
                    r,
                    r,
                    u128::from(r) + 1,
                    1,
                    0,
                    &directions(&[sample(1, r, 0, 0, 0, 0)]),
                    &[],
                    now,
                    now,
                );
            }
            tap.finish(Some((2, 1)));
            assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
            assert!(matches!(rx.try_recv(), Some(Record::Round(row)) if row.round == 0));
            assert!(matches!(
                rx.try_recv(),
                Some(Record::Gap { first: 1, snapshot, .. })
                    if snapshot.rows[0].busy_total == rounds && snapshot.rows[0].wait == rounds as u64 - 1
            ));
            assert!(matches!(
                rx.try_recv(), Some(Record::End { events_total, .. }) if *events_total == rounds
            ));
            assert!(rx.try_recv().is_none());
        }
    }

    #[test]
    fn maximum_tick_send_and_clipped_horizon_keep_their_presence() {
        // Synthetic revision 1 partition reports. These test the publication
        // boundary independently of which times an executor accepts as inputs.
        let u = u64::MAX;
        let t = u128::from(u) + 1;
        let (tap, mut rx) = VizObserver::with_slots(vec![], 2);
        let mut tap = tap.with_host_headroom(1 << 20);
        assert!(tap.begin(0, &[], 25, t, 2));
        let sender = Partition {
            local: Some(u - 25),
            sent: Some(u),
            events: 1,
        };
        let receiver = Partition {
            local: Some(u),
            sent: None,
            events: 1,
        };
        let idle = Partition::default();
        let now = Instant::now();
        tap.publish(
            0,
            u - 25,
            u.into(),
            1,
            1,
            &directions(&[]),
            &[sender, idle],
            now,
            now,
        );
        tap.publish(1, u, t, 1, 0, &directions(&[]), &[idle, receiver], now, now);
        assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Round(r)) if r.partitions[0].sent == Some(u) && r.digest == 0x97b3ba28ce53e900
        ));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Round(r)) if r.h == t && r.partitions[1].local == Some(u) && r.digest == 0x562c886e6406a419
        ));
    }

    #[test]
    fn grouped_reduction_and_overflow() {
        let (tap, mut rx) = VizObserver::channel(vec![vec![0, 1], vec![2, 3, 4, 5]], 4);
        let mut tap = tap.with_host_headroom(1 << 20);
        assert!(tap.begin(u32::MAX, &[0, 1, 2, 3, 4, 5].map(LinkId), 10, 117, 0));
        let mut members = [
            sample(10, 100, 0, 1, 0, 8),
            sample(4, 600, 0, 1, 1, 128),
            sample(8, 100, 0, 1, 2, 0),
            sample(1, 900, 2, 0, 0, 4),
            sample(0, 0, 1, 0, 0, 0),
            Sample::default(),
        ];
        let now = Instant::now();
        tap.publish(0, 100, 110, 16, 9, &directions(&members), &[], now, now);
        assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
        let Some(Record::Round(record)) = rx.try_recv() else {
            panic!()
        };
        assert_eq!(
            record.rows,
            [sample(10, 600, 0, 2, 1, 136), sample(8, 900, 3, 1, 2, 4)]
        );
        assert_eq!(record.digest, 0xd5c3409036d15139);
        members.fill(Sample::default());
        members[0].marks = u32::MAX;
        members[1].marks = 1;
        tap.publish(1, 110, 117, 1, 0, &directions(&members), &[], now, now);
        assert_eq!(rx.discarded(), Some((u32::MAX, 3)));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Invalidate { reason: 3, .. })
        ));
    }

    #[test]
    fn failed_attempt_discards_pending_gap_and_cannot_confirm() {
        let (mut tap, mut rx) = pulse_feed();
        pulse(&mut tap, 0);
        pulse(&mut tap, 1);
        tap.invalidate(2);
        tap.finish(Some((1, 1)));
        assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
        assert!(matches!(rx.try_recv(), Some(Record::Round(_))));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Invalidate { reason: 2, .. })
        ));
        assert!(rx.try_recv().is_none() && rx.is_closed());
    }

    #[test]
    fn invalid_capacity_or_projection_refuses_before_start() {
        for (groups, pages) in [
            (vec![], usize::MAX),
            (vec![vec![0], vec![0]], 1),
            (vec![vec![1], vec![0]], 1),
            (vec![vec![1]], 1),
            (vec![vec![]], 1),
        ] {
            let (tap, mut rx) = VizObserver::channel(groups, pages);
            let mut tap = tap.with_host_headroom(1 << 20);
            assert!(!tap.begin(0, &[LinkId(1), LinkId(4)], 1, 1, 0));
            assert!(rx.try_recv().is_none() && rx.is_closed());
        }
    }

    #[test]
    fn batches_available_records_and_exposes_a_trailing_partial_before_end() {
        let (tap, mut rx) = VizObserver::with_slots(vec![], 3);
        let mut tap = tap.with_host_headroom(1 << 20);
        assert!(tap.begin(0, &[LinkId(4)], 1, 100, 0));
        let now = Instant::now();
        let push = |tap: &mut VizObserver, r: u64| {
            let row = Sample {
                wait: r,
                ..Default::default()
            };
            tap.publish(
                r,
                r,
                u128::from(r) + 1,
                1,
                0,
                &directions(&[row]),
                &[],
                now,
                now,
            );
        };
        push(&mut tap, 0);
        assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
        let first_batch = rx.boundary;
        push(&mut tap, 1);
        assert!(matches!(rx.try_recv(), Some(Record::Round(r)) if r.round == 0));
        assert_eq!(rx.boundary, first_batch);
        assert!(matches!(rx.try_recv(), Some(Record::Round(r)) if r.round == 1));
        assert_ne!(rx.boundary, first_batch);
        for first in (2..32).step_by(2) {
            push(&mut tap, first);
            push(&mut tap, first + 1);
            for i in first..first + 2 {
                assert!(matches!(
                    rx.try_recv(), Some(Record::Round(r)) if r.round == i && r.rows[0].wait == i
                ));
            }
        }
        push(&mut tap, 32);
        assert!(matches!(rx.try_recv(), Some(Record::Round(r)) if r.round == 32));
        assert!(rx.try_recv().is_none());
        assert!(!rx.is_closed());
        push(&mut tap, 33);
        tap.invalidate(2);
        assert!(matches!(rx.try_recv(), Some(Record::Round(r)) if r.round == 33));
        assert!(matches!(
            rx.try_recv(),
            Some(Record::Invalidate { reason: 2, .. })
        ));
        assert!(rx.try_recv().is_none() && rx.is_closed());
    }
    #[test]
    fn idle_backoff_tracks_batches_and_preserves_pending_control() {
        let (tap, mut rx) = VizObserver::channel(vec![], 4);
        let mut tap = tap.with_host_headroom(1 << 20);
        assert_eq!(rx.idle_delay(), Duration::from_micros(100));
        for _ in 0..20 {
            rx.idle_delay();
        }
        assert_eq!(rx.idle_delay(), Duration::from_micros(500));
        assert!(tap.begin(0, &[LinkId(4)], 1, 1000, 0));
        rx.idle();
        assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
        let now = Instant::now();
        for r in 0..64 {
            tap.publish(
                r,
                r,
                u128::from(r) + 1,
                1,
                0,
                &directions(&[Sample::default()]),
                &[],
                now,
                now,
            );
        }
        for i in 0..64 {
            assert!(matches!(rx.try_recv(), Some(Record::Round(r)) if r.round == i));
        }
        assert!(rx.try_recv().is_none());
        assert_eq!(rx.idle_delay(), Duration::from_micros(250));
        tap.invalidate(2);
        rx.idle();
        assert!(matches!(rx.try_recv(), Some(Record::Invalidate { .. })));
        assert!(rx.try_recv().is_none() && rx.is_closed());
        rx.idle();
        let (_, mut tiny) = VizObserver::with_slots(vec![], 1);
        for _ in 0..20 {
            assert_eq!(tiny.idle_delay(), Duration::from_micros(50));
        }
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[path = "metal.rs"]
mod metal;
