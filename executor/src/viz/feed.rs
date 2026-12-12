use std::fmt::Write;
use std::sync::Arc;
use std::time::Instant;

use crossbeam::channel::{Receiver, Sender, TryRecvError, bounded};
use crossbeam::queue::ArrayQueue;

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

/// A single tentative CPU attempt. The recorder supplies the dictionary and framing.
/// A Gap carries its matching snapshot in the same handoff.
#[derive(Clone, Debug)]
pub enum Record {
    Start {
        attempt: u32,
    },
    Round(RoundRecord),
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

// Only the reader returns buffers. The producer can never borrow a reader-owned page.
struct Pool {
    rounds: ArrayQueue<(Vec<Sample>, Vec<Partition>)>,
    recovery: ArrayQueue<Vec<State>>,
}

/// The single writer-side consumer of a live CPU feed.
pub struct VizReceiver {
    inbox: Receiver<Record>,
    pool: Arc<Pool>,
    current: Option<Record>,
    closed: bool,
}

impl VizReceiver {
    /// Return the previous slot to the publisher and borrow the next record, if ready.
    pub fn try_recv(&mut self) -> Option<&Record> {
        match self.current.take() {
            Some(Record::Round(r)) => {
                let _ = self.pool.rounds.push((r.rows, r.partitions));
            }
            Some(Record::Gap { snapshot, .. }) => {
                let _ = self.pool.recovery.push(snapshot.rows);
            }
            _ => {}
        }
        match self.inbox.try_recv() {
            Ok(record) => self.current = Some(record),
            Err(TryRecvError::Disconnected) => self.closed = true,
            Err(TryRecvError::Empty) => {}
        }
        self.current.as_ref()
    }

    /// True once a poll has observed a drained, closed feed. Only End confirms success.
    pub fn is_closed(&self) -> bool {
        self.closed
    }
}

/// Single producer. Construct one channel per CPU run, then call confirm on success.
pub struct VizObserver {
    output: Option<Sender<Record>>,
    pool: Arc<Pool>,
    groups: Vec<Vec<u32>>,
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
fn feed(mut hash: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        hash = (hash ^ u64::from(b)).wrapping_mul(FNV_PRIME);
    }
    hash
}

impl VizObserver {
    /// Each page reserves 64 rounds. Four pages are recommended for live CPU runs.
    /// Empty groups select individual links. Otherwise use a sorted, disjoint cover
    /// of the packet egress ordinals, in increasing order of each group's first member.
    pub fn channel(groups: Vec<Vec<u32>>, pages: usize) -> (Self, VizReceiver) {
        Self::with_slots(groups, pages.checked_mul(64).unwrap_or(0))
    }

    /// Reserve an exact number of round slots plus separate control and recovery space.
    pub fn with_slots(groups: Vec<Vec<u32>>, slots: usize) -> (Self, VizReceiver) {
        let valid = slots != 0
            && u32::try_from(slots).is_ok()
            && slots.checked_add(4).is_some_and(|n| {
                n <= isize::MAX as usize / (size_of::<Record>() + size_of::<usize>())
            });
        let slots = if valid { slots } else { 1 };
        // At most Start, one outstanding recovery, one terminal recovery, and End.
        let (output, inbox) = bounded(slots + 4);
        let pool = Arc::new(Pool {
            rounds: ArrayQueue::new(slots),
            recovery: ArrayQueue::new(1),
        });
        (
            Self {
                output: valid.then_some(output),
                pool: pool.clone(),
                groups,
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
                pool,
                current: None,
                closed: false,
            },
        )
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
        if self.attempt.is_some() {
            self.invalidate(3);
            return false;
        }
        if self.prepare(links, lookahead, end, k).is_none() {
            self.output = None;
            return false;
        }
        self.attempt = Some(attempt);
        self.send(Record::Start { attempt })
    }

    fn prepare(&mut self, links: &[LinkId], lookahead: u64, end: u128, k: usize) -> Option<()> {
        let grouped = !self.groups.is_empty();
        let rows = if grouped {
            self.groups.len()
        } else {
            links.len()
        };
        // Both wire record lengths and the host-side reserve must fit before Start.
        u32::try_from(links.len()).ok()?;
        u32::try_from(88 + (rows as u128 + k as u128) * 32).ok()?;
        u32::try_from(96 + rows as u128 * 80).ok()?;
        let samples = rows.checked_mul(size_of::<Sample>())?;
        let slot = samples.checked_add(k.checked_mul(size_of::<Partition>())?)?;
        // In addition to the ring, one producer scratch row set and two snapshot
        // row sets (the live prefix and one in flight) coexist at the high water.
        slot.checked_mul(self.pool.rounds.capacity())?
            .checked_add(samples)?
            .checked_add(rows.checked_mul(2 * size_of::<State>())?)?;
        if end > 1 << 64 || !links.windows(2).all(|pair| pair[0] < pair[1]) {
            return None;
        }

        let mut hash = feed(0xcbf29ce484222325, b"DVIZ1");
        hash = feed(hash, &lookahead.to_le_bytes());
        hash = feed(hash, &end.to_le_bytes());
        hash = feed(hash, &[u8::from(grouped)]);
        hash = feed(hash, &(rows as u32).to_le_bytes());
        if grouped {
            let mut visited = filled::<bool>(links.len())?;
            let mut previous = None;
            for members in &self.groups {
                let first = *members.first()?;
                if previous.is_some_and(|p| p >= first)
                    || !members.windows(2).all(|pair| pair[0] < pair[1])
                {
                    return None;
                }
                previous = Some(first);
                hash = feed(hash, &u32::try_from(members.len()).ok()?.to_le_bytes());
                for &i in members {
                    if std::mem::replace(visited.get_mut(i as usize)?, true) {
                        return None;
                    }
                    hash = feed(hash, &links[i as usize].0.to_le_bytes());
                }
            }
            if visited.contains(&false) {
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
        self.prefix.rows = filled(rows)?;
        self.scratch = filled(rows)?;
        self.pool.recovery.push(filled(rows)?).ok()?;
        for _ in 0..self.pool.rounds.capacity() {
            self.pool.rounds.push((filled(rows)?, filled(k)?)).ok()?;
        }
        Some(())
    }

    fn send(&mut self, record: Record) -> bool {
        if self
            .output
            .as_ref()
            .is_some_and(|tx| tx.try_send(record).is_ok())
        {
            return true;
        }
        self.output = None;
        self.attempt = None;
        false
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn publish(
        &mut self,
        round: u64,
        f: u64,
        h: u128,
        events: u64,
        messages: u64,
        directions: &[Sample],
        partitions: &[Partition],
        completed: Instant,
        last_drain: Instant,
    ) {
        let Some(attempt) = self.attempt else { return };
        let horizon = if self.lookahead == 0 {
            self.end
        } else {
            self.end.min(u128::from(f) + u128::from(self.lookahead))
        };
        if directions.len() != self.links
            || partitions.len() != self.k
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

        // A recovered prefix is the state *before* the first new displayed round.
        // Its page is returned independently of the round pages.
        if let Some(first) = self.gap {
            if !self.pool.rounds.is_empty() {
                if let Some(mut rows) = self.pool.recovery.pop() {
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
        if reduce(&self.groups, directions, &mut row.rows).is_none()
            || self.prefix.add(&row).is_none()
        {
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

    pub(crate) fn invalidate(&mut self, reason: u32) {
        if let (Some(attempt), Some(tx)) = (self.attempt.take(), self.output.take()) {
            let _ = tx.try_send(Record::Invalidate { attempt, reason });
        }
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

fn reduce(groups: &[Vec<u32>], directions: &[Sample], rows: &mut [Sample]) -> Option<()> {
    if groups.is_empty() {
        rows.copy_from_slice(directions);
    } else {
        for (members, dst) in groups.iter().zip(rows) {
            let mut group = Sample::default();
            for &i in members {
                let s = directions[i as usize];
                group.busy = group.busy.max(s.busy);
                group.wait = group.wait.max(s.wait);
                group.paused |= s.paused;
                group.marks = group.marks.checked_add(s.marks)?;
                group.xoff = group.xoff.checked_add(s.xoff)?;
                group.xon = group.xon.checked_add(s.xon)?;
            }
            *dst = group;
        }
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
            commands += u128::from(s.xoff) + u128::from(s.xon);
            state.busy_total += u128::from(s.busy);
            state.marks_total += u128::from(s.marks);
            state.xoff_total += u128::from(s.xoff);
            state.xon_total += u128::from(s.xon);
            state.wait = s.wait;
            state.paused = s.paused;
            hash = field(hash, s.busy, 8);
            hash = field(hash, s.wait, 8);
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
            &rows,
            &[],
            now,
            now,
        );
    }

    fn pulse_feed() -> (VizObserver, VizReceiver) {
        let (mut tap, rx) = VizObserver::with_slots(vec![], 1);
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
            let (mut tap, mut rx) = VizObserver::with_slots(vec![], 1);
            assert!(tap.begin(0, &[LinkId(7)], 1, rounds, 0));
            let now = Instant::now();
            for r in 0..rounds as u64 {
                tap.publish(
                    r,
                    r,
                    u128::from(r) + 1,
                    1,
                    0,
                    &[sample(1, r, 0, 0, 0, 0)],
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
        let (mut tap, mut rx) = VizObserver::with_slots(vec![], 2);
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
        tap.publish(0, u - 25, u.into(), 1, 1, &[], &[sender, idle], now, now);
        tap.publish(1, u, t, 1, 0, &[], &[idle, receiver], now, now);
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
        let (mut tap, mut rx) = VizObserver::channel(vec![vec![0, 1], vec![2, 3, 4, 5]], 4);
        assert!(tap.begin(0, &[0, 1, 2, 3, 4, 5].map(LinkId), 10, 117, 0));
        let mut members = [
            sample(10, 100, 0, 1, 0, 8),
            sample(4, 600, 0, 1, 1, 128),
            sample(8, 100, 0, 1, 2, 0),
            sample(1, 900, 2, 0, 0, 4),
            sample(0, 0, 1, 0, 0, 0),
            Sample::default(),
        ];
        let now = Instant::now();
        tap.publish(0, 100, 110, 16, 9, &members, &[], now, now);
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
        tap.publish(1, 110, 117, 1, 0, &members, &[], now, now);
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
            let (mut tap, mut rx) = VizObserver::channel(groups, pages);
            assert!(!tap.begin(0, &[LinkId(1), LinkId(4)], 1, 1, 0));
            assert!(rx.try_recv().is_none() && rx.is_closed());
        }
    }
}
