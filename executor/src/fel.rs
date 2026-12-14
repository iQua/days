//! The host future-event list: the pending events of one queue owner (the Scalar run, or one CPU
//! LP), popped in ascending `EventKey` order.
//!
//! Every event kind except `RetransmissionTimeout` lives in a binary min-heap on `EventKey`. The
//! retransmission timeouts keep an ordered map, because a superseded timer is removed from the
//! middle of the queue (`remove_superseded_timer`); pop-min takes the smaller of the two heads.
//!
//! **Exactness.** `EventKey`s are unique by construction (`origin_seq` is allocated per origin
//! node), so every correct min-queue pops the same sequence, and the heap's internal layout can
//! reach no output: the only ways out are `pop` and `into_sorted_vec`, both in key order, and
//! `count_below`, an order-free count.
//!
//! **Duplicate keys.** The ordered map refused a duplicate on insert; the heap cannot see one
//! there. In a valid run the popped keys are strictly increasing: a child is strictly later than
//! its parent (`NonMonotoneChild`), and a remote event lands at or after the round horizon
//! (`RemoteEventBeforeHorizon`). So when one of two equal keys is popped, the other is still
//! pending and is the new minimum: `pop` reports `DuplicateEventKey` then. A duplicate pair still
//! pending when the run stops is reported by `into_sorted_vec`, where the two are adjacent. An
//! image that runs to `Ok` therefore produces the same bytes as with the ordered map; an image
//! with a duplicate key still fails with `DuplicateEventKey`, possibly later in the run.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BinaryHeap};

use crate::event::{Event, EventKey, EventKind};
use crate::scalar::{ExecutionError, SupersededTimer, remove_superseded_timer};

/// A pending event ordered by its key, reversed, so that `BinaryHeap`'s maximum is the minimum
/// key. Same size and alignment as `Event`, so draining the heap reuses its buffer.
#[derive(Clone, Copy)]
#[repr(transparent)]
struct Pending(Event);

impl PartialEq for Pending {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0.key == other.0.key
    }
}

impl Eq for Pending {}

impl PartialOrd for Pending {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Pending {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        other.0.key.cmp(&self.0.key)
    }
}

/// The pending events of one CPU LP, popped in ascending `EventKey` order.
///
/// Holds no iteration API: events leave in key order through `pop` and `into_sorted_vec`.
#[derive(Default)]
pub(crate) struct FutureEvents {
    /// Every pending event but the retransmission timeouts.
    heap: BinaryHeap<Pending>,
    /// The pending retransmission timeouts, which a superseding transition removes by identity.
    timers: BTreeMap<EventKey, Event>,
}

impl FutureEvents {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// A queue for `capacity` events of any kind but retransmission timeouts, allocated once.
    #[cfg(test)]
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self {
            heap: BinaryHeap::with_capacity(capacity),
            timers: BTreeMap::new(),
        }
    }

    /// Adds one pending event. Only a retransmission timeout's duplicate is seen here; any other
    /// duplicate is reported when it is popped or drained.
    #[inline]
    pub(crate) fn insert(&mut self, event: Event) -> Result<(), ExecutionError> {
        if event.kind == EventKind::RetransmissionTimeout {
            if self.timers.insert(event.key, event).is_some() {
                return Err(ExecutionError::DuplicateEventKey(event.key));
            }
        } else {
            self.heap.push(Pending(event));
        }
        Ok(())
    }

    /// The minimum pending key.
    #[inline]
    pub(crate) fn peek_key(&self) -> Option<EventKey> {
        let queued = self.heap.peek().map(|pending| pending.0.key);
        if self.timers.is_empty() {
            return queued;
        }
        let timer = self.timers.first_key_value().map(|(key, _)| *key);
        match (queued, timer) {
            (Some(queued), Some(timer)) => Some(queued.min(timer)),
            (queued, timer) => queued.or(timer),
        }
    }

    /// Pop the minimum and reject a duplicate if it now heads the queue.
    #[cfg_attr(not(feature = "viz"), inline)]
    #[cfg_attr(feature = "viz", inline(always))]
    pub(crate) fn pop(&mut self) -> Result<Option<Event>, ExecutionError> {
        let from_timers = self.timers.first_key_value().is_some_and(|(timer, _)| {
            self.heap
                .peek()
                .is_none_or(|pending| *timer < pending.0.key)
        });
        let event = if from_timers {
            self.timers.pop_first().map(|(_, event)| event)
        } else {
            self.heap.pop().map(|pending| pending.0)
        };
        if let Some(event) = event {
            if self.peek_key() == Some(event.key) {
                return Err(ExecutionError::DuplicateEventKey(event.key));
            }
        }
        Ok(event)
    }

    /// Removes the pending event that carries a superseded timer identity.
    pub(crate) fn remove_superseded_timer(
        &mut self,
        timer: SupersededTimer,
    ) -> Result<Event, ExecutionError> {
        remove_superseded_timer(&mut self.timers, timer)
    }

    /// The pending events whose time is below `exclusive_horizon_ns`: an exact, order-free count.
    pub(crate) fn count_below(&self, exclusive_horizon_ns: u128) -> usize {
        let below = |key: &EventKey| u128::from(key.time_ns) < exclusive_horizon_ns;
        self.heap
            .iter()
            .filter(|pending| below(&pending.0.key))
            .count()
            + self.timers.keys().take_while(|key| below(key)).count()
    }

    /// The pending events in ascending key order. Two adjacent equal keys are a duplicate.
    ///
    /// The `Vec` is the heap's own buffer and keeps its capacity: a caller that holds it beyond
    /// the drain (the Scalar result) shrinks it.
    pub(crate) fn into_sorted_vec(self) -> Result<Vec<Event>, ExecutionError> {
        // `Pending` is `Event` in a transparent wrapper, so this collect reuses the heap's buffer.
        let mut events = self
            .heap
            .into_vec()
            .into_iter()
            .map(|pending| pending.0)
            .collect::<Vec<_>>();
        events.extend(self.timers.into_values());
        events.sort_unstable_by_key(|event| event.key);
        if let Some(pair) = events.windows(2).find(|pair| pair[0].key == pair[1].key) {
            return Err(ExecutionError::DuplicateEventKey(pair[1].key));
        }
        Ok(events)
    }
}

/// Maximum empty bucket capacity retained across pulls (16,384 × 56 B ≈ 917 KiB).
///
/// Low buckets (short timestamp deltas) are pulled frequently and stay tiny, so keeping their
/// buffers avoids per-pull reallocations. Higher buckets fill once per power-of-two timestamp
/// crossing and would otherwise keep tens of megabytes of empty capacity across bit positions.
const MAX_RETAINED_BUCKET_CAPACITY: usize = 16_384;

/// The global future-event list of one Scalar run, popped in ascending `EventKey` order.
///
/// Scalar holds all pending events of the whole network in one queue (often ~1M events, tens of
/// megabytes). A flat binary heap spills L2/L3 cache and incurs dependent, branch-unpredictable
/// cache misses on every `pop`. Because Scalar execution is monotone in `key.time_ns` (every
/// initial event has `time_ns >= 0`, and `TransitionState::insert_child` rejects any child with
/// `child.key <= parent.key`), a 64-bucket monotone radix heap on `key.time_ns` partitions future
/// events by the highest differing bit from `last_time_ns`:
///
/// - `insert`: O(1) `xor` + `leading_zeros` and sequential append into a contiguous bucket `Vec`
///   that retains its high-water buffer across pulls (no per-event allocation).
/// - `pop`: pops from `current`, a small min-heap holding only events at `last_time_ns`. When
///   `current` empties, one linear pass pulls the lowest non-empty bucket `b` into `current` and
///   strictly lower buckets `0..b`, so each event moves strictly downward at most 64 times.
/// - `timers`: retransmission timeouts stay in a `BTreeMap` so `remove_superseded_timer` is
///   unchanged; `last_time_ns` never advances past the earliest pending timer.
pub(crate) struct ScalarFutureEvents {
    /// Current monotone timestamp floor. Every event in `current` has `key.time_ns == last_time_ns`;
    /// every event in `buckets[b]` has `key.time_ns > last_time_ns` with highest differing bit
    /// `b = 63 - (time_ns ^ last_time_ns).leading_zeros()`.
    last_time_ns: u64,
    /// Pending non-timer events at `last_time_ns`, ordered as a min-heap by `EventKey`.
    current: BinaryHeap<Pending>,
    /// Future non-timer events (`time_ns > last_time_ns`), indexed by highest differing bit `0..64`.
    buckets: [Vec<Event>; 64],
    /// Minimum `time_ns` currently in each bucket (`u64::MAX` when empty).
    bucket_min: [u64; 64],
    /// Bit `b` is set iff `!buckets[b].is_empty()`.
    non_empty: u64,
    /// Pending retransmission timeouts, removed by identity on `remove_superseded_timer`.
    timers: BTreeMap<EventKey, Event>,
}

impl Default for ScalarFutureEvents {
    fn default() -> Self {
        Self::new()
    }
}

impl ScalarFutureEvents {
    pub(crate) fn new() -> Self {
        Self {
            last_time_ns: 0,
            current: BinaryHeap::new(),
            buckets: [const { Vec::new() }; 64],
            bucket_min: [u64::MAX; 64],
            non_empty: 0,
            timers: BTreeMap::new(),
        }
    }

    /// Bucket index in `0..64` for `time_ns > last_time_ns`.
    #[inline(always)]
    fn bucket_index(time_ns: u64, last_time_ns: u64) -> usize {
        debug_assert!(time_ns > last_time_ns);
        (63 - (time_ns ^ last_time_ns).leading_zeros()) as usize
    }

    #[inline(always)]
    fn push_bucket(&mut self, event: Event) {
        let time_ns = event.key.time_ns;
        let b = Self::bucket_index(time_ns, self.last_time_ns);
        self.buckets[b].push(event);
        if time_ns < self.bucket_min[b] {
            self.bucket_min[b] = time_ns;
        }
        self.non_empty |= 1_u64 << b;
    }

    /// Adds one pending event whose `time_ns >= last_time_ns`. Only a retransmission timeout's
    /// duplicate is seen here; any other duplicate is reported when popped or drained.
    #[inline]
    pub(crate) fn insert(&mut self, event: Event) -> Result<(), ExecutionError> {
        debug_assert!(
            event.key.time_ns >= self.last_time_ns,
            "Scalar future-event list requires monotone timestamps: {:?} < floor {} ns",
            event.key,
            self.last_time_ns
        );
        if event.key.time_ns < self.last_time_ns {
            return Err(ExecutionError::NonMonotoneEventTime {
                floor_ns: self.last_time_ns,
                key: event.key,
            });
        }
        if event.kind == EventKind::RetransmissionTimeout {
            if self.timers.insert(event.key, event).is_some() {
                return Err(ExecutionError::DuplicateEventKey(event.key));
            }
            return Ok(());
        }
        if event.key.time_ns > self.last_time_ns {
            self.push_bucket(event);
        } else {
            self.current.push(Pending(event));
        }
        Ok(())
    }

    /// The minimum pending timestamp, in O(1) without pulling any bucket.
    #[inline]
    pub(crate) fn peek_min_time_ns(&self) -> Option<u64> {
        let non_timer = if !self.current.is_empty() {
            Some(self.last_time_ns)
        } else if self.non_empty != 0 {
            Some(self.bucket_min[self.non_empty.trailing_zeros() as usize])
        } else {
            None
        };
        if self.timers.is_empty() {
            return non_timer;
        }
        let timer = self.timers.first_key_value().map(|(key, _)| key.time_ns);
        match (non_timer, timer) {
            (Some(queued), Some(timer)) => Some(queued.min(timer)),
            (queued, timer) => queued.or(timer),
        }
    }

    /// Pulls the lowest non-empty bucket `b`, advancing `last_time_ns` to `new_last`, moving all
    /// events at `new_last` into `current` (reusing its heap buffer via O(k) heapify) and
    /// scattering the rest into strictly lower buckets `0..b`.
    ///
    /// Small buckets (`capacity <= MAX_RETAINED_BUCKET_CAPACITY`) keep their buffers in place.
    /// Large buckets compact their largest destination bucket in place inside the drained buffer
    /// (when that destination has insufficient capacity) and exact-reserve the remaining
    /// destinations so empty high-bit capacity does not accumulate across timestamp crossings.
    #[inline(never)]
    fn pull_next_bucket(&mut self, b: usize, new_last: u64) {
        debug_assert!(self.current.is_empty());
        self.bucket_min[b] = u64::MAX;
        self.non_empty &= !(1_u64 << b);
        self.last_time_ns = new_last;

        let mut current = std::mem::take(&mut self.current).into_vec();
        let mut drained = std::mem::take(&mut self.buckets[b]);
        if drained.capacity() <= MAX_RETAINED_BUCKET_CAPACITY {
            for event in drained.drain(..) {
                let time_ns = event.key.time_ns;
                if time_ns == new_last {
                    current.push(Pending(event));
                } else {
                    let dst = Self::bucket_index(time_ns, new_last);
                    self.buckets[dst].push(event);
                    if time_ns < self.bucket_min[dst] {
                        self.bucket_min[dst] = time_ns;
                    }
                    self.non_empty |= 1_u64 << dst;
                }
            }
            self.buckets[b] = drained;
        } else {
            let mut counts = [0_usize; 64];
            let mut current_count = 0_usize;
            for event in &drained {
                let time_ns = event.key.time_ns;
                if time_ns == new_last {
                    current_count += 1;
                } else {
                    counts[Self::bucket_index(time_ns, new_last)] += 1;
                }
            }
            let mut keep_dst = None;
            let mut keep_count = 0_usize;
            for (dst, &count) in counts[..b].iter().enumerate() {
                if count > keep_count && count > self.buckets[dst].capacity() {
                    keep_count = count;
                    keep_dst = Some(dst);
                }
            }
            if current.capacity() < current_count {
                current.reserve_exact(current_count - current.len());
            }
            for (dst, &count) in counts[..b].iter().enumerate() {
                if count > 0 && Some(dst) != keep_dst && self.buckets[dst].capacity() < count {
                    debug_assert!(self.buckets[dst].is_empty());
                    self.buckets[dst].reserve_exact(count);
                }
            }
            let mut write = 0_usize;
            for read in 0..drained.len() {
                let event = drained[read];
                let time_ns = event.key.time_ns;
                if time_ns == new_last {
                    current.push(Pending(event));
                } else {
                    let dst = Self::bucket_index(time_ns, new_last);
                    if Some(dst) == keep_dst {
                        drained[write] = event;
                        write += 1;
                    } else {
                        self.buckets[dst].push(event);
                    }
                    if time_ns < self.bucket_min[dst] {
                        self.bucket_min[dst] = time_ns;
                    }
                    self.non_empty |= 1_u64 << dst;
                }
            }
            if let Some(dst) = keep_dst {
                drained.truncate(write);
                if drained.capacity() > MAX_RETAINED_BUCKET_CAPACITY
                    && drained.capacity() > write.saturating_mul(2)
                {
                    drained.shrink_to_fit();
                }
                self.buckets[dst] = drained;
            }
        }
        self.current = BinaryHeap::from(current);
    }

    /// Removes and returns the minimum pending event. A pending event with the same key, which is
    /// then the minimum, is a duplicate.
    #[inline]
    pub(crate) fn pop(&mut self) -> Result<Option<Event>, ExecutionError> {
        self.pop_hot()
    }

    /// The ordinary Scalar loop calls this directly to keep the pop body inlined.
    #[inline(always)]
    pub(crate) fn pop_hot(&mut self) -> Result<Option<Event>, ExecutionError> {
        if self.current.is_empty() && self.non_empty != 0 {
            let b = self.non_empty.trailing_zeros() as usize;
            let min_t = self.bucket_min[b];
            // Never advance `last_time_ns` past an earlier pending timer.
            let timer_strictly_earlier = !self.timers.is_empty()
                && self
                    .timers
                    .first_key_value()
                    .is_some_and(|(timer, _)| timer.time_ns < min_t);
            if !timer_strictly_earlier {
                self.pull_next_bucket(b, min_t);
            }
        }

        let from_timers = !self.timers.is_empty()
            && self.timers.first_key_value().is_some_and(|(timer, _)| {
                self.current
                    .peek()
                    .is_none_or(|pending| *timer < pending.0.key)
            });
        let event = if from_timers {
            self.timers.pop_first().map(|(_, event)| event)
        } else {
            self.current.pop().map(|pending| pending.0)
        };
        let Some(event) = event else {
            return Ok(None);
        };
        // Any pending duplicate shares `event.key.time_ns`, so it cannot sit in `buckets[0..64]`.
        let duplicate = self
            .current
            .peek()
            .is_some_and(|next| next.0.key == event.key)
            || (!self.timers.is_empty()
                && self
                    .timers
                    .first_key_value()
                    .is_some_and(|(next, _)| *next == event.key));
        if duplicate {
            return Err(ExecutionError::DuplicateEventKey(event.key));
        }
        Ok(Some(event))
    }

    /// Removes the pending event that carries a superseded timer identity.
    pub(crate) fn remove_superseded_timer(
        &mut self,
        timer: SupersededTimer,
    ) -> Result<Event, ExecutionError> {
        remove_superseded_timer(&mut self.timers, timer)
    }

    /// The pending events in ascending key order. Two adjacent equal keys are a duplicate.
    ///
    /// Reuses the largest bucket's buffer and drops each other bucket as it drains so the drain
    /// avoids holding a full second copy of all pending events. Returns capacity zero when empty.
    pub(crate) fn into_sorted_vec(mut self) -> Result<Vec<Event>, ExecutionError> {
        let mut total = self.current.len() + self.timers.len();
        let mut largest_bucket = None;
        let mut largest_len = 0_usize;
        let mut mask = self.non_empty;
        while mask != 0 {
            let b = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let len = self.buckets[b].len();
            total += len;
            if len > largest_len {
                largest_len = len;
                largest_bucket = Some(b);
            }
        }
        if total == 0 {
            return Ok(Vec::new());
        }
        let mut events = match largest_bucket {
            Some(b) => {
                let mut buf = std::mem::take(&mut self.buckets[b]);
                buf.reserve_exact(total - buf.len());
                buf
            }
            None => Vec::with_capacity(total),
        };
        events.extend(self.current.into_vec().into_iter().map(|pending| pending.0));
        let mut mask = self.non_empty;
        while mask != 0 {
            let b = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if Some(b) != largest_bucket {
                events.extend(std::mem::take(&mut self.buckets[b]));
            }
        }
        events.extend(self.timers.into_values());
        events.sort_unstable_by_key(|event| event.key);
        if let Some(pair) = events.windows(2).find(|pair| pair[0].key == pair[1].key) {
            return Err(ExecutionError::DuplicateEventKey(pair[1].key));
        }
        Ok(events)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::event::{NodeId, PayloadId, event_phase};

    fn event(time_ns: u64, origin_seq: u64, kind: EventKind) -> Event {
        Event {
            key: EventKey {
                time_ns,
                phase: event_phase(kind),
                origin_node: NodeId(3),
                origin_seq,
            },
            target: NodeId(3),
            kind,
            payload: PayloadId(origin_seq),
        }
    }

    /// A deterministic xorshift stream for the model tests.
    struct Stream(u64);

    impl Stream {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    const KINDS: [EventKind; 6] = [
        EventKind::PacketArrival,
        EventKind::TxReady,
        EventKind::TxComplete,
        EventKind::RemoteArrival,
        EventKind::RetransmissionTimeout,
        EventKind::PacingTimer,
    ];

    /// Pops, peeks, superseded-timer removals and the final drain agree with the ordered map they
    /// replace, under a monotone churn of every event kind (children strictly later than the
    /// popped event, as a run makes them).
    #[test]
    fn future_events_match_the_ordered_map_under_monotone_churn() {
        let mut queue = FutureEvents::new();
        let mut model = BTreeMap::<EventKey, Event>::new();
        let mut stream = Stream(0x2545_f491_4f6c_dd1d);
        let mut origin_seq = 0_u64;
        let mut now = 0_u64;
        let mut removals = 0_u64;
        for step in 0..60_000_u64 {
            let draw = stream.next();
            if draw.is_multiple_of(3) && !model.is_empty() {
                assert_eq!(
                    queue.peek_key(),
                    model.first_key_value().map(|(key, _)| *key)
                );
                let popped = queue.pop().expect("no duplicate key");
                let expected = model.pop_first().map(|(_, event)| event);
                assert_eq!(popped, expected, "step {step}");
                now = popped.expect("a pending event").key.time_ns;
            } else if draw % 7 == 1 {
                // Supersede the earliest pending retransmission timeout, as a sender does.
                let Some(timer) = model
                    .values()
                    .find(|event| event.kind == EventKind::RetransmissionTimeout)
                    .copied()
                else {
                    continue;
                };
                let superseded = SupersededTimer {
                    target: timer.target,
                    payload: timer.payload,
                    deadline_ns: timer.key.time_ns,
                };
                let removed = queue
                    .remove_superseded_timer(superseded)
                    .expect("the timer is pending");
                assert_eq!(removed, timer);
                model.remove(&timer.key);
                removals += 1;
            } else {
                origin_seq += 1;
                let kind = KINDS[(draw >> 8) as usize % KINDS.len()];
                let child = event(now + 1 + (draw >> 16) % 5_000, origin_seq, kind);
                queue.insert(child).expect("a fresh key");
                assert!(model.insert(child.key, child).is_none());
            }
            if !step.is_multiple_of(64) {
                continue;
            }
            assert_eq!(
                queue.count_below(u128::from(now) + 2_500),
                model
                    .keys()
                    .take_while(|key| u128::from(key.time_ns) < u128::from(now) + 2_500)
                    .count()
            );
        }
        assert!(removals > 100, "the churn removed {removals} timers");
        assert!(model.len() > 100, "the churn left {} pending", model.len());
        assert_eq!(
            queue.into_sorted_vec().expect("no duplicate key"),
            model.into_values().collect::<Vec<_>>()
        );
    }

    /// A missing superseded timer is reported, as the ordered map reported it.
    #[test]
    fn a_missing_superseded_timer_is_reported() {
        let mut queue = FutureEvents::new();
        queue
            .insert(event(10, 1, EventKind::PacingTimer))
            .expect("a fresh key");
        let error = queue
            .remove_superseded_timer(SupersededTimer {
                target: NodeId(3),
                payload: PayloadId(1),
                deadline_ns: 10,
            })
            .expect_err("a pacing timer is not a retransmission timeout");
        assert!(matches!(
            error,
            ExecutionError::SupersededTimerMissing { .. }
        ));
    }

    /// A duplicate key in the heap is reported when the first of the two is popped.
    #[test]
    fn a_duplicate_key_is_reported_when_popped() {
        let mut queue = FutureEvents::new();
        let first = event(10, 1, EventKind::TxReady);
        queue.insert(event(5, 0, EventKind::TxReady)).unwrap();
        queue.insert(first).unwrap();
        queue
            .insert(Event {
                payload: PayloadId(9),
                ..first
            })
            .unwrap();
        assert_eq!(queue.pop().unwrap().map(|event| event.key.time_ns), Some(5));
        assert!(matches!(
            queue.pop(),
            Err(ExecutionError::DuplicateEventKey(key)) if key == first.key
        ));
    }

    /// A duplicate key across the heap and the timer map is reported when popped.
    #[test]
    fn a_duplicate_key_across_heap_and_timers_is_reported_when_popped() {
        let mut queue = FutureEvents::new();
        let timer = event(10, 1, EventKind::RetransmissionTimeout);
        queue.insert(timer).unwrap();
        queue
            .insert(Event {
                kind: EventKind::PacingTimer,
                ..timer
            })
            .unwrap();
        assert!(matches!(
            queue.pop(),
            Err(ExecutionError::DuplicateEventKey(key)) if key == timer.key
        ));
    }

    /// Two retransmission timeouts with one key are refused on insert, as by the ordered map.
    #[test]
    fn a_duplicate_timer_key_is_refused_on_insert() {
        let mut queue = FutureEvents::new();
        let timer = event(10, 1, EventKind::RetransmissionTimeout);
        queue.insert(timer).unwrap();
        assert!(matches!(
            queue.insert(timer),
            Err(ExecutionError::DuplicateEventKey(key)) if key == timer.key
        ));
    }

    /// A duplicate key still pending when the run stops is reported by the drain.
    #[test]
    fn a_pending_duplicate_key_is_reported_by_the_drain() {
        let mut queue = FutureEvents::with_capacity(4);
        let duplicate = event(10, 1, EventKind::RemoteArrival);
        queue.insert(event(20, 2, EventKind::TxReady)).unwrap();
        queue.insert(duplicate).unwrap();
        queue
            .insert(event(7, 3, EventKind::RetransmissionTimeout))
            .unwrap();
        queue.insert(duplicate).unwrap();
        assert!(matches!(
            queue.into_sorted_vec(),
            Err(ExecutionError::DuplicateEventKey(key)) if key == duplicate.key
        ));
    }

    /// Every CPU LP carries one: the heap and the timer map, 24 B each, and nothing else.
    #[test]
    fn the_future_event_list_is_two_containers() {
        assert_eq!(std::mem::size_of::<FutureEvents>(), 48);
    }

    /// The drain reuses the heap's buffer: an empty queue allocates nothing, and the heap's
    /// events come back in the same allocation.
    #[test]
    fn the_drain_reuses_the_heap_buffer() {
        assert_eq!(FutureEvents::new().into_sorted_vec().unwrap().capacity(), 0);
        let mut queue = FutureEvents::with_capacity(8);
        for seq in 0..8 {
            queue
                .insert(event(100 - seq, seq, EventKind::TxComplete))
                .unwrap();
        }
        let buffer = queue.heap.as_slice().as_ptr().cast::<Event>();
        let drained = queue.into_sorted_vec().unwrap();
        assert_eq!(drained.as_ptr(), buffer);
        assert!(drained.windows(2).all(|pair| pair[0].key < pair[1].key));
    }

    /// `ScalarFutureEvents` matches `BTreeMap` across monotone churn with same-time children,
    /// multiple phases, superseded timers, extreme timestamps, and final sorted drain.
    #[test]
    fn scalar_future_events_match_the_ordered_map_under_monotone_churn() {
        let mut queue = ScalarFutureEvents::new();
        let mut model = BTreeMap::<EventKey, Event>::new();
        let mut stream = Stream(0x2545_f491_4f6c_dd1d);
        let mut origin_seq = 0_u64;
        let mut now = 0_u64;
        let mut removals = 0_u64;
        for step in 0..80_000_u64 {
            let draw = stream.next();
            if draw.is_multiple_of(3) && !model.is_empty() {
                assert_eq!(
                    queue.peek_min_time_ns(),
                    model.first_key_value().map(|(key, _)| key.time_ns)
                );
                let popped = queue.pop().expect("no duplicate key");
                let expected = model.pop_first().map(|(_, event)| event);
                assert_eq!(popped, expected, "step {step}");
                let popped = popped.expect("a pending event");
                now = popped.key.time_ns;
                // Emit a same-time higher-phase child on half of phase-0 pops, as Scalar does.
                if popped.key.phase == 0 && draw & 1 == 0 {
                    origin_seq += 1;
                    let same_time = event(now, origin_seq, EventKind::TxReady);
                    queue.insert(same_time).expect("a fresh same-time key");
                    assert!(model.insert(same_time.key, same_time).is_none());
                }
            } else if draw % 7 == 1 {
                let Some(timer) = model
                    .values()
                    .find(|event| event.kind == EventKind::RetransmissionTimeout)
                    .copied()
                else {
                    continue;
                };
                let superseded = SupersededTimer {
                    target: timer.target,
                    payload: timer.payload,
                    deadline_ns: timer.key.time_ns,
                };
                let removed = queue
                    .remove_superseded_timer(superseded)
                    .expect("the timer is pending");
                assert_eq!(removed, timer);
                model.remove(&timer.key);
                removals += 1;
            } else {
                origin_seq += 1;
                let kind = KINDS[(draw >> 8) as usize % KINDS.len()];
                let delta = match (draw >> 12) % 8 {
                    0 => 0,
                    1 => 1,
                    2 => (draw >> 16) % 16,
                    3 => (draw >> 16) % 5_000,
                    _ => (draw >> 16) % 100_000,
                };
                // Avoid emitting a same-time event with a smaller key than `now`'s minimum when
                // `now` has already advanced; use `delta.max(1)` unless `kind` is `TxReady`.
                let time_ns = if delta == 0 && kind != EventKind::TxReady {
                    now.saturating_add(1)
                } else {
                    now.saturating_add(delta)
                };
                let child = event(time_ns, origin_seq, kind);
                queue.insert(child).expect("a fresh key");
                assert!(model.insert(child.key, child).is_none());
            }
        }
        assert!(removals > 100, "the churn removed {removals} timers");
        assert!(model.len() > 100, "the churn left {} pending", model.len());
        assert_eq!(
            queue.into_sorted_vec().expect("no duplicate key"),
            model.into_values().collect::<Vec<_>>()
        );
    }

    /// Timers strictly before non-timer buckets must not advance `last_time_ns` past the timer,
    /// so children emitted by that timer before the bucket's timestamp still insert cleanly.
    #[test]
    fn scalar_future_events_keep_last_time_behind_earlier_timers() {
        let mut queue = ScalarFutureEvents::new();
        let late = event(1_000, 1, EventKind::RemoteArrival);
        let early_timer = event(100, 2, EventKind::RetransmissionTimeout);
        queue.insert(late).unwrap();
        queue.insert(early_timer).unwrap();
        assert_eq!(queue.peek_min_time_ns(), Some(100));
        assert_eq!(queue.pop().unwrap(), Some(early_timer));
        // Child emitted by the timer at 100 lands at 250 (< late's 1_000).
        let child = event(250, 3, EventKind::TxReady);
        queue.insert(child).unwrap();
        assert_eq!(queue.peek_min_time_ns(), Some(250));
        assert_eq!(queue.pop().unwrap(), Some(child));
        assert_eq!(queue.pop().unwrap(), Some(late));
        assert_eq!(queue.pop().unwrap(), None);
    }

    /// Same-time insertions earlier than remaining `front` events pop in exact `EventKey` order,
    /// and extreme timestamps up to `u64::MAX` work without overflow.
    #[test]
    fn scalar_future_events_handle_same_time_interleaving_and_extreme_times() {
        let mut queue = ScalarFutureEvents::new();
        let p0 = event(50, 1, EventKind::PacketArrival);
        let p2 = event(50, 2, EventKind::TxReady);
        let max_event = event(u64::MAX, 3, EventKind::RemoteArrival);
        queue.insert(p2).unwrap();
        queue.insert(p0).unwrap();
        queue.insert(max_event).unwrap();

        assert_eq!(queue.pop().unwrap(), Some(p0));
        // Insert a phase-1 event at the same `time_ns = 50`, strictly earlier than `p2` in `front`.
        let p1 = event(50, 4, EventKind::TxComplete);
        queue.insert(p1).unwrap();
        assert_eq!(queue.pop().unwrap(), Some(p1));
        assert_eq!(queue.pop().unwrap(), Some(p2));
        assert_eq!(queue.peek_min_time_ns(), Some(u64::MAX));
        assert_eq!(queue.pop().unwrap(), Some(max_event));
        assert_eq!(queue.into_sorted_vec().unwrap().capacity(), 0);
    }

    /// Duplicate keys across `front`, `inbox`, `timers`, and pending drain are all reported.
    #[test]
    fn scalar_future_events_report_all_duplicate_keys() {
        // Duplicate in same bucket -> adjacent in `front`.
        let mut queue = ScalarFutureEvents::new();
        let dup = event(10, 1, EventKind::TxReady);
        queue.insert(event(5, 0, EventKind::TxReady)).unwrap();
        queue.insert(dup).unwrap();
        queue
            .insert(Event {
                payload: PayloadId(9),
                ..dup
            })
            .unwrap();
        assert_eq!(queue.pop().unwrap().map(|e| e.key.time_ns), Some(5));
        assert!(matches!(
            queue.pop(),
            Err(ExecutionError::DuplicateEventKey(key)) if key == dup.key
        ));

        // Duplicate across `front` and `timers`.
        let mut queue = ScalarFutureEvents::new();
        let timer = event(10, 1, EventKind::RetransmissionTimeout);
        queue.insert(timer).unwrap();
        queue
            .insert(Event {
                kind: EventKind::PacingTimer,
                ..timer
            })
            .unwrap();
        assert!(matches!(
            queue.pop(),
            Err(ExecutionError::DuplicateEventKey(key)) if key == timer.key
        ));

        // Duplicate timer on insert.
        let mut queue = ScalarFutureEvents::new();
        queue.insert(timer).unwrap();
        assert!(matches!(
            queue.insert(timer),
            Err(ExecutionError::DuplicateEventKey(key)) if key == timer.key
        ));

        // Duplicate still pending at drain.
        let mut queue = ScalarFutureEvents::new();
        let pending_dup = event(10, 1, EventKind::RemoteArrival);
        queue.insert(event(20, 2, EventKind::TxReady)).unwrap();
        queue.insert(pending_dup).unwrap();
        queue
            .insert(event(7, 3, EventKind::RetransmissionTimeout))
            .unwrap();
        queue.insert(pending_dup).unwrap();
        assert!(matches!(
            queue.into_sorted_vec(),
            Err(ExecutionError::DuplicateEventKey(key)) if key == pending_dup.key
        ));
    }

    /// Inserting an event before the current timestamp floor trips `debug_assert` in debug builds.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "monotone timestamps")]
    fn scalar_future_events_debug_assert_rejects_non_monotone_insert() {
        let mut queue = ScalarFutureEvents::new();
        queue.insert(event(100, 1, EventKind::TxReady)).unwrap();
        assert_eq!(queue.pop().unwrap().map(|e| e.key.time_ns), Some(100));
        let _ = queue.insert(event(99, 2, EventKind::TxReady));
    }

    /// Inserting an event before the current timestamp floor returns a clear error in release.
    #[cfg(not(debug_assertions))]
    #[test]
    fn scalar_future_events_release_rejects_non_monotone_insert() {
        let mut queue = ScalarFutureEvents::new();
        queue.insert(event(100, 1, EventKind::TxReady)).unwrap();
        assert_eq!(queue.pop().unwrap().map(|e| e.key.time_ns), Some(100));
        let earlier = event(99, 2, EventKind::TxReady);
        assert!(matches!(
            queue.insert(earlier),
            Err(ExecutionError::NonMonotoneEventTime { floor_ns: 100, key }) if key == earlier.key
        ));
        let earlier_timer = event(50, 3, EventKind::RetransmissionTimeout);
        assert!(matches!(
            queue.insert(earlier_timer),
            Err(ExecutionError::NonMonotoneEventTime { floor_ns: 100, key })
                if key == earlier_timer.key
        ));
    }

    /// Pulling a bucket larger than `MAX_RETAINED_BUCKET_CAPACITY` compacts the largest
    /// destination bucket in place, leaves the drained bucket with zero capacity, and preserves
    /// exact `EventKey` order across pops and `into_sorted_vec`.
    #[test]
    fn scalar_future_events_compacts_large_bucket_in_place_and_releases_empty_capacity() {
        let mut queue = ScalarFutureEvents::new();
        let mut model = BTreeMap::<EventKey, Event>::new();
        let count = (MAX_RETAINED_BUCKET_CAPACITY + 2_000) as u64;
        for i in 0..count {
            let time_ns = (1_u64 << 16) + (i % 8_192);
            let kind = KINDS[(i as usize) % 4]; // non-timer kinds, all landing in buckets[16]
            let ev = event(time_ns, i, kind);
            queue.insert(ev).unwrap();
            assert!(model.insert(ev.key, ev).is_none());
        }
        assert!(queue.buckets[16].capacity() > MAX_RETAINED_BUCKET_CAPACITY);
        for _ in 0..256 {
            assert_eq!(queue.pop().unwrap(), model.pop_first().map(|(_, ev)| ev));
        }
        assert_eq!(queue.buckets[16].capacity(), 0);
        assert_eq!(
            queue.into_sorted_vec().unwrap(),
            model.into_values().collect::<Vec<_>>()
        );
    }
}
