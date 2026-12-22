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
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use crate::event::{Event, EventKey, EventKind};
use crate::scalar::{ExecutionError, SupersededTimer, TimerSearch, remove_superseded_timer};

/// A pending event ordered by its key, reversed, so that `BinaryHeap`'s maximum is the minimum
/// key. Same size and alignment as `Event`, so draining the heap reuses its buffer.
#[derive(Clone, Copy)]
#[repr(transparent)]
pub(crate) struct Pending(Event);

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

/// Container operations used by the two Scalar layouts. See Proof/Fel/ASSUMPTIONS.md.
/// The heap is a max-heap on Pending, hence a min-heap on EventKey.
pub(crate) trait PendingHeap {
    fn with_capacity(capacity: usize) -> Self;
    fn len(&self) -> usize;
    fn into_vec(self) -> Vec<Pending>;
    /// The pending events in any order, in the heap's own buffer.
    fn into_events(self) -> Vec<Event>;
    /// Takes the buffer out and leaves an empty heap.
    fn take_vec(&mut self) -> Vec<Pending>;
    /// Heapifies `pending` in its own buffer.
    fn from_vec(pending: Vec<Pending>) -> Self;
    fn push(&mut self, pending: Pending);
    fn first_key(&self) -> Option<EventKey>;
    fn pop(&mut self) -> Option<Pending>;
}

impl PendingHeap for BinaryHeap<Pending> {
    #[inline]
    fn with_capacity(capacity: usize) -> Self {
        BinaryHeap::with_capacity(capacity)
    }
    #[inline]
    fn len(&self) -> usize {
        BinaryHeap::len(self)
    }
    #[inline]
    fn into_vec(self) -> Vec<Pending> {
        BinaryHeap::into_vec(self)
    }
    #[inline]
    fn into_events(self) -> Vec<Event> {
        // `Pending` is `Event` in a transparent wrapper, so this collect reuses the heap's buffer.
        self.into_vec()
            .into_iter()
            .map(|pending| pending.0)
            .collect()
    }
    #[inline]
    fn take_vec(&mut self) -> Vec<Pending> {
        std::mem::take(self).into_vec()
    }
    #[inline]
    fn from_vec(pending: Vec<Pending>) -> Self {
        BinaryHeap::from(pending)
    }
    #[inline]
    fn push(&mut self, pending: Pending) {
        BinaryHeap::push(self, pending)
    }
    #[inline]
    fn first_key(&self) -> Option<EventKey> {
        self.peek().map(|pending| pending.0.key)
    }
    #[inline]
    fn pop(&mut self) -> Option<Pending> {
        BinaryHeap::pop(self)
    }
}

pub(crate) trait TimerMap {
    fn new() -> Self;
    fn len(&self) -> usize;
    /// Moves every event to the end of `events`.
    fn append_to(self, events: &mut Vec<Event>);
    fn insert(&mut self, key: EventKey, value: Event) -> Option<Event>;
    fn first_key(&self) -> Option<EventKey>;
    fn take_first(&mut self) -> Option<Event>;
}

impl TimerMap for BTreeMap<EventKey, Event> {
    #[inline]
    fn new() -> Self {
        BTreeMap::new()
    }
    #[inline]
    fn len(&self) -> usize {
        BTreeMap::len(self)
    }
    #[inline]
    fn append_to(self, events: &mut Vec<Event>) {
        events.extend(self.into_values());
    }
    #[inline]
    fn insert(&mut self, key: EventKey, value: Event) -> Option<Event> {
        BTreeMap::insert(self, key, value)
    }
    #[inline]
    fn first_key(&self) -> Option<EventKey> {
        if self.is_empty() {
            return None;
        }
        self.first_key_value().map(|(key, _)| *key)
    }
    #[inline]
    fn take_first(&mut self) -> Option<Event> {
        self.pop_first().map(|(_, event)| event)
    }
}

/// Break equal keys toward the heap. The duplicate check below then detects the other copy.
#[inline(always)]
fn take_min(heap: &mut impl PendingHeap, timers: &mut impl TimerMap) -> Option<Event> {
    if let Some(timer) = timers.first_key() {
        match heap.first_key() {
            None => return timers.take_first(),
            Some(queued) if timer < queued => return timers.take_first(),
            _ => {}
        }
    }
    heap.pop().map(|pending| pending.0)
}

/// In radix mode any remaining duplicate has the same timestamp as the popped event,
/// so it cannot be in a future bucket.
#[inline(always)]
fn pop_heads(
    heap: &mut impl PendingHeap,
    timers: &mut impl TimerMap,
) -> Result<Option<Event>, ExecutionError> {
    let Some(item) = take_min(heap, timers) else {
        return Ok(None);
    };
    if let Some(next) = heap.first_key() {
        if next == item.key {
            return Err(ExecutionError::DuplicateEventKey(item.key));
        }
    }
    if let Some(next) = timers.first_key() {
        if next == item.key {
            return Err(ExecutionError::DuplicateEventKey(item.key));
        }
    }
    Ok(Some(item))
}

/// The sort of a final drain. No two pending events of a valid run have equal keys.
fn sort_by_key(mut events: Vec<Event>) -> Vec<Event> {
    events.sort_unstable_by_key(|event| event.key);
    events
}

/// Sorts the drained events. Two adjacent equal keys are a duplicate.
fn sorted(
    events: Vec<Event>,
    sort: impl FnOnce(Vec<Event>) -> Vec<Event>,
) -> Result<Vec<Event>, ExecutionError> {
    let events = sort(events);
    let mut next = 1;
    while next < events.len() {
        if events[next - 1].key == events[next].key {
            return Err(ExecutionError::DuplicateEventKey(events[next].key));
        }
        next += 1;
    }
    Ok(events)
}

/// The pending events of one CPU LP, popped in ascending `EventKey` order.
///
/// Holds no iteration API: events leave in key order through `pop` and `into_sorted_vec`.
#[derive(Default)]
pub(crate) struct FutureEvents<H = BinaryHeap<Pending>, M = BTreeMap<EventKey, Event>> {
    /// Every pending event but the retransmission timeouts.
    heap: H,
    /// The pending retransmission timeouts, which a superseding transition removes by identity.
    timers: M,
}

impl FutureEvents {
    pub(crate) fn new() -> Self {
        Self::default()
    }
}

impl<H: PendingHeap, M: TimerMap> FutureEvents<H, M> {
    /// A queue for `capacity` events of any kind but retransmission timeouts, allocated once.
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self {
            heap: H::with_capacity(capacity),
            timers: M::new(),
        }
    }

    fn into_sorted_with(
        self,
        sort: impl FnOnce(Vec<Event>) -> Vec<Event>,
    ) -> Result<Vec<Event>, ExecutionError> {
        let mut events = self.heap.into_events();
        self.timers.append_to(&mut events);
        sorted(events, sort)
    }

    #[inline]
    fn needs_promotion(&self, item: Event) -> bool {
        item.kind != EventKind::RetransmissionTimeout
            && self.heap.len() >= RADIX_PROMOTION_THRESHOLD
    }

    /// Adds one pending event. Only a retransmission timeout's duplicate is seen here; any other
    /// duplicate is reported when it is popped or drained.
    #[inline]
    pub(crate) fn insert(&mut self, item: Event) -> Result<(), ExecutionError> {
        if item.kind == EventKind::RetransmissionTimeout {
            if self.timers.insert(item.key, item).is_some() {
                return Err(ExecutionError::DuplicateEventKey(item.key));
            }
        } else {
            self.heap.push(Pending(item));
        }
        Ok(())
    }

    /// The minimum pending key.
    #[inline]
    pub(crate) fn peek_key(&self) -> Option<EventKey> {
        match (self.heap.first_key(), self.timers.first_key()) {
            (Some(queued), Some(timer)) => Some(if timer < queued { timer } else { queued }),
            (Some(queued), None) => Some(queued),
            (None, timer) => timer,
        }
    }

    /// Pop the minimum and reject a duplicate if it now heads the queue.
    // The static and the sprayed worker loop both pop here, so `inline` alone leaves a call.
    #[inline(always)]
    pub(crate) fn pop(&mut self) -> Result<Option<Event>, ExecutionError> {
        self.pop_hot()
    }

    /// The ordinary Scalar loop calls this directly to keep the pop body inlined.
    #[inline(always)]
    pub(crate) fn pop_hot(&mut self) -> Result<Option<Event>, ExecutionError> {
        pop_heads(&mut self.heap, &mut self.timers)
    }
}

impl<H, M: TimerSearch> FutureEvents<H, M> {
    /// Removes the pending event that carries a superseded timer identity.
    pub(crate) fn remove_superseded_timer(
        &mut self,
        timer: SupersededTimer,
    ) -> Result<Event, ExecutionError> {
        remove_superseded_timer(&mut self.timers, timer)
    }
}

impl FutureEvents {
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
        self.into_sorted_with(sort_by_key)
    }
}

/// Pending non-timer events kept in a single pre-sized `BinaryHeap` before promoting to the
/// 64-bucket radix heap.
///
/// At 56 B per `Event`, 512 events occupy 28 KiB and stay within a 32 KiB L1 data cache, so small
/// Scalar runs keep one reusable buffer with zero per-bucket allocation overhead. Above this
/// threshold the queue promotes once to the radix heap so large queues avoid L2/L3 sift-down misses.
const RADIX_PROMOTION_THRESHOLD: usize = 512;

/// Maximum empty bucket capacity retained across pulls (16,384 × 56 B ≈ 917 KiB).
///
/// Low buckets (short timestamp deltas) are pulled frequently and stay tiny, so keeping their
/// buffers avoids per-pull reallocations. Higher buckets fill once per power-of-two timestamp
/// crossing and would otherwise keep tens of megabytes of empty capacity across bit positions.
const MAX_RETAINED_BUCKET_CAPACITY: usize = 16_384;

/// The global future-event list of one Scalar run, popped in ascending `EventKey` order.
///
/// Small queues (`<= RADIX_PROMOTION_THRESHOLD` pending non-timer events) stay in one pre-sized
/// [`FutureEvents`] binary heap. Once pending non-timer events exceed `RADIX_PROMOTION_THRESHOLD`
/// (or when constructed with `with_capacity` above it), the queue promotes once to a 64-bucket
/// monotone radix heap (`RadixFutureEvents`).
pub(crate) enum ScalarFutureEvents<H = BinaryHeap<Pending>, M = BTreeMap<EventKey, Event>> {
    Small(FutureEvents<H, M>),
    Radix(Box<RadixFutureEvents<H, M>>),
}

#[cfg(test)]
impl ScalarFutureEvents {
    pub(crate) fn with_capacity(capacity: usize) -> Self {
        Self::sized(capacity, Self::promotion_buffers)
    }

    pub(crate) fn new() -> Self {
        Self::with_capacity(0)
    }

    pub(crate) fn insert(&mut self, item: Event) -> Result<(), ExecutionError> {
        self.insert_with(item, Self::promotion_buffers)
    }
}

impl ScalarFutureEvents {
    /// The empty replacement and the empty destination, allocated only on promotion.
    pub(crate) fn promotion_buffers() -> (FutureEvents, Box<RadixFutureEvents>) {
        (FutureEvents::new(), Box::new(RadixFutureEvents::new()))
    }
}

impl<H: PendingHeap, M: TimerMap> ScalarFutureEvents<H, M> {
    /// A Scalar queue pre-sized for `capacity` initial events: one flat buffer when `capacity <=
    /// RADIX_PROMOTION_THRESHOLD`, or the 64-bucket radix heap directly above it.
    fn sized(
        capacity: usize,
        allocate: impl FnOnce() -> (FutureEvents<H, M>, Box<RadixFutureEvents<H, M>>),
    ) -> Self {
        if capacity > RADIX_PROMOTION_THRESHOLD {
            Self::Radix(allocate().1)
        } else {
            Self::Small(FutureEvents::with_capacity(capacity))
        }
    }

    /// The image's initial events as the run's future-event list. A duplicate key is refused here,
    /// at the first event in image order that repeats an earlier key, as the ordered map refused
    /// it.
    pub(crate) fn load(
        initial: &[Event],
        allocate: impl Copy + FnOnce() -> (FutureEvents<H, M>, Box<RadixFutureEvents<H, M>>),
    ) -> Result<Self, ExecutionError> {
        let mut keys = BTreeSet::new();
        let mut events = Self::sized(initial.len(), allocate);
        let mut read = 0;
        while read < initial.len() {
            let item = initial[read];
            if !keys.insert(item.key) {
                return Err(ExecutionError::DuplicateEventKey(item.key));
            }
            events.insert_with(item, allocate)?;
            read += 1;
        }
        Ok(events)
    }

    /// Promotes a `Small` queue once into a `Radix` queue at floor `0` (so every pending event and
    /// any remaining same-time children of the active dispatch satisfy `time_ns >= last_time_ns`),
    /// then inserts `item`.
    #[cold]
    #[inline(never)]
    fn promote_and_insert(
        &mut self,
        item: Event,
        allocate: impl FnOnce() -> (FutureEvents<H, M>, Box<RadixFutureEvents<H, M>>),
    ) -> Result<(), ExecutionError> {
        let (empty, mut radix) = allocate();
        let Self::Small(small) = std::mem::replace(self, Self::Small(empty)) else {
            unreachable!("promote_and_insert is only called on Small");
        };
        radix.timers = small.timers;
        for pending in small.heap.into_vec() {
            radix.insert(pending.0)?;
        }
        radix.insert(item)?;
        *self = Self::Radix(radix);
        Ok(())
    }

    /// Adds one pending event. Only a retransmission timeout's duplicate is seen here; any other
    /// duplicate is reported when popped or drained.
    #[inline]
    pub(crate) fn insert_with(
        &mut self,
        item: Event,
        allocate: impl FnOnce() -> (FutureEvents<H, M>, Box<RadixFutureEvents<H, M>>),
    ) -> Result<(), ExecutionError> {
        match self {
            Self::Small(small) => {
                if small.needs_promotion(item) {
                    return self.promote_and_insert(item, allocate);
                }
                small.insert(item)
            }
            Self::Radix(radix) => radix.insert(item),
        }
    }
}

impl<H: PendingHeap, M: TimerMap> ScalarFutureEvents<H, M>
where
    RadixFutureEvents<H, M>: RadixStorage,
{
    /// The minimum pending timestamp, in O(1) without pulling any bucket.
    #[inline]
    pub(crate) fn peek_min_time_ns(&self) -> Option<u64> {
        match self {
            Self::Small(small) => small.peek_key().map(|key| key.time_ns),
            Self::Radix(radix) => radix.peek_min_time_ns(),
        }
    }

    /// The ordinary Scalar loop calls this directly to keep the pop body inlined.
    #[inline(always)]
    pub(crate) fn pop_hot(&mut self) -> Result<Option<Event>, ExecutionError> {
        match self {
            Self::Small(small) => small.pop_hot(),
            Self::Radix(radix) => radix.pop_hot(),
        }
    }

    /// Removes and returns the minimum pending event. A pending event with the same key, which is
    /// then the minimum, is a duplicate.
    #[inline]
    pub(crate) fn pop(&mut self) -> Result<Option<Event>, ExecutionError> {
        match self {
            Self::Small(small) => small.pop(),
            Self::Radix(radix) => radix.pop(),
        }
    }
}

impl<H, M: TimerSearch> ScalarFutureEvents<H, M> {
    /// Removes the pending event that carries a superseded timer identity.
    pub(crate) fn remove_superseded_timer(
        &mut self,
        timer: SupersededTimer,
    ) -> Result<Event, ExecutionError> {
        match self {
            Self::Small(small) => small.remove_superseded_timer(timer),
            Self::Radix(radix) => radix.remove_superseded_timer(timer),
        }
    }
}

impl ScalarFutureEvents {
    /// The pending events in ascending key order. Two adjacent equal keys are a duplicate.
    pub(crate) fn into_sorted_vec(self) -> Result<Vec<Event>, ExecutionError> {
        self.into_sorted_with(sort_by_key)
    }
}

impl<H: PendingHeap, M: TimerMap> ScalarFutureEvents<H, M>
where
    RadixFutureEvents<H, M>: RadixStorage,
{
    fn into_sorted_with(
        self,
        sort: impl FnOnce(Vec<Event>) -> Vec<Event>,
    ) -> Result<Vec<Event>, ExecutionError> {
        match self {
            Self::Small(small) => small.into_sorted_with(sort),
            Self::Radix(radix) => (*radix).into_sorted_with(sort),
        }
    }
}

/// The 64-bucket monotone radix heap used by large Scalar runs, popped in ascending `EventKey`
/// order.
///
/// Large Scalar runs hold all pending events of the whole network in one queue (often ~1M events,
/// tens of megabytes). A flat binary heap spills L2/L3 cache and incurs dependent,
/// branch-unpredictable cache misses on every `pop`. Because Scalar execution is monotone in
/// `key.time_ns` (every initial event has `time_ns >= 0`, and `TransitionState::insert_child`
/// rejects any child with `child.key <= parent.key`), a 64-bucket monotone radix heap on
/// `key.time_ns` partitions future events by the highest differing bit from `last_time_ns`:
///
/// - `insert`: O(1) `xor` + `leading_zeros` and sequential append into a contiguous bucket `Vec`
///   that retains its high-water buffer across pulls (no per-event allocation).
/// - `pop`: pops from `current`, a small min-heap holding only events at `last_time_ns`. When
///   `current` empties, one linear pass pulls the lowest non-empty bucket `b` into `current` and
///   strictly lower buckets `0..b`, so each event moves strictly downward at most 64 times.
/// - `timers`: retransmission timeouts stay in a `BTreeMap` so `remove_superseded_timer` is
///   unchanged; `last_time_ns` never advances past the earliest pending timer.
pub(crate) struct RadixFutureEvents<H = BinaryHeap<Pending>, M = BTreeMap<EventKey, Event>> {
    /// Current monotone timestamp floor. Every event in `current` has `key.time_ns == last_time_ns`;
    /// every event in `buckets[b]` has `key.time_ns > last_time_ns` with highest differing bit
    /// `b = 63 - (time_ns ^ last_time_ns).leading_zeros()`.
    last_time_ns: u64,
    /// Pending non-timer events at `last_time_ns`, ordered as a min-heap by `EventKey`.
    current: H,
    /// Future non-timer events (`time_ns > last_time_ns`), indexed by highest differing bit `0..64`.
    buckets: [Vec<Event>; 64],
    /// Minimum `time_ns` currently in each bucket (`u64::MAX` when empty).
    bucket_min: [u64; 64],
    /// Bit `b` is set iff `!buckets[b].is_empty()`.
    non_empty: u64,
    /// Pending retransmission timeouts, removed by identity on `remove_superseded_timer`.
    timers: M,
}

impl RadixFutureEvents {
    fn new() -> Self {
        Self {
            last_time_ns: 0,
            current: BinaryHeap::new(),
            buckets: [const { Vec::new() }; 64],
            bucket_min: [u64::MAX; 64],
            non_empty: 0,
            timers: BTreeMap::new(),
        }
    }
}

/// Bucket index in `0..64` for `time_ns > last_time_ns`.
#[inline(always)]
fn bucket_index(time_ns: u64, last_time_ns: u64) -> usize {
    debug_assert!(time_ns > last_time_ns);
    (63 - (time_ns ^ last_time_ns).leading_zeros()) as usize
}

/// Takes the buffer of a bucket out.
#[inline(always)]
fn detach(bucket: &mut Vec<Event>) -> Vec<Event> {
    let mut events = Vec::new();
    std::mem::swap(bucket, &mut events);
    events
}

impl<H: PendingHeap, M: TimerMap> RadixFutureEvents<H, M> {
    #[expect(clippy::ptr_arg)] // Keep the extracted loop and its write on the same Vec.
    #[inline(always)]
    fn scatter_item(
        &mut self,
        current: &mut Vec<Pending>,
        drained: &mut Vec<Event>,
        new_last: u64,
        keep_dst: usize,
        mut write: usize,
        item: Event,
    ) -> usize {
        let time_ns = item.key.time_ns;
        if time_ns == new_last {
            current.push(Pending(item));
        } else {
            let dst = bucket_index(time_ns, new_last);
            if dst == keep_dst {
                drained[write] = item;
                write += 1;
            } else {
                self.buckets[dst].push(item);
            }
            if time_ns < self.bucket_min[dst] {
                self.bucket_min[dst] = time_ns;
            }
            self.non_empty |= 1_u64 << dst;
        }
        write
    }

    /// Scatter a detached bin. Index 64 means no destination reuses the input.
    /// The compacted prefix never overlaps unread entries.
    #[inline(always)]
    fn scatter_bucket(
        &mut self,
        current: &mut Vec<Pending>,
        drained: &mut Vec<Event>,
        new_last: u64,
        keep_dst: usize,
    ) -> usize {
        let mut write = 0_usize;
        let mut read = 0;
        while read < drained.len() {
            let event = drained[read];
            write = self.scatter_item(current, drained, new_last, keep_dst, write, event);
            read += 1;
        }
        write
    }

    #[inline(always)]
    fn push_bucket(&mut self, b: usize, item: Event) {
        self.buckets[b].push(item);
        if item.key.time_ns < self.bucket_min[b] {
            self.bucket_min[b] = item.key.time_ns;
        }
        self.non_empty |= 1_u64 << b;
    }

    /// Adds one pending event whose `time_ns >= last_time_ns`. Only a retransmission timeout's
    /// duplicate is seen here; any other duplicate is reported when popped or drained.
    #[inline]
    fn insert(&mut self, item: Event) -> Result<(), ExecutionError> {
        debug_assert!(
            item.key.time_ns >= self.last_time_ns,
            "Scalar future-event list requires monotone timestamps: {:?} < floor {} ns",
            item.key,
            self.last_time_ns
        );
        if item.key.time_ns < self.last_time_ns {
            return Err(ExecutionError::NonMonotoneEventTime {
                floor_ns: self.last_time_ns,
                key: item.key,
            });
        }
        if item.kind == EventKind::RetransmissionTimeout {
            if self.timers.insert(item.key, item).is_some() {
                return Err(ExecutionError::DuplicateEventKey(item.key));
            }
            return Ok(());
        }
        if item.key.time_ns > self.last_time_ns {
            let b = bucket_index(item.key.time_ns, self.last_time_ns);
            self.push_bucket(b, item);
        } else {
            self.current.push(Pending(item));
        }
        Ok(())
    }
}

/// Library operations of a radix read and of the final drain. No capacity can change a result.
pub(crate) trait RadixStorage {
    fn trailing_zeros(bits: u64) -> u32;
    #[expect(clippy::ptr_arg)] // A slice has no capacity.
    fn capacity(events: &Vec<Event>) -> usize;
    fn bucket_capacity(&self, b: usize) -> usize;
    fn reserve_exact(events: &mut Vec<Event>, additional: usize);
    fn reserve_current(pending: &mut Vec<Pending>, additional: usize);
    fn truncate(events: &mut Vec<Event>, len: usize);
    fn shrink_to_fit(events: &mut Vec<Event>);
}

impl<H: PendingHeap, M: TimerMap> RadixFutureEvents<H, M>
where
    Self: RadixStorage,
{
    /// Lowest occupied bin, only when the current heap is empty. The bit scan is called
    /// only for a nonzero word.
    #[inline(always)]
    fn next_bucket(&self) -> Option<(usize, u64)> {
        if self.current.len() == 0 && self.non_empty != 0 {
            let b = Self::trailing_zeros(self.non_empty) as usize;
            Some((b, self.bucket_min[b]))
        } else {
            None
        }
    }

    /// Pulls the lowest non-empty bucket `b`, advancing `last_time_ns` to `new_last`, moving all
    /// events at `new_last` into `current` (reusing its heap buffer via O(k) heapify) and
    /// scattering the rest into strictly lower buckets `0..b`, which are empty.
    ///
    /// Small buckets (`capacity <= MAX_RETAINED_BUCKET_CAPACITY`) keep their buffers in place.
    /// Large buckets compact their largest destination bucket in place inside the drained buffer
    /// (when that destination has insufficient capacity) and exact-reserve the remaining
    /// destinations so empty high-bit capacity does not accumulate across timestamp crossings.
    #[inline(never)]
    fn pull_next_bucket(&mut self, b: usize, new_last: u64) {
        self.bucket_min[b] = u64::MAX;
        self.non_empty &= !(1_u64 << b);
        self.last_time_ns = new_last;

        let mut current = self.current.take_vec();
        let mut drained = detach(&mut self.buckets[b]);
        if Self::capacity(&drained) <= MAX_RETAINED_BUCKET_CAPACITY {
            self.scatter_bucket(&mut current, &mut drained, new_last, 64);
            drained.clear();
            self.buckets[b] = drained;
        } else {
            let mut counts = [0_usize; 64];
            let mut current_count = 0_usize;
            let mut read = 0;
            while read < drained.len() {
                let time_ns = drained[read].key.time_ns;
                if time_ns == new_last {
                    current_count += 1;
                } else {
                    counts[bucket_index(time_ns, new_last)] += 1;
                }
                read += 1;
            }
            let mut keep_dst = 64;
            let mut keep_count = 0_usize;
            let mut dst = 0;
            while dst < b {
                let count = counts[dst];
                if count > keep_count && count > self.bucket_capacity(dst) {
                    keep_count = count;
                    keep_dst = dst;
                }
                dst += 1;
            }
            // Nothing is reserved where the capacity suffices.
            Self::reserve_current(&mut current, current_count);
            let mut dst = 0;
            while dst < b {
                if dst != keep_dst {
                    Self::reserve_exact(&mut self.buckets[dst], counts[dst]);
                }
                dst += 1;
            }
            let write = self.scatter_bucket(&mut current, &mut drained, new_last, keep_dst);
            if keep_dst < 64 {
                Self::truncate(&mut drained, write);
                // Shrink when more than twice the capacity in use is held.
                let capacity = Self::capacity(&drained);
                if capacity - capacity / 2 > write {
                    Self::shrink_to_fit(&mut drained);
                }
                self.buckets[keep_dst] = drained;
            }
        }
        self.current = H::from_vec(current);
    }

    /// The pending events in ascending key order.
    ///
    /// Reuses the largest bucket's buffer and drops each other bucket as it drains so the drain
    /// avoids holding a full second copy of all pending events. Returns capacity zero when empty.
    fn into_sorted_with(
        mut self,
        sort: impl FnOnce(Vec<Event>) -> Vec<Event>,
    ) -> Result<Vec<Event>, ExecutionError> {
        let mut total = self.current.len() + self.timers.len();
        let mut largest_bucket = 64;
        let mut largest_len = 0_usize;
        let mut mask = self.non_empty;
        while mask != 0 {
            let b = Self::trailing_zeros(mask) as usize;
            mask &= mask - 1;
            let len = self.buckets[b].len();
            total += len;
            if len > largest_len {
                largest_len = len;
                largest_bucket = b;
            }
        }
        if total == 0 {
            return Ok(Vec::new());
        }
        let mut events = if largest_bucket < 64 {
            let mut largest = detach(&mut self.buckets[largest_bucket]);
            Self::reserve_exact(&mut largest, total - largest_len);
            largest
        } else {
            Vec::with_capacity(total)
        };
        let mut current = self.current.into_events();
        events.append(&mut current);
        let mut mask = self.non_empty;
        while mask != 0 {
            let b = Self::trailing_zeros(mask) as usize;
            mask &= mask - 1;
            // The largest bucket is empty by now.
            let mut bucket = detach(&mut self.buckets[b]);
            events.append(&mut bucket);
        }
        self.timers.append_to(&mut events);
        sorted(events, sort)
    }

    #[inline(always)]
    fn pop_hot(&mut self) -> Result<Option<Event>, ExecutionError> {
        if let Some((b, min_t)) = self.next_bucket() {
            // Never advance the floor past an earlier pending timer.
            let earlier = match self.timers.first_key() {
                Some(timer) => timer.time_ns < min_t,
                None => false,
            };
            if !earlier {
                self.pull_next_bucket(b, min_t);
            }
        }
        pop_heads(&mut self.current, &mut self.timers)
    }

    #[inline]
    fn peek_min_time_ns(&self) -> Option<u64> {
        let non_timer = if self.current.len() != 0 {
            Some(self.last_time_ns)
        } else {
            self.next_bucket().map(|(_, time)| time)
        };
        match (non_timer, self.timers.first_key()) {
            (Some(queued), Some(timer)) => Some(if timer.time_ns < queued {
                timer.time_ns
            } else {
                queued
            }),
            (None, Some(timer)) => Some(timer.time_ns),
            (queued, None) => queued,
        }
    }

    /// Removes and returns the minimum pending event. A pending event with the same key, which is
    /// then the minimum, is a duplicate.
    #[inline]
    fn pop(&mut self) -> Result<Option<Event>, ExecutionError> {
        self.pop_hot()
    }
}

impl RadixStorage for RadixFutureEvents {
    #[inline(always)]
    fn trailing_zeros(bits: u64) -> u32 {
        bits.trailing_zeros()
    }
    #[inline]
    fn capacity(events: &Vec<Event>) -> usize {
        events.capacity()
    }
    #[inline]
    fn bucket_capacity(&self, b: usize) -> usize {
        self.buckets[b].capacity()
    }
    #[inline]
    fn reserve_exact(events: &mut Vec<Event>, additional: usize) {
        events.reserve_exact(additional);
    }
    #[inline]
    fn reserve_current(pending: &mut Vec<Pending>, additional: usize) {
        pending.reserve_exact(additional);
    }
    #[inline]
    fn truncate(events: &mut Vec<Event>, len: usize) {
        events.truncate(len);
    }
    #[inline]
    fn shrink_to_fit(events: &mut Vec<Event>) {
        events.shrink_to_fit();
    }
}

impl<H, M: TimerSearch> RadixFutureEvents<H, M> {
    /// Removes the pending event that carries a superseded timer identity.
    fn remove_superseded_timer(&mut self, timer: SupersededTimer) -> Result<Event, ExecutionError> {
        remove_superseded_timer(&mut self.timers, timer)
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
        let mut queue = <FutureEvents>::with_capacity(4);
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
        let mut queue = <FutureEvents>::with_capacity(8);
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
        assert!(matches!(queue, ScalarFutureEvents::Radix(_)));
        assert_eq!(
            queue.into_sorted_vec().expect("no duplicate key"),
            model.into_values().collect::<Vec<_>>()
        );
    }

    /// Timers strictly before non-timer buckets must not advance `last_time_ns` past the timer,
    /// so children emitted by that timer before the bucket's timestamp still insert cleanly.
    #[test]
    fn scalar_future_events_keep_last_time_behind_earlier_timers() {
        for mut queue in [
            ScalarFutureEvents::new(),
            ScalarFutureEvents::with_capacity(RADIX_PROMOTION_THRESHOLD + 1),
        ] {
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
    }

    /// Same-time insertions earlier than remaining `current` events pop in exact `EventKey` order,
    /// and extreme timestamps up to `u64::MAX` work without overflow.
    #[test]
    fn scalar_future_events_handle_same_time_interleaving_and_extreme_times() {
        for mut queue in [
            ScalarFutureEvents::new(),
            ScalarFutureEvents::with_capacity(RADIX_PROMOTION_THRESHOLD + 1),
        ] {
            let p0 = event(50, 1, EventKind::PacketArrival);
            let p2 = event(50, 2, EventKind::TxReady);
            let max_event = event(u64::MAX, 3, EventKind::RemoteArrival);
            queue.insert(p2).unwrap();
            queue.insert(p0).unwrap();
            queue.insert(max_event).unwrap();

            assert_eq!(queue.pop().unwrap(), Some(p0));
            // Insert a phase-1 event at the same `time_ns = 50`, strictly earlier than `p2`.
            let p1 = event(50, 4, EventKind::TxComplete);
            queue.insert(p1).unwrap();
            assert_eq!(queue.pop().unwrap(), Some(p1));
            assert_eq!(queue.pop().unwrap(), Some(p2));
            assert_eq!(queue.peek_min_time_ns(), Some(u64::MAX));
            assert_eq!(queue.pop().unwrap(), Some(max_event));
            let is_radix = matches!(queue, ScalarFutureEvents::Radix(_));
            let drained = queue.into_sorted_vec().unwrap();
            assert!(drained.is_empty());
            if is_radix {
                assert_eq!(drained.capacity(), 0);
            }
        }
    }

    /// Duplicate keys across `current`, `timers`, and pending drain are all reported in radix mode.
    #[test]
    fn scalar_future_events_report_all_duplicate_keys() {
        let radix = || ScalarFutureEvents::with_capacity(RADIX_PROMOTION_THRESHOLD + 1);
        // Duplicate in same bucket -> adjacent in `current`.
        let mut queue = radix();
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

        // Duplicate across `current` and `timers`.
        let mut queue = radix();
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
        let mut queue = radix();
        queue.insert(timer).unwrap();
        assert!(matches!(
            queue.insert(timer),
            Err(ExecutionError::DuplicateEventKey(key)) if key == timer.key
        ));

        // Duplicate still pending at drain.
        let mut queue = radix();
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
        let mut queue = ScalarFutureEvents::with_capacity(RADIX_PROMOTION_THRESHOLD + 1);
        queue.insert(event(100, 1, EventKind::TxReady)).unwrap();
        assert_eq!(queue.pop().unwrap().map(|e| e.key.time_ns), Some(100));
        let _ = queue.insert(event(99, 2, EventKind::TxReady));
    }

    /// Inserting an event before the current timestamp floor returns a clear error in release.
    #[cfg(not(debug_assertions))]
    #[test]
    fn scalar_future_events_release_rejects_non_monotone_insert() {
        let mut queue = ScalarFutureEvents::with_capacity(RADIX_PROMOTION_THRESHOLD + 1);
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

    /// Crossing `RADIX_PROMOTION_THRESHOLD` promotes from `Small` to `Radix` once while preserving
    /// pending timers, superseded-timer removal, and same-time children emitted after a later
    /// sibling triggered promotion.
    #[test]
    fn scalar_future_events_promote_at_threshold_with_timers_and_same_time_children() {
        let mut queue = ScalarFutureEvents::with_capacity(4);
        let mut model = BTreeMap::<EventKey, Event>::new();
        assert!(matches!(queue, ScalarFutureEvents::Small(_)));

        // Fill `Small` right up to the threshold plus two pending timers.
        let early_timer = event(50, 0, EventKind::RetransmissionTimeout);
        let late_timer = event(5_000, 1, EventKind::RetransmissionTimeout);
        for timer in [early_timer, late_timer] {
            queue.insert(timer).unwrap();
            assert!(model.insert(timer.key, timer).is_none());
        }
        for i in 0..RADIX_PROMOTION_THRESHOLD as u64 {
            let ev = event(100 + i * 10, 10 + i, KINDS[(i as usize) % 4]);
            queue.insert(ev).unwrap();
            assert!(model.insert(ev.key, ev).is_none());
        }
        assert!(matches!(queue, ScalarFutureEvents::Small(_)));

        // Pop the earliest timer (50) and one non-timer (100), leaving 511 non-timer events.
        for _ in 0..2 {
            assert_eq!(queue.pop().unwrap(), model.pop_first().map(|(_, ev)| ev));
        }
        assert!(matches!(queue, ScalarFutureEvents::Small(_)));

        // Refill to 512, then insert a far-future child that triggers promotion, followed by a
        // same-time child at the popped timestamp (100) from the same dispatch.
        let filler = event(1_200, 10_000, EventKind::RemoteArrival);
        queue.insert(filler).unwrap();
        assert!(model.insert(filler.key, filler).is_none());
        assert!(matches!(queue, ScalarFutureEvents::Small(_)));

        let trigger = event(9_000, 10_001, EventKind::RemoteArrival);
        queue.insert(trigger).unwrap();
        assert!(model.insert(trigger.key, trigger).is_none());
        assert!(matches!(queue, ScalarFutureEvents::Radix(_)));

        let same_time_child = event(100, 10_002, EventKind::TxReady);
        queue.insert(same_time_child).unwrap();
        assert!(model.insert(same_time_child.key, same_time_child).is_none());

        // Supersede the timer that was inserted before promotion.
        let removed = queue
            .remove_superseded_timer(SupersededTimer {
                target: late_timer.target,
                payload: late_timer.payload,
                deadline_ns: late_timer.key.time_ns,
            })
            .unwrap();
        assert_eq!(removed, late_timer);
        model.remove(&late_timer.key);

        // Drain half by pop and verify the rest via `into_sorted_vec`.
        for _ in 0..256 {
            assert_eq!(
                queue.peek_min_time_ns(),
                model.first_key_value().map(|(key, _)| key.time_ns)
            );
            assert_eq!(queue.pop().unwrap(), model.pop_first().map(|(_, ev)| ev));
        }
        assert_eq!(
            queue.into_sorted_vec().unwrap(),
            model.into_values().collect::<Vec<_>>()
        );
    }

    #[test]
    fn scatter_updates_the_reused_prefix_and_all_three_destinations() {
        let input: Vec<_> = [8, 15, 9, 8, 12, 14]
            .into_iter()
            .enumerate()
            .map(|(i, time)| event(time, i as u64, EventKind::TxReady))
            .collect();
        for keep in [2, 64] {
            let mut radix = RadixFutureEvents::new();
            let mut current = Vec::<Pending>::new();
            let mut drained = input.clone();
            let written = radix.scatter_bucket(&mut current, &mut drained, 8, keep);
            assert_eq!(
                current.iter().map(|pending| pending.0).collect::<Vec<_>>(),
                [input[0], input[3]]
            );
            assert_eq!(radix.buckets[0], [input[2]]);
            assert_eq!(radix.bucket_min[0], 9);
            assert_eq!(radix.bucket_min[2], 12);
            assert_eq!(radix.non_empty, 0b101);
            let later = [input[1], input[4], input[5]];
            if keep == 2 {
                assert_eq!(drained[..written], later);
                assert!(radix.buckets[2].is_empty());
            } else {
                assert_eq!(written, 0);
                assert_eq!(radix.buckets[2], later);
            }
        }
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
        let ScalarFutureEvents::Radix(radix) = &queue else {
            panic!("queue above threshold must promote to Radix");
        };
        assert!(radix.buckets[16].capacity() > MAX_RETAINED_BUCKET_CAPACITY);
        for _ in 0..256 {
            assert_eq!(queue.pop().unwrap(), model.pop_first().map(|(_, ev)| ev));
        }
        let ScalarFutureEvents::Radix(radix) = &queue else {
            panic!("promoted queue stays Radix");
        };
        assert_eq!(radix.buckets[16].capacity(), 0);
        assert_eq!(
            queue.into_sorted_vec().unwrap(),
            model.into_values().collect::<Vec<_>>()
        );
    }
}
