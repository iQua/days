//! The host packet store: the packets resident at one executor queue owner (the Scalar run, or one
//! CPU LP), by payload identity.
//!
//! A store of at most `SMALL_LIMIT` packets is an unsorted `Vec` searched linearly: one
//! allocation, like the single `BTreeMap` leaf it replaces, and no index for a switch port's few
//! packets. Above that the packets live in a slab (a `Vec` of slots with a free list, so it never
//! holds more slots than the store's high-water packet count) behind an open-addressing index of
//! 16-B `(PayloadId, slot)` buckets with linear probing. An index growth step moves 16 B per
//! packet, not the packet. Deletion shifts the rest of the probe run back (no tombstones), so
//! churn never forces a growth step. A store that empties drops its slab and index and is an
//! empty `Vec` again, so a queue owner that has drained (a switch port after a burst) holds
//! nothing: on a CPU run the LPs' stores peak at different times, and kept slabs would add up.
//! The index hashes with a fixed multiply-shift (`bucket_of`), so even the layout is a pure
//! function of the operations.
//!
//! **Load.** The index doubles before it exceeds half capacity. Scalar sources keep sliding
//! windows of consecutive sequence numbers resident. Multiply-shift hashing maps those windows
//! to shifted copies of one lattice, so linear probing can produce long runs even as the packet
//! count falls. At a 7/8 load limit one such workload averaged 8.1 probes per lookup. A 1/2
//! limit kept the average near one probe. The trade-off is earlier growth allocations and
//! 32 to 64 bytes of index space per resident packet instead of 18 to 37. Growth stops at 2^31
//! buckets, so a store holds at most 2^30 packets; the insertion of one more panics.
//!
//! **Exactness.** The store answers point lookups only and has no iteration API; the one way out
//! is `into_sorted`, which consumes it and returns the packets in ascending payload order, the
//! order of the `BTreeMap` it replaces. No output can depend on the layout.
//!
//! **Size.** 24 B, the size of the `BTreeMap` it replaces, so `TransitionState` keeps its size.
//!
//! **Proof.** The Time extraction (`proofs/Proof/Time/roots`) includes this file; it uses index
//! loops and `Vec` operations Aeneas models (`push`, indexing, `resize` to shrink).
//! `proofs/Proof/PacketStore` proves that every operation sequence from `new` answers as the
//! association list `Assoc` alone would: the slab is a faster representation of that list.

use crate::event::PayloadId;

/// A packet the store holds, keyed by its own payload identity.
pub(crate) trait Resident {
    fn payload(&self) -> PayloadId;
}

/// Above this many packets a small store becomes an indexed slab, and stays one.
const SMALL_LIMIT: usize = 16;
/// The index's first size in buckets (a power of two).
const FIRST_BUCKETS: usize = 64;
/// `bucket_of`'s shift for `FIRST_BUCKETS` buckets: 64 minus their log2. Each growth step doubles
/// the buckets and lowers the shift by one.
const FIRST_SHIFT: u32 = 58;
/// The largest index that still doubles (2^30 buckets), so an index has at most 2^31 buckets and
/// a slab at most 2^30 packets.
const LARGEST_GROWN: usize = 0x4000_0000;
/// A bucket's slot when the bucket holds no packet; never a slot number.
const EMPTY: u32 = u32::MAX;
/// The end of the slab's free list.
const NO_SLOT: u32 = u32::MAX;
/// 2^64 divided by the golden ratio: Fibonacci hashing's multiplier.
const FIBONACCI: u64 = 0x9e37_79b9_7f4a_7c15;

/// The packets resident at one executor queue owner, by payload identity.
pub(crate) struct PacketStore<V>(Repr<V>);

enum Repr<V> {
    Small(Assoc<V>),
    Large(Box<Slab<V>>),
}

/// An association list: the packets in a `Vec`, at most one per payload, found by a linear
/// search. A small store is one.
struct Assoc<V>(Vec<V>);

#[derive(Clone, Copy)]
struct Bucket {
    payload: u64,
    slot: u32,
}

const EMPTY_BUCKET: Bucket = Bucket {
    payload: 0,
    slot: EMPTY,
};

enum Slot<V> {
    Full(V),
    /// A free slot, with the next free slot (or `NO_SLOT`).
    Vacant(u32),
}

struct Slab<V> {
    /// The index: a power-of-two count of buckets, at most half full.
    buckets: Vec<Bucket>,
    /// 64 minus log2 of the bucket count: `bucket_of`'s shift.
    shift: u32,
    len: usize,
    slots: Vec<Slot<V>>,
    /// The first free slot (or `NO_SLOT`).
    free: u32,
}

/// The home bucket of a payload identity: a fixed multiply-shift hash, the top bits of the
/// product, so payload identities that differ only in their low bits (consecutive sequence
/// numbers of one source, `PayloadId::from_node_sequence`) still spread.
#[inline]
fn bucket_of(payload: u64, shift: u32) -> usize {
    (payload.wrapping_mul(FIBONACCI) >> shift) as usize
}

impl<V: Resident + Copy> Assoc<V> {
    /// The position of `payload`'s packet, searching in list order.
    #[inline]
    fn position(&self, payload: u64) -> Option<usize> {
        let mut index = 0;
        while index < self.0.len() {
            if self.0[index].payload().0 == payload {
                return Some(index);
            }
            index += 1;
        }
        None
    }

    #[inline]
    fn get(&self, payload: u64) -> Option<&V> {
        match self.position(payload) {
            Some(index) => Some(&self.0[index]),
            None => None,
        }
    }

    #[inline(always)]
    fn get_mut(&mut self, payload: u64) -> Option<&mut V> {
        match self.position(payload) {
            Some(index) => Some(&mut self.0[index]),
            None => None,
        }
    }

    /// Stores `packet` under its own payload, returning the packet it replaces.
    #[inline]
    fn insert(&mut self, packet: V) -> Option<V> {
        match self.position(packet.payload().0) {
            Some(index) => Some(std::mem::replace(&mut self.0[index], packet)),
            None => {
                self.0.push(packet);
                None
            }
        }
    }

    /// Removes `payload`'s packet. The last packet takes its place, and `resize` to a shorter
    /// length drops the last entry.
    #[inline]
    fn remove(&mut self, payload: u64) -> Option<V> {
        match self.position(payload) {
            Some(index) => {
                let last = self.0.len() - 1;
                let removed = self.0[index];
                self.0[index] = self.0[last];
                self.0.resize(last, removed);
                Some(removed)
            }
            None => None,
        }
    }
}

impl<V: Copy> Slab<V> {
    /// The stored packets in slot order.
    fn packets(&self) -> Vec<V> {
        let mut packets = Vec::with_capacity(self.len);
        let mut slot = 0;
        while slot < self.slots.len() {
            if let Slot::Full(packet) = self.slots[slot] {
                packets.push(packet);
            }
            slot += 1;
        }
        packets
    }
}

impl<V> Slab<V> {
    /// An empty slab behind `FIRST_BUCKETS` empty buckets.
    fn new() -> Self {
        Self {
            buckets: vec![EMPTY_BUCKET; FIRST_BUCKETS],
            shift: FIRST_SHIFT,
            len: 0,
            slots: Vec::new(),
            free: NO_SLOT,
        }
    }

    #[inline]
    fn mask(&self) -> usize {
        self.buckets.len() - 1
    }

    /// The bucket holding `payload`, if any.
    #[inline]
    fn find(&self, payload: u64) -> Option<usize> {
        let mask = self.mask();
        let mut index = bucket_of(payload, self.shift);
        loop {
            let bucket = self.buckets[index];
            if bucket.slot == EMPTY {
                return None;
            }
            if bucket.payload == payload {
                return Some(index);
            }
            index = (index + 1) & mask;
        }
    }

    /// Places a payload known to be absent in the first empty bucket of its probe run.
    #[inline]
    fn place(&mut self, payload: u64, slot: u32) {
        let mask = self.mask();
        let mut index = bucket_of(payload, self.shift);
        while self.buckets[index].slot != EMPTY {
            index = (index + 1) & mask;
        }
        self.buckets[index] = Bucket { payload, slot };
    }

    /// Doubles the index and re-places every bucket in index order; the slab does not move.
    fn grow(&mut self) {
        assert!(
            self.buckets.len() <= LARGEST_GROWN,
            "a packet store holds at most 2^30 packets"
        );
        let buckets = self.buckets.len() * 2;
        let old = std::mem::replace(&mut self.buckets, vec![EMPTY_BUCKET; buckets]);
        self.shift -= 1;
        let mut index = 0;
        while index < old.len() {
            let bucket = old[index];
            if bucket.slot != EMPTY {
                self.place(bucket.payload, bucket.slot);
            }
            index += 1;
        }
    }

    #[inline]
    fn get(&self, payload: u64) -> Option<&V> {
        match self.find(payload) {
            Some(index) => match &self.slots[self.buckets[index].slot as usize] {
                Slot::Full(value) => Some(value),
                Slot::Vacant(_) => unreachable!("an indexed slot holds a packet"),
            },
            None => None,
        }
    }

    #[inline]
    fn get_mut(&mut self, payload: u64) -> Option<&mut V> {
        match self.find(payload) {
            Some(index) => match &mut self.slots[self.buckets[index].slot as usize] {
                Slot::Full(value) => Some(value),
                Slot::Vacant(_) => unreachable!("an indexed slot holds a packet"),
            },
            None => None,
        }
    }

    #[inline]
    fn insert(&mut self, payload: u64, value: V) -> Option<V> {
        if let Some(index) = self.find(payload) {
            let slot = self.buckets[index].slot as usize;
            return match std::mem::replace(&mut self.slots[slot], Slot::Full(value)) {
                Slot::Full(old) => Some(old),
                Slot::Vacant(_) => unreachable!("an indexed slot holds a packet"),
            };
        }
        if (self.len + 1) * 2 > self.buckets.len() {
            self.grow();
        }
        let slot = if self.free == NO_SLOT {
            // At most 2^30 packets (`grow`), so the slot number fits.
            let slot = self.slots.len();
            self.slots.push(Slot::Full(value));
            slot as u32
        } else {
            let slot = self.free;
            self.free = match std::mem::replace(&mut self.slots[slot as usize], Slot::Full(value)) {
                Slot::Vacant(next) => next,
                Slot::Full(_) => unreachable!("the free list holds vacant slots"),
            };
            slot
        };
        self.place(payload, slot);
        self.len += 1;
        None
    }

    #[inline]
    fn remove(&mut self, payload: u64) -> Option<V> {
        match self.find(payload) {
            Some(mut hole) => {
                let slot = self.buckets[hole].slot;
                let value = match std::mem::replace(
                    &mut self.slots[slot as usize],
                    Slot::Vacant(self.free),
                ) {
                    Slot::Full(value) => value,
                    Slot::Vacant(_) => unreachable!("an indexed slot holds a packet"),
                };
                self.free = slot;
                self.len -= 1;
                // Backward-shift deletion: move later members of the probe run into the hole, unless a
                // member's home bucket lies cyclically in (hole, next], where it must stay.
                let mask = self.mask();
                let mut next = (hole + 1) & mask;
                while self.buckets[next].slot != EMPTY {
                    let home = bucket_of(self.buckets[next].payload, self.shift);
                    // Distances from the hole, cyclically: the home stays in (hole, next] when
                    // its distance is positive and at most the next bucket's.
                    let to_home = home.wrapping_sub(hole) & mask;
                    let to_next = next.wrapping_sub(hole) & mask;
                    if to_home == 0 || to_home > to_next {
                        self.buckets[hole] = self.buckets[next];
                        hole = next;
                    }
                    next = (next + 1) & mask;
                }
                self.buckets[hole] = EMPTY_BUCKET;
                Some(value)
            }
            None => None,
        }
    }
}

impl<V> Default for PacketStore<V> {
    fn default() -> Self {
        Self(Repr::Small(Assoc(Vec::new())))
    }
}

impl<V: Resident + Copy> PacketStore<V> {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    #[inline(always)]
    pub(crate) fn get(&self, payload: &PayloadId) -> Option<&V> {
        match &self.0 {
            Repr::Small(list) => list.get(payload.0),
            Repr::Large(slab) => slab.get(payload.0),
        }
    }

    /// Whether the packets live in a slab behind an index.
    #[cfg(test)]
    pub(crate) fn is_indexed(&self) -> bool {
        matches!(self.0, Repr::Large(_))
    }

    #[inline(always)]
    pub(crate) fn get_mut(&mut self, payload: &PayloadId) -> Option<&mut V> {
        match &mut self.0 {
            Repr::Small(list) => list.get_mut(payload.0),
            Repr::Large(slab) => slab.get_mut(payload.0),
        }
    }

    #[inline]
    pub(crate) fn contains_key(&self, payload: &PayloadId) -> bool {
        self.get(payload).is_some()
    }

    /// Stores `packet` under its own payload identity, returning the packet it replaces. The
    /// packet that would make a small store exceed `SMALL_LIMIT` moves the store into a slab, in
    /// list order.
    #[inline]
    pub(crate) fn insert(&mut self, packet: V) -> Option<V> {
        let payload = packet.payload();
        match &mut self.0 {
            Repr::Small(list) => {
                if list.0.len() < SMALL_LIMIT {
                    return list.insert(packet);
                }
                if let Some(old) = list.get_mut(payload.0) {
                    return Some(std::mem::replace(old, packet));
                }
                let mut slab = Box::new(Slab::new());
                let mut index = 0;
                while index < list.0.len() {
                    let old = list.0[index];
                    slab.insert(old.payload().0, old);
                    index += 1;
                }
                slab.insert(payload.0, packet);
                self.0 = Repr::Large(slab);
                None
            }
            Repr::Large(slab) => slab.insert(payload.0, packet),
        }
    }

    #[inline]
    pub(crate) fn remove(&mut self, payload: &PayloadId) -> Option<V> {
        match &mut self.0 {
            Repr::Small(list) => list.remove(payload.0),
            Repr::Large(slab) => {
                let removed = slab.remove(payload.0);
                if slab.len == 0 {
                    // Release the slab and its index: a queue owner that drained keeps nothing.
                    self.0 = Repr::Small(Assoc(Vec::new()));
                }
                removed
            }
        }
    }

    /// Every resident packet in ascending payload order: the one way out of the store.
    pub(crate) fn into_sorted(self) -> Vec<V> {
        self.into_sorted_with(sort_by_payload)
    }

    pub(crate) fn into_sorted_with(self, sort: impl FnOnce(Vec<V>) -> Vec<V>) -> Vec<V> {
        sort(match self.0 {
            Repr::Small(list) => list.0,
            Repr::Large(slab) => slab.packets(),
        })
    }
}

/// No two stored packets have equal payloads.
pub(crate) fn sort_by_payload<V: Resident>(mut packets: Vec<V>) -> Vec<V> {
    packets.sort_unstable_by_key(|packet| packet.payload());
    packets
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    struct Packet {
        payload: PayloadId,
        value: u64,
    }

    impl Resident for Packet {
        fn payload(&self) -> PayloadId {
            self.payload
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

    #[test]
    fn packet_lookups_stay_inline() {
        let source = include_str!("packet_store.rs");
        let small = source.split("impl<V: Copy> Slab<V>").next().unwrap();
        assert!(small.contains("#[inline(always)]\n    fn get_mut("));
        for name in ["get", "get_mut"] {
            assert!(
                source.contains(&format!("#[inline(always)]\n    pub(crate) fn {name}(")),
                "{name} must stay #[inline(always)]"
            );
        }
    }

    /// The store answers every lookup, insert and remove as the `BTreeMap` it replaces, under a
    /// churn that crosses the small limit and several index growths and wraps probe runs, with
    /// payload identities spaced as `PayloadId::from_node_sequence` spaces them.
    #[test]
    fn the_store_matches_the_ordered_map_under_churn() {
        let mut store = PacketStore::new();
        let mut model = BTreeMap::new();
        let mut stream = Stream(0x2545_f491_4f6c_dd1d);
        let mut largest = 0;
        for step in 0..200_000_u64 {
            let draw = stream.next();
            // Grow towards about 3,000 resident packets, then churn around that size.
            let payload = PayloadId(draw % 4_096 * 1_280 + draw % 7);
            let packet = Packet {
                payload,
                value: step,
            };
            match (draw >> 32) % 5 {
                0 | 1 => assert_eq!(
                    store.insert(packet),
                    model.insert(payload, packet),
                    "step {step}"
                ),
                2 => assert_eq!(
                    store.remove(&payload),
                    model.remove(&payload),
                    "step {step}"
                ),
                3 => {
                    assert_eq!(store.get(&payload), model.get(&payload), "step {step}");
                    assert_eq!(store.contains_key(&payload), model.contains_key(&payload));
                }
                _ => {
                    if let Some(packet) = store.get_mut(&payload) {
                        packet.value += 1;
                    }
                    if let Some(packet) = model.get_mut(&payload) {
                        packet.value += 1;
                    }
                }
            }
            largest = largest.max(model.len());
        }
        assert!(largest > 1_000, "the churn reached {largest} packets");
        assert_eq!(store.into_sorted(), model.into_values().collect::<Vec<_>>());
    }

    /// A store that never exceeds the small limit stays one `Vec`, and drains sorted.
    #[test]
    fn a_small_store_drains_sorted() {
        let mut store = PacketStore::new();
        for payload in [9_u64, 3, 12, 1, 7] {
            assert!(
                store
                    .insert(Packet {
                        payload: PayloadId(payload),
                        value: payload,
                    })
                    .is_none()
            );
        }
        assert!(store.remove(&PayloadId(12)).is_some());
        assert!(store.remove(&PayloadId(12)).is_none());
        assert!(matches!(store.0, Repr::Small(_)));
        assert!(!store.is_indexed());
        let drained = store.into_sorted();
        assert_eq!(
            drained
                .iter()
                .map(|packet| packet.payload.0)
                .collect::<Vec<_>>(),
            [1, 3, 7, 9]
        );
    }

    /// Removing all but one packet of a large store, in insertion order, empties every other
    /// bucket: the backward shift leaves no tombstone and loses no packet on the way. The slab
    /// keeps its slots on its free list while it holds a packet, and reuses them.
    #[test]
    fn removal_leaves_no_tombstone() {
        let mut store = PacketStore::new();
        let payloads = (0..2_000_u64)
            .map(|seq| seq * 1_280 + 5)
            .collect::<Vec<_>>();
        for &payload in &payloads {
            store.insert(Packet {
                payload: PayloadId(payload),
                value: payload,
            });
        }
        let (last, rest) = payloads.split_last().expect("2,000 payloads");
        for &payload in rest {
            assert_eq!(
                store.remove(&PayloadId(payload)).map(|packet| packet.value),
                Some(payload)
            );
        }
        let Repr::Large(slab) = &store.0 else {
            panic!("2,000 packets made the store an indexed slab");
        };
        assert_eq!(slab.len, 1);
        assert_eq!(
            slab.buckets
                .iter()
                .filter(|bucket| bucket.slot != EMPTY)
                .count(),
            1
        );
        let slots = slab.slots.len();
        store.insert(Packet {
            payload: PayloadId(1),
            value: 1,
        });
        let Repr::Large(slab) = &store.0 else {
            unreachable!("a store that never emptied stays a slab")
        };
        assert_eq!(slab.slots.len(), slots);
        assert_eq!(
            store.get(&PayloadId(*last)).map(|packet| packet.value),
            Some(*last)
        );
        assert_eq!(store.into_sorted().len(), 2);
    }

    /// A large store that empties drops its slab and index: a queue owner that has drained (a
    /// switch port after a burst) holds nothing until it fills again.
    #[test]
    fn a_store_that_empties_drops_its_slab() {
        let mut store = PacketStore::new();
        for payload in 0..100_u64 {
            store.insert(Packet {
                payload: PayloadId(payload),
                value: payload,
            });
            assert_eq!(store.is_indexed(), payload >= SMALL_LIMIT as u64);
        }
        for payload in 0..100_u64 {
            assert!(store.remove(&PayloadId(payload)).is_some());
        }
        assert!(!store.is_indexed());
        assert!(
            matches!(&store.0, Repr::Small(list) if list.0.capacity() == 0),
            "an empty store holds no slab and no buffer"
        );
        store.insert(Packet {
            payload: PayloadId(7),
            value: 7,
        });
        assert_eq!(store.into_sorted().len(), 1);
    }

    /// The store is the size of the `BTreeMap` it replaces, so `TransitionState` keeps its size.
    #[test]
    fn the_store_is_the_size_of_an_ordered_map() {
        assert_eq!(
            std::mem::size_of::<PacketStore<Packet>>(),
            std::mem::size_of::<BTreeMap<PayloadId, Packet>>()
        );
        assert_eq!(std::mem::size_of::<PacketStore<Packet>>(), 24);
        assert_eq!(std::mem::size_of::<Bucket>(), 16);
    }

    /// The probes a lookup of `payload` takes in `store`'s index, counted as `Slab::find` walks
    /// it: the home bucket, then each bucket after it until the payload or an empty bucket.
    fn probes_to_find(store: &PacketStore<Packet>, payload: PayloadId) -> u64 {
        let Repr::Large(slab) = &store.0 else {
            return 0;
        };
        let mask = slab.mask();
        let mut index = bucket_of(payload.0, slab.shift);
        let mut probes = 1;
        while slab.buckets[index].slot != EMPTY && slab.buckets[index].payload != payload.0 {
            index = (index + 1) & mask;
            probes += 1;
        }
        probes
    }

    /// Sliding windows of source packets should keep lookups short. Sixteen sources in a
    /// 1,280-node image (nodes 0, 8, ..., 120) each keep 219 consecutive sequences resident,
    /// for 3,504 packets in total. Each round every source retires its oldest packet, inserts
    /// the next and looks up four resident packets. Prioritizing control packets at host egress
    /// can leave fewer packets resident and delay index growth. A 7/8 load limit would fit
    /// these packets into 4,096 buckets, where linear probing averaged 12.1 probes per lookup
    /// (9.7 with splitmix64). Growing at half capacity gives 8,192 buckets. The store must
    /// drain in payload order regardless of layout.
    #[test]
    fn sliding_source_windows_keep_lookups_short() {
        const NODES: u64 = 1_280;
        const WINDOW: u64 = 219;
        let sources = (0..16_u64).map(|index| index * 8).collect::<Vec<_>>();
        let payload = |node: u64, sequence: u64| PayloadId(sequence * NODES + node);
        let mut store = PacketStore::new();
        for &node in &sources {
            for sequence in 0..WINDOW {
                let packet = Packet {
                    payload: payload(node, sequence),
                    value: sequence,
                };
                assert!(store.insert(packet).is_none());
            }
        }
        let (mut lookups, mut probes) = (0_u64, 0_u64);
        for round in 0..300_u64 {
            for &node in &sources {
                let oldest = payload(node, round);
                probes += probes_to_find(&store, oldest);
                assert!(store.remove(&oldest).is_some());
                let next = payload(node, round + WINDOW);
                probes += probes_to_find(&store, next);
                assert!(
                    store
                        .insert(Packet {
                            payload: next,
                            value: round
                        })
                        .is_none()
                );
                for back in [0, 37, 74, 111] {
                    let resident = payload(node, round + WINDOW - back);
                    probes += probes_to_find(&store, resident);
                    assert!(store.get(&resident).is_some());
                }
                lookups += 6;
            }
        }
        let per_lookup = probes as f64 / lookups as f64;
        assert!(
            probes <= 2 * lookups,
            "{probes} probes for {lookups} lookups ({per_lookup:.2} per lookup)"
        );
        let mut expected = sources
            .iter()
            .flat_map(|&node| (300..300 + WINDOW).map(move |sequence| payload(node, sequence)))
            .collect::<Vec<_>>();
        expected.sort_unstable();
        let drained = store
            .into_sorted()
            .into_iter()
            .map(|packet| packet.payload)
            .collect::<Vec<_>>();
        assert_eq!(drained, expected, "the drain is in payload order");
    }
}
