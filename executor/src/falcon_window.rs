//! The packets in the window of a Falcon sender (R45).
//!
//! `proofs/Proof/Falcon/Spec.lean` keeps a list of the packets from the base to the last one that
//! has left, and walks it. Here nothing walks the window. Two bit rings say where each packet is:
//! `open` for those that are not acknowledged, `waiting` for those that wait to leave again. The
//! others that are open are in flight, and `departures` has the time at which each of them left.
//!
//! `departures` is a tree in an array: the times are its leaves, each inner node is the lesser of
//! its two children, and the root is node 1. So the earliest departure is one read, and the first
//! packet that left at a time or before is found in as many steps as the tree has levels. A packet
//! that leaves changes no node above the first one that is not empty, and packets that are
//! acknowledged in a row are taken out from the last to the first, so both cost about two nodes
//! for each packet.

use crate::roce_selective::{
    ctz64, ring_clear, ring_extract_sack, ring_find_first_set, ring_set, ring_test,
};

/// The leaf of a packet that is not in flight. No time is that late.
pub const NOT_IN_FLIGHT: u64 = u64::MAX;

/// How often one packet was found lost.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct FalconRepeats {
    /// "Timeout-based Retransmit Counter".
    pub timeouts: u32,
    /// "Early Retransmission Counter". Probes count here.
    pub early: u32,
}

/// The packets `base..next`. A packet has its place in each table by its sequence number, modulo
/// the size of the table, which is a power of two.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FalconWindow {
    /// The oldest packet that is not acknowledged.
    pub base: u64,
    /// The next new packet.
    pub next: u64,
    /// Packets that have left and are not acknowledged (DORC).
    pub unacknowledged: u64,
    /// Those of them that wait to leave again.
    pub lost: u64,
    /// Repeated packets in flight (DORRC).
    pub repeated: u64,
    pub open: Box<[u64]>,
    pub waiting: Box<[u64]>,
    pub departures: Box<[u64]>,
    pub repeats: Box<[FalconRepeats]>,
}

/// The least power of two that is at least `packets`, for at most `2^20` packets.
pub fn places_for(packets: u64) -> usize {
    let mut places = 1_usize;
    while (places as u64) < packets && places < 1 << 20 {
        places *= 2;
    }
    places
}

/// An empty window with room for `packets` packets.
pub fn new_window(packets: u64) -> FalconWindow {
    let places = places_for(packets);
    let words = (places - 1) / 64 + 1;
    let never = FalconRepeats {
        timeouts: 0,
        early: 0,
    };
    FalconWindow {
        base: 0,
        next: 0,
        unacknowledged: 0,
        lost: 0,
        repeated: 0,
        open: vec![0_u64; words].into_boxed_slice(),
        waiting: vec![0_u64; words].into_boxed_slice(),
        departures: vec![NOT_IN_FLIGHT; 2 * places].into_boxed_slice(),
        repeats: vec![never; places].into_boxed_slice(),
    }
}

/* =========================================================================
 * The tree of departures
 * ========================================================================= */

/// The lesser of two times.
#[inline(always)]
fn least(first: u64, second: u64) -> u64 {
    if first <= second { first } else { second }
}

/// Writes the leaf at `place` and the nodes above it, as far as they change.
pub fn tree_set(tree: &mut [u64], place: usize, value: u64) {
    let mut node = tree.len() / 2 + place;
    tree[node] = value;
    while node > 1 {
        node /= 2;
        let children = least(tree[2 * node], tree[2 * node + 1]);
        if tree[node] == children {
            return;
        }
        tree[node] = children;
    }
}

/// The first leaf at `place` or after it whose time is at most `bound`. Without one, the number of
/// leaves.
pub fn tree_first(tree: &[u64], place: usize, bound: u64) -> usize {
    let leaves = tree.len() / 2;
    let mut node = leaves + place;
    while tree[node] > bound {
        // Nothing below this node: go on with the leaves after it.
        node = highest_with_start(node + 1);
        if node == 1 {
            return leaves;
        }
    }
    while node < leaves {
        node *= 2;
        if tree[node] > bound {
            node += 1;
        }
    }
    node - leaves
}

/// The highest node whose leaves begin where those of `node` begin.
fn highest_with_start(node: usize) -> usize {
    let mut node = node;
    while node > 1 && node & 1 == 0 {
        node /= 2;
    }
    node
}

/// The least of the leaves `from..to`.
pub fn tree_least(tree: &[u64], from: usize, to: usize) -> u64 {
    let leaves = tree.len() / 2;
    let mut left = leaves + from;
    let mut right = leaves + to;
    let mut earliest = NOT_IN_FLIGHT;
    while left < right {
        if left & 1 == 1 {
            earliest = least(earliest, tree[left]);
            left += 1;
        }
        if right & 1 == 1 {
            right -= 1;
            earliest = least(earliest, tree[right]);
        }
        left /= 2;
        right /= 2;
    }
    earliest
}

/* =========================================================================
 * The packets
 * ========================================================================= */

/// The place of a packet in `repeats` and among the leaves.
#[inline(always)]
pub fn place_of(window: &FalconWindow, psn: u64) -> usize {
    (psn & (window.repeats.len() as u64 - 1)) as usize
}

/// The next new packet leaves.
pub fn send_first(window: &mut FalconWindow, now_ns: u64) {
    let psn = window.next;
    let place = place_of(window, psn);
    window.repeats[place] = FalconRepeats {
        timeouts: 0,
        early: 0,
    };
    tree_set(&mut window.departures, place, now_ns);
    ring_set(&mut window.open, psn);
    window.unacknowledged += 1;
    window.next += 1;
}

/// A packet that waits leaves again.
pub fn send_again(window: &mut FalconWindow, psn: u64, now_ns: u64) {
    let place = place_of(window, psn);
    tree_set(&mut window.departures, place, now_ns);
    ring_clear(&mut window.waiting, psn);
    window.lost -= 1;
    window.repeated += 1;
}

/// A packet in flight is found lost: from now on it waits. Returns how often it was found lost.
pub fn lose_packet(window: &mut FalconWindow, psn: u64, timeout: bool) -> u64 {
    let place = place_of(window, psn);
    let before = window.repeats[place];
    let after = if timeout {
        FalconRepeats {
            timeouts: before.timeouts + 1,
            early: before.early,
        }
    } else {
        FalconRepeats {
            timeouts: before.timeouts,
            early: before.early + 1,
        }
    };
    window.repeats[place] = after;
    tree_set(&mut window.departures, place, NOT_IN_FLIGHT);
    ring_set(&mut window.waiting, psn);
    window.lost += 1;
    let count = after.timeouts as u64 + after.early as u64;
    if count > 1 {
        window.repeated -= 1;
    }
    count
}

/// A packet is acknowledged. Returns 1, or 0 if it was acknowledged before.
fn acknowledge(window: &mut FalconWindow, psn: u64) -> u64 {
    if !ring_clear(&mut window.open, psn) {
        return 0;
    }
    window.unacknowledged -= 1;
    if window.lost > 0 && ring_clear(&mut window.waiting, psn) {
        window.lost -= 1;
        return 1;
    }
    let place = place_of(window, psn);
    if window.repeated > 0 {
        let repeats = window.repeats[place];
        if repeats.timeouts > 0 || repeats.early > 0 {
            window.repeated -= 1;
        }
    }
    tree_set(&mut window.departures, place, NOT_IN_FLIGHT);
    1
}

/// All packets below `base` are acknowledged. Returns how many of them are new.
pub fn acknowledge_below(window: &mut FalconWindow, base: u64) -> u64 {
    let mut psn = base;
    let mut count = 0;
    while psn > window.base {
        psn -= 1;
        count += acknowledge(window, psn);
    }
    window.base = base;
    count
}

/// The packet `start + n` is acknowledged for each bit `n` of `bits`. Returns how many of them are
/// new.
pub fn acknowledge_bits(window: &mut FalconWindow, start: u64, bits: u64) -> u64 {
    // Without the packets that an earlier bitmap has reported.
    let mut new = bits & ring_extract_sack(&window.open, start, window.next);
    let mut count = 0;
    while new != 0 {
        count += acknowledge(window, start + ctz64(new) as u64);
        new &= new - 1;
    }
    count
}

/// The lowest packet that waits to leave again.
pub fn lowest_waiting(window: &FalconWindow) -> Option<u64> {
    if window.lost == 0 {
        None
    } else {
        ring_find_first_set(&window.waiting, window.base, window.next)
    }
}

/// When the packet in flight that left first has left.
#[inline(always)]
pub fn earliest_departure(window: &FalconWindow) -> u64 {
    window.departures[1]
}

/// The same among the packets below `limit`, which is above the base.
pub fn earliest_departure_below(window: &FalconWindow, limit: u64) -> u64 {
    if limit >= window.next {
        return earliest_departure(window);
    }
    let from = place_of(window, window.base);
    let to = place_of(window, limit);
    if from < to {
        return tree_least(&window.departures, from, to);
    }
    // The packets go on at the start of the table.
    least(
        tree_least(&window.departures, from, window.repeats.len()),
        tree_least(&window.departures, 0, to),
    )
}

/// The first packet in flight among `from..limit` that left at `bound_ns` or before.
pub fn next_departed(window: &FalconWindow, from: u64, limit: u64, bound_ns: u64) -> Option<u64> {
    if from >= limit || from >= window.next {
        return None;
    }
    let places = window.repeats.len();
    let place = place_of(window, from);
    let found = tree_first(&window.departures, place, bound_ns);
    let psn = if found < places {
        from + (found - place) as u64
    } else {
        // The packets go on at the start of the table.
        from + (places - place) as u64 + tree_first(&window.departures, 0, bound_ns) as u64
    };
    if psn < limit && psn < window.next {
        Some(psn)
    } else {
        None
    }
}

/// Where a packet of the window is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FalconPlace {
    /// It left at this time.
    InFlight(u64),
    Waiting,
    Acknowledged,
}

/// For a reader of the state. The steps do not call it.
pub fn place(window: &FalconWindow, psn: u64) -> FalconPlace {
    if !ring_test(&window.open, psn) {
        FalconPlace::Acknowledged
    } else if ring_test(&window.waiting, psn) {
        FalconPlace::Waiting
    } else {
        FalconPlace::InFlight(window.departures[window.repeats.len() + place_of(window, psn)])
    }
}
