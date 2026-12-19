//! A queue pair's parse-time slot becomes the dense rank of its full configuration.

use super::{CollectiveKey, ExplicitFlowKey, FlowSetKey, RoceTrafficKey, TrafficKind};

/// Appending a new key keeps earlier declarations' slots valid.
pub(super) fn intern(recorded: &mut Vec<RoceTrafficKey>, key: RoceTrafficKey) -> usize {
    let mut i = 0;
    while i < recorded.len() {
        if recorded[i] == key {
            return i;
        }
        i += 1;
    }
    recorded.push(key);
    i
}

/// Standard library operations on the key table.
trait TableOps {
    fn sort(&self, table: &mut [RoceTrafficKey]);
    fn dedup(&self, table: &mut Vec<RoceTrafficKey>);
    fn search(&self, table: &[RoceTrafficKey], key: &RoceTrafficKey) -> Option<usize>;
}

struct Native;

impl TableOps for Native {
    fn sort(&self, table: &mut [RoceTrafficKey]) {
        table.sort_unstable();
    }

    fn dedup(&self, table: &mut Vec<RoceTrafficKey>) {
        table.dedup();
    }

    fn search(&self, table: &[RoceTrafficKey], key: &RoceTrafficKey) -> Option<usize> {
        table.binary_search(key).ok()
    }
}

fn ranks(ops: &impl TableOps, recorded: &[RoceTrafficKey]) -> (Vec<RoceTrafficKey>, Vec<u64>) {
    let mut sorted = recorded.to_vec();
    ops.sort(&mut sorted);
    ops.dedup(&mut sorted);
    let mut rank = Vec::with_capacity(recorded.len());
    while rank.len() < recorded.len() {
        let i = ops
            .search(&sorted, &recorded[rank.len()])
            .expect("every recorded key is in the sorted table");
        rank.push(i as u64);
    }
    (sorted, rank)
}

fn remap(kind: &mut TrafficKind, rank: &[u64]) {
    if let TrafficKind::Roce(slot) = kind {
        *slot = rank[*slot as usize];
    }
}

fn canonical(
    ops: &impl TableOps,
    recorded: Vec<RoceTrafficKey>,
    explicit: &mut [ExplicitFlowKey],
    sets: &mut [FlowSetKey],
    collectives: &mut [CollectiveKey],
) -> Vec<RoceTrafficKey> {
    if recorded.is_empty() {
        return recorded;
    }
    let (sorted, rank) = ranks(ops, &recorded);
    let mut i = 0;
    while i < explicit.len() {
        remap(&mut explicit[i].traffic.kind, &rank);
        i += 1;
    }
    i = 0;
    while i < sets.len() {
        remap(&mut sets[i].traffic.kind, &rank);
        i += 1;
    }
    i = 0;
    while i < collectives.len() {
        remap(&mut collectives[i].traffic.kind, &rank);
        i += 1;
    }
    sorted
}

/// Resolve all declarations against one sorted table before ordering flows.
pub(super) fn canonical_roce_keys(
    recorded: Vec<RoceTrafficKey>,
    explicit: &mut [ExplicitFlowKey],
    sets: &mut [FlowSetKey],
    collectives: &mut [CollectiveKey],
) -> Vec<RoceTrafficKey> {
    canonical(&Native, recorded, explicit, sets, collectives)
}
