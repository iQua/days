//! The stage groups as a whole: their names are distinct, every group's `after` list meets the
//! rules ([`groups::check`]), and the single-server fold turns rings into compute groups.
//!
//! A scenario's stage groups are its collectives, then its compute groups. Group resolution
//! names them ([`index`]), checks each one's `after` list ([`check_all`]) and, when any named
//! group lists another, checks the edges for a cycle ([`groups::acyclic`]).

use days_executor::CollectiveAlgorithm;

use super::groups::{self, Lookup, Unmet};
use super::{CollectiveKey, CollectiveShapeKey, ComputeKey};

/// A broadcast starts at the root and, with CTS, at routed receivers.
/// Named successors still see the full participant list in the lookup.
pub(super) fn entry_hosts<'a>(
    key: &'a CollectiveKey,
    rail_broadcast: Option<&'a [u64]>,
) -> &'a [u64] {
    if key.rendezvous.is_some() {
        if let Some(hosts) = rail_broadcast {
            return hosts;
        }
        return &key.sources;
    }
    if let Some(shape) = &key.shape {
        if let CollectiveShapeKey::Broadcast { root, .. } = &**shape {
            let r = *root as usize;
            return &key.sources[r..r + 1];
        }
    }
    &key.sources
}

/// The stage groups in order: the collectives, then the compute groups.
pub(super) trait Plan {
    /// The number of groups.
    fn count(&self) -> usize;
    /// The group's name; `None` for a collective without one.
    fn name(&self, group: usize) -> Option<&String>;
    /// The group's hosts for the entry check, in rank order.
    fn hosts(&self, group: usize) -> &[u64];
    /// Receivers may post grants as soon as their own host enters.
    fn rendezvous(&self, group: usize) -> bool;
    /// A collective's algorithm; `None` for a compute group.
    fn algorithm(&self, group: usize) -> Option<CollectiveAlgorithm>;
    /// The names the group's `after` lists, in order.
    fn after(&self, group: usize) -> &[String];
}

/// The name table the `after` rules look names up in.
pub(super) trait Names {
    /// Adds the named `group`; `false` when a group added earlier has its name.
    fn insert(&mut self, group: usize) -> bool;
}

/// Adds every named group to `names`, in order. Returns the first group whose name is taken.
pub(super) fn index(plan: &impl Plan, names: &mut impl Names) -> Result<(), usize> {
    let mut group = 0;
    while group < plan.count() {
        if plan.name(group).is_some() && !names.insert(group) {
            return Err(group);
        }
        group += 1;
    }
    Ok(())
}

/// Checks every group's `after` list ([`groups::check`]), in order. Returns whether a named group
/// lists another (only those edges can close a cycle), or the first group whose list breaks a
/// rule, with the rule.
pub(super) fn check_all(plan: &impl Plan, lookup: &impl Lookup) -> Result<bool, (usize, Unmet)> {
    let mut edges = false;
    let mut group = 0;
    while group < plan.count() {
        let after = plan.after(group);
        if let Err(unmet) = groups::check(
            lookup,
            plan.hosts(group),
            plan.algorithm(group),
            after,
            plan.rendezvous(group),
        ) {
            return Err((group, unmet));
        }
        if plan.name(group).is_some() && !after.is_empty() {
            edges = true;
        }
        group += 1;
    }
    Ok(edges)
}

/// The collectives, in order, one at a time.
pub(super) trait Keys {
    /// The next collective.
    fn next(&mut self) -> CollectiveKey;
}

/// The internal names of unnamed folded rings.
pub(super) trait Fresh {
    /// The name of the unnamed collective `index`.
    fn name(&self, index: usize) -> String;
}

/// A folded ring's name: its own, or `fresh`'s for the unnamed collective `index`.
fn named(name: Option<String>, fresh: &impl Fresh, index: usize) -> String {
    match name {
        Some(name) => name,
        None => fresh.name(index),
    }
}

/// The single-server fold: collective `index` (from `keys`) with a delay becomes a compute group
/// with its name (or `fresh`'s), its hosts in rank order, the delay and its `after` list,
/// appended to `computes` in order. Returns the collectives without a delay, in order.
pub(super) fn fold(
    keys: &mut impl Keys,
    delays: &[Option<u64>],
    fresh: &impl Fresh,
    computes: &mut Vec<ComputeKey>,
) -> Vec<CollectiveKey> {
    let mut remaining = Vec::with_capacity(delays.len());
    let mut index = 0;
    while index < delays.len() {
        let key = keys.next();
        let delay = delays[index];
        match delay {
            None => remaining.push(key),
            Some(duration_ns) => computes.push(ComputeKey {
                name: named(key.name, fresh, index),
                hosts: key.sources,
                duration_ns,
                after: key.after,
            }),
        }
        index += 1;
    }
    remaining
}
