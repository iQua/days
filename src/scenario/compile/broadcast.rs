//! One path per channel. Invert each explicit host order once, so that
//! a stage and its only possible inbound predecessor use indexed reads.

use std::collections::BTreeMap;
use std::num::NonZeroU32;

use days_executor::{CollectivePhase, broadcast};
use serde::{Deserialize, Deserializer};

use super::entries::{self, Overflow};
use super::stages::{self, Entries, Stamp, Waits};
use super::{
    CollectiveKey, CollectiveShapeKey, CollectiveStagePosition, CompileError, FlowInput,
    PredecessorKeys, StageKey,
};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Channel {
    pub(super) order: Vec<u32>,
    positions: Vec<u32>,
}

/// No group has more than u32::MAX members. Reserve zero for omission.
pub(super) fn rank<'de, D: Deserializer<'de>>(d: D) -> Result<Option<NonZeroU32>, D::Error> {
    let root = u32::deserialize(d)?;
    root.checked_add(1)
        .and_then(NonZeroU32::new)
        .map(Some)
        .ok_or_else(|| serde::de::Error::custom("root_rank exceeds the largest rank"))
}

pub(super) fn shape(
    key: &mut CollectiveKey,
    root_rank: Option<NonZeroU32>,
    channels: Option<Vec<Vec<u64>>>,
) -> Result<(), CompileError> {
    let root = root_rank
        .ok_or_else(|| CompileError::Invalid("Broadcast requires a zero-based root_rank".into()))?
        .get()
        - 1;
    let count = channels.as_ref().map_or(1, Vec::len);
    if !broadcast::fits(key.flow_count, stages::total_bytes(key), root, count as u64) {
        return Err(CompileError::Invalid(
            "Broadcast requires a valid root_rank, nonempty stripes and a stage count within u32"
                .into(),
        ));
    }
    let mut lanes = Vec::new();
    if let Some(channels) = channels {
        if key.sources.is_empty() {
            return Err(CompileError::Invalid(
                "Broadcast channels require explicit sources".into(),
            ));
        }
        let by_host: BTreeMap<_, _> = key
            .sources
            .iter()
            .enumerate()
            .map(|(r, &host)| (host, r as u32))
            .collect();
        lanes.reserve_exact(count);
        for hosts in channels {
            let invalid = || {
                CompileError::Invalid(
                    "each Broadcast channel must be a permutation of sources".into(),
                )
            };
            if hosts.len() != key.sources.len() {
                return Err(invalid());
            }
            let order = hosts
                .into_iter()
                .map(|h| by_host.get(&h).copied().ok_or_else(invalid))
                .collect::<Result<Vec<_>, _>>()?;
            let positions = broadcast::inverse(&order).ok_or_else(invalid)?;
            lanes.push(Channel { order, positions });
        }
    }
    key.shape = Some(Box::new(CollectiveShapeKey::Broadcast { root, lanes }));
    Ok(())
}

fn plan(key: &CollectiveKey) -> (u32, &[Channel]) {
    let Some(shape) = &key.shape else {
        panic!("missing broadcast")
    };
    let CollectiveShapeKey::Broadcast { root, lanes } = &**shape else {
        panic!("missing broadcast")
    };
    (*root, lanes)
}

fn channels(lanes: &[Channel]) -> u32 {
    if lanes.is_empty() {
        1
    } else {
        lanes.len() as u32
    }
}

pub(super) fn count(key: &CollectiveKey) -> u64 {
    let (_, lanes) = plan(key);
    channels(lanes) as u64 * (key.flow_count - 1)
}

/// The successor, predecessor and hop distance from the root. Widen
/// before adding two rank indices. Omission means the identity order.
fn hop(lanes: &[Channel], n: u32, root: u32, k: u32, rank: u32) -> (u32, u32, u32) {
    let (i, start) = if lanes.is_empty() {
        (rank, root)
    } else {
        let pos = &lanes[k as usize].positions;
        (pos[rank as usize], pos[root as usize])
    };
    let n = n as u64;
    let next = ((i as u64 + 1) % n) as u32;
    let prev = ((i as u64 + (n - 1)) % n) as u32;
    let distance = ((i as u64 + n - start as u64) % n) as u32;
    if lanes.is_empty() {
        (next, prev, distance)
    } else {
        let order = &lanes[k as usize].order;
        (order[next as usize], order[prev as usize], distance)
    }
}

/// The root starts every stripe. A receiver posts a grant if at least
/// one stripe reaches it from another server.
pub(super) fn entry_hosts(key: &CollectiveKey, locality: super::ServerLocality) -> Vec<u64> {
    let (root, lanes) = plan(key);
    let mut hosts = Vec::new();
    for (i, &host) in key.sources.iter().enumerate() {
        let rank = i as u32;
        if rank == root
            || (0..channels(lanes)).any(|k| {
                let (_, prev, _) = hop(lanes, key.flow_count as u32, root, k, rank);
                !locality.same_server(key.sources[prev as usize], host)
            })
        {
            hosts.push(host);
        }
    }
    hosts
}

/// The last receiver contributes a receipt and never returns the stripe.
fn forwards(peer: u32, root: u32) -> bool {
    peer != root
}

fn position(channel: u32, rank: u32, step: u32) -> CollectiveStagePosition {
    CollectiveStagePosition {
        phase: CollectivePhase::Broadcast,
        channel,
        rank,
        step,
    }
}

fn key(stamp: Stamp, channel: u32, rank: u32, step: u32) -> StageKey {
    stamp.message(position(channel, rank, step))
}

fn path<E>(
    mut flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    entries: &impl Entries<E>,
    k: u32,
) -> Result<Vec<FlowInput>, E> {
    let (root, lanes) = plan(semantic);
    let chunk = stages::collective_chunk_bounds(
        stages::total_bytes(semantic),
        channels(lanes) as u64,
        k as u64,
    );
    let mut rank = 0;
    while rank < stamp.group_size {
        let (peer, previous, distance) = hop(lanes, stamp.group_size, root, k, rank);
        if forwards(peer, root) {
            let inputs = if rank == root {
                entries.entry(rank)?
            } else {
                (
                    PredecessorKeys::None,
                    PredecessorKeys::One(key(stamp, k, previous, distance)),
                    chunk.1,
                )
            };
            let pos = position(k, rank, distance + 1);
            let target = semantic.sources[peer as usize];
            flows.push(stages::stage(semantic, stamp, pos, target, chunk, inputs));
        }
        rank += 1;
    }
    Ok(flows)
}

pub(super) fn expand<E>(
    mut flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    entries: &impl Entries<E>,
) -> Result<Vec<FlowInput>, E> {
    let (_, lanes) = plan(semantic);
    let count = channels(lanes);
    let mut k = 0;
    while k < count {
        flows = path(flows, semantic, stamp, entries, k)?;
        k += 1;
    }
    Ok(flows)
}

/// The terminal can differ across channels. Count a receipt once even
/// when multiple branches of the dependency graph name the same stage.
pub(super) fn completion(
    semantic: &CollectiveKey,
    ordinal: u64,
    rank: u32,
    dedup: bool,
    (mut local, mut inbound, mut bytes): Waits,
) -> Result<Waits, Overflow> {
    let (root, lanes) = plan(semantic);
    let count = channels(lanes);
    let stamp = Stamp {
        collective: ordinal,
        duplicate_ordinal: 0,
        collective_id: ordinal,
        group_size: semantic.flow_count as u32,
    };
    let mut k = 0;
    while k < count {
        let (peer, previous, distance) = hop(lanes, stamp.group_size, root, k, rank);
        if forwards(peer, root) {
            entries::insert(&mut local, key(stamp, k, rank, distance + 1), dedup);
        }
        if rank != root && entries::insert(&mut inbound, key(stamp, k, previous, distance), dedup) {
            let (_, size) = stages::collective_chunk_bounds(
                stages::total_bytes(semantic),
                count as u64,
                k as u64,
            );
            bytes = entries::add(bytes, size)?;
        }
        k += 1;
    }
    Ok((local, inbound, bytes))
}
