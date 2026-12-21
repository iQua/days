//! Lower each tree stripe to a reduction and a broadcast along the same edges.
//! The topology is built once per declaration. Only resolved joins reach execution.

use days_executor::{
    CollectivePhase,
    trees::{self, Branch},
};

use super::entries::{self, Overflow};
use super::stages::{self, Entries, Stamp, Waits};
use super::{
    BTreeSet, CollectiveKey, CollectiveShapeKey, CollectiveStagePosition, CompileError, FlowInput,
    PredecessorKeys, ServerLocality, StageKey, TopologyProfile,
};

pub(super) fn shape(key: &mut CollectiveKey, channels: u32) -> Result<(), CompileError> {
    if !trees::fits(key.flow_count, channels, stages::total_bytes(key)) {
        return Err(CompileError::Invalid(
            "TreeAllReduce requires at least two ranks, paired nonempty tree_channels and a stage count within u32".into(),
        ));
    }
    key.shape = Some(Box::new(CollectiveShapeKey::Trees {
        channels,
        branches: Vec::new(),
    }));
    Ok(())
}

struct Servers {
    locality: Option<ServerLocality>,
    seen: BTreeSet<u64>,
}

impl trees::Nodes for Servers {
    fn server(&self, host: u64) -> Option<u64> {
        match &self.locality {
            Some(locality) => locality.server_of(host),
            None => Some(host),
        }
    }

    fn first(&mut self, server: u64) -> bool {
        // Admission already checked distinct hosts.
        self.locality.is_none() || self.seen.insert(server)
    }
}

/// Node numbers follow first appearance. On a rail each node owns a
/// contiguous run of ranks. Other hosts are singleton nodes.
pub(super) fn place(key: &mut CollectiveKey, profile: TopologyProfile) -> Result<(), CompileError> {
    let ranks = key.flow_count as u32;
    let mut servers = Servers {
        locality: match profile {
            TopologyProfile::Rail(rail) => Some(ServerLocality::new(rail)),
            _ => None,
        },
        seen: BTreeSet::new(),
    };
    let heads = trees::heads(&key.sources, &mut servers).ok_or_else(|| {
        CompileError::Invalid("TreeAllReduce requires contiguous ranks on each server".into())
    })?;
    let Some(CollectiveShapeKey::Trees { branches, .. }) = key.shape.as_deref_mut() else {
        unreachable!("admission shapes every tree")
    };
    *branches = trees::pair(ranks, &heads)
        .ok_or_else(|| CompileError::Invalid("invalid tree node order".into()))?;
    Ok(())
}

pub(super) fn plan(key: &CollectiveKey) -> (u32, &[Branch]) {
    let Some(shape) = &key.shape else {
        panic!("a tree has a channel pair")
    };
    let CollectiveShapeKey::Trees { channels, branches } = &**shape else {
        panic!("a tree has a channel pair")
    };
    (*channels, branches)
}

/// The one-based distance is unique among a rank's outgoing edges.
fn position(n: u32, channel: u32, rank: u32, target: u32, down: bool) -> CollectiveStagePosition {
    let step = if rank < target {
        target - rank
    } else {
        n - rank + target
    };
    let phase = if down {
        CollectivePhase::Broadcast
    } else {
        CollectivePhase::Reduce
    };
    CollectiveStagePosition {
        phase,
        channel,
        rank,
        step,
    }
}

fn key(stamp: Stamp, channel: u32, rank: u32, target: u32, down: bool) -> StageKey {
    StageKey::Collective {
        collective: stamp.collective,
        duplicate_ordinal: stamp.duplicate_ordinal,
        stage: position(stamp.group_size, channel, rank, target, down),
    }
}

/// An upward send or a root broadcast waits for the rank's external
/// prerequisites and every child. A relay waits for its parent's result.
fn waits<E>(
    entries: &impl Entries<E>,
    stamp: Stamp,
    branch: &Branch,
    (channel, rank, down): (u32, u32, bool),
    bytes: u64,
) -> Result<Waits, E> {
    if down && branch.parent != rank {
        let incoming = key(stamp, channel, branch.parent, rank, true);
        return Ok((PredecessorKeys::None, PredecessorKeys::One(incoming), bytes));
    }
    gate(entries, stamp, &branch.children, channel, rank, bytes)
}

fn gate<E>(
    entries: &impl Entries<E>,
    stamp: Stamp,
    children: &[u32; 3],
    channel: u32,
    rank: u32,
    bytes: u64,
) -> Result<Waits, E> {
    let (local, mut inbound, mut total) = entries.entry(rank)?;
    let mut i = 0;
    while i < 3 && children[i] != u32::MAX {
        let child = children[i];
        entries::push(&mut inbound, key(stamp, channel, child, rank, false));
        total = match total.checked_add(bytes) {
            Some(sum) => sum,
            None => return Err(entries.overflow()),
        };
        i += 1;
    }
    Ok((local, inbound, total))
}

/// Emit all directed edges of one channel, ordered by the non-root endpoint.
fn stripe<E>(
    mut flows: Vec<FlowInput>,
    (semantic, branches, stamp): (&CollectiveKey, &[Branch], Stamp),
    entries: &impl Entries<E>,
    channel: u32,
    chunk: (u64, u64),
) -> Result<Vec<FlowInput>, E> {
    let n = stamp.group_size;
    let base = (channel % 2) * n;
    let mut child = 0;
    while child < n {
        let branch = &branches[(base + child) as usize];
        let parent = branch.parent;
        if parent != child {
            let up = waits(entries, stamp, branch, (channel, child, false), chunk.1)?;
            let pos = position(n, channel, child, parent, false);
            let to = semantic.sources[parent as usize];
            flows.push(stages::stage(semantic, stamp, pos, to, chunk, up));

            let head = &branches[(base + parent) as usize];
            let down = waits(entries, stamp, head, (channel, parent, true), chunk.1)?;
            let pos = position(n, channel, parent, child, true);
            let to = semantic.sources[child as usize];
            flows.push(stages::stage(semantic, stamp, pos, to, chunk, down));
        }
        child += 1;
    }
    Ok(flows)
}

/// The same pair serves every two channels. Walk by non-root endpoint,
/// emitting each reduction immediately followed by its reverse broadcast.
pub(super) fn expand<E>(
    mut flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    entries: &impl Entries<E>,
) -> Result<Vec<FlowInput>, E> {
    let (channels, branches) = plan(semantic);
    let total = stages::total_bytes(semantic);
    let mut channel = 0;
    while channel < channels {
        let chunk = stages::collective_chunk_bounds(total, channels as u64, channel as u64);
        flows = stripe(flows, (semantic, branches, stamp), entries, channel, chunk)?;
        channel += 1;
    }
    Ok(flows)
}

/// The caller names a group, so its duplicate ordinal is zero. Completion
/// includes all local ACKs and the final inbound broadcast, even at a leaf.
pub(super) fn completion(
    semantic: &CollectiveKey,
    ordinal: u64,
    rank: u32,
    dedup: bool,
    (mut local, mut inbound, mut bytes): Waits,
) -> Result<Waits, Overflow> {
    let (channels, branches) = plan(semantic);
    let n = semantic.flow_count as u32;
    let stamp = Stamp {
        collective: ordinal,
        duplicate_ordinal: 0,
        collective_id: ordinal,
        group_size: n,
    };
    let mut channel = 0;
    while channel < channels {
        let branch = &branches[((channel % 2) * n + rank) as usize];
        if branch.parent != rank {
            entries::insert(
                &mut local,
                key(stamp, channel, rank, branch.parent, false),
                dedup,
            );
            let receipt = key(stamp, channel, branch.parent, rank, true);
            if entries::insert(&mut inbound, receipt, dedup) {
                let total = stages::total_bytes(semantic);
                let chunk = stages::collective_chunk_bounds(total, channels as u64, channel as u64);
                bytes = entries::add(bytes, chunk.1)?;
            }
        }
        local = sent_down(local, stamp, &branch.children, channel, rank, dedup);
        channel += 1;
    }
    Ok((local, inbound, bytes))
}

/// The local sends acknowledged by a root or relay.
fn sent_down(
    mut local: PredecessorKeys,
    stamp: Stamp,
    children: &[u32; 3],
    channel: u32,
    rank: u32,
    dedup: bool,
) -> PredecessorKeys {
    let mut i = 0;
    while i < 3 && children[i] != u32::MAX {
        let child = children[i];
        entries::insert(&mut local, key(stamp, channel, rank, child, true), dedup);
        i += 1;
    }
    local
}
