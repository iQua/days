//! Reconstruct each ring from the group dimensions. The common pass has
//! checked stage positions, endpoints, transport bytes and progress counters.

use super::{
    BTreeMap, CollectivePartitionState, CollectivePosition, SimulationImage, ValidationError,
    collective_identity, flow, is_notify_generator,
};
use crate::{
    CollectiveChannelPolicy as Policy, CollectiveChunkPolicy as Chunk, CollectivePhase as Phase,
    CollectiveStageIdentity as Stage, FlowId, hierarchy,
};

pub(super) fn policy(s: &Stage) -> bool {
    matches!(s.phase, Phase::ReduceScatter | Phase::AllGather)
        && matches!(s.channel_policy, Policy::Hierarchy)
        && matches!(s.chunk_policy, Chunk::EqualRemainderLast)
}

pub(super) fn entry(s: &Stage) -> bool {
    s.step == 1 && matches!(s.phase, Phase::ReduceScatter)
}

pub(super) const fn complete(s: &Stage) -> bool {
    // This can be asked before the group itself has been validated.
    let g = s.channel % 65536;
    matches!(s.phase, Phase::AllGather)
        && g > 0
        && s.step as u64 + 2 == g as u64 + (s.group_size / g) as u64
}

/// Unique positions and one common channel give full coverage once each
/// step is in bounds. Check the count before allocating the rank map.
fn judge(n: u32, total: u64, channel: u32, stages: u64) -> Option<(u32, u32, u32)> {
    let g = channel % 65536;
    if g == 0 || g > channel / 65536 {
        return None;
    }
    let s = n / g;
    match hierarchy::steps(n as u64, g, s, total) {
        Some(m) => {
            if m > 0 && stages == 2 * n as u64 * m as u64 {
                Some((g, s, m))
            } else {
                None
            }
        }
        None => None,
    }
}

struct Hop {
    target: u32,
    source: u32,
    offset: u64,
    bytes: u64,
    rail: bool,
}

fn on_rail(g: u32, s: u32, gather: bool, step: u32) -> bool {
    if gather { step < s } else { step >= g }
}

/// Expected endpoints and interval. The step belongs to a nontrivial axis,
/// and the stage bound puts each dimension below 2^16.
fn hop(g: u32, s: u32, total: u64, gather: bool, rank: u32, step: u32) -> Hop {
    let rail = on_rail(g, s, gather, step);
    let (coord, width, first, stride, base, bytes) = if rail {
        (
            rank / g,
            s,
            rank % g,
            g,
            rank % g * s,
            total / (g * s) as u64,
        )
    } else {
        (rank % g, g, rank / g * g, 1, 0, total / g as u64)
    };
    let index = if gather && !rail {
        step - (s - 1)
    } else if !gather && rail {
        step - (g - 1)
    } else {
        step
    };
    let shift = if gather { 1 } else { 0 };
    let owner = (coord + width + shift - index) % width;
    Hop {
        target: (coord + 1) % width * stride + first,
        source: (coord + width - 1) % width * stride + first,
        offset: (base + owner) as u64 * bytes,
        bytes,
        rail,
    }
}

fn row(stage: &Stage, (g, s, m): (u32, u32, u32), notify: bool) -> Option<u32> {
    if stage.step > m {
        return None;
    }
    let gather = matches!(stage.phase, Phase::AllGather);
    let h = hop(
        g,
        s,
        stage.declared_total_bytes,
        gather,
        stage.rank,
        stage.step,
    );
    if h.rail != notify && stage.chunk_bytes == h.bytes && stage.chunk_offset_bytes == h.offset {
        Some(h.target)
    } else {
        None
    }
}

/// Both inputs come from the previous step's ring, even at a change of axis.
fn join(stage: &Stage, (g, s, m): (u32, u32, u32), local: &Stage, inbound: &Stage) -> bool {
    let step = if stage.step == 1 { m } else { stage.step - 1 };
    let gather = matches!(stage.phase, Phase::AllGather) && stage.step > 1;
    let phase = if gather {
        Phase::AllGather
    } else {
        Phase::ReduceScatter
    };
    let h = hop(g, s, stage.declared_total_bytes, gather, stage.rank, step);
    local.collective_id == stage.collective_id
        && inbound.collective_id == stage.collective_id
        && local.phase as u8 == phase as u8
        && inbound.phase as u8 == phase as u8
        && local.rank == stage.rank
        && inbound.rank == h.source
        && local.step == step
        && inbound.step == step
}

/// A host LP is a dense index into the image. The sentinel cannot be a host.
fn bind(slot: &mut u64, host: u64) -> bool {
    if *slot == u64::MAX {
        *slot = host;
        true
    } else {
        *slot == host
    }
}

/// A subset can skip whole servers. All groups must still fit the same
/// physical layout. Zero marks the first group. Placement orders the hosts,
/// so the last host bounds every participating physical ID.
#[allow(clippy::manual_is_multiple_of)]
fn same_fabric(hosts: u64, last: u64, previous: u32, width: u32) -> bool {
    width != 0 && (previous == 0 || previous == width) && last < hosts && hosts % width as u64 == 0
}

pub(super) fn check(
    image: &SimulationImage,
    index: &super::rendezvous::Messages,
    positions: &BTreeMap<CollectivePosition, FlowId>,
    id: u64,
    state: &CollectivePartitionState,
    previous: u32,
) -> Result<u32, ValidationError> {
    let error = || {
        ValidationError::new(format!(
            "collective {id} has an invalid hierarchical rail, block, carrier or join"
        ))
    };
    if state.stages_by_channel.len() != 1 {
        return Err(error());
    }
    let (&channel, &count) = state
        .stages_by_channel
        .first_key_value()
        .ok_or_else(error)?;
    let n = state.shape.group_size;
    let shape = judge(n, state.shape.declared_total_bytes, channel, count).ok_or_else(error)?;
    let mut hosts = vec![u64::MAX; n as usize];
    let mut fabric = None;
    let identity = |key| {
        index
            .generator_for_flow(image, key)
            .and_then(collective_identity)
    };
    let first = (id, Phase::ReduceScatter, channel, 0, 0);
    let last = (id, Phase::AllGather, channel, u32::MAX, u32::MAX);
    for (&(_, _, _, rank, _), &fid) in positions.range(first..=last) {
        let f = flow(image, fid).ok_or_else(error)?;
        let generator = index.generator_for_flow(image, fid).ok_or_else(error)?;
        let stage = generator.stage.ok_or_else(error)?;
        let s = collective_identity(generator).ok_or_else(error)?;
        let notify = is_notify_generator(generator);
        let peer = row(&s, shape, notify).ok_or_else(error)?;
        if !bind(&mut hosts[rank as usize], f.source.0)
            || !bind(&mut hosts[peer as usize], f.target.0)
        {
            return Err(error());
        }
        if !notify {
            let kind = std::mem::discriminant(&generator.kind);
            if *fabric.get_or_insert(kind) != kind {
                return Err(error());
            }
        }
        if !entry(&s) {
            let deps = stage.dependencies;
            let a = deps.local.one().and_then(identity).ok_or_else(error)?;
            let b = deps.inbound.one().and_then(identity).ok_or_else(error)?;
            if !join(&s, shape, &a, &b) {
                return Err(error());
            }
        }
    }
    let width = channel / 65536;
    let last = hosts.last().copied().ok_or_else(error)?;
    if !same_fabric(image.host_states.len() as u64, last, previous, width)
        || !hierarchy::placed(&hosts, shape.0, width)
    {
        return Err(error());
    }
    Ok(width)
}
