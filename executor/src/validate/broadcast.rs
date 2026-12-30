//! Recover the ordered paths without a channel table in the image.
//! Positions are ordered by channel then source rank. The common pass
//! has checked the rank and step ranges, and that every inbound flow
//! actually delivers to this sender.

use super::{
    BTreeMap, CollectivePartitionState, CollectivePosition, SimulationImage, ValidationError,
    collective_identity, flow, is_notify_generator, partitions::Summary,
};
use crate::{
    CollectiveChannelPolicy as Policy, CollectiveChunkPolicy as Chunk, CollectivePhase as Phase,
    CollectiveStageIdentity as Stage, FlowId, broadcast,
};

pub(super) fn policy(s: &Stage) -> bool {
    matches!(s.phase, Phase::Broadcast)
        && matches!(s.channel_policy, Policy::Broadcast)
        && matches!(s.chunk_policy, Chunk::EqualRemainderLast)
}

pub(super) fn entry(s: &Stage) -> bool {
    s.step == 1
}

fn judge(n: u32, total: u64, channels: u64, contiguous: bool, counts: bool) -> bool {
    n >= 2 && broadcast::fits(n as u64, total, 0, channels) && contiguous && counts
}

/// After i senders the lowest absent rank is at most i. It advances
/// only while the senders form an unbroken prefix. With n−1 senders
/// this leaves exactly one hole, the terminal rank of this channel.
fn gap(i: u32, missing: u32, rank: u32) -> Option<u32> {
    if rank == i && missing == i {
        Some(i + 1)
    } else if rank == i + 1 {
        Some(missing)
    } else {
        None
    }
}

fn row(s: &Stage, channels: u32, previous_channel: u32) -> bool {
    if s.channel >= channels || previous_channel == s.channel {
        return false;
    }
    let (offset, bytes) = broadcast::stripe(s.declared_total_bytes, channels, s.channel);
    s.chunk_offset_bytes == offset && s.chunk_bytes == bytes
}

/// There is exactly one sender per step. Its predecessor's step and
/// channel identify the unique inbound transfer, even on a local hop.
fn relay(s: &Stage, local: u32, inbound: Option<Stage>) -> bool {
    let Some(p) = inbound else { return false };
    local == 0
        && p.collective_id == s.collective_id
        && p.channel == s.channel
        && p.step as u64 + 1 == s.step as u64
}

fn bind(slot: &mut u64, value: u64) -> bool {
    if *slot == u64::MAX {
        *slot = value;
        true
    } else {
        *slot == value
    }
}

pub(super) fn check(
    image: &SimulationImage,
    index: &super::rendezvous::Messages,
    positions: &BTreeMap<CollectivePosition, FlowId>,
    id: u64,
    state: &CollectivePartitionState,
) -> Result<(), ValidationError> {
    let error = || {
        ValidationError::new(format!(
            "collective {id} has an invalid broadcast path, root, stripe or receipt"
        ))
    };
    let n = state.shape.group_size;
    if !judge(
        n,
        state.shape.declared_total_bytes,
        state.channels(),
        state.contiguous(),
        state.every_channel(n as u64 - 1),
    ) {
        return Err(error());
    }
    let channels = state.channels() as u32;
    // The common count and the judge bound these allocations by the image.
    let mut hosts = vec![u64::MAX; n as usize];
    let mut seen = vec![u32::MAX; n as usize];
    let mut root = u64::MAX;
    let mut fabric = None;
    let first = (id, Phase::Broadcast, 0, 0, 0);
    let last = (id, Phase::Broadcast, u32::MAX, u32::MAX, u32::MAX);
    let mut rows = positions.range(first..=last);
    for k in 0..channels {
        let mut missing = 0;
        let mut terminal = u64::MAX;
        for i in 0..n - 1 {
            let (_, &fid) = rows.next().ok_or_else(error)?;
            let f = flow(image, fid).ok_or_else(error)?;
            let generator = index.generator_for_flow(image, fid).ok_or_else(error)?;
            let s = collective_identity(generator).ok_or_else(error)?;
            missing = gap(i, missing, s.rank).ok_or_else(error)?;
            let tag = &mut seen[s.step as usize];
            if s.channel != k
                || !row(&s, channels, *tag)
                || !bind(&mut hosts[s.rank as usize], f.source.0)
            {
                return Err(error());
            }
            *tag = k;
            if entry(&s) {
                if !bind(&mut root, s.rank as u64) {
                    return Err(error());
                }
            } else {
                let deps = generator.stage.ok_or_else(error)?.dependencies;
                let incoming = deps
                    .inbound
                    .one()
                    .and_then(|key| index.generator_for_flow(image, key))
                    .and_then(collective_identity);
                if !relay(&s, deps.local.count(), incoming) {
                    return Err(error());
                }
            }
            if s.step == n - 1 {
                terminal = f.target.0;
            }
            if !is_notify_generator(generator) {
                let kind = std::mem::discriminant(&generator.kind);
                if *fabric.get_or_insert(kind) != kind {
                    return Err(error());
                }
            }
        }
        if !bind(&mut hosts[missing as usize], terminal) {
            return Err(error());
        }
    }
    // A terminal that never sends has no source record elsewhere.
    hosts.sort_unstable();
    if hosts.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(error());
    }
    Ok(())
}
