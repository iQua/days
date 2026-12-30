//! Check the complete exchange domain before allocating the host map.
//! The common pass has already checked unique positions, same-host joins,
//! exact byte counters, notifications and each transport's restart state.

use super::{
    BTreeMap, BTreeSet, CollectivePartitionState, CollectivePosition, SimulationImage,
    ValidationError, collective_identity, flow, is_notify_generator,
};
use crate::{
    CollectiveAlgorithm as Algorithm, CollectiveChannelPolicy as Policy,
    CollectiveChunkPolicy as Chunk, CollectivePhase as Phase, CollectiveStageIdentity as Stage,
    FlowId, NodeId, recursive,
};

pub(super) fn policy(s: &Stage) -> bool {
    let phase = match s.phase {
        Phase::ReduceScatter => matches!(
            s.algorithm,
            Algorithm::RecursiveReduceScatter | Algorithm::RecursiveAllReduce
        ),
        Phase::AllGather => matches!(
            s.algorithm,
            Algorithm::RecursiveAllGather | Algorithm::RecursiveAllReduce
        ),
        _ => false,
    };
    phase
        && s.channel == 0
        && matches!(s.channel_policy, Policy::Recursive)
        && matches!(s.chunk_policy, Chunk::EqualRemainderLast)
}

pub(super) fn entry(s: &Stage) -> bool {
    s.step == 1
        && (matches!(s.phase, Phase::ReduceScatter)
            || matches!(s.algorithm, Algorithm::RecursiveAllGather))
}

pub(super) const fn complete(s: &Stage) -> bool {
    let last = match s.algorithm {
        Algorithm::RecursiveReduceScatter => matches!(s.phase, Phase::ReduceScatter),
        _ => matches!(s.phase, Phase::AllGather),
    };
    last && s.step < 32 && 1_u32 << s.step == s.group_size
}

fn judge(n: u32, total: u64, both: bool, stages: u64) -> Option<u32> {
    match recursive::depth(n as u64, total, both) {
        None => None,
        Some(k) => {
            let count = n as u64 * k as u64;
            if k > 0 && stages == (if both { 2 * count } else { count }) {
                Some(k)
            } else {
                None
            }
        }
    }
}

/// Return the required target. A sender transmits its peer's half during
/// scatter and its own half during gather. The step has already been
/// checked positive, and the rank's slot is in the admitted permutation.
fn row(s: &Stage, depth: u32, slot: u32) -> Option<u32> {
    if s.step > depth {
        return None;
    }
    let gather = matches!(s.phase, Phase::AllGather);
    let d = if gather { depth - s.step } else { s.step - 1 };
    let bytes = s.declared_total_bytes >> (d + 1);
    let own = slot >> (depth - d - 1);
    let half = if gather { own } else { own ^ 1 };
    if s.chunk_bytes == bytes && s.chunk_offset_bytes == half as u64 * bytes {
        Some(s.rank ^ (1 << d))
    } else {
        None
    }
}

/// A non-entry consumes both ends of the previous exchange, even when
/// this is the first gather step following a complete reduce-scatter.
fn join(s: &Stage, depth: u32, local: &Stage, inbound: &Stage) -> bool {
    let step = if s.step == 1 { depth } else { s.step - 1 };
    let gather = matches!(s.phase, Phase::AllGather) && s.step > 1;
    let d = if gather { depth - step } else { step - 1 };
    let phase = if gather {
        Phase::AllGather
    } else {
        Phase::ReduceScatter
    };
    local.collective_id == s.collective_id
        && inbound.collective_id == s.collective_id
        && local.phase as u8 == phase as u8
        && inbound.phase as u8 == phase as u8
        && local.rank == s.rank
        && inbound.rank == s.rank ^ (1 << d)
        && local.step == step
        && inbound.step == step
}

/// A rank's first endpoint fixes its host in both directions.
fn bind(slot: &mut Option<NodeId>, host: NodeId) -> bool {
    match *slot {
        Some(previous) => previous.0 == host.0,
        None => {
            *slot = Some(host);
            true
        }
    }
}

pub(super) fn check(
    image: &SimulationImage,
    index: &super::rendezvous::Messages,
    positions: &BTreeMap<CollectivePosition, FlowId>,
    id: u64,
    state: &CollectivePartitionState,
) -> Result<(), ValidationError> {
    use super::partitions::Summary;
    let error = || {
        ValidationError::new(format!(
            "collective {id} has an invalid recursive exchange, block or join"
        ))
    };
    let n = state.shape.group_size;
    let both = state.shape.algorithm == Algorithm::RecursiveAllReduce;
    let k = judge(n, state.shape.declared_total_bytes, both, state.stages()).ok_or_else(error)?;
    let slots = recursive::slots(n);
    let first = (id, Phase::ReduceScatter, 0, 0, 0);
    let last = (id, Phase::AllGather, 0, u32::MAX, u32::MAX);
    let mut hosts = vec![None; n as usize];
    let mut fabric = None;
    let identity = |key| {
        index
            .generator_for_flow(image, key)
            .and_then(collective_identity)
    };
    for (&(_, _, _, rank, _), &fid) in positions.range(first..=last) {
        let f = flow(image, fid).ok_or_else(error)?;
        let generator = index.generator_for_flow(image, fid).ok_or_else(error)?;
        let stage = generator.stage.ok_or_else(error)?;
        let s = collective_identity(generator).ok_or_else(error)?;
        let peer = row(&s, k, slots[rank as usize]).ok_or_else(error)?;
        if !bind(&mut hosts[rank as usize], f.source) || !bind(&mut hosts[peer as usize], f.target)
        {
            return Err(error());
        }
        if !is_notify_generator(generator) {
            let kind = std::mem::discriminant(&generator.kind);
            if *fabric.get_or_insert(kind) != kind {
                return Err(error());
            }
        }
        if !entry(&s) {
            let deps = stage.dependencies;
            let a = deps.local.one().and_then(identity).ok_or_else(error)?;
            let b = deps.inbound.one().and_then(identity).ok_or_else(error)?;
            if !join(&s, k, &a, &b) {
                return Err(error());
            }
        }
    }
    if hosts.contains(&None) || hosts.iter().collect::<BTreeSet<_>>().len() != hosts.len() {
        return Err(error());
    }
    Ok(())
}
