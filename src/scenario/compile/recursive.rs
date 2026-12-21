//! Exchange one contiguous interval, using the same bit to split the
//! interval and select the peer. All joins are resolved before execution.

use days_executor::{CollectiveAlgorithm as Algorithm, CollectivePhase as Phase, recursive};

use super::entries::{self, Overflow};
use super::stages::{self, Entries, Stamp, Waits};
use super::{
    CollectiveKey, CollectiveShapeKey, CollectiveStagePosition, CompileError, FlowInput,
    PredecessorKeys, StageKey,
};

pub(super) fn shape(key: &mut CollectiveKey) -> Result<(), CompileError> {
    let depth = recursive::depth(key.flow_count, stages::total_bytes(key), key.algorithm == Algorithm::RecursiveAllReduce)
        .ok_or_else(|| CompileError::Invalid(format!(
            "{:?} requires a power-of-two rank count, equal nonempty blocks and a stage count within u32", key.algorithm
        )))?;
    key.shape = Some(Box::new(CollectiveShapeKey::Recursive {
        depth,
        slots: Vec::new(),
    }));
    Ok(())
}

/// Fill the permutation only after resolving every host.
pub(super) fn place(key: &mut CollectiveKey) {
    let Some(CollectiveShapeKey::Recursive { slots, .. }) = key.shape.as_deref_mut() else {
        unreachable!("recursive groups have an admitted depth")
    };
    *slots = recursive::slots(key.flow_count as u32);
}

fn plan(key: &CollectiveKey) -> (u32, &[u32]) {
    let Some(shape) = &key.shape else {
        panic!("missing recursive layout")
    };
    let CollectiveShapeKey::Recursive { depth, slots } = &**shape else {
        panic!("missing recursive layout")
    };
    (*depth, slots)
}

pub(super) fn count(key: &CollectiveKey) -> u64 {
    let (depth, _) = plan(key);
    let phases = if matches!(key.algorithm, Algorithm::RecursiveAllReduce) {
        2
    } else {
        1
    };
    key.flow_count * depth as u64 * phases
}

fn position(gather: bool, rank: u32, step: u32) -> CollectiveStagePosition {
    let phase = if gather {
        Phase::AllGather
    } else {
        Phase::ReduceScatter
    };
    CollectiveStagePosition {
        phase,
        channel: 0,
        rank,
        step,
    }
}

fn key(stamp: Stamp, gather: bool, rank: u32, step: u32) -> StageKey {
    StageKey::Collective {
        collective: stamp.collective,
        duplicate_ordinal: stamp.duplicate_ordinal,
        stage: position(gather, rank, step),
    }
}

/// A step's partner and bytes. Gather traverses the scatter levels backwards.
fn exchange(depth: u32, total: u64, gather: bool, rank: u32, step: u32) -> (u32, u64) {
    let d = if gather { depth - step } else { step - 1 };
    (rank ^ (1 << d), total >> (d + 1))
}

/// The slot selects this rank's half for gather and the opposite half for scatter.
fn offset(depth: u32, gather: bool, step: u32, slot: u32, bytes: u64) -> u64 {
    let skip = if gather { step - 1 } else { depth - step };
    let half = slot >> skip;
    let send = if gather { half } else { half ^ 1 };
    send as u64 * bytes
}

fn waits<E>(
    entries: &impl Entries<E>,
    stamp: Stamp,
    (depth, total, both): (u32, u64, bool),
    (gather, rank, step): (bool, u32, u32),
) -> Result<Waits, E> {
    let (prev_gather, prev_step) = if step > 1 {
        (gather, step - 1)
    } else if both && gather {
        (false, depth)
    } else {
        return entries.entry(rank);
    };
    let (peer, bytes) = exchange(depth, total, prev_gather, rank, prev_step);
    Ok((
        PredecessorKeys::One(key(stamp, prev_gather, rank, prev_step)),
        PredecessorKeys::One(key(stamp, prev_gather, peer, prev_step)),
        bytes,
    ))
}

fn rank_steps<E>(
    mut flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    entries: &impl Entries<E>,
    gather: bool,
    rank: u32,
) -> Result<Vec<FlowInput>, E> {
    let (depth, slots) = plan(semantic);
    let total = stages::total_bytes(semantic);
    let both = matches!(semantic.algorithm, Algorithm::RecursiveAllReduce);
    let slot = slots[rank as usize];
    let mut step = 1;
    while step <= depth {
        let (peer, bytes) = exchange(depth, total, gather, rank, step);
        let start = offset(depth, gather, step, slot, bytes);
        let inputs = waits(entries, stamp, (depth, total, both), (gather, rank, step))?;
        let pos = position(gather, rank, step);
        let target = semantic.sources[peer as usize];
        flows.push(stages::stage(
            semantic,
            stamp,
            pos,
            target,
            (start, bytes),
            inputs,
        ));
        step += 1;
    }
    Ok(flows)
}

fn phase<E>(
    mut flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    entries: &impl Entries<E>,
    gather: bool,
) -> Result<Vec<FlowInput>, E> {
    let mut rank = 0;
    while rank < stamp.group_size {
        flows = rank_steps(flows, semantic, stamp, entries, gather, rank)?;
        rank += 1;
    }
    Ok(flows)
}

pub(super) fn expand<E>(
    flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    entries: &impl Entries<E>,
) -> Result<Vec<FlowInput>, E> {
    match semantic.algorithm {
        Algorithm::RecursiveAllReduce => {
            let reduced = phase(flows, semantic, stamp, entries, false)?;
            phase(reduced, semantic, stamp, entries, true)
        }
        Algorithm::RecursiveReduceScatter => phase(flows, semantic, stamp, entries, false),
        _ => phase(flows, semantic, stamp, entries, true),
    }
}

pub(super) fn completion(
    semantic: &CollectiveKey,
    ordinal: u64,
    rank: u32,
    dedup: bool,
    (mut local, mut inbound, mut bytes): Waits,
) -> Result<Waits, Overflow> {
    let (depth, _) = plan(semantic);
    let stamp = Stamp {
        collective: ordinal,
        duplicate_ordinal: 0,
        collective_id: ordinal,
        group_size: semantic.flow_count as u32,
    };
    let gather = !matches!(semantic.algorithm, Algorithm::RecursiveReduceScatter);
    let (peer, size) = exchange(depth, stages::total_bytes(semantic), gather, rank, depth);
    entries::insert(&mut local, key(stamp, gather, rank, depth), dedup);
    if entries::insert(&mut inbound, key(stamp, gather, peer, depth), dedup) {
        bytes = entries::add(bytes, size)?;
    }
    Ok((local, inbound, bytes))
}
