//! Lower the two scatters and their inverse gathers directly into the
//! ordered stage table. No per-transfer search or intermediate ring lists.

use days_executor::{CollectivePhase, hierarchy};

use super::entries::{self, Overflow};
use super::stages::{self, Entries, Stamp, Waits};
use super::{
    CollectiveKey, CollectiveShapeKey, CollectiveStagePosition, CompileError, FlowInput,
    PredecessorKeys, StageKey, TopologyProfile,
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Grid {
    pub(super) local: u32,
    pub(super) servers: u32,
    steps: u32,
    channel: u32,
}

pub(super) fn shape(
    key: &mut CollectiveKey,
    dimensions: Option<[u32; 2]>,
) -> Result<(), CompileError> {
    let Some([local, servers]) = dimensions else {
        return Err(CompileError::Invalid(
            "HierarchicalAllReduce requires dimensions = [local_ranks, servers]".into(),
        ));
    };
    let steps = hierarchy::steps(key.flow_count, local, servers, stages::total_bytes(key))
        .ok_or_else(|| CompileError::Invalid(
            "HierarchicalAllReduce requires a rectangular rank count, equal nonempty blocks and a stage count within u32".into()
        ))?;
    key.shape = Some(Box::new(CollectiveShapeKey::Hierarchy(Grid {
        local,
        servers,
        steps,
        channel: 0,
    })));
    Ok(())
}

/// Resolve physical coordinates after filling omitted sources, before
/// sorting or assigning collective ordinals.
pub(super) fn place(key: &mut CollectiveKey, profile: TopologyProfile) -> Result<(), CompileError> {
    let TopologyProfile::Rail(rail) = profile else {
        return Err(CompileError::Invalid(
            "HierarchicalAllReduce requires a rail topology".into(),
        ));
    };
    let Some(CollectiveShapeKey::Hierarchy(grid)) = key.shape.as_deref_mut() else {
        unreachable!("admission shapes every hierarchy")
    };
    let stride = rail.gpus_per_server;
    if !hierarchy::placed(&key.sources, grid.local, stride) {
        return Err(CompileError::Invalid(
            "HierarchicalAllReduce requires increasing servers, the same increasing rails on each and at most 65535 GPUs per server".into(),
        ));
    }
    grid.channel = hierarchy::channel(stride, grid.local);
    Ok(())
}

fn plan(key: &CollectiveKey) -> Grid {
    let Some(shape) = &key.shape else {
        panic!("missing hierarchy")
    };
    let CollectiveShapeKey::Hierarchy(grid) = &**shape else {
        panic!("missing hierarchy")
    };
    *grid
}

pub(super) fn count(key: &CollectiveKey) -> u64 {
    2 * key.flow_count * plan(key).steps as u64
}

fn position(grid: Grid, gather: bool, rank: u32, step: u32) -> CollectiveStagePosition {
    let phase = if gather {
        CollectivePhase::AllGather
    } else {
        CollectivePhase::ReduceScatter
    };
    CollectiveStagePosition {
        phase,
        channel: grid.channel,
        rank,
        step,
    }
}

fn key(stamp: Stamp, grid: Grid, gather: bool, rank: u32, step: u32) -> StageKey {
    StageKey::Collective {
        collective: stamp.collective,
        duplicate_ordinal: stamp.duplicate_ordinal,
        stage: position(grid, gather, rank, step),
    }
}

fn on_rail(grid: Grid, gather: bool, step: u32) -> bool {
    if gather {
        step < grid.servers
    } else {
        step >= grid.local
    }
}

/// The next and previous ranks and the common length of a ring's transfers.
fn ring(grid: Grid, total: u64, rail: bool, rank: u32) -> (u32, u32, u64) {
    let g = grid.local;
    let s = grid.servers;
    let lane = rank % g;
    let server = rank / g;
    if rail {
        let next = (server + 1) % s;
        let prev = (server + s - 1) % s;
        (next * g + lane, prev * g + lane, total / (g * s) as u64)
    } else {
        let next = (lane + 1) % g;
        let prev = (lane + g - 1) % g;
        (server * g + next, server * g + prev, total / g as u64)
    }
}

/// A scatter sends the preceding owner's block first. A gather starts at
/// its own block. A rail ring is confined to the lane's reduced slice.
fn offset(grid: Grid, gather: bool, rail: bool, rank: u32, step: u32, bytes: u64) -> u64 {
    let g = grid.local;
    let s = grid.servers;
    let lane = rank % g;
    let shift = if gather { 1 } else { 0 };
    let owner = if rail {
        let index = if gather { step } else { step - (g - 1) };
        lane * s + (rank / g + s + shift - index) % s
    } else {
        let index = if gather { step - (s - 1) } else { step };
        (lane + g + shift - index) % g
    };
    owner as u64 * bytes
}

fn waits<E>(
    entries: &impl Entries<E>,
    stamp: Stamp,
    (grid, total): (Grid, u64),
    (gather, rank, step): (bool, u32, u32),
) -> Result<Waits, E> {
    let (prior, j) = if step > 1 {
        (gather, step - 1)
    } else if gather {
        (false, grid.steps)
    } else {
        return entries.entry(rank);
    };
    let (_, source, bytes) = ring(grid, total, on_rail(grid, prior, j), rank);
    Ok((
        PredecessorKeys::One(key(stamp, grid, prior, rank, j)),
        PredecessorKeys::One(key(stamp, grid, prior, source, j)),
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
    let grid = plan(semantic);
    let total = stages::total_bytes(semantic);
    let mut step = 1;
    while step <= grid.steps {
        let rail = on_rail(grid, gather, step);
        let (peer, _, bytes) = ring(grid, total, rail, rank);
        let start = offset(grid, gather, rail, rank, step, bytes);
        let inputs = waits(entries, stamp, (grid, total), (gather, rank, step))?;
        let pos = position(grid, gather, rank, step);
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
    let reduced = phase(flows, semantic, stamp, entries, false)?;
    phase(reduced, semantic, stamp, entries, true)
}

pub(super) fn completion(
    semantic: &CollectiveKey,
    ordinal: u64,
    rank: u32,
    dedup: bool,
    (mut local, mut inbound, mut bytes): Waits,
) -> Result<Waits, Overflow> {
    let grid = plan(semantic);
    let stamp = Stamp {
        collective: ordinal,
        duplicate_ordinal: 0,
        collective_id: ordinal,
        group_size: semantic.flow_count as u32,
    };
    let rail = on_rail(grid, true, grid.steps);
    let (_, source, size) = ring(grid, stages::total_bytes(semantic), rail, rank);
    entries::insert(&mut local, key(stamp, grid, true, rank, grid.steps), dedup);
    if entries::insert(
        &mut inbound,
        key(stamp, grid, true, source, grid.steps),
        dedup,
    ) {
        bytes = entries::add(bytes, size)?;
    }
    Ok((local, inbound, bytes))
}
