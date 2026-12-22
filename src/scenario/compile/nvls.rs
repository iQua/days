//! One NVLS channel on a rail server. A stripe uses ordinary notifications
//! in each direction. The reduction is a private local compute stage in
//! the head's unused contribution slot. No self message or routed traffic.

use std::num::NonZeroU64;

use days_executor::nvls::{self, Slot};
use days_executor::{CollectiveAlgorithm, CollectivePhase};

use super::entries::{self, Overflow};
use super::stages::{self, Entries, Stamp, Waits};
use super::{
    CollectiveKey, CollectiveShapeKey, CollectiveStagePosition, CompileError, ComputeStageInput,
    FlowInput, FlowKey, PredecessorKeys, StageKey, Termination, TopologyProfile, TrafficKey,
    TrafficKind,
};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Plan {
    pub(super) heads: Vec<u32>,
    pub(super) chunk: u64,
    pub(super) reduce: u64,
    stripes: u32,
    slots: Vec<Slot>,
}

/// Check even a declaration set with no members.
pub(super) fn options(
    algorithm: CollectiveAlgorithm,
    heads: Option<&[u32]>,
    chunk: Option<NonZeroU64>,
    reduce: Option<NonZeroU64>,
) -> Result<(), CompileError> {
    if algorithm == CollectiveAlgorithm::NvlsAllReduce {
        if heads.is_none() || chunk.is_none() || reduce.is_none() {
            return Err(CompileError::Invalid(
                "NvlsAllReduce requires nvls_heads, nvls_chunk_bytes and reduce_ns".into(),
            ));
        }
    } else if heads.is_some() || chunk.is_some() || reduce.is_some() {
        return Err(CompileError::Invalid(
            "nvls_heads, nvls_chunk_bytes and reduce_ns require NvlsAllReduce".into(),
        ));
    }
    Ok(())
}

pub(super) fn shape(
    key: &mut CollectiveKey,
    heads: Vec<u32>,
    chunk: NonZeroU64,
    reduce: NonZeroU64,
) -> Result<(), CompileError> {
    let total = stages::total_bytes(key);
    let (chunk, reduce) = (chunk.get(), reduce.get());
    if !nvls::fits(key.flow_count, total, heads.len() as u64, chunk, reduce) {
        return Err(CompileError::Invalid(
            "NvlsAllReduce needs two or more ranks, a nonempty head list, positive bytes and a stage count within u32".into(),
        ));
    }
    let stripes = nvls::count(total, heads.len() as u32, chunk) as u32;
    key.shape = Some(Box::new(CollectiveShapeKey::Nvls(Box::new(Plan {
        heads,
        chunk,
        reduce,
        stripes,
        slots: Vec::new(),
    }))));
    Ok(())
}

/// Only allocate the rank bitmap after the ordinary participant check.
pub(super) fn place(key: &mut CollectiveKey, profile: TopologyProfile) -> Result<(), CompileError> {
    let TopologyProfile::Rail(rail) = profile else {
        return Err(CompileError::Invalid(
            "NvlsAllReduce requires a rail topology".into(),
        ));
    };
    let total = stages::total_bytes(key);
    let Some(CollectiveShapeKey::Nvls(p)) = key.shape.as_deref_mut() else {
        unreachable!("missing NVLS shape")
    };
    let width = rail.gpus_per_server;
    if rail.nvlink_rate_bps == 0 || !nvls::placed(&key.sources, width) {
        return Err(CompileError::Invalid(
            "NvlsAllReduce requires one server with a positive NVLink rate".into(),
        ));
    }
    if !nvls::distinct(&p.heads, key.flow_count as u32) {
        return Err(CompileError::Invalid(
            "nvls_heads must be distinct zero-based source ranks".into(),
        ));
    }
    if width.checked_add(p.stripes - 1).is_none() {
        return Err(CompileError::Invalid("NVLS channel exceeds u32".into()));
    }
    p.slots = nvls::slots(
        total,
        &p.heads,
        p.chunk,
        p.reduce,
        width,
        rail.nvlink_rate_bps,
        p.stripes,
    )
    .ok_or_else(|| CompileError::Invalid("NVLS timer exceeds u64".into()))?;
    Ok(())
}

fn plan(key: &CollectiveKey) -> &Plan {
    let Some(shape) = &key.shape else {
        panic!("missing NVLS")
    };
    let CollectiveShapeKey::Nvls(p) = &**shape else {
        panic!("missing NVLS")
    };
    p
}

pub(super) fn count(key: &CollectiveKey) -> u64 {
    plan(key).stripes as u64 * (2 * key.flow_count - 1)
}

/// Both legs use the one-based index of the peer among nonheads.
fn step(head: u32, rank: u32) -> u32 {
    if rank < head { rank + 1 } else { rank }
}

fn gather(s: Slot, rank: u32) -> CollectiveStagePosition {
    CollectiveStagePosition {
        phase: CollectivePhase::Reduce,
        channel: s.channel,
        rank,
        step: if rank == s.head {
            1
        } else {
            step(s.head, rank)
        },
    }
}

fn deliver(s: Slot, step: u32) -> CollectiveStagePosition {
    CollectiveStagePosition {
        phase: CollectivePhase::Broadcast,
        channel: s.channel,
        rank: s.head,
        step,
    }
}

fn key(stamp: Stamp, stage: CollectiveStagePosition) -> StageKey {
    StageKey::Collective {
        collective: stamp.collective,
        duplicate_ordinal: stamp.duplicate_ordinal,
        stage,
    }
}

fn inputs(stamp: Stamp, s: Slot, mut inbound: PredecessorKeys) -> PredecessorKeys {
    let mut r = 0;
    while r < stamp.group_size {
        if r != s.head {
            entries::push(&mut inbound, key(stamp, gather(s, r)));
        }
        r += 1;
    }
    inbound
}

// The pinned extractor needs explicit option branches here.
#[allow(clippy::question_mark)]
fn reduction(
    stamp: Stamp,
    s: Slot,
    j: u32,
    host: u64,
    (local, inbound, bytes): Waits,
) -> Option<FlowInput> {
    let Some(demand) = s.chunk.1.checked_mul((stamp.group_size - 1) as u64) else {
        return None;
    };
    let Some(inbound_predecessor_bytes) = bytes.checked_add(demand) else {
        return None;
    };
    Some(FlowInput {
        key: FlowKey::CollectiveStage {
            collective: stamp.collective,
            duplicate_ordinal: stamp.duplicate_ordinal,
            stage: gather(s, s.head),
        },
        source: host,
        target: host,
        priority: 0,
        traffic: TrafficKey {
            initial_delay_ns: 0,
            interval_ns: s.duration,
            packet_size_bytes: 0,
            termination: Termination::Bytes(0),
            kind: TrafficKind::Constant,
        },
        collective: None,
        compute: Some(Box::new(ComputeStageInput {
            compute_id: (1_u64 << 62) + stamp.collective_id * (1_u64 << 32) + j as u64,
            group_size: 1,
            rank: 0,
            duration_ns: s.duration,
            local,
            inbound: inputs(stamp, s, inbound),
            inbound_predecessor_bytes,
        })),
    })
}

fn collect<E>(
    mut flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    j: u32,
    entries: &impl Entries<E>,
) -> Result<Vec<FlowInput>, E> {
    let p = plan(semantic);
    let s = p.slots[j as usize];
    let host = semantic.sources[s.head as usize];
    let mut rank = 0;
    while rank < stamp.group_size {
        let waits = entries.entry(rank)?;
        if rank == s.head {
            let Some(timer) = reduction(stamp, s, j, host, waits) else {
                return Err(entries.overflow());
            };
            flows.push(timer);
        } else {
            flows.push(stages::stage(
                semantic,
                stamp,
                gather(s, rank),
                host,
                s.chunk,
                waits,
            ));
        }
        rank += 1;
    }
    Ok(flows)
}

/// Fan-out is one local dependency per recipient, all on the same timer.
fn distribute(
    mut flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    s: Slot,
) -> Vec<FlowInput> {
    let mut rank = 0;
    while rank < stamp.group_size {
        if rank != s.head {
            let local = PredecessorKeys::One(key(stamp, gather(s, s.head)));
            flows.push(stages::stage(
                semantic,
                stamp,
                deliver(s, step(s.head, rank)),
                semantic.sources[rank as usize],
                s.chunk,
                (local, PredecessorKeys::None, 0),
            ));
        }
        rank += 1;
    }
    flows
}

pub(super) fn expand<E>(
    mut flows: Vec<FlowInput>,
    semantic: &CollectiveKey,
    stamp: Stamp,
    entries: &impl Entries<E>,
) -> Result<Vec<FlowInput>, E> {
    let p = plan(semantic);
    let mut j = 0;
    while j < p.stripes {
        flows = collect(flows, semantic, stamp, j, entries)?;
        j += 1;
    }
    j = 0;
    while j < p.stripes {
        let s = p.slots[j as usize];
        flows = distribute(flows, semantic, stamp, s);
        j += 1;
    }
    Ok(flows)
}

fn sent(stamp: Stamp, s: Slot, dedup: bool, mut local: PredecessorKeys) -> PredecessorKeys {
    let mut i = 1;
    while i < stamp.group_size {
        entries::insert(&mut local, key(stamp, deliver(s, i)), dedup);
        i += 1;
    }
    local
}

/// The multicast dominates all contributions and the timer. Gate a
/// successor only on its final sends and inbound multicast receipts.
pub(super) fn completion(
    semantic: &CollectiveKey,
    ordinal: u64,
    rank: u32,
    dedup: bool,
    (mut local, mut inbound, mut bytes): Waits,
) -> Result<Waits, Overflow> {
    let p = plan(semantic);
    let stamp = Stamp {
        collective: ordinal,
        duplicate_ordinal: 0,
        collective_id: ordinal,
        group_size: semantic.flow_count as u32,
    };
    let mut j = 0;
    while j < p.stripes {
        let s = p.slots[j as usize];
        if rank == s.head {
            local = sent(stamp, s, dedup, local);
        } else {
            let message = key(stamp, deliver(s, step(s.head, rank)));
            if entries::insert(&mut inbound, message, dedup) {
                bytes = entries::add(bytes, s.chunk.1)?;
            }
        }
        j += 1;
    }
    Ok((local, inbound, bytes))
}
