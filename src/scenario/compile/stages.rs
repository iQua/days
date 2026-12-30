//! The stages of one collective: its layout, ring chunks and owners, the stage count and the
//! expansion into stage flows.
//!
//! A ring algorithm runs `n - 1` steps per phase on every channel. In step `s` the rank at ring
//! position `p` sends to position `p + 1` the chunk owned by position `p - s + offset`, where the
//! offset is two in an all-reduce's all-gather phase and one otherwise. An all-to-all sends one
//! message per ordered pair with bytes ([`all_to_all`]) and a send/recv one message.

use days_executor::{
    CollectiveAlgorithm, CollectiveChannelPolicy, CollectiveChunkPolicy, CollectivePhase,
};

use super::{
    CollectiveKey, CollectiveStageInput, CollectiveStagePosition, FlowInput, PredecessorKeys,
    SeededAllToAll, Termination, all_to_all,
};

/// What a stage waits for: its local and inbound predecessors and the inbound bytes.
pub(super) type Waits = (PredecessorKeys, PredecessorKeys, u64);

/// The predecessors a collective's root stages take from the groups it follows.
pub(super) trait Entries<E> {
    /// The predecessors of rank `rank`'s root stages.
    fn entry(&self, rank: u32) -> Result<Waits, E>;
    /// A reduction joined to an entry exceeds the inbound byte counter.
    fn overflow(&self) -> E;
}

/// A seeded all-to-all's matrix: [`SeededAllToAll::bytes`].
pub(super) trait Matrices {
    fn bytes(&self, seeded: &SeededAllToAll, n: u64) -> Option<Vec<u64>>;
}

/// Why a collective has no layout.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LayoutError {
    /// The group size exceeds `usize`.
    Group,
    /// The seeded matrix is refused.
    Seeded,
}

/// A collective's declared total. Collective validation requires byte termination.
pub(super) fn total_bytes(semantic: &CollectiveKey) -> u64 {
    match semantic.traffic.termination {
        Termination::Bytes(total) => total,
        Termination::DurationNs(_) => panic!("collective validation requires byte termination"),
    }
}

/// `EqualRemainderLast`: the offset and size of `owner`'s chunk. The last chunk takes the
/// remainder.
pub(super) fn collective_chunk_bounds(total: u64, group_size: u64, owner: u64) -> (u64, u64) {
    let base = total / group_size;
    let offset = owner * base;
    let bytes = if owner + 1 == group_size {
        total - offset
    } else {
        base
    };
    (offset, bytes)
}

/// The owner offset of the ring recurrence: in step `s` a rank forwards the chunk its ring
/// position `s - offset` back owns.
const fn owner_offset(algorithm: CollectiveAlgorithm, phase: CollectivePhase) -> u64 {
    match (algorithm, phase) {
        (CollectiveAlgorithm::RingAllReduce, CollectivePhase::AllGather) => 2,
        _ => 1,
    }
}

/// The rank whose chunk the stage of `rank` sends in `step` on channel `channel` of a ring of `n`.
fn collective_stage_owner(
    algorithm: CollectiveAlgorithm,
    phase: CollectivePhase,
    layout: &CollectiveLayout,
    channel: usize,
    (n, rank): (u64, u32),
    step: u64,
) -> u64 {
    let position = layout.position(channel, rank) as u64;
    let owner = (position + n - step + owner_offset(algorithm, phase)) % n;
    layout.rank_at(channel, owner as u32) as u64
}

/// The number of ring phases: two for an all-reduce, one otherwise.
pub(super) const fn phase_count(algorithm: CollectiveAlgorithm) -> u32 {
    match algorithm {
        CollectiveAlgorithm::RingAllReduce => 2,
        _ => 1,
    }
}

/// Ring phase `index`: an all-reduce's reduce-scatter and then all-gather, a reduce-scatter's
/// one phase, or an all-gather's.
pub(super) const fn ring_phase(algorithm: CollectiveAlgorithm, index: u32) -> CollectivePhase {
    match algorithm {
        CollectiveAlgorithm::RingAllReduce if index == 0 => CollectivePhase::ReduceScatter,
        CollectiveAlgorithm::ReduceScatter => CollectivePhase::ReduceScatter,
        _ => CollectivePhase::AllGather,
    }
}

/// `a * b`, or `u64::MAX` if it overflows. (The extraction models `checked_mul`, not
/// `saturating_mul` or `Option::unwrap_or`.)
#[allow(clippy::manual_unwrap_or)]
fn saturating(a: u64, b: u64) -> u64 {
    match a.checked_mul(b) {
        Some(product) => product,
        None => u64::MAX,
    }
}

/// How many stages [`expand`] pushes for `semantic`, computed without expanding it, so the flow
/// table can be reserved at its exact length: a ring's phases × channels × n × (n - 1), an
/// all-to-all's ordered pairs with bytes, a send/recv's one message.
pub(super) fn collective_stage_count(semantic: &CollectiveKey, layout: &CollectiveLayout) -> u64 {
    let total = total_bytes(semantic);
    if semantic.flow_count <= 1 || total == 0 {
        return 0;
    }
    let n = semantic.flow_count;
    match semantic.algorithm {
        CollectiveAlgorithm::AllToAll => {
            assert!(n <= u32::MAX as u64, "the group size fits u32");
            all_to_all::count(&layout.pair_bytes, n as u32)
        }
        CollectiveAlgorithm::SendRecv => 1,
        CollectiveAlgorithm::Broadcast => super::broadcast::count(semantic),
        CollectiveAlgorithm::NvlsAllReduce => super::nvls::count(semantic),
        CollectiveAlgorithm::HierarchicalAllReduce => super::hierarchy::count(semantic),
        CollectiveAlgorithm::RecursiveAllReduce
        | CollectiveAlgorithm::RecursiveReduceScatter
        | CollectiveAlgorithm::RecursiveAllGather => super::recursive::count(semantic),
        CollectiveAlgorithm::TreeAllReduce => {
            let (channels, _) = super::trees::plan(semantic);
            2 * (n - 1) * channels as u64
        }
        _ => saturating(
            saturating(
                saturating(
                    phase_count(semantic.algorithm) as u64,
                    layout.channels() as u64,
                ),
                n,
            ),
            n - 1,
        ),
    }
}

/// The message structure of one collective key, computed once for its expansion and for the
/// completion sets its successors wait for. One ring in rank order (every TOML ring without
/// `channels`) is the empty layout, which allocates nothing.
pub(super) struct CollectiveLayout {
    /// A ring algorithm's channels: each a rank order; empty for one ring in `sources` order.
    pub(super) rings: Vec<Vec<u32>>,
    /// `positions[k][rank]`: the rank's position in channel `k`.
    pub(super) positions: Vec<Vec<u32>>,
    /// An all-to-all's bytes per ordered pair, row-major; zero for a pair without a message.
    pub(super) pair_bytes: Vec<u64>,
}

/// Each ring's positions by rank.
fn ring_positions(rings: &[Vec<u32>], n: usize) -> Vec<Vec<u32>> {
    let mut all = Vec::with_capacity(rings.len());
    let mut channel = 0;
    while channel < rings.len() {
        let order = &rings[channel];
        let mut positions = vec![0_u32; n];
        let mut position = 0;
        while position < order.len() {
            positions[order[position] as usize] = position as u32;
            position += 1;
        }
        all.push(positions);
        channel += 1;
    }
    all
}

/// A uniform all-to-all's bytes per ordered pair: `bytes` off the diagonal.
fn uniform_pairs(bytes: u64, n: usize) -> Vec<u64> {
    let mut pairs = vec![bytes; n * n];
    let mut rank = 0;
    while rank < n {
        pairs[rank * n + rank] = 0;
        rank += 1;
    }
    pairs
}

impl CollectiveLayout {
    /// The layout of a ring in rank order and of a send/recv.
    pub(super) const IDENTITY: Self = Self {
        rings: Vec::new(),
        positions: Vec::new(),
        pair_bytes: Vec::new(),
    };

    pub(super) fn of(
        semantic: &CollectiveKey,
        matrices: &impl Matrices,
    ) -> Result<Self, LayoutError> {
        if semantic.flow_count > usize::MAX as u64 {
            return Err(LayoutError::Group);
        }
        let n = semantic.flow_count as usize;
        let total = total_bytes(semantic);
        let mut layout = Self::IDENTITY;
        match semantic.algorithm {
            CollectiveAlgorithm::AllToAll => {
                layout.pair_bytes = match semantic.seeded() {
                    Some(seeded) => match matrices.bytes(seeded, semantic.flow_count) {
                        Some(bytes) => bytes,
                        None => return Err(LayoutError::Seeded),
                    },
                    None => uniform_pairs(total / semantic.flow_count, n),
                };
            }
            CollectiveAlgorithm::SendRecv => {}
            _ => {
                let channels = semantic.channels();
                if !channels.is_empty() {
                    layout.rings = channels.to_vec();
                    layout.positions = ring_positions(channels, n);
                }
            }
        }
        Ok(layout)
    }

    /// Whether `semantic` needs a layout of its own: channel rings, or an all-to-all's pairs.
    pub(super) fn needed(semantic: &CollectiveKey) -> bool {
        !semantic.channels().is_empty() || semantic.algorithm == CollectiveAlgorithm::AllToAll
    }

    /// A ring algorithm's channel count.
    pub(super) fn channels(&self) -> usize {
        if self.rings.is_empty() {
            1
        } else {
            self.rings.len()
        }
    }

    /// `rank`'s position on channel `channel`.
    fn position(&self, channel: usize, rank: u32) -> u32 {
        if channel < self.positions.len() {
            self.positions[channel][rank as usize]
        } else {
            rank
        }
    }

    /// The rank at `position` on channel `channel`.
    fn rank_at(&self, channel: usize, position: u32) -> u32 {
        if channel < self.rings.len() {
            self.rings[channel][position as usize]
        } else {
            position
        }
    }

    /// The rank before `rank` on channel `channel` of an `n`-rank ring.
    pub(super) fn previous(&self, channel: usize, rank: u32, n: u32) -> u32 {
        self.rank_at(channel, (self.position(channel, rank) + n - 1) % n)
    }

    /// The rank after `rank` on channel `channel` of an `n`-rank ring.
    fn next(&self, channel: usize, rank: u32, n: u32) -> u32 {
        self.rank_at(channel, (self.position(channel, rank) + 1) % n)
    }
}

/// A ring stage's chunk: `(offset, bytes)`.
pub(super) fn ring_chunk(
    semantic: &CollectiveKey,
    layout: &CollectiveLayout,
    phase: CollectivePhase,
    channel: usize,
    rank: u32,
    step: u64,
) -> (u64, u64) {
    let n = semantic.flow_count;
    let total = total_bytes(semantic);
    let owner = collective_stage_owner(semantic.algorithm, phase, layout, channel, (n, rank), step);
    match semantic.chunk {
        CollectiveChunkPolicy::UniformFloor => {
            let channels = layout.channels() as u64;
            let bytes = total / n / channels;
            ((owner * channels + channel as u64) * bytes, bytes)
        }
        _ => collective_chunk_bounds(total, n, owner),
    }
}

/// The identity every stage of one collective carries besides its position.
#[derive(Clone, Copy)]
pub(super) struct Stamp {
    /// The ordinal of the collective's key among the distinct keys.
    pub(super) collective: u64,
    pub(super) duplicate_ordinal: u64,
    pub(super) collective_id: u64,
    pub(super) group_size: u32,
}

impl Stamp {
    pub(super) fn key(self, stage: super::rendezvous::StagePlace) -> super::StageKey {
        super::StageKey::Collective {
            collective: self.collective,
            duplicate_ordinal: self.duplicate_ordinal,
            stage,
        }
    }

    pub(super) fn message(self, position: CollectiveStagePosition) -> super::StageKey {
        self.key(super::rendezvous::StagePlace::Message(position))
    }
}

/// The key of the stage at `(phase, channel, rank, step)`.
fn key(
    stamp: Stamp,
    phase: CollectivePhase,
    channel: usize,
    rank: u32,
    step: u32,
) -> super::StageKey {
    stamp.message(CollectiveStagePosition {
        phase,
        channel: channel as u32,
        rank,
        step,
    })
}

/// The stage at `position` sending `chunk` to the host `target` once `waits` are done.
pub(super) fn stage(
    semantic: &CollectiveKey,
    stamp: Stamp,
    position: CollectiveStagePosition,
    target: u64,
    (chunk_offset_bytes, chunk_bytes): (u64, u64),
    (local, inbound, inbound_predecessor_bytes): Waits,
) -> FlowInput {
    let channel_policy = match semantic.algorithm {
        CollectiveAlgorithm::AllToAll => CollectiveChannelPolicy::AllPairs,
        CollectiveAlgorithm::SendRecv => CollectiveChannelPolicy::Pair,
        CollectiveAlgorithm::RecursiveAllReduce
        | CollectiveAlgorithm::RecursiveReduceScatter
        | CollectiveAlgorithm::RecursiveAllGather => CollectiveChannelPolicy::Recursive,
        CollectiveAlgorithm::TreeAllReduce => CollectiveChannelPolicy::Tree,
        CollectiveAlgorithm::Broadcast => CollectiveChannelPolicy::Broadcast,
        CollectiveAlgorithm::NvlsAllReduce => CollectiveChannelPolicy::Nvls,
        CollectiveAlgorithm::HierarchicalAllReduce => CollectiveChannelPolicy::Hierarchy,
        _ if semantic.channels().is_empty() => CollectiveChannelPolicy::RingNext,
        _ => CollectiveChannelPolicy::Channels,
    };
    let mut traffic = semantic.traffic;
    traffic.termination = Termination::Bytes(chunk_bytes);
    FlowInput {
        key: stamp.message(position).flow_key(),
        source: semantic.sources[position.rank as usize],
        target,
        priority: semantic.priority,
        traffic,
        collective: Some(Box::new(CollectiveStageInput {
            collective_id: stamp.collective_id,
            algorithm: semantic.algorithm,
            group_size: stamp.group_size,
            declared_total_bytes: total_bytes(semantic),
            position,
            chunk_policy: semantic.chunk,
            channel_policy,
            chunk_offset_bytes,
            chunk_bytes,
            local,
            inbound,
            inbound_predecessor_bytes,
            notify_delay_ns: None,
        })),
        compute: None,
    }
}

/// The consumer of one rank's all-to-all pairs: each becomes a stage after the rank's entry.
struct Pairs<'a> {
    flows: Vec<FlowInput>,
    semantic: &'a CollectiveKey,
    stamp: Stamp,
    entry: Waits,
}

impl<E> all_to_all::Stages<E> for Pairs<'_> {
    fn send(&mut self, rank: u32, step: u32, target: u32, bytes: u64) -> Result<(), E> {
        let position = CollectiveStagePosition {
            phase: CollectivePhase::AllToAll,
            channel: 0,
            rank,
            step,
        };
        let target = self.semantic.sources[target as usize];
        let waits = (self.entry.0.clone(), self.entry.1.clone(), self.entry.2);
        let stage = stage(
            self.semantic,
            self.stamp,
            position,
            target,
            (0, bytes),
            waits,
        );
        self.flows.push(stage);
        Ok(())
    }
}

/// Appends rank `rank`'s all-to-all stages, each after the rank's entry.
fn pairs<E>(
    flows: Vec<FlowInput>,
    (semantic, layout, stamp): (&CollectiveKey, &CollectiveLayout, Stamp),
    entries: &impl Entries<E>,
    rank: u32,
) -> Result<Vec<FlowInput>, E> {
    let entry = entries.entry(rank)?;
    let mut pairs = Pairs {
        flows,
        semantic,
        stamp,
        entry,
    };
    all_to_all::sends(&layout.pair_bytes, stamp.group_size, rank, &mut pairs)?;
    Ok(pairs.flows)
}

/// Appends an all-to-all's stages by rank.
fn all_pairs<E>(
    mut flows: Vec<FlowInput>,
    plan: (&CollectiveKey, &CollectiveLayout, Stamp),
    entries: &impl Entries<E>,
) -> Result<Vec<FlowInput>, E> {
    let mut rank = 0;
    while rank < plan.2.group_size {
        flows = pairs(flows, plan, entries, rank)?;
        rank += 1;
    }
    Ok(flows)
}

/// Appends steps `2..n` of `rank` on `channel` in `phase`, each after its rank's previous step
/// (local) and the previous rank's (inbound), whose chunk it forwards.
fn later_steps(
    mut flows: Vec<FlowInput>,
    (semantic, layout, stamp): (&CollectiveKey, &CollectiveLayout, Stamp),
    (phase, channel, rank): (CollectivePhase, usize, u32),
    (previous, target): (u32, u64),
) -> Vec<FlowInput> {
    let n = stamp.group_size;
    let mut step = 2;
    while step < n {
        let chunk = ring_chunk(semantic, layout, phase, channel, rank, step as u64);
        let waits = (
            PredecessorKeys::One(key(stamp, phase, channel, rank, step - 1)),
            PredecessorKeys::One(key(stamp, phase, channel, previous, step - 1)),
            chunk.1,
        );
        let position = CollectiveStagePosition {
            phase,
            channel: channel as u32,
            rank,
            step,
        };
        flows.push(stage(semantic, stamp, position, target, chunk, waits));
        step += 1;
    }
    flows
}

/// Appends the steps of `rank` on `channel` in ring phase `phase_index`. Step one of the first
/// phase is a root, and step one of a later phase waits for the last step of the phase before.
fn ring_steps<E>(
    mut flows: Vec<FlowInput>,
    (semantic, layout, stamp): (&CollectiveKey, &CollectiveLayout, Stamp),
    entries: &impl Entries<E>,
    (phase_index, channel, rank): (u32, usize, u32),
) -> Result<Vec<FlowInput>, E> {
    let n = stamp.group_size;
    let phase = ring_phase(semantic.algorithm, phase_index);
    let previous = layout.previous(channel, rank, n);
    let target = semantic.sources[layout.next(channel, rank, n) as usize];
    if 1 < n {
        let chunk = ring_chunk(semantic, layout, phase, channel, rank, 1);
        let waits = if phase_index > 0 {
            let first = ring_phase(semantic.algorithm, phase_index - 1);
            (
                PredecessorKeys::One(key(stamp, first, channel, rank, n - 1)),
                PredecessorKeys::One(key(stamp, first, channel, previous, n - 1)),
                chunk.1,
            )
        } else {
            entries.entry(rank)?
        };
        let position = CollectiveStagePosition {
            phase,
            channel: channel as u32,
            rank,
            step: 1,
        };
        flows.push(stage(semantic, stamp, position, target, chunk, waits));
    }
    let plan = (semantic, layout, stamp);
    Ok(later_steps(
        flows,
        plan,
        (phase, channel, rank),
        (previous, target),
    ))
}

/// Appends every rank's steps on `channel` in ring phase `phase_index`.
fn ring_ranks<E>(
    mut flows: Vec<FlowInput>,
    plan: (&CollectiveKey, &CollectiveLayout, Stamp),
    entries: &impl Entries<E>,
    (phase_index, channel): (u32, usize),
) -> Result<Vec<FlowInput>, E> {
    let mut rank = 0;
    while rank < plan.2.group_size {
        flows = ring_steps(flows, plan, entries, (phase_index, channel, rank))?;
        rank += 1;
    }
    Ok(flows)
}

/// Appends every channel's stages in ring phase `phase_index`.
fn ring_channels<E>(
    mut flows: Vec<FlowInput>,
    plan: (&CollectiveKey, &CollectiveLayout, Stamp),
    entries: &impl Entries<E>,
    phase_index: u32,
) -> Result<Vec<FlowInput>, E> {
    let mut channel = 0;
    while channel < plan.1.channels() {
        flows = ring_ranks(flows, plan, entries, (phase_index, channel))?;
        channel += 1;
    }
    Ok(flows)
}

/// Appends a ring's stages by phase, channel, rank and step.
fn ring<E>(
    mut flows: Vec<FlowInput>,
    plan: (&CollectiveKey, &CollectiveLayout, Stamp),
    entries: &impl Entries<E>,
) -> Result<Vec<FlowInput>, E> {
    let mut phase_index = 0;
    while phase_index < phase_count(plan.0.algorithm) {
        flows = ring_channels(flows, plan, entries, phase_index)?;
        phase_index += 1;
    }
    Ok(flows)
}

/// Appends one collective's stages: rings per phase and channel, an all-to-all's ordered pairs,
/// or a send/recv's one message. Only a collective of at least two ranks and one byte has stages.
pub(super) fn expand<E>(
    mut flows: Vec<FlowInput>,
    (semantic, layout, stamp): (&CollectiveKey, &CollectiveLayout, Stamp),
    entries: &impl Entries<E>,
) -> Result<Vec<FlowInput>, E> {
    if semantic.flow_count <= 1 || total_bytes(semantic) == 0 {
        return Ok(flows);
    }
    let plan = (semantic, layout, stamp);
    match semantic.algorithm {
        CollectiveAlgorithm::AllToAll => all_pairs(flows, plan, entries),
        CollectiveAlgorithm::SendRecv => {
            let entry = entries.entry(0)?;
            let position = CollectiveStagePosition {
                phase: CollectivePhase::SendRecv,
                channel: 0,
                rank: 0,
                step: 1,
            };
            let chunk = (0, total_bytes(semantic));
            flows.push(stage(
                semantic,
                stamp,
                position,
                semantic.sources[1],
                chunk,
                entry,
            ));
            Ok(flows)
        }
        CollectiveAlgorithm::RecursiveAllReduce
        | CollectiveAlgorithm::RecursiveReduceScatter
        | CollectiveAlgorithm::RecursiveAllGather => {
            super::recursive::expand(flows, semantic, stamp, entries)
        }
        CollectiveAlgorithm::HierarchicalAllReduce => {
            super::hierarchy::expand(flows, semantic, stamp, entries)
        }
        CollectiveAlgorithm::NvlsAllReduce => super::nvls::expand(flows, semantic, stamp, entries),
        CollectiveAlgorithm::Broadcast => super::broadcast::expand(flows, semantic, stamp, entries),
        CollectiveAlgorithm::TreeAllReduce => super::trees::expand(flows, semantic, stamp, entries),
        _ => ring(flows, plan, entries),
    }
}
