//! The collective partition check: every stage of a collective is recorded once ([`observe`]),
//! then its record is judged against the partition its algorithm and policies prescribe
//! ([`judge`]).
//!
//! One ring under `EqualRemainderLast`: each owner's chunk is `EqualRemainderLast` of the declared
//! total and is propagated by `n - 1` stages per phase. Rings under `UniformFloor` (one or several
//! channels): every message is `floor(floor(S / n) / c)` bytes and each of the `c` channels has
//! `n (n - 1)` stages per phase. A uniform all-to-all has `n (n - 1)` messages of `floor(S / n)`;
//! a seeded one at most that many; a send/recv one message of `S`.

use crate::{
    CollectiveAlgorithm as Algorithm, CollectiveChannelPolicy as Channels,
    CollectiveChunkPolicy as Chunk, CollectivePhase as Phase, CollectiveStageIdentity,
};

/// A collective's metadata, as its first recorded stage declares it.
#[derive(Clone, Copy)]
pub(super) struct Shape {
    pub(super) algorithm: Algorithm,
    pub(super) group_size: u32,
    pub(super) declared_total_bytes: u64,
    pub(super) chunk_policy: Chunk,
    pub(super) channel_policy: Channels,
}

/// What one collective's stages have recorded so far (`BTreeMap`s and a `BTreeSet`).
pub(super) trait Tally {
    /// Counts one more stage on `channel`.
    fn stage(&mut self, channel: u32);
    /// Records a stage's chunk size.
    fn size(&mut self, bytes: u64);
    /// The chunk bounds recorded for `owner`, if any.
    fn bounds(&self, owner: u32) -> Option<(u64, u64)>;
    /// Records `owner`'s chunk bounds and one more propagation of it; `false` past `u64`.
    fn propagate(&mut self, owner: u32, bounds: (u64, u64)) -> bool;
}

/// Why a stage cannot be recorded.
pub(super) enum Unrecorded {
    /// Its metadata differs from its collective's.
    Metadata,
    /// Its owner's chunk has other bounds in an earlier stage.
    Bounds(u32),
    /// Its owner's propagation count exceeds `u64`.
    Copies,
}

/// Whether a stage's metadata is its collective's.
pub(super) fn same(shape: &Shape, stage: &CollectiveStageIdentity) -> bool {
    shape.algorithm as u8 == stage.algorithm as u8
        && shape.group_size == stage.group_size
        && shape.declared_total_bytes == stage.declared_total_bytes
        && shape.chunk_policy as u8 == stage.chunk_policy as u8
        && shape.channel_policy as u8 == stage.channel_policy as u8
}

/// One ring under `EqualRemainderLast`, which is checked by owner.
pub(super) fn one_ring(shape: &Shape) -> bool {
    matches!(shape.chunk_policy, Chunk::EqualRemainderLast)
        && matches!(shape.channel_policy, Channels::RingNext)
}

/// The owner of the block a ring stage forwards: offset two in an all-reduce's all-gather, one
/// otherwise. Stage validation keeps `1 <= step < group_size`.
pub(super) fn owner(stage: &CollectiveStageIdentity) -> u32 {
    let group_size = stage.group_size as u64;
    let offset = match (stage.algorithm, stage.phase) {
        (Algorithm::RingAllReduce, Phase::AllGather) => 2,
        _ => 1,
    };
    ((stage.rank as u64 + group_size - stage.step as u64 + offset) % group_size) as u32
}

/// Records one stage of the collective whose metadata is `shape`: its channel and size, or, on
/// one ring under `EqualRemainderLast`, its owner's chunk bounds and one more propagation.
pub(super) fn observe(
    shape: &Shape,
    stage: &CollectiveStageIdentity,
    tally: &mut impl Tally,
) -> Result<(), Unrecorded> {
    if !same(shape, stage) {
        return Err(Unrecorded::Metadata);
    }
    if !one_ring(shape) {
        tally.stage(stage.channel);
        tally.size(stage.chunk_bytes);
        return Ok(());
    }
    let owner = owner(stage);
    let bounds = (stage.chunk_offset_bytes, stage.chunk_bytes);
    if let Some(expected) = tally.bounds(owner) {
        if expected.0 != bounds.0 || expected.1 != bounds.1 {
            return Err(Unrecorded::Bounds(owner));
        }
    }
    if !tally.propagate(owner, bounds) {
        return Err(Unrecorded::Copies);
    }
    Ok(())
}

/// One collective's record, as the judge reads it.
pub(super) trait Summary {
    /// The number of channels with stages.
    fn channels(&self) -> u64;
    /// Whether the channels with stages are exactly `0 .. channels`.
    fn contiguous(&self) -> bool;
    /// The number of stages over all channels.
    fn stages(&self) -> u64;
    /// Whether every channel has `count` stages.
    fn every_channel(&self, count: u64) -> bool;
    /// Whether every recorded chunk size is `bytes`.
    fn every_size(&self, bytes: u64) -> bool;
    /// The number of owners with chunk bounds.
    fn owners(&self) -> u64;
    /// The number of owners with propagations.
    fn copied(&self) -> u64;
    /// Whether every owner was propagated `copies` times.
    fn every_copy(&self, copies: u64) -> bool;
    /// The chunk bounds of `owner`, if any.
    fn bounds_of(&self, owner: u32) -> Option<(u64, u64)>;
}

/// Why a collective's record is not its partition.
pub(super) enum Unpartitioned {
    /// An all-to-all that does not send each ordered pair its floor share.
    Pairs,
    /// A send/recv that is not one message of its declared size.
    Message,
    /// A `UniformFloor` ring that does not send every channel its messages.
    Channels,
    /// One ring that does not propagate every owner exactly this many times.
    Owners(u64),
    /// One ring whose chunk at this owner is not its `EqualRemainderLast` share.
    Total(u32),
}

/// An all-to-all sends at most one message per ordered pair, on one channel; a uniform one sends
/// every pair its floor share.
fn all_to_all(
    shape: &Shape,
    summary: &impl Summary,
    n: u64,
    total: u64,
) -> Result<(), Unpartitioned> {
    let stages = summary.stages();
    let pairs = n * (n - 1);
    let uniform = matches!(shape.chunk_policy, Chunk::UniformFloor);
    if summary.channels() != 1
        || stages > pairs
        || uniform && (stages != pairs || !summary.every_size(total / n))
    {
        return Err(Unpartitioned::Pairs);
    }
    Ok(())
}

/// A send/recv is one message of the declared size.
fn send_recv(summary: &impl Summary, total: u64) -> Result<(), Unpartitioned> {
    if summary.stages() != 1 || !summary.every_size(total) {
        return Err(Unpartitioned::Message);
    }
    Ok(())
}

/// Rings under `UniformFloor`: every channel `0 .. c` sends `phases n (n - 1)` messages of
/// `floor(floor(S / n) / c)` bytes, and one ring in rank order is one channel.
fn uniform_floor(
    shape: &Shape,
    summary: &impl Summary,
    (n, phases, total): (u64, u64, u64),
) -> Result<(), Unpartitioned> {
    let channels = summary.channels();
    let divisor = if channels == 0 { 1 } else { channels };
    let bytes = total / n / divisor;
    if !summary.contiguous()
        || matches!(shape.channel_policy, Channels::RingNext) && channels != 1
        || !summary.every_channel(phases * n * (n - 1))
        || !summary.every_size(bytes)
    {
        return Err(Unpartitioned::Channels);
    }
    Ok(())
}

/// One ring under `EqualRemainderLast`: every owner `0 .. n` propagated `phases (n - 1)` times
/// with its `EqualRemainderLast` chunk.
fn owners(
    summary: &impl Summary,
    (n, phases, total): (u64, u64, u64),
) -> Result<(), Unpartitioned> {
    let copies = phases * (n - 1);
    if summary.owners() != n || summary.copied() != n || !summary.every_copy(copies) {
        return Err(Unpartitioned::Owners(copies));
    }
    owner_loop(summary, n, total, 0)
}

/// Each owner's chunk, `EqualRemainderLast` of `total` over `n`, from `owner` on.
fn owner_loop(summary: &impl Summary, n: u64, total: u64, owner: u32) -> Result<(), Unpartitioned> {
    let base = total / n;
    let mut owner = owner;
    while (owner as u64) < n {
        let offset = owner as u64 * base;
        let bytes = if owner as u64 + 1 == n {
            total - offset
        } else {
            base
        };
        match summary.bounds_of(owner) {
            Some(bounds) => {
                if bounds.0 != offset || bounds.1 != bytes {
                    return Err(Unpartitioned::Total(owner));
                }
            }
            None => return Err(Unpartitioned::Total(owner)),
        }
        owner += 1;
    }
    Ok(())
}

/// Judges one collective's record against its partition.
pub(super) fn judge(shape: &Shape, summary: &impl Summary) -> Result<(), Unpartitioned> {
    let n = shape.group_size as u64;
    let phases = match shape.algorithm {
        Algorithm::RingAllReduce => 2,
        _ => 1,
    };
    let total = shape.declared_total_bytes;
    match shape.algorithm {
        Algorithm::AllToAll => all_to_all(shape, summary, n, total),
        Algorithm::SendRecv => send_recv(summary, total),
        _ => {
            if matches!(shape.chunk_policy, Chunk::UniformFloor) {
                uniform_floor(shape, summary, (n, phases, total))
            } else {
                owners(summary, (n, phases, total))
            }
        }
    }
}
