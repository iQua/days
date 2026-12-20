//! Admission of one collective declaration: its endpoints, byte total, chunk policy, ring
//! channels and seeded sizes, and its participants among the configured hosts.
//!
//! `compile.rs` reads the declaration, validates its traffic and words each [`Rejection`]. A ring
//! channel lists hosts; admission stores it as the order of their ranks, a rank being a position
//! in `sources`. Omitted sources stand for every configured host in ascending order, and an
//! omitted ring's sinks for the next rank's host.

use days_executor::{CollectiveAlgorithm, CollectiveChunkPolicy};

use super::{CollectiveKey, CollectiveShapeKey, SeededAllToAll, Termination, TrafficKey, stages};

/// Why admission refuses a collective declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Rejection {
    /// `flow_count` is zero, below two for an all-reduce, or not two for a send/recv.
    Count,
    /// `sources` or `sinks` is an explicitly empty list.
    EmptyList,
    /// An all-to-all or a send/recv lists `sinks`.
    Sinks,
    /// A send/recv does not list two sources.
    SendRecvSources,
    /// An all-to-all's or a send/recv's sources are not `flow_count` hosts.
    SourcesCount,
    /// A ring with channels lacks `flow_count` sources, or lists sinks.
    ChannelEndpoints,
    /// A ring without channels lists only one of `sources` and `sinks`.
    BothOrNeither,
    /// A ring without channels lists other than `flow_count` sources or sinks.
    EachCount,
    /// The sink of rank `.0` is not the next rank's source.
    RingNext(usize),
    /// The traffic stops after a duration, not a byte count.
    Duration,
    /// An all-reduce of fewer bytes than ranks.
    AllReduceBytes,
    /// Fewer bytes than ranks.
    TooFewBytes,
    /// The algorithm takes no such chunk policy.
    Chunk,
    /// `channels` on an all-to-all or a send/recv.
    NotRing,
    /// `channels` without `sources`, or with `sinks`.
    ChannelSources,
    /// `channels` lists no ring.
    NoRing,
    /// A channel does not order exactly the sources.
    ChannelMembers,
    /// Several channels without `UniformFloor`.
    SeveralChannels,
    /// Seeded sizes on another algorithm than an all-to-all.
    SeededAlgorithm,
    /// The seeded table is refused.
    Seeded(SeededRejection),
    /// A message would carry no byte.
    EmptyMessage,
    /// Omitted sources, but `flow_count` is not the configured host count.
    HostCount,
    /// A participant is not a configured host.
    Participant(u64),
    /// The sources repeat a host.
    Unique,
}

/// Why the seeded table is refused ([`SeededAllToAll::admission`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SeededRejection {
    Experts,
    Choices,
    Size,
}

/// The declared chunk policy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DeclaredChunk {
    EqualRemainderLast,
    UniformFloor,
    /// Any other name, which no algorithm takes.
    Other,
}

/// The library calls admission makes: sorting, the seeded table's own admission and the
/// configured hosts.
pub(super) trait Tools {
    /// `hosts` in ascending order.
    fn sorted(&self, hosts: &[u64]) -> Vec<u64>;
    /// [`SeededAllToAll::admission`] for `n` ranks and `total` bytes.
    fn seeded(&self, seeded: &SeededAllToAll, n: u64, total: u64) -> Result<(), SeededRejection>;
    /// The number of configured hosts.
    fn host_count(&self) -> u64;
    /// The configured hosts, ascending.
    fn hosts(&self) -> Vec<u64>;
    /// Whether `host` is a configured host.
    fn is_host(&self, host: u64) -> bool;
    /// Whether `hosts` has no repeated entry.
    fn distinct(&self, hosts: &[u64]) -> bool;
}

/// Whether `algorithm` runs on rings (and so has channels and ring sinks).
pub(super) const fn is_ring(algorithm: CollectiveAlgorithm) -> bool {
    matches!(
        algorithm,
        CollectiveAlgorithm::RingAllReduce
            | CollectiveAlgorithm::AllGather
            | CollectiveAlgorithm::ReduceScatter
    )
}

/// The rank-count and endpoint-list rules of a declaration with `flow_count` ranks.
pub(super) fn endpoints(
    algorithm: CollectiveAlgorithm,
    flow_count: u64,
    sources: Option<&[u64]>,
    sinks: Option<&[u64]>,
    has_channels: bool,
) -> Result<(), Rejection> {
    count(algorithm, flow_count)?;
    // Only omission selects every host. An explicitly empty list is not a permutation of a
    // positive number of ranks.
    let sources = listed(sources)?;
    let sinks = listed(sinks)?;
    lists(algorithm, flow_count, (sources, sinks), has_channels)?;
    if is_ring(algorithm) && !has_channels && !sources.is_empty() {
        ring_order(sources, sinks)?;
    }
    Ok(())
}

/// At least one rank, two for an all-reduce, exactly two for a send/recv.
fn count(algorithm: CollectiveAlgorithm, flow_count: u64) -> Result<(), Rejection> {
    let (least, most) = match algorithm {
        CollectiveAlgorithm::RingAllReduce => (2, u64::MAX),
        CollectiveAlgorithm::SendRecv => (2, 2),
        _ => (1, u64::MAX),
    };
    if flow_count < least || flow_count > most {
        Err(Rejection::Count)
    } else {
        Ok(())
    }
}

/// A list as written, empty when omitted; a list written empty is refused.
fn listed(list: Option<&[u64]>) -> Result<&[u64], Rejection> {
    match list {
        None => Ok(&[]),
        Some(list) => {
            if list.is_empty() {
                Err(Rejection::EmptyList)
            } else {
                Ok(list)
            }
        }
    }
}

/// Which lists each algorithm takes, and their lengths.
fn lists(
    algorithm: CollectiveAlgorithm,
    flow_count: u64,
    (sources, sinks): (&[u64], &[u64]),
    has_channels: bool,
) -> Result<(), Rejection> {
    let n = flow_count as usize;
    if !is_ring(algorithm) {
        if !sinks.is_empty() {
            return Err(Rejection::Sinks);
        }
        if matches!(algorithm, CollectiveAlgorithm::SendRecv) && sources.len() != 2 {
            return Err(Rejection::SendRecvSources);
        }
        if !sources.is_empty() && sources.len() != n {
            return Err(Rejection::SourcesCount);
        }
        return Ok(());
    }
    if has_channels {
        // Ring channels replace `sinks`; `shape` checks them against the sources.
        if sources.len() != n || !sinks.is_empty() {
            return Err(Rejection::ChannelEndpoints);
        }
        return Ok(());
    }
    if sources.is_empty() != sinks.is_empty() {
        return Err(Rejection::BothOrNeither);
    }
    if !sources.is_empty() && (sources.len() != n || sinks.len() != n) {
        return Err(Rejection::EachCount);
    }
    Ok(())
}

/// Every sink is the next rank's source.
fn ring_order(sources: &[u64], sinks: &[u64]) -> Result<(), Rejection> {
    let mut rank = 0;
    while rank < sources.len() {
        if sinks[rank] != sources[(rank + 1) % sources.len()] {
            return Err(Rejection::RingNext(rank));
        }
        rank += 1;
    }
    Ok(())
}

/// The key of a declaration whose endpoints [`endpoints`] admits, once its traffic is
/// validated: byte termination is required, and an all-reduce needs a byte per rank.
pub(super) fn key(
    (algorithm, flow_count): (CollectiveAlgorithm, u64),
    (sources, sinks): (Vec<u64>, Vec<u64>),
    priority: u8,
    traffic: TrafficKey,
) -> Result<CollectiveKey, Rejection> {
    let total = match traffic.termination {
        Termination::Bytes(total) => total,
        Termination::DurationNs(_) => return Err(Rejection::Duration),
    };
    if matches!(algorithm, CollectiveAlgorithm::RingAllReduce) && total < flow_count {
        return Err(Rejection::AllReduceBytes);
    }
    Ok(CollectiveKey {
        issue_order: 0,
        algorithm,
        flow_count,
        sources,
        sinks,
        priority,
        traffic,
        name: None,
        after: None,
        shape: None,
        chunk: CollectiveChunkPolicy::EqualRemainderLast,
    })
}

/// Whether `a` and `b` are the same list.
fn same(a: &[u64], b: &[u64]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut index = 0;
    while index < a.len() {
        if a[index] != b[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// The position of `host` in `sources`; the caller checked that it is one.
fn rank_of(sources: &[u64], host: u64) -> usize {
    let mut rank = 0;
    while rank < sources.len() {
        if sources[rank] == host {
            return rank;
        }
        rank += 1;
    }
    panic!("a channel member is a source")
}

/// A channel as the order of its hosts' ranks.
fn rank_order(sources: &[u64], ring: &[u64]) -> Vec<u32> {
    let mut order = Vec::with_capacity(ring.len());
    let mut index = 0;
    while index < ring.len() {
        let rank = rank_of(sources, ring[index]);
        assert!(rank <= u32::MAX as usize, "the group size fits u32");
        order.push(rank as u32);
        index += 1;
    }
    order
}

/// Every channel as a rank order, each checked to order exactly the sources.
fn rank_orders(
    sources: &[u64],
    channels: &[Vec<u64>],
    tools: &impl Tools,
) -> Result<Vec<Vec<u32>>, Rejection> {
    let sorted = tools.sorted(sources);
    let mut rings = Vec::with_capacity(channels.len());
    let mut channel = 0;
    while channel < channels.len() {
        let ring = &channels[channel];
        if !same(&tools.sorted(ring), &sorted) {
            return Err(Rejection::ChannelMembers);
        }
        rings.push(rank_order(sources, ring));
        channel += 1;
    }
    Ok(rings)
}

/// Attaches ring channels, the chunk policy and seeded all-to-all sizes, and requires at least
/// one byte per message. The AICB adapter applies SimAI's size clamps and skips empty rings.
pub(super) fn shape(
    key: &mut CollectiveKey,
    channels: Option<Vec<Vec<u64>>>,
    chunk: Option<DeclaredChunk>,
    seeded: Option<SeededAllToAll>,
    tools: &impl Tools,
) -> Result<(), Rejection> {
    let n = key.flow_count;
    let total = stages::total_bytes(key);
    if too_few(key.algorithm, (total, n), seeded.is_some()) {
        return Err(Rejection::TooFewBytes);
    }
    key.chunk = policy(key.algorithm, chunk)?;
    if let Some(channels) = channels {
        attach_channels(key, channels, tools)?;
    }
    if let Some(seeded) = seeded {
        attach_seeded(key, seeded, tools)?;
    }
    if n > 1 && message(key, total) == 0 {
        return Err(Rejection::EmptyMessage);
    }
    Ok(())
}

/// Whether `total` bytes are fewer than the `n` ranks. Sparse seeded matrices omit empty pairs:
/// only their matrix determines pair sizes.
fn too_few(algorithm: CollectiveAlgorithm, (total, n): (u64, u64), seeded: bool) -> bool {
    let sparse = matches!(algorithm, CollectiveAlgorithm::AllToAll) && seeded;
    total < n && !sparse
}

/// The chunk policy: the algorithm's default, or a declared policy it takes.
fn policy(
    algorithm: CollectiveAlgorithm,
    chunk: Option<DeclaredChunk>,
) -> Result<CollectiveChunkPolicy, Rejection> {
    let ring = is_ring(algorithm);
    match chunk {
        None => Ok(match algorithm {
            CollectiveAlgorithm::AllToAll => CollectiveChunkPolicy::UniformFloor,
            _ => CollectiveChunkPolicy::EqualRemainderLast,
        }),
        Some(DeclaredChunk::EqualRemainderLast) if ring => {
            Ok(CollectiveChunkPolicy::EqualRemainderLast)
        }
        Some(DeclaredChunk::UniformFloor)
            if !matches!(algorithm, CollectiveAlgorithm::SendRecv) =>
        {
            Ok(CollectiveChunkPolicy::UniformFloor)
        }
        Some(_) => Err(Rejection::Chunk),
    }
}

/// Attaches a ring's channels as rank orders.
fn attach_channels(
    key: &mut CollectiveKey,
    channels: Vec<Vec<u64>>,
    tools: &impl Tools,
) -> Result<(), Rejection> {
    if !is_ring(key.algorithm) {
        return Err(Rejection::NotRing);
    }
    if !key.sinks.is_empty() || key.sources.is_empty() {
        return Err(Rejection::ChannelSources);
    }
    if channels.is_empty() {
        return Err(Rejection::NoRing);
    }
    let rings = rank_orders(&key.sources, &channels, tools)?;
    if rings.len() > 1 && !matches!(key.chunk, CollectiveChunkPolicy::UniformFloor) {
        return Err(Rejection::SeveralChannels);
    }
    match &mut key.shape {
        Some(shape) => shape.channels = rings,
        None => {
            key.shape = Some(Box::new(CollectiveShapeKey {
                channels: rings,
                seeded: None,
            }));
        }
    }
    Ok(())
}

/// Attaches an all-to-all's seeded sizes.
fn attach_seeded(
    key: &mut CollectiveKey,
    seeded: SeededAllToAll,
    tools: &impl Tools,
) -> Result<(), Rejection> {
    if !matches!(key.algorithm, CollectiveAlgorithm::AllToAll) {
        return Err(Rejection::SeededAlgorithm);
    }
    if let Err(refusal) = tools.seeded(&seeded, key.flow_count, stages::total_bytes(key)) {
        return Err(Rejection::Seeded(refusal));
    }
    key.chunk = CollectiveChunkPolicy::Seeded;
    match &mut key.shape {
        Some(shape) => shape.seeded = Some(seeded),
        None => {
            key.shape = Some(Box::new(CollectiveShapeKey {
                channels: Vec::new(),
                seeded: Some(seeded),
            }));
        }
    }
    Ok(())
}

/// The channel count of a shaped key: its channels, or one ring.
pub(super) fn channel_count(key: &CollectiveKey) -> u64 {
    let channels = key.channels().len();
    if channels == 0 { 1 } else { channels as u64 }
}

/// The size every message of a shaped key carries at least.
fn message(key: &CollectiveKey, total: u64) -> u64 {
    let n = key.flow_count;
    match (key.algorithm, key.chunk) {
        (CollectiveAlgorithm::SendRecv, _) => total,
        (_, CollectiveChunkPolicy::Seeded) => 1,
        (CollectiveAlgorithm::AllToAll, _) => total / n,
        (_, CollectiveChunkPolicy::UniformFloor) => total / n / channel_count(key),
        _ => total / n,
    }
}

/// Whether `hosts` ascends strictly.
fn ascending(hosts: &[u64]) -> bool {
    let mut index = 1;
    while index < hosts.len() {
        if hosts[index - 1] >= hosts[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// The ring-next sinks of `sources`: each rank's successor, the first after the last.
fn ring_next(sources: &[u64]) -> Vec<u64> {
    let mut sinks = Vec::with_capacity(sources.len());
    let mut rank = 1;
    while rank < sources.len() {
        sinks.push(sources[rank]);
        rank += 1;
    }
    sinks.push(sources[0]);
    sinks
}

/// The first participant of `hosts` that is not a configured host.
fn foreign(hosts: &[u64], tools: &impl Tools) -> Option<u64> {
    let mut index = 0;
    while index < hosts.len() {
        if !tools.is_host(hosts[index]) {
            return Some(hosts[index]);
        }
        index += 1;
    }
    None
}

/// Resolves omitted sources to every configured host (and an omitted ring's sinks to the next
/// rank's), and requires explicit participants to be distinct configured hosts. Explicit rings
/// already have a checked successor list or channel permutation.
pub(super) fn participants(key: &mut CollectiveKey, tools: &impl Tools) -> Result<(), Rejection> {
    if key.sources.is_empty() {
        if tools.host_count() != key.flow_count {
            return Err(Rejection::HostCount);
        }
        key.sources = tools.hosts();
        if is_ring(key.algorithm) {
            key.sinks = ring_next(&key.sources);
        }
        return Ok(());
    }
    if let Some(host) = foreign(&key.sources, tools) {
        return Err(Rejection::Participant(host));
    }
    if let Some(host) = foreign(&key.sinks, tools) {
        return Err(Rejection::Participant(host));
    }
    if !ascending(&key.sources) && !tools.distinct(&key.sources) {
        return Err(Rejection::Unique);
    }
    Ok(())
}
