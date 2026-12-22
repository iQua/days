//! Recover the active NVLS heads from the return legs. An imported image
//! retains rate and propagation on the direct links. Check C4 delays,
//! the private head timers, and the exact two-way schedule at every cut.

use super::{
    BTreeMap, BTreeSet, CollectivePartitionState, CollectivePosition, FlowIndex, SimulationImage,
    StagedGenerator, ValidationError, collective_identity, flow, partitions::Summary,
};
use crate::{
    CollectiveChannelPolicy as Policy, CollectiveChunkPolicy as Chunk, CollectivePhase as Phase,
    CollectiveStageIdentity as Stage, FlowGeneratorKind, FlowId, StageDependencies, StageRole,
    nvls,
};

pub(super) fn policy(s: &Stage) -> bool {
    matches!(s.phase, Phase::Reduce | Phase::Broadcast)
        && matches!(s.channel_policy, Policy::Nvls)
        && matches!(s.chunk_policy, Chunk::EqualRemainderLast)
}

#[allow(clippy::manual_range_contains)]
pub(super) fn owner(timer: u64) -> Option<u64> {
    if timer >= (1_u64 << 62) && timer < (1_u64 << 63) {
        Some((timer - (1_u64 << 62)) / (1_u64 << 32))
    } else {
        None
    }
}

/// Before allocating, bound each claimed dimension by the number of
/// observed rows, and check that the last channel is representable.
#[allow(clippy::manual_is_multiple_of)]
fn judge(
    (id, n, total): (u64, u32, u64),
    k: u64,
    counts: bool,
    width: u32,
    previous: u32,
    hosts: u64,
) -> bool {
    id < 1 << 30
        && hosts < 1_u64 << 32
        && n >= 2
        && total > 0
        && k > 0
        && k <= u32::MAX as u64
        && counts
        && k as u128 * (2 * n as u128 - 1) <= u32::MAX as u128
        && width != 0
        && (previous == 0 || previous == width)
        && width as u64 + k <= 1_u64 << 32
        && hosts % width as u64 == 0
}

/// The first repetition of slot zero gives the period. Without a
/// repetition only the nonempty prefix of the original heads is visible.
fn period(heads: &[u32]) -> usize {
    let mut i = 1;
    while i < heads.len() {
        if heads[i] == heads[0] {
            break;
        }
        i += 1;
    }
    i
}

fn shape(total: u64, h: u32, chunk: u64, k: u32) -> bool {
    h != 0 && chunk != 0 && nvls::count(total, h, chunk) == k as u64
}

fn row(s: &Stage, h: u32, first: u64, j: u32, head: u32) -> bool {
    let (offset, bytes) = nvls::stripe(s.declared_total_bytes, h, first, j);
    let rank = match s.phase {
        Phase::Reduce => nvls::peer(head, s.step),
        _ => head,
    };
    s.rank == rank && s.chunk_offset_bytes == offset && s.chunk_bytes == bytes
}

/// For either direction a nonempty interval uses the same C4 service.
/// Each pair may divide it differently between lead and lane.
fn service(lane: u64, lead: u64) -> Option<u64> {
    if lane == 0 || lead == 0 {
        None
    } else {
        lane.checked_add(lead)
    }
}

fn gate(local: Option<u64>, inbound: u32, timer: u64) -> bool {
    let Some(id) = local else { return false };
    id == timer && inbound == 0
}

fn entry_count(n: u32, timer: bool, received: u32) -> bool {
    received == if timer { n - 1 } else { 0 }
}

fn timing(group_size: u32, duration: u64, agreed: u64) -> bool {
    group_size == 1 && duration > 1 && duration == agreed
}

fn receipt(s: &Stage, channel: u32) -> bool {
    s.channel == channel && matches!(s.phase, Phase::Reduce)
}

fn bind(slot: &mut u64, value: u64) -> bool {
    if *slot == u64::MAX {
        *slot = value;
        true
    } else {
        *slot == value
    }
}

fn wire_ns(bytes: u64, rate: u64) -> u128 {
    (bytes as u128 * 8_000_000_000).div_ceil(rate as u128)
}

/// Propagation on a host-to-host link already includes both switch hops.
/// Pick the least packet size giving the largest stripe's forwarding time.
/// All shorter stripes must agree, including those smaller than the packet.
fn mtu(bytes: u64, rate: u64, prop: u64, delay: u64) -> Option<u64> {
    let work = prop as u128 + wire_ns(bytes, rate);
    if delay as u128 <= work {
        return None;
    }
    let excess = delay as u128 - work;
    let packet = (excess - 1) * rate as u128 / 8_000_000_000 + 1;
    if packet > bytes as u128 {
        None
    } else {
        Some(packet as u64)
    }
}

fn transfer(bytes: u64, rate: u64, prop: u64, packet: u64, delay: u64) -> bool {
    prop as u128 + wire_ns(bytes, rate) + wire_ns(bytes.min(packet), rate) == delay as u128
}

/// The timer at stripe zero fixes the reduction cost for the whole group.
#[allow(clippy::question_mark)] // Keep the option branch explicit for extraction.
fn reduction(rate: u64, bytes: u64, k: u32, h: u32, duration: u64) -> Option<u64> {
    let Some(send) = nvls::timer(rate, 0, bytes, k, h, 0) else {
        return None;
    };
    if duration <= send {
        None
    } else {
        Some(duration - send)
    }
}

fn clock(deadline: u64, delay: u64, latest: u64, exact: bool) -> bool {
    let Some(start) = deadline.checked_sub(delay) else {
        return false;
    };
    if exact {
        start == latest
    } else {
        start >= latest
    }
}

/// All stripes at this rank see the same external waits. Intersect
/// the possible times of their last untimestamped transport event.
/// If a known parent released a stage, the event could be earlier.
/// Otherwise it must coincide with this stage's start.
fn shared((lo, hi): (u64, u64), start: u64, latest: u64) -> (bool, (u64, u64)) {
    let lo = if start > latest { lo.max(start) } else { lo };
    let hi = hi.min(start);
    (lo <= hi, (lo, hi))
}

/// Compute and notify deadlines survive completion. A local completion
/// uses that time directly. An inbound notify traverses its lane as well.
/// A transport frontier has no timestamp, so other known waits still
/// lower-bound the release but need not set it exactly.
fn released(
    image: &SimulationImage,
    index: &FlowIndex,
    g: StagedGenerator<'_>,
    delay: u64,
    root: &mut u64,
    span: &mut (u64, u64),
) -> bool {
    let Some(stage) = g.stage else { return false };
    if !stage.activated {
        return true;
    }
    let deadline = g.next_emission.departure_time_ns;
    let d = stage.dependencies;
    if d.local.count() == 0 && d.inbound.count() == 0 {
        return deadline
            .checked_sub(delay)
            .is_some_and(|offset| bind(root, offset));
    }
    let mut latest = 0;
    let mut exact = true;
    for (waits, inbound) in [(d.local, false), (d.inbound, true)] {
        for id in waits.iter(&image.stage_joins) {
            let Some(parent) = index.generator_for_flow(image, id) else {
                return false;
            };
            if let FlowGeneratorKind::Constant(c) = parent.kind {
                let lane = if inbound { c.first_departure_ns } else { 0 };
                let Some(time) = parent.next_emission.departure_time_ns.checked_add(lane) else {
                    return false;
                };
                latest = latest.max(time);
            } else {
                exact = false;
            }
        }
    }
    if !clock(deadline, delay, latest, exact) {
        return false;
    }
    if exact {
        return true;
    }
    let (valid, next) = shared(*span, deadline - delay, latest);
    *span = next;
    valid
}

/// Once per image containing NVLS. All direct GPU lanes share the
/// immutable physical parameters of the same rail profile.
pub(super) fn domain(
    image: &SimulationImage,
    index: &FlowIndex,
    groups: &BTreeMap<u64, CollectivePartitionState>,
    computes: &BTreeMap<(u64, u32), FlowId>,
) -> Result<(u64, u64), ValidationError> {
    let error = || ValidationError::new("invalid NVLS domain or orphan reduction");
    for (&(timer, _), _) in computes.range((1 << 62, 0)..(1 << 63, 0)) {
        let id = owner(timer).ok_or_else(error)?;
        if !groups
            .get(&id)
            .is_some_and(|g| g.shape.algorithm == crate::CollectiveAlgorithm::NvlsAllReduce)
        {
            return Err(error());
        }
    }
    let mut rail = None;
    for link in &image.links {
        if index.notify_lane(link.source, link.target).is_some() {
            let pair = (link.rate_bps, link.propagation_ns);
            if link.rate_bps == 0
                || link.propagation_ns % 2 != 0
                || *rail.get_or_insert(pair) != pair
            {
                return Err(error());
            }
        }
    }
    rail.ok_or_else(error)
}

/// Every rank imports its external predecessors once per stripe. The
/// timer additionally takes the n−1 local-domain contributions. Incoming
/// IDs are strictly increasing and already checked for their destination.
fn entry(
    image: &SimulationImage,
    index: &FlowIndex,
    seen: &mut Option<StageDependencies>,
    d: StageDependencies,
    group: u64,
    timer: Option<u32>,
    n: u32,
) -> bool {
    let internal = |id| {
        index
            .generator_for_flow(image, id)
            .and_then(collective_identity)
            .filter(|s| s.collective_id == group)
    };
    let joins = &image.stage_joins;
    if d.local.iter(joins).any(|id| internal(id).is_some()) {
        return false;
    }
    let mut received = 0;
    for id in d.inbound.iter(joins) {
        if let Some(s) = internal(id) {
            if !timer.is_some_and(|channel| receipt(&s, channel)) {
                return false;
            }
            received += 1;
        }
    }
    if !entry_count(n, timer.is_some(), received) {
        return false;
    }
    if let Some(previous) = *seen {
        let external = |waits: StageDependencies| {
            waits
                .inbound
                .iter(joins)
                .filter(|id| internal(*id).is_none())
        };
        previous.local.iter(joins).eq(d.local.iter(joins)) && external(previous).eq(external(d))
    } else {
        *seen = Some(d);
        true
    }
}

pub(super) fn check(
    image: &SimulationImage,
    index: &FlowIndex,
    positions: &BTreeMap<CollectivePosition, FlowId>,
    computes: &BTreeMap<(u64, u32), FlowId>,
    id: u64,
    state: &CollectivePartitionState,
    (previous, (rate, prop)): (u32, (u64, u64)),
) -> Result<u32, ValidationError> {
    let error = || {
        ValidationError::new(format!(
            "collective {id} has an invalid NVLS head, stripe, timer or dependency"
        ))
    };
    let n = state.shape.group_size;
    let total = state.shape.declared_total_bytes;
    let k = state.channels();
    let (&width, _) = state
        .stages_by_channel
        .first_key_value()
        .ok_or_else(error)?;
    let hosts = image.host_states.len() as u64;
    if !judge(
        (id, n, total),
        k,
        state.every_channel(2 * (n as u64 - 1)),
        width,
        previous,
        hosts,
    ) {
        return Err(error());
    }
    let k = k as u32;
    let first = (nvls::timer_id(id, 0), 0);
    let last = (nvls::timer_id(id, u32::MAX), u32::MAX);
    if computes.range(first..=last).count() != k as usize {
        return Err(error());
    }
    let generator = |fid| index.generator_for_flow(image, fid).ok_or_else(error);
    let mut heads = Vec::with_capacity(k as usize);
    let mut chunk = 0;
    for j in 0..k {
        let channel = nvls::channel(width, j);
        let lo = (id, Phase::Broadcast, channel, 0, 0);
        let hi = (id, Phase::Broadcast, channel, u32::MAX, u32::MAX);
        let (_, &fid) = positions.range(lo..=hi).next().ok_or_else(error)?;
        let s = collective_identity(generator(fid)?).ok_or_else(error)?;
        if j == 0 {
            chunk = s.chunk_bytes;
        }
        heads.push(s.rank);
    }
    let h = period(&heads);
    let slots = &heads[..h];
    let h = h as u32;
    if !nvls::distinct(slots, n) || !shape(total, h, chunk, k) {
        return Err(error());
    }
    let mut binding = vec![u64::MAX; n as usize];
    let mut entries = vec![(None, (0, u64::MAX)); n as usize];
    let mut delays = BTreeMap::new();
    let mut reduce = 0;
    let mut root = u64::MAX;
    for j in 0..k {
        let head = slots[(j % h) as usize];
        let channel = nvls::channel(width, j);
        let &timer = computes
            .get(&(nvls::timer_id(id, j), 0))
            .ok_or_else(error)?;
        let compute = generator(timer)?;
        let stage = compute.stage.ok_or_else(error)?;
        let StageRole::Compute(c) = stage.role else {
            return Err(error());
        };
        let host = flow(image, timer).ok_or_else(error)?.source.0;
        let bytes = nvls::stripe(total, h, chunk, j).1;
        if j == 0 {
            reduce = reduction(rate, bytes, k, h, c.duration_ns).ok_or_else(error)?;
        }
        let agreed = nvls::timer(rate, reduce, bytes, k, h, j).ok_or_else(error)?;
        let (previous, span) = &mut entries[head as usize];
        if !timing(c.group_size, c.duration_ns, agreed)
            || !released(image, index, compute, c.duration_ns, &mut root, span)
            || !bind(&mut binding[head as usize], host)
            || !entry(
                image,
                index,
                previous,
                stage.dependencies,
                id,
                Some(channel),
                n,
            )
        {
            return Err(error());
        }
        for i in 1..n {
            let peer = nvls::peer(head, i);
            for (phase, source, target) in
                [(Phase::Reduce, peer, head), (Phase::Broadcast, head, peer)]
            {
                let &fid = positions
                    .get(&(id, phase, channel, source, i))
                    .ok_or_else(error)?;
                let f = flow(image, fid).ok_or_else(error)?;
                let g = generator(fid)?;
                let s = collective_identity(g).ok_or_else(error)?;
                let FlowGeneratorKind::Constant(t) = g.kind else {
                    return Err(error());
                };
                let delay = service(t.first_departure_ns, t.interval_ns).ok_or_else(error)?;
                if !row(&s, h, chunk, j, head)
                    || !bind(&mut binding[source as usize], f.source.0)
                    || !bind(&mut binding[target as usize], f.target.0)
                    || *delays.entry(bytes).or_insert(delay) != delay
                {
                    return Err(error());
                }
                let d = g.stage.ok_or_else(error)?.dependencies;
                let (previous, span) = &mut entries[source as usize];
                let valid = if phase == Phase::Reduce {
                    entry(image, index, previous, d, id, None, n)
                } else {
                    gate(d.local.one().map(|id| id.0), d.inbound.count(), timer.0)
                };
                if !valid || !released(image, index, g, t.interval_ns, &mut root, span) {
                    return Err(error());
                }
            }
        }
    }
    let (&bytes, &delay) = delays.last_key_value().ok_or_else(error)?;
    let packet = mtu(bytes, rate, prop, delay).ok_or_else(error)?;
    if delays
        .iter()
        .any(|(&b, &time)| !transfer(b, rate, prop, packet, time))
        || binding.iter().any(|&x| x >= hosts)
        || binding.iter().collect::<BTreeSet<_>>().len() != n as usize
        || !nvls::placed(&binding, width)
    {
        return Err(error());
    }
    Ok(width)
}
