//! Validate a tree against the rank order reconstructed from the transport endpoints.
//! Position uniqueness and the typed progress counters were checked by the common pass.

use super::{
    BTreeMap, BTreeSet, CollectivePartitionState, CollectivePosition, FlowIndex, SimulationImage,
    ValidationError, collective_identity, flow, is_completion_stage, is_notify_generator,
};
use crate::{
    CollectiveAlgorithm as Algorithm, CollectivePhase as Phase, CollectiveStageIdentity, FlowId,
    NodeId, trees,
};

/// Stage positions are unique. Check channel coverage before allocating
/// anything proportional to the claimed group size.
pub(super) fn judge(n: u32, total: u64, summary: &impl super::partitions::Summary) -> Option<u32> {
    let count = summary.channels();
    if count > u32::MAX as u64 {
        return None;
    }
    let channels = count as u32;
    if trees::fits(n as u64, channels, total)
        && summary.contiguous()
        && summary.every_channel(2 * (n as u64 - 1))
    {
        Some(channels)
    } else {
        None
    }
}

/// Endpoints and same-channel receipts have already been checked. An
/// internal send takes exactly one receipt per child, a relay only one
/// receipt and no external waits.
pub(super) fn join(
    branch: &trees::Branch,
    rank: u32,
    down: bool,
    inputs: u32,
    external: bool,
) -> bool {
    if down && branch.parent != rank {
        return inputs == 1 && !external;
    }
    let count = if branch.children[0] == u32::MAX {
        0
    } else if branch.children[1] == u32::MAX {
        1
    } else if branch.children[2] == u32::MAX {
        2
    } else {
        3
    };
    inputs == count
}

/// A same-server reduction on channel zero identifies the local chain.
/// Rank zero is the root on that channel and stays a head.
fn local_link(phase: Phase, channel: u32, notify: bool) -> bool {
    notify && matches!(phase, Phase::Reduce) && channel == 0
}

fn infer_heads(n: u32, local: &[bool]) -> Vec<u32> {
    let mut heads = Vec::new();
    let mut rank = 0;
    while rank < n {
        if !local[rank as usize] {
            heads.push(rank);
        }
        rank += 1;
    }
    heads
}

/// The common stage pass checked each rank, positive step and phase.
/// The partition pass tied the group size and total to the same identity.
/// After judge both the rank sum and the two table offsets fit u32.
struct Row {
    branch: trees::Branch,
    down: bool,
    relay: bool,
}

fn row(
    s: &CollectiveStageIdentity,
    channels: u32,
    pair: &[trees::Branch],
    hosts: &[Option<NodeId>],
    local: &[bool],
    endpoint: NodeId,
    notify: bool,
) -> Option<Row> {
    let down = match s.phase {
        Phase::Reduce => false,
        Phase::Broadcast => true,
        _ => return None,
    };
    let target = (s.rank + s.step) % s.group_size;
    let (child, parent) = if down {
        (target, s.rank)
    } else {
        (s.rank, target)
    };
    let base = (s.channel % 2) * s.group_size;
    if pair[(base + child) as usize].parent != parent || local[child as usize] != notify {
        return None;
    }
    let host = hosts[target as usize];
    let at_target = match host {
        Some(node) => node.0 == endpoint.0,
        None => false,
    };
    if !at_target
        || !trees::stripe(
            s.declared_total_bytes,
            channels,
            s.channel,
            s.chunk_offset_bytes,
            s.chunk_bytes,
        )
    {
        return None;
    }
    let branch = pair[(base + s.rank) as usize];
    Some(Row {
        branch,
        down,
        relay: down && branch.parent != s.rank,
    })
}

enum Receipt {
    Internal,
    External,
    Invalid,
}

/// Local predecessors are external completions, including compute.
/// Internal receipts are inbound reductions or the relay's broadcast.
fn receipt(
    id: u64,
    channel: u32,
    relay: bool,
    inbound: bool,
    other: Option<CollectiveStageIdentity>,
) -> Receipt {
    let Some(stage) = other else {
        return if inbound {
            Receipt::Invalid
        } else {
            Receipt::External
        };
    };
    if stage.collective_id != id {
        return if is_completion_stage(stage) && !(inbound && matches!(stage.phase, Phase::Reduce)) {
            Receipt::External
        } else {
            Receipt::Invalid
        };
    }
    let phase_ok = if relay {
        matches!(stage.phase, Phase::Broadcast)
    } else {
        matches!(stage.phase, Phase::Reduce)
    };
    if inbound && stage.channel == channel && phase_ok {
        Receipt::Internal
    } else {
        Receipt::Invalid
    }
}

fn exit_weight(stage: &CollectiveStageIdentity) -> u64 {
    if super::is_ring_algorithm(stage.algorithm)
        || crate::recursive::selected(stage.algorithm)
        || matches!(stage.algorithm, Algorithm::HierarchicalAllReduce)
    {
        if is_completion_stage(*stage) { 2 } else { 0 }
    } else if matches!(stage.algorithm, Algorithm::NvlsAllReduce) {
        if matches!(stage.phase, Phase::Broadcast) {
            1
        } else {
            0
        }
    } else if matches!(stage.algorithm, Algorithm::TreeAllReduce)
        && matches!(stage.phase, Phase::Reduce)
    {
        2
    } else {
        1
    }
}

/// A pair has its ACK at the sender and a separate completion at the
/// destination. An all-to-all rank with no sends can still receive data.
fn pair_target(stage: &CollectiveStageIdentity) -> Option<u32> {
    if matches!(stage.algorithm, Algorithm::AllToAll | Algorithm::SendRecv) {
        Some(((stage.rank as u64 + stage.step as u64) % stage.group_size as u64) as u32)
    } else {
        None
    }
}

/// Tree entries are checked in `check` after removing their own receipts.
/// All other groups use the same complete entry at every start on a host.
pub(super) fn ordinary_entry(stage: &CollectiveStageIdentity) -> bool {
    match stage.algorithm {
        Algorithm::RecursiveAllReduce
        | Algorithm::RecursiveReduceScatter
        | Algorithm::RecursiveAllGather => super::recursive::entry(stage),
        Algorithm::TreeAllReduce => false,
        Algorithm::NvlsAllReduce => matches!(stage.phase, Phase::Reduce),
        Algorithm::AllToAll | Algorithm::SendRecv => true,
        Algorithm::RingAllReduce | Algorithm::HierarchicalAllReduce => {
            stage.step == 1 && matches!(stage.phase, Phase::ReduceScatter)
        }
        Algorithm::Broadcast | Algorithm::ReduceScatter | Algorithm::AllGather => stage.step == 1,
    }
}

fn complete_exit(expected: Option<u64>, actual: u64) -> bool {
    match expected {
        Some(size) => size == actual,
        None => false,
    }
}

/// The compiler appends one distinct run for each non-inline predecessor list.
fn advance(first: u32, count: u32, cursor: u64) -> Option<u64> {
    if first as u64 != cursor || count < 2 {
        return None;
    }
    Some(first as u64 + count as u64)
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
            "collective {id} has an invalid tree, stripe or dependency"
        ))
    };
    let n = state.shape.group_size;
    let total = state.shape.declared_total_bytes;
    let channels = judge(n, total, state).ok_or_else(error)?;
    let first = (id, Phase::Reduce, 0, 0, 0);
    let last = (id, Phase::Broadcast, u32::MAX, u32::MAX, u32::MAX);
    let mut hosts = vec![None; n as usize];
    let mut local = vec![false; n as usize];
    let mut fabric = None;
    for (&(_, phase, channel, rank, _), &fid) in positions.range(first..=last) {
        let generator = index.generator_for_flow(image, fid).ok_or_else(error)?;
        let src = flow(image, fid).ok_or_else(error)?.source;
        let host = &mut hosts[rank as usize];
        if *host.get_or_insert(src) != src {
            return Err(error());
        }
        let notify = is_notify_generator(generator);
        if local_link(phase, channel, notify) {
            local[rank as usize] = true;
        }
        if !notify {
            let kind = std::mem::discriminant(&generator.kind);
            if *fabric.get_or_insert(kind) != kind {
                return Err(error());
            }
        }
    }
    if hosts.contains(&None) || hosts.iter().collect::<BTreeSet<_>>().len() != hosts.len() {
        return Err(error());
    }
    let heads = infer_heads(n, &local);
    let pair = trees::pair(n, &heads).ok_or_else(error)?;
    let mut gates = vec![None; n as usize];
    for (_, &fid) in positions.range(first..=last) {
        let generator = index.generator_for_flow(image, fid).ok_or_else(error)?;
        let stage = generator.stage.ok_or_else(error)?;
        let s = collective_identity(generator).ok_or_else(error)?;
        let row = row(
            &s,
            channels,
            &pair,
            &hosts,
            &local,
            flow(image, fid).ok_or_else(error)?.target,
            is_notify_generator(generator),
        )
        .ok_or_else(error)?;
        let mut external = (Vec::new(), Vec::new());
        let mut inputs = 0;
        for prev in stage.dependencies.local.iter(&index.joins) {
            let pred = index.generator_for_flow(image, prev).ok_or_else(error)?;
            match receipt(id, s.channel, row.relay, false, collective_identity(pred)) {
                Receipt::External => external.0.push(prev),
                _ => return Err(error()),
            }
        }
        for prev in stage.dependencies.inbound.iter(&index.joins) {
            let pred = index.generator_for_flow(image, prev).ok_or_else(error)?;
            match receipt(id, s.channel, row.relay, true, collective_identity(pred)) {
                Receipt::External => external.1.push(prev),
                Receipt::Internal => inputs += 1,
                Receipt::Invalid => return Err(error()),
            }
        }
        if !join(
            &row.branch,
            s.rank,
            row.down,
            inputs,
            !external.0.is_empty() || !external.1.is_empty(),
        ) {
            return Err(error());
        }
        if !row.relay {
            let gate = &mut gates[s.rank as usize];
            match gate {
                None => *gate = Some(external),
                Some(earlier) if earlier != &external => return Err(error()),
                _ => {}
            }
        }
    }
    Ok(())
}

fn operation(role: crate::StageRole) -> crate::StageOperation {
    match role {
        crate::StageRole::Collective(c) => crate::StageOperation::Collective(c.collective_id),
        crate::StageRole::Compute(c) => crate::StageOperation::Compute(c.compute_id),
    }
}

/// The stage table is lowered in flow order, local run before inbound run.
/// An import that drops a whole exit must not leave its old joins behind.
fn check_runs(image: &SimulationImage, index: &FlowIndex) -> Result<(), ValidationError> {
    let mut cursor = 0;
    for flow in &image.flows {
        let Some(stage) = index
            .generator_for_flow(image, flow.id)
            .and_then(|g| g.stage)
        else {
            continue;
        };
        for deps in [stage.dependencies.local, stage.dependencies.inbound] {
            if let crate::StagePredecessors::Join { first, count } = deps {
                cursor = advance(first, count, cursor)
                    .ok_or_else(|| ValidationError::new("out-of-order stage join run"))?;
            }
        }
    }
    if cursor != image.stage_joins.len() as u64 {
        return Err(ValidationError::new("unreferenced stage join run"));
    }
    Ok(())
}

/// Only an intermediate all-to-all rank with no local send can pass on
/// another group's waits. A receiver-only source cannot be its own
/// intermediate. The dependent itself has a send at this host.
fn may_inherit(sparse: usize, sending: usize, passive_source: bool) -> bool {
    sending < sparse && (!passive_source || sparse - sending > 1)
}

/// Check dependencies between groups once for the entire tree-bearing image.
/// Every local reduction has one reverse receipt. Thus at a host the exit
/// consists of one ACK per local send, plus one delivery per local reduction.
/// The common pass already proved distinct, host-correct predecessor IDs, and
/// only broadcasts of another tree can appear among inbound predecessors.
/// Each final ring send likewise requires its ACK and one inbound delivery.
/// For all-to-all and send/recv, count each endpoint at the host that owns it.
pub(super) fn exits(
    image: &SimulationImage,
    index: &super::rendezvous::Messages,
    partitions: &BTreeMap<u64, CollectivePartitionState>,
) -> Result<(), ValidationError> {
    use crate::{StageOperation, StageRole};
    check_runs(image, index.index)?;
    // A private reduction is inside the operation it serves. Treating
    // it as an independent operation would introduce a false cycle.
    let group_of = |role| {
        if let StageRole::Compute(c) = role {
            if let Some(id) = super::nvls::owner(c.compute_id) {
                if partitions
                    .get(&id)
                    .is_some_and(|p| p.shape.algorithm == Algorithm::NvlsAllReduce)
                {
                    return StageOperation::Collective(id);
                }
            }
        }
        operation(role)
    };
    let mut groups = BTreeMap::<StageOperation, (usize, BTreeSet<StageOperation>)>::new();
    let mut starts = BTreeMap::<StageOperation, BTreeSet<usize>>::new();
    let mut senders = BTreeMap::<StageOperation, BTreeSet<usize>>::new();
    let mut receivers = BTreeMap::<StageOperation, BTreeSet<usize>>::new();
    let mut covered = BTreeMap::<_, BTreeSet<usize>>::new();
    let mut exits = vec![BTreeMap::<u64, (u32, u64)>::new(); image.host_states.len()];
    for (host_index, host) in image.host_states.iter().enumerate() {
        for (generator, stage) in host.generators_with_stages() {
            let Some(stage) = index.project(generator.flow, stage.as_ref()) else {
                continue;
            };
            let StageRole::Collective(c) = stage.role else {
                continue;
            };
            if super::rendezvous::grant(&c) {
                continue;
            }
            // A grant starts the group here but does not send any matrix data.
            if !index.rows.is_empty() && c.chunk_policy == crate::CollectiveChunkPolicy::Seeded {
                senders
                    .entry(operation(stage.role))
                    .or_default()
                    .insert(host_index);
            }
            let mut add = |slot: usize, rank, weight| {
                let sizes = exits
                    .get_mut(slot)
                    .ok_or_else(|| ValidationError::new("absent exit host"))?;
                let (previous, size) = sizes.entry(c.collective_id).or_insert((rank, 0));
                if *previous != rank {
                    return Err(ValidationError::new("collective ranks share a host"));
                }
                *size += weight;
                Ok(())
            };
            let weight = exit_weight(&c);
            // Broadcast has already bound every rank to a distinct host,
            // including a terminal that has no sender row in this stripe.
            // Only the counts are needed for its per-host exit check.
            let path = c.algorithm == Algorithm::Broadcast
                || (c.algorithm == Algorithm::NvlsAllReduce && c.phase == Phase::Broadcast);
            if weight != 0 {
                add(host_index, if path { 0 } else { c.rank }, weight)?;
            }
            if let Some(rank) = pair_target(&c).or(path.then_some(0)) {
                let dst = flow(image, generator.flow)
                    .and_then(|f| super::node(image, f.target))
                    .ok_or_else(|| ValidationError::new("absent pair target"))?;
                let slot = dst.state_slot as usize;
                add(slot, rank, 1)?;
                // Uniform all-to-all has a send at every participant.
                if path
                    || c.algorithm == Algorithm::SendRecv
                    || c.chunk_policy == crate::CollectiveChunkPolicy::Seeded
                {
                    receivers
                        .entry(operation(stage.role))
                        .or_default()
                        .insert(slot);
                }
            }
        }
    }
    let joins = &index.joins;
    for (host_index, host) in image.host_states.iter().enumerate() {
        let sizes = &exits[host_index];
        let mut entries = BTreeMap::new();
        let mut seen = BTreeMap::<u64, u64>::new();
        for (generator, stage) in host.generators_with_stages() {
            let Some(stage) = index.project(generator.flow, stage.as_ref()) else {
                continue;
            };
            let to = group_of(stage.role);
            // The root alone imports group dependencies. Relays wait
            // exclusively for the preceding delivery on their channel.
            let relay = matches!(stage.role, StageRole::Collective(c) if c.algorithm == Algorithm::Broadcast && c.step != 1 && !super::rendezvous::grant(&c));
            if !relay
                && !starts.entry(to).or_default().insert(host_index)
                && matches!(to, StageOperation::Compute(_))
            {
                return Err(ValidationError::new("compute ranks share a host"));
            }
            let d = stage.dependencies;
            let entry = matches!(stage.role, StageRole::Collective(c) if ordinary_entry(&c) || super::rendezvous::grant(&c));
            if entry {
                if let Some(prev) = entries.insert(to, d) {
                    if !prev.local.iter(joins).eq(d.local.iter(joins))
                        || !prev.inbound.iter(joins).eq(d.inbound.iter(joins))
                    {
                        return Err(ValidationError::new("inconsistent entry at a shared host"));
                    }
                }
            }
            for (id, inbound) in d
                .local
                .iter(&index.joins)
                .map(|id| (id, false))
                .chain(d.inbound.iter(&index.joins).map(|id| (id, true)))
            {
                let role = index
                    .generator_for_flow(image, id)
                    .and_then(|g| g.stage)
                    .ok_or_else(|| ValidationError::new("missing stage predecessor"))?
                    .role;
                let from = group_of(role);
                if matches!(role, StageRole::Compute(_))
                    && matches!(from, StageOperation::Collective(_))
                    && (from != to
                        || !matches!(stage.role, StageRole::Collective(c) if c.phase==Phase::Broadcast))
                {
                    return Err(ValidationError::new(
                        "private NVLS timer used outside its multicast",
                    ));
                }
                if from == to {
                    if entry {
                        return Err(ValidationError::new("an entry depends on its own group"));
                    }
                    continue;
                }
                if groups.entry(from).or_default().1.insert(to) {
                    groups.entry(to).or_default().0 += 1;
                }
                covered.entry((from, to)).or_default().insert(host_index);
                if let StageRole::Collective(c) = role {
                    if inbound
                        && c.channel_policy == crate::CollectiveChannelPolicy::RingNext
                        && !sizes.get(&c.collective_id).is_some_and(|&(rank, _)| {
                            c.rank == super::previous_rank(rank, c.group_size)
                        })
                    {
                        return Err(ValidationError::new("wrong ring completion rank"));
                    }
                    *seen.entry(c.collective_id).or_default() += 1;
                }
            }
            for (&group, count) in &seen {
                if !complete_exit(sizes.get(&group).map(|x| x.1), *count) {
                    return Err(ValidationError::new(format!(
                        "incomplete exit for collective {group}"
                    )));
                }
            }
            seen.clear();
        }
    }
    // Every rank of a dense group sends. A sparse or silent group
    // can pass waits through only at a host where it did not send.
    let senders = if index.rows.is_empty() {
        &starts
    } else {
        &senders
    };
    let mut sparse = BTreeSet::new();
    let mut sending = Vec::new();
    for seed in &image.seeded_all_to_alls {
        let op = StageOperation::Collective(seed.collective_id);
        if let Some(hosts) = senders.get(&op) {
            if hosts.len() == partitions[&seed.collective_id].shape.group_size as usize {
                continue;
            }
            sending.resize(image.host_states.len(), 0_usize);
            for &h in hosts {
                sending[h] += 1;
            }
        }
        sparse.insert(op);
    }
    for ((from, to), hosts) in covered {
        // One non-inherited occurrence proves a direct dependency.
        let source = &starts[&from];
        let target = &starts[&to];
        if !sparse.is_empty()
            && hosts.iter().all(|h| {
                may_inherit(
                    sparse.len(),
                    sending.get(*h).copied().unwrap_or(0),
                    sparse.contains(&from) && senders.get(&from).is_none_or(|s| !s.contains(h)),
                )
            })
        {
            continue;
        }
        if source.intersection(target).any(|h| !hosts.contains(h))
            || receivers
                .get(&from)
                .is_some_and(|ends| ends.intersection(target).any(|h| !hosts.contains(h)))
        {
            return Err(ValidationError::new("missing dependency at a shared host"));
        }
    }
    let mut ready: Vec<_> = groups
        .iter()
        .filter_map(|(&op, (degree, _))| (*degree == 0).then_some(op))
        .collect();
    while let Some(op) = ready.pop() {
        let (_, next) = groups.remove(&op).expect("ready group");
        for successor in next {
            let degree = &mut groups.get_mut(&successor).expect("dependent group").0;
            *degree -= 1;
            if *degree == 0 {
                ready.push(successor);
            }
        }
    }
    if !groups.is_empty() {
        return Err(ValidationError::new("cycle between stage groups"));
    }
    Ok(())
}
