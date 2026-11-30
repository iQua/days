//! Lower the supported replicated model chain and its serialized terminal data queue.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::scenario::collective_shapes::{CollectiveShape, uniform_floor_message_bytes};
use crate::scenario::workload::{
    Algorithm, Collective, Operation, OperationKind, Transport, Workload,
};
use crate::topos::rail::ServerLocality;
use crate::workload::fusion::{PendingSegment, fused_duration_ns};

use super::{AttributeValue, ChakraError, Node, Trace};

const DEPENDENCIES: &str = "UnsupportedChakraDependencies";
const AMBIGUOUS: &str = "AmbiguousChakraCollectiveOrder";
const MISMATCH: &str = "ChakraCollectiveMismatch";

struct Group {
    ranks: Vec<u64>,
    local: bool,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct Communication {
    pg: u32,
    shape: CollectiveShape,
    bytes: u64,
}

#[derive(Clone, Copy)]
enum Step {
    Compute(u64),
    Collective(Communication),
}

struct QueueStep {
    anchor: usize,
    collective: Communication,
}

struct RankPlan {
    model: Vec<Step>,
    queue: Vec<QueueStep>,
}

/// Match collective occurrences by communicator and dependency order, then lower a rail workload.
///
/// The rank files appear in rank order. Their node IDs are local to each file.
pub fn lower(
    traces: &[Trace],
    comm_groups: &BTreeMap<u32, Vec<u64>>,
    locality: &ServerLocality,
    mtu_bytes: u64,
    transport: Transport,
) -> Result<Workload, ChakraError> {
    let world = u64::from(locality.profile().gpus);
    if traces.is_empty() || traces.len() as u64 != world {
        return Err(ChakraError::new(
            MISMATCH,
            format!("expected {world} rank traces, found {}", traces.len()),
        ));
    }
    let groups = groups(comm_groups, world, locality)?;
    let plans = traces
        .iter()
        .enumerate()
        .map(|(rank, trace)| plan_rank(trace, rank as u64, &groups))
        .collect::<Result<Vec<_>, _>>()?;
    check_occurrences(&plans, &groups)?;
    lower_plans(&plans, &groups, locality, mtu_bytes, transport)
}

fn groups(
    supplied: &BTreeMap<u32, Vec<u64>>,
    world: u64,
    locality: &ServerLocality,
) -> Result<BTreeMap<u32, Group>, ChakraError> {
    let mut groups = BTreeMap::new();
    for (pg, mut ranks) in supplied
        .iter()
        .map(|(&pg, ranks)| (pg, ranks.clone()))
        .chain(std::iter::once((0, (0..world).collect())))
    {
        ranks.sort_unstable();
        if ranks.last().is_none_or(|&rank| rank >= world)
            || ranks.windows(2).any(|pair| pair[0] == pair[1])
            || groups.contains_key(&pg)
        {
            return Err(ChakraError::new(
                MISMATCH,
                format!("invalid ranks for pg {pg}"),
            ));
        }
        let local = locality.server_of(ranks[0]) == locality.server_of(ranks[ranks.len() - 1]);
        groups.insert(pg, Group { ranks, local });
    }
    Ok(groups)
}

fn parse_step(node: &Node, rank: u64, groups: &BTreeMap<u32, Group>) -> Result<Step, ChakraError> {
    let invalid = |kind, message| node_error(kind, rank, node.id, message);
    if node.node_type == 4 {
        let ns = node
            .duration_micros
            .checked_mul(1_000)
            .ok_or_else(|| invalid(DEPENDENCIES, "compute duration overflows nanoseconds"))?;
        return Ok(Step::Compute(ns.max(1)));
    }
    if node.node_type != 7 {
        return Err(node_error(
            "UnsupportedChakraNode",
            rank,
            node.id,
            format!("unsupported node type {}", node.node_type),
        ));
    }
    let mut shape = None;
    let mut size = None;
    let mut pg = None;
    for attr in &node.attributes {
        match (attr.name.as_str(), &attr.value) {
            ("comm_type", Some(AttributeValue::Int64(value))) if shape.is_none() => {
                shape = Some(match value {
                    0 => CollectiveShape::AllReduce,
                    2 => CollectiveShape::AllGather,
                    6 => CollectiveShape::AllToAll,
                    7 => CollectiveShape::ReduceScatter,
                    _ => {
                        return Err(node_error(
                            "UnsupportedChakraCollective",
                            rank,
                            node.id,
                            format!("unsupported collective type {value}"),
                        ));
                    }
                });
            }
            ("comm_size", Some(AttributeValue::Int64(value))) if size.is_none() => {
                size = u64::try_from(*value).ok().filter(|&value| value > 0);
                if size.is_none() {
                    return Err(invalid(MISMATCH, "comm_size must be positive"));
                }
            }
            ("pg_name", Some(AttributeValue::String(value))) if pg.is_none() => {
                pg = Some(if value.is_empty() {
                    0
                } else {
                    value
                        .parse()
                        .map_err(|_| invalid(MISMATCH, "invalid pg_name"))?
                });
            }
            ("comm_type" | "comm_size" | "pg_name", _) => {
                return Err(node_error(
                    MISMATCH,
                    rank,
                    node.id,
                    format!("invalid or duplicate attribute {}", attr.name),
                ));
            }
            _ => {}
        }
    }
    let pg = pg.unwrap_or(0);
    let group = groups
        .get(&pg)
        .filter(|g| g.ranks.binary_search(&rank).is_ok() && g.ranks.len() >= 2)
        .ok_or_else(|| {
            node_error(
                MISMATCH,
                rank,
                node.id,
                format!("invalid membership in pg {pg}"),
            )
        })?;
    let shape = shape.ok_or_else(|| invalid(MISMATCH, "collective is missing comm_type"))?;
    let mut bytes = size.ok_or_else(|| invalid(MISMATCH, "collective is missing comm_size"))?;
    if shape == CollectiveShape::AllGather {
        bytes = bytes
            .checked_mul(group.ranks.len() as u64)
            .ok_or_else(|| invalid(MISMATCH, "AllGather payload overflows bytes"))?;
    }
    Ok(Step::Collective(Communication { pg, shape, bytes }))
}

fn node_error(
    kind: &'static str,
    rank: u64,
    id: u64,
    message: impl std::fmt::Display,
) -> ChakraError {
    ChakraError::new(kind, format!("rank {rank} node {id}: {message}"))
}

struct Graph {
    parents: Vec<Vec<usize>>,
    order: Vec<usize>,
}

impl Graph {
    fn new(nodes: &[Node], rank: u64) -> Result<Self, ChakraError> {
        let mut index = BTreeMap::new();
        for (i, node) in nodes.iter().enumerate() {
            if index.insert(node.id, i).is_some() {
                return Err(node_error(DEPENDENCIES, rank, node.id, "duplicate ID"));
            }
        }
        let mut parents = Vec::with_capacity(nodes.len());
        let mut children = vec![Vec::new(); nodes.len()];
        let mut ready = VecDeque::new();
        for (i, node) in nodes.iter().enumerate() {
            let mut deps = node
                .ctrl_deps
                .iter()
                .chain(&node.data_deps)
                .map(|p| {
                    index.get(p).copied().ok_or_else(|| {
                        node_error(DEPENDENCIES, rank, node.id, format!("missing parent {p}"))
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            deps.sort_unstable();
            deps.dedup();
            for &p in &deps {
                children[p].push(i);
            }
            if deps.is_empty() {
                ready.push_back(i);
            }
            parents.push(deps);
        }
        let mut waiting = parents.iter().map(Vec::len).collect::<Vec<_>>();
        let mut order = Vec::with_capacity(nodes.len());
        while let Some(i) = ready.pop_front() {
            order.push(i);
            for &child in &children[i] {
                waiting[child] -= 1;
                if waiting[child] == 0 {
                    ready.push_back(child);
                }
            }
        }
        if order.len() != nodes.len() {
            return Err(ChakraError::new(
                DEPENDENCIES,
                format!("rank {rank} has a dependency cycle"),
            ));
        }
        Ok(Self { parents, order })
    }
}

fn plan_rank(
    trace: &Trace,
    rank: u64,
    groups: &BTreeMap<u32, Group>,
) -> Result<RankPlan, ChakraError> {
    let steps = trace
        .nodes
        .iter()
        .map(|node| parse_step(node, rank, groups))
        .collect::<Result<Vec<_>, _>>()?;
    let graph = Graph::new(&trace.nodes, rank)?;
    let error = |i: usize, kind, text| node_error(kind, rank, trace.nodes[i].id, text);

    // The model includes every COMP and every ancestor of a COMP.
    let mut in_model = vec![false; steps.len()];
    for &i in graph.order.iter().rev() {
        if in_model[i] || matches!(steps[i], Step::Compute(_)) {
            in_model[i] = true;
            for &p in &graph.parents[i] {
                in_model[p] = true;
            }
        }
    }
    let mut model = Vec::new();
    let mut model_position = vec![None; steps.len()];
    let mut last_model = None;
    let mut last_on_model = BTreeMap::new();
    for i in graph.order.iter().copied().filter(|&i| in_model[i]) {
        if graph.parents[i].as_slice() != last_model.as_slice() {
            return Err(error(
                i,
                DEPENDENCIES,
                "model dependencies do not form one chain",
            ));
        }
        let position = model.len();
        model_position[i] = Some(position);
        if let Step::Collective(c) = steps[i] {
            last_on_model.insert(c.pg, position);
        }
        model.push(steps[i]);
        last_model = Some(i);
    }
    if model.is_empty() {
        return Err(ChakraError::new(
            DEPENDENCIES,
            format!("rank {rank} has no model compute"),
        ));
    }

    let mut queue = Vec::new();
    let mut last_queue = None;
    let mut first_unserialized = None;
    let mut last_on_queue = BTreeMap::new();
    let mut queue_parent = vec![None; steps.len()];
    let mut latest_anchor = vec![0; steps.len()];
    for i in graph.order.iter().copied().filter(|&i| !in_model[i]) {
        let Step::Collective(c) = steps[i] else {
            unreachable!("every compute is in the model")
        };
        let mut anchor = None;
        let mut previous = None;
        for &p in &graph.parents[i] {
            match model_position[p] {
                Some(pos) if anchor.is_none() && matches!(steps[p], Step::Compute(_)) => {
                    anchor = Some(pos);
                }
                None if previous.is_none() => previous = Some(p),
                _ => {
                    return Err(error(
                        i,
                        DEPENDENCIES,
                        "invalid terminal queue predecessors",
                    ));
                }
            }
        }
        let anchor = anchor
            .ok_or_else(|| error(i, DEPENDENCIES, "terminal collective has no compute anchor"))?;
        queue_parent[i] = previous;
        latest_anchor[i] = previous.map_or(anchor, |p| anchor.max(latest_anchor[p]));
        if last_on_model
            .get(&c.pg)
            .is_some_and(|&pos| pos > latest_anchor[i])
        {
            return Err(error(
                i,
                AMBIGUOUS,
                "model and terminal collectives lack a dependency order",
            ));
        }
        // ASTRA-sim uses one GPU communication slot for both branches. A later
        // anchor inherited through the queue already orders the two collectives.
        if latest_anchor[i] == anchor
            && matches!(model.get(anchor + 1), Some(Step::Collective(c)) if !groups[&c.pg].local)
        {
            return Err(error(
                i,
                DEPENDENCIES,
                "model and terminal collectives share a compute predecessor. Cross-stream communication ordering is unsupported",
            ));
        }
        if previous != last_queue {
            first_unserialized.get_or_insert(i);
        }
        if let Some(&earlier) = last_on_queue
            .get(&c.pg)
            .filter(|_| first_unserialized.is_some())
        {
            let mut ancestor = previous;
            while let Some(parent) = ancestor {
                if parent == earlier {
                    break;
                }
                ancestor = queue_parent[parent];
            }
            if ancestor.is_none() {
                return Err(error(
                    i,
                    AMBIGUOUS,
                    "terminal collectives lack a dependency order",
                ));
            }
        }
        last_on_queue.insert(c.pg, i);
        last_queue = Some(i);
        queue.push(QueueStep {
            anchor,
            collective: c,
        });
    }
    if let Some(i) = first_unserialized {
        return Err(error(
            i,
            DEPENDENCIES,
            "terminal dependencies do not form one serialized queue",
        ));
    }
    Ok(RankPlan { model, queue })
}

fn check_occurrences(plans: &[RankPlan], groups: &BTreeMap<u32, Group>) -> Result<(), ChakraError> {
    let mut occurrences = BTreeMap::new();
    for (rank, plan) in plans.iter().enumerate() {
        let mut ordinals = BTreeMap::new();
        let model = plan
            .model
            .iter()
            .enumerate()
            .filter_map(|(i, step)| match step {
                Step::Collective(c) => Some(((0, i), *c)),
                Step::Compute(_) => None,
            });
        let queue = plan
            .queue
            .iter()
            .enumerate()
            .map(|(i, step)| ((1, i), step.collective));
        for (position, c) in model.chain(queue) {
            let ordinal = ordinals.entry(c.pg).or_insert(0_usize);
            let (expected, expected_position, seen) = occurrences
                .entry((c.pg, *ordinal))
                .or_insert((c, position, 0));
            if *expected != c {
                return Err(ChakraError::new(
                    MISMATCH,
                    format!(
                        "rank {rank}: pg {} occurrence {ordinal} disagrees in kind or bytes",
                        c.pg
                    ),
                ));
            }
            if *expected_position != position {
                return Err(ChakraError::new(
                    DEPENDENCIES,
                    format!(
                        "rank {rank}: pg {} occurrence {ordinal} is at a different model or queue position",
                        c.pg
                    ),
                ));
            }
            *seen += 1;
            *ordinal += 1;
        }
    }
    for ((pg, ordinal), (_, _, seen)) in occurrences {
        if seen != groups[&pg].ranks.len() {
            return Err(ChakraError::new(
                MISMATCH,
                format!("pg {pg} occurrence {ordinal} does not occur on every member"),
            ));
        }
    }
    Ok(())
}

struct WorkloadBuilder {
    inner: Workload,
    groups: BTreeMap<Vec<u64>, usize>,
    next_ordinal: u64,
}

impl WorkloadBuilder {
    fn push(
        &mut self,
        ranks: &[u64],
        kind: OperationKind,
        stream: u32,
        after: Vec<usize>,
    ) -> usize {
        let index = self.inner.groups.len();
        let group = *self.groups.entry(ranks.to_vec()).or_insert_with(|| {
            self.inner.groups.push(ranks.to_vec());
            index
        });
        let index = self.inner.operations.len();
        self.inner.operations.push(Operation {
            group,
            after,
            stream,
            kind,
        });
        index
    }

    fn collective(
        &mut self,
        c: Communication,
        ranks: &[u64],
        stream: u32,
        after: Vec<usize>,
    ) -> usize {
        let algorithm = match c.shape {
            CollectiveShape::AllGather => Algorithm::AllGather,
            CollectiveShape::AllReduce => Algorithm::AllReduce,
            CollectiveShape::ReduceScatter => Algorithm::ReduceScatter,
            CollectiveShape::AllToAll => Algorithm::AllToAll,
        };
        self.push(
            ranks,
            OperationKind::Collective(Collective {
                algorithm,
                bytes: c.bytes,
                transport: 0,
                channels: None,
                uniform_floor: true,
                seeded: None,
                issue_ordinal: Some(self.next_ordinal),
            }),
            stream,
            after,
        )
    }
}

fn sorted_instances(
    operations: impl Iterator<Item = Communication>,
    groups: &BTreeMap<u32, Group>,
) -> Vec<Communication> {
    let mut instances = operations
        .map(|c| (c.pg, c))
        .collect::<BTreeMap<_, _>>()
        .into_values()
        .collect::<Vec<_>>();
    instances.sort_unstable_by_key(|c| groups[&c.pg].ranks[0]);
    instances
}

fn local_shape(c: Communication, group: &Group) -> Result<(u32, u64, u32), ChakraError> {
    let ranks = group.ranks.len() as u64;
    let channels = if c.shape == CollectiveShape::AllToAll {
        1
    } else {
        ranks
    };
    let steps = u32::try_from(c.shape.steps(ranks))
        .map_err(|_| ChakraError::new(MISMATCH, "server-local collective step count overflows"))?;
    Ok((
        steps,
        uniform_floor_message_bytes(c.shape, c.bytes, ranks, channels),
        channels as u32,
    ))
}

fn take_compute(
    pending: &mut PendingSegment,
    local: &mut Vec<(u32, u64, u32)>,
    locality: &ServerLocality,
    mtu: u64,
) -> Result<Option<OperationKind>, ChakraError> {
    pending
        .take()
        .map(|(delay, indices)| {
            let duration_ns =
                fused_duration_ns(delay, indices.into_iter().map(|i| local[i]), locality, mtu)
                    .map_err(|_| {
                        ChakraError::new(DEPENDENCIES, "invalid server-local fused delay")
                    })?;
            local.clear();
            Ok(OperationKind::Compute { duration_ns })
        })
        .transpose()
}

fn lower_plans(
    plans: &[RankPlan],
    groups: &BTreeMap<u32, Group>,
    locality: &ServerLocality,
    mtu: u64,
    transport: Transport,
) -> Result<Workload, ChakraError> {
    let ranks = &groups[&0].ranks;
    let first = &plans[0];
    let divergent = || ChakraError::new(DEPENDENCIES, "rank model or terminal queue plans differ");
    if plans
        .iter()
        .any(|p| p.model.len() != first.model.len() || p.queue.len() != first.queue.len())
    {
        return Err(divergent());
    }
    for (i, step) in first.queue.iter().enumerate() {
        if plans.iter().any(|p| p.queue[i].anchor != step.anchor) {
            return Err(divergent());
        }
    }
    let forks = first
        .queue
        .iter()
        .map(|entry| entry.anchor)
        .collect::<BTreeSet<_>>();
    let mut builder = WorkloadBuilder {
        inner: Workload {
            transports: vec![transport],
            ..Workload::default()
        },
        groups: BTreeMap::new(),
        next_ordinal: 0,
    };
    let mut pending = PendingSegment::default();
    let mut local = Vec::new();
    let mut previous = Vec::new();
    let mut anchors = BTreeMap::new();
    for (i, step) in first.model.iter().enumerate() {
        match *step {
            Step::Compute(ns) => {
                if plans
                    .iter()
                    .any(|p| !matches!(p.model[i], Step::Compute(other) if other == ns))
                {
                    return Err(divergent());
                }
                pending
                    .add_delay(ns)
                    .ok_or_else(|| ChakraError::new(DEPENDENCIES, "compute delay overflows"))?;
                if forks.contains(&i) {
                    let compute = take_compute(&mut pending, &mut local, locality, mtu)?
                        .expect("a compute anchor has a positive duration");
                    let index = builder.push(ranks, compute, 0, std::mem::take(&mut previous));
                    previous.push(index);
                    anchors.insert(i, index);
                }
            }
            Step::Collective(c) => {
                let all = plans
                    .iter()
                    .map(|p| match p.model[i] {
                        Step::Collective(other)
                            if other.shape == c.shape
                                && other.bytes == c.bytes
                                && groups[&other.pg].local == groups[&c.pg].local =>
                        {
                            Ok(other)
                        }
                        _ => Err(divergent()),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let instances = sorted_instances(all.into_iter(), groups);
                if groups[&c.pg].local {
                    let shape = local_shape(c, &groups[&c.pg])?;
                    for other in instances {
                        if local_shape(other, &groups[&other.pg])? != shape {
                            return Err(divergent());
                        }
                    }
                    pending.add_local(local.len());
                    local.push(shape);
                } else {
                    let index = if let Some(compute) =
                        take_compute(&mut pending, &mut local, locality, mtu)?
                    {
                        builder.push(ranks, compute, 0, std::mem::take(&mut previous))
                    } else {
                        // A queue fork can have emitted the immediately preceding compute.
                        let index = i
                            .checked_sub(1)
                            .and_then(|position| anchors.get(&position))
                            .copied()
                            .ok_or_else(|| {
                                ChakraError::new(
                                    DEPENDENCIES,
                                    "model collective has no preceding compute",
                                )
                            })?;
                        previous.clear();
                        index
                    };
                    for instance in instances {
                        previous.push(builder.collective(
                            instance,
                            &groups[&instance.pg].ranks,
                            0,
                            vec![index],
                        ));
                    }
                    builder.next_ordinal += 1;
                }
            }
        }
    }
    if let Some(compute) = take_compute(&mut pending, &mut local, locality, mtu)? {
        builder.push(ranks, compute, 0, previous);
    }

    let mut previous_at_rank = vec![None; ranks.len()];
    for (i, step) in first.queue.iter().enumerate() {
        let all = plans
            .iter()
            .map(|p| p.queue[i].collective)
            .collect::<Vec<_>>();
        if all
            .iter()
            .any(|c| c.shape != step.collective.shape || c.bytes != step.collective.bytes)
        {
            return Err(divergent());
        }
        let mut current_at_rank = vec![None; ranks.len()];
        for instance in sorted_instances(all.into_iter(), groups) {
            let group = &groups[&instance.pg];
            if group.local {
                return Err(ChakraError::new(
                    DEPENDENCIES,
                    "terminal data collective is server-local",
                ));
            }
            let shared = group
                .ranks
                .iter()
                .filter_map(|&rank| previous_at_rank[rank as usize])
                .collect::<BTreeSet<_>>();
            let mut after = vec![anchors[&step.anchor]];
            after.extend(shared);
            let index = builder.collective(instance, &group.ranks, 1, after);
            for &rank in &group.ranks {
                current_at_rank[rank as usize] = Some(index);
            }
        }
        previous_at_rank = current_at_rank;
        builder.next_ordinal += 1;
    }
    Ok(builder.inner)
}
