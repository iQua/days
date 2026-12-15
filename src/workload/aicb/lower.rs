//! A planned AICB schedule as H1's typed workload IR (design note §3.2; ruling R12).
//!
//! Every rank of a pipeline stage runs the same chain, and `after` is host-matched (ruling C1:
//! rank `r` of an operation waits, at its host, for each listed operation that runs there), so:
//!
//! - each fused segment (ruling A1) of a stage becomes one compute operation over the stage's
//!   ranks, with the segment's delays plus the per-rank delay of each single-server collective
//!   inside it (H2's `single_server_collective_delay_ns`), after whatever ended the previous
//!   segment at those ranks;
//! - each cross-host model-stream collective becomes one collective operation per group instance
//!   of the stage, after the segment that ends at it; the next segment follows every instance;
//! - each pipeline transfer becomes one Send/Recv operation per stage pair `(r, r ± W/PP)`, after
//!   the sender's segment; the sender's next segment follows the transfers (Megatron's send
//!   waits for completion) and the receiver's next segment follows its own previous segment and
//!   the transfers;
//! - each weight-gradient collective becomes one data-stream (stream 1) collective per instance,
//!   after the segment that ends at its fork in the instance's stage and after the instances of
//!   the previous data collective in R9's order that share a host with it;
//! - every collective carries its record column's (or transfer's) position in the realized start
//!   order as its `issue_ordinal` (ruling A7/C2), so SimAI's ECMP ports follow issue order.

use crate::workload::expert_tp::{ExpertDelays, predecessors};
use std::{collections::BTreeMap, ops::Range};

use crate::scenario::collective_shapes::{
    CollectiveShape, RoutingSkew, SeededAllToAll, simai_ring_channels,
};
use crate::scenario::workload::{
    Algorithm as IrAlgorithm, Collective, Operation, OperationKind, Transport, Workload,
};
use crate::topos::rail::{NvlinkDelayModel, ServerLocality};
use crate::workload::fusion::{DelayOverflow, fused_duration_ns, local_port_concurrency};

use super::{
    AicbError, Algorithm, ChainItem, CollectiveOp, ExpertRouting, GroupKind, Groups,
    PipelineTransfer, Plan, SegmentEnd, StartItem,
};

/// Builds the workload IR of a planned schedule.
pub fn lower_plan(
    plan: &Plan,
    groups: &Groups,
    routing: ExpertRouting,
    locality: &ServerLocality,
    mtu_bytes: u64,
    transport: Transport,
) -> Result<Workload, AicbError> {
    let mut ordinals = BTreeMap::new();
    let mut transfer_ordinals = BTreeMap::new();
    for (position, item) in plan.start_order.iter().enumerate() {
        match *item {
            StartItem::Collective(op) => {
                ordinals.insert(op, position as u64);
            }
            StartItem::Pipeline(transfer) => {
                transfer_ordinals.insert(transfer, position as u64);
            }
        }
    }
    let stage_ranks = groups.stage_ranks();
    let mut builder = Builder {
        experts: ExpertDelays::default(),
        workload: Workload {
            groups: Vec::new(),
            transports: vec![transport],
            operations: Vec::new(),
        },
        group_index: BTreeMap::new(),
        groups,
        routing,
    };
    // The Send/Recv operations of each transfer, created when first met (by its sender or its
    // receiver); their `after` is the sender's segment, set when the sender's chain reaches it.
    let mut transfers: BTreeMap<PipelineTransfer, Vec<usize>> = BTreeMap::new();
    // The compute operation that ends at each data collective's fork, by stage.
    let mut forks: BTreeMap<(usize, u32), usize> = BTreeMap::new();
    for (stage, chain) in plan.stages.iter().enumerate() {
        let stage = stage as u32;
        let ranks = (stage * stage_ranks..(stage + 1) * stage_ranks)
            .map(u64::from)
            .collect::<Vec<_>>();
        // What the next segment follows at this stage's ranks.
        let mut previous: Vec<usize> = Vec::new();
        let mut segments = chain.segments.iter();
        // A send or receive may directly precede the next collective.
        // Keep the compute that gated the transfers for native R4.
        let mut anchor = 0..0;
        for (index, item) in chain.items.iter().enumerate() {
            let end = match *item {
                ChainItem::Collective(op) if !plan.ops[op].fuses_into_segment() => {
                    SegmentEnd::Collective(op)
                }
                ChainItem::Fork(op) => SegmentEnd::Fork(op),
                ChainItem::Send(transfer) => SegmentEnd::Send(transfer),
                ChainItem::Receive(transfer) => SegmentEnd::Receive(transfer),
                _ => continue,
            };
            // Roots and adjacent pipeline points consume no delay segment.
            let follows_transfer = index > 0
                && matches!(
                    chain.items[index - 1],
                    ChainItem::Send(_) | ChainItem::Receive(_)
                );
            let compute = if (index == 0 || follows_transfer)
                && matches!(end, SegmentEnd::Collective(_) | SegmentEnd::Receive(_))
            {
                0..0
            } else {
                let segment = segments
                    .next()
                    .ok_or_else(|| AicbError::new("a cross-host point has no preceding delay"))?;
                if segment.end != end {
                    return Err(AicbError::new(format!(
                        "the chain's segment ends at {:?}, its cross-host point is {end:?}",
                        segment.end
                    )));
                }
                builder.segment(plan, segment, &ranks, &mut previous, locality, mtu_bytes)?
            };
            match end {
                SegmentEnd::Terminal => unreachable!("a terminal segment has no network boundary"),
                SegmentEnd::Collective(op) => {
                    let collective = &plan.ops[op];
                    let ordinal = ordinals[&op];
                    // A real segment has already consumed previous. For an immediate
                    // issue, keep the prior compute and join only the matching pairs.
                    let pending = std::mem::take(&mut previous);
                    let compute = if pending.is_empty() {
                        compute
                    } else {
                        anchor.clone()
                    };
                    for instance in builder.stage_instances(collective.group, stage) {
                        let kind = builder.collective(collective, instance, ordinal)?;
                        let members = builder.groups.family(collective.group).group(instance);
                        let mut after = predecessors(&compute, ranks[0], members);
                        // Each transfer contributes one pair per stage rank, in order.
                        for pairs in pending.chunks(ranks.len()) {
                            after.extend(
                                members
                                    .iter()
                                    .map(|&rank| pairs[(rank as u64 - ranks[0]) as usize]),
                            );
                        }
                        previous.push(builder.push_instance(
                            collective.group,
                            instance,
                            after,
                            0,
                            kind,
                        ));
                    }
                }
                SegmentEnd::Fork(op) => {
                    forks.insert((op, stage), compute.start);
                    previous.extend(compute);
                }
                SegmentEnd::Send(transfer) => {
                    let operations =
                        builder.transfer(&mut transfers, transfer, &transfer_ordinals, plan)?;
                    for &operation in &operations {
                        let group = builder.workload.operations[operation].group;
                        builder.workload.operations[operation].after =
                            predecessors(&compute, ranks[0], &builder.workload.groups[group][..1]);
                    }
                    anchor = compute;
                    previous.extend(operations);
                }
                SegmentEnd::Receive(transfer) => {
                    let operations =
                        builder.transfer(&mut transfers, transfer, &transfer_ordinals, plan)?;
                    if matches!(chain.items.get(index + 1), Some(ChainItem::Collective(op)) if !plan.ops[*op].fuses_into_segment())
                    {
                        // An adjacent send has already set the compute anchor.
                        if !compute.is_empty() {
                            anchor = compute;
                        }
                        if anchor.is_empty() {
                            return Err(AicbError::new(
                                "a pipeline collective after a receive needs a compute ancestor",
                            ));
                        }
                    } else {
                        previous.extend(compute);
                    }
                    previous.extend(operations);
                }
            }
        }
        if let Some(segment) = segments.next() {
            if segment.end != SegmentEnd::Terminal {
                return Err(AicbError::new("unexpected trailing segment"));
            }
            builder.segment(plan, segment, &ranks, &mut previous, locality, mtu_bytes)?;
        }
    }
    // The data queue, in R9's start order.
    let mut previous_data: Option<(GroupKind, Vec<usize>)> = None;
    for &op in &plan.data_queue.order {
        let collective = &plan.ops[op];
        let ordinal = ordinals[&op];
        let family = groups.family(collective.group);
        let mut operations = Vec::with_capacity(family.len());
        for instance in 0..family.len() {
            let stage = family.group(instance)[0] / stage_ranks;
            let fork = *forks
                .get(&(op, stage))
                .ok_or_else(|| AicbError::new("a data collective has no fork in its stage"))?;
            let mut after =
                if builder.workload.groups[builder.workload.operations[fork].group].len() == 1 {
                    family
                        .group(instance)
                        .iter()
                        .map(|&rank| fork + (rank - stage * stage_ranks) as usize)
                        .collect()
                } else {
                    vec![fork]
                };
            if let Some((previous_kind, previous_operations)) = &previous_data {
                // The previous data collective's instances that share a host with this one.
                let previous_family = groups.family(*previous_kind);
                let mut shared = family
                    .group(instance)
                    .iter()
                    .filter_map(|&rank| previous_family.group_index_of(rank))
                    .collect::<Vec<_>>();
                shared.sort_unstable();
                shared.dedup();
                after.extend(shared.into_iter().map(|index| previous_operations[index]));
            }
            let kind = builder.collective(collective, instance, ordinal)?;
            operations.push(builder.push_instance(collective.group, instance, after, 1, kind));
        }
        previous_data = Some((collective.group, operations));
    }
    if transfers
        .values()
        .flatten()
        .any(|&operation| builder.workload.operations[operation].after.is_empty())
    {
        return Err(AicbError::new("a pipeline transfer has no sender segment"));
    }
    Ok(builder.workload)
}

struct Builder<'a> {
    experts: ExpertDelays,
    workload: Workload,
    group_index: BTreeMap<Vec<u64>, usize>,
    groups: &'a Groups,
    routing: ExpertRouting,
}

impl Builder<'_> {
    fn segment(
        &mut self,
        plan: &Plan,
        segment: &super::Segment,
        ranks: &[u64],
        previous: &mut Vec<usize>,
        locality: &ServerLocality,
        mtu: u64,
    ) -> Result<Range<usize>, AicbError> {
        let hosts = ranks[0] as usize..(ranks[ranks.len() - 1] as usize + 1);
        if locality.profile().nvlink_delay_model == NvlinkDelayModel::Load
            && segment.single_server_ops.iter().any(|&id| {
                let op = &plan.ops[id];
                op.algorithm == Algorithm::AllToAll && op.matrix.is_some()
            })
        {
            return Err(AicbError::new(
                "nvlink_delay_model = \"load\" does not support fused matrix-bearing local \
                 DP_EP all-to-all",
            ));
        }
        let local_shapes = segment.single_server_ops.iter().filter_map(|&id| {
            let op = &plan.ops[id];
            if op.group == GroupKind::Tp && op.matrix.is_some() {
                return None;
            }
            let port_concurrency = if op.matrix.is_some() {
                op.channels
            } else {
                let shape = match op.algorithm {
                    Algorithm::AllGather => CollectiveShape::AllGather,
                    Algorithm::AllReduce => CollectiveShape::AllReduce,
                    Algorithm::ReduceScatter => CollectiveShape::ReduceScatter,
                    Algorithm::AllToAll => CollectiveShape::AllToAll,
                };
                local_port_concurrency(shape, op.group_size, op.channels)
            };
            Some((op.steps, op.message_bytes, port_concurrency))
        });
        let mut duration_ns = fused_duration_ns(segment.delay_ns, local_shapes, locality, mtu)
            .map_err(|err| match err {
                DelayOverflow::LocalCollective => {
                    AicbError::new("a single-server collective's delay overflows")
                }
                DelayOverflow::Segment => AicbError::new("a fused segment's delay overflows"),
            })?;
        if let ExpertRouting::Imbalanced(p) = self.routing {
            for &id in &segment.single_server_ops {
                let op = &plan.ops[id];
                let (GroupKind::Tp, Some(m)) = (op.group, op.matrix) else {
                    continue;
                };
                let Some(group) = m.dispatch_group else {
                    // Standalone EP1 retains every copy. Its common delay must
                    // neither read nor populate a later dispatch's matrix.
                    let delay = p
                        .tokens_per_rank
                        .checked_mul(u64::from(p.topk))
                        .and_then(|copies| copies.checked_mul(m.bytes_per_copy))
                        .and_then(|bytes| {
                            locality.local_expert_tp_delay_ns(
                                bytes,
                                u64::from(op.channels),
                                u64::from(op.steps),
                                mtu,
                            )
                        })
                        .ok_or_else(|| AicbError::new("local expert TP delay overflows"))?;
                    duration_ns = duration_ns
                        .checked_add(delay)
                        .ok_or_else(|| AicbError::new("a fused segment's delay overflows"))?;
                    continue;
                };
                self.experts
                    .charge(
                        (p, u64::from(m.matrix)),
                        self.groups.family(group).groups(),
                        hosts.clone(),
                        (m.bytes_per_copy, op.steps, op.channels),
                        locality,
                        mtu,
                    )
                    .map_err(AicbError::new)?;
            }
            if self.experts.pending() {
                return self
                    .experts
                    .push_segment(
                        &mut self.workload,
                        hosts,
                        &std::mem::take(previous),
                        duration_ns,
                    )
                    .map_err(AicbError::new);
            }
        }
        let id = self.push_hosts(
            ranks,
            std::mem::take(previous),
            0,
            OperationKind::Compute { duration_ns },
        );
        Ok(id..id + 1)
    }

    fn group(&mut self, hosts: Vec<u64>) -> usize {
        let workload = &mut self.workload;
        *self.group_index.entry(hosts).or_insert_with_key(|hosts| {
            workload.groups.push(hosts.clone());
            workload.groups.len() - 1
        })
    }

    fn push_hosts(
        &mut self,
        hosts: &[u64],
        after: Vec<usize>,
        stream: u32,
        kind: OperationKind,
    ) -> usize {
        let group = self.group(hosts.to_vec());
        self.workload.operations.push(Operation {
            group,
            after,
            stream,
            kind,
        });
        self.workload.operations.len() - 1
    }

    fn push_instance(
        &mut self,
        family: GroupKind,
        instance: usize,
        after: Vec<usize>,
        stream: u32,
        kind: OperationKind,
    ) -> usize {
        let hosts = self
            .groups
            .family(family)
            .group(instance)
            .iter()
            .map(|&rank| u64::from(rank))
            .collect::<Vec<_>>();
        self.push_hosts(&hosts, after, stream, kind)
    }

    /// The instances of a family that lie in pipeline stage `stage`.
    fn stage_instances(&self, family: GroupKind, stage: u32) -> Vec<usize> {
        let stage_ranks = self.groups.stage_ranks();
        let family = self.groups.family(family);
        (0..family.len())
            .filter(|&instance| family.group(instance)[0] / stage_ranks == stage)
            .collect()
    }

    /// The Send/Recv operations of a transfer: one per pair, sender first.
    fn transfer(
        &mut self,
        transfers: &mut BTreeMap<PipelineTransfer, Vec<usize>>,
        transfer: PipelineTransfer,
        ordinals: &BTreeMap<PipelineTransfer, u64>,
        plan: &Plan,
    ) -> Result<Vec<usize>, AicbError> {
        if let Some(operations) = transfers.get(&transfer) {
            return Ok(operations.clone());
        }
        let ordinal = *ordinals
            .get(&transfer)
            .ok_or_else(|| AicbError::new("a pipeline transfer is not in the start order"))?;
        let bytes = plan.pipeline_bytes;
        let stage_ranks = self.groups.stage_ranks();
        let low = transfer.boundary * stage_ranks;
        let mut operations = Vec::with_capacity(stage_ranks as usize);
        for rank in low..low + stage_ranks {
            let (sender, receiver) = if transfer.backward {
                (rank + stage_ranks, rank)
            } else {
                (rank, rank + stage_ranks)
            };
            operations.push(self.push_hosts(
                &[u64::from(sender), u64::from(receiver)],
                Vec::new(),
                0,
                OperationKind::Collective(Collective {
                    algorithm: IrAlgorithm::SendRecv,
                    bytes,
                    transport: 0,
                    channels: None,
                    uniform_floor: false,
                    seeded: None,
                    issue_ordinal: Some(ordinal),
                }),
            ));
        }
        transfers.insert(transfer, operations.clone());
        Ok(operations)
    }

    fn collective(
        &self,
        collective: &CollectiveOp,
        instance: usize,
        issue_ordinal: u64,
    ) -> Result<OperationKind, AicbError> {
        let ranks = self.groups.family(collective.group).group(instance);
        let hosts = ranks
            .iter()
            .map(|&rank| u64::from(rank))
            .collect::<Vec<_>>();
        let algorithm = match collective.algorithm {
            Algorithm::AllGather => IrAlgorithm::AllGather,
            Algorithm::AllReduce => IrAlgorithm::AllReduce,
            Algorithm::ReduceScatter => IrAlgorithm::ReduceScatter,
            Algorithm::AllToAll => IrAlgorithm::AllToAll,
        };
        let seeded = match (self.routing, collective.matrix) {
            (ExpertRouting::Imbalanced(params), Some(m)) => {
                Some(params.matrix(u64::from(m.matrix), instance, m.transpose, m.bytes_per_copy))
            }
            _ => None,
        };
        WireCollective {
            algorithm,
            bytes: collective.total_bytes,
            single_ring: false,
            seeded,
        }
        .operation(&hosts, self.groups.gpus_per_server, issue_ordinal)
        .ok_or_else(|| {
            AicbError::new(format!(
                "{:?} group {instance} is not SimAI-regular",
                collective.group
            ))
        })
    }
}

impl super::ImbalanceParams {
    pub(in crate::workload) fn matrix(
        self,
        matrix: u64,
        instance: usize,
        transpose: bool,
        bytes_per_copy: u64,
    ) -> SeededAllToAll {
        SeededAllToAll {
            seed: self.seed,
            matrix,
            group: instance as u64,
            transpose,
            experts: u64::from(self.experts),
            topk: u64::from(self.topk),
            tokens: self.tokens_per_rank,
            bytes_per_copy,
            skew: if self.zipf == 0 {
                RoutingSkew::Uniform
            } else {
                RoutingSkew::Zipf1
            },
        }
    }
}

/// Materialize an issued collective. The ordinary channel rings and a mesh's
/// seeded token matrix have the same IR representation for both workload inputs.
pub(in crate::workload) struct WireCollective {
    pub algorithm: IrAlgorithm,
    pub bytes: u64,
    pub single_ring: bool,
    pub seeded: Option<SeededAllToAll>,
}

impl WireCollective {
    pub(in crate::workload) fn operation(
        self,
        hosts: &[u64],
        gpus_per_server: u32,
        ordinal: u64,
    ) -> Option<OperationKind> {
        let channels = if self.algorithm == IrAlgorithm::AllToAll || self.single_ring {
            None
        } else {
            Some(simai_ring_channels(hosts, |rank| {
                rank / u64::from(gpus_per_server)
            })?)
        };
        Some(OperationKind::Collective(Collective {
            algorithm: self.algorithm,
            bytes: self.bytes,
            transport: 0,
            channels,
            uniform_floor: self.seeded.is_none(),
            seeded: self.seeded,
            issue_ordinal: Some(ordinal),
        }))
    }
}

#[cfg(test)]
#[path = "pipeline_tests.rs"]
mod tests;
