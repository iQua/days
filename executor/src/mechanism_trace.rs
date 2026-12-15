//! Stable exact-integer certificates for stateful mechanism replay.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write};

use crate::{
    CollectiveAlgorithm, CollectivePhase, DcqcnController, DcqcnTransitionRecord, EventKey,
    EventKind, ExactRational, FlowId, GeneratorStatus, LinkId, NodeId, NodeKind, PacketDescriptor,
    PayloadId, SchedulerKind, SimulationImage, SwitchQueueState, WfqSchedulerState,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RateReplayConfig {
    pub pacing_interval_ns: u64,
    pub packet_size_bytes: u64,
    pub total_bytes: u64,
    pub rate_numerator_bits_per_second: u64,
    pub rate_denominator: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RateReplayState {
    pub packets_emitted: u64,
    pub bytes_emitted: u64,
    pub credit_quanta: u128,
    pub status: GeneratorStatus,
    pub next_time_ns: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RateTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub flow: FlowId,
    pub payload: PayloadId,
    pub stop_time_ns: u64,
    pub current_packet_size_bytes: u64,
    pub config: RateReplayConfig,
    pub before: RateReplayState,
    pub after: RateReplayState,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PfcOccupancyAction {
    Admit,
    Drain,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PfcControlAction {
    Pause,
    Resume,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PfcThresholdTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub queue_id: u64,
    pub controlled_link: LinkId,
    pub priority: u8,
    pub xon_bytes: u64,
    pub xoff_bytes: u64,
    pub buffer_capacity_bytes: u64,
    pub amount_bytes: u64,
    pub action: PfcOccupancyAction,
    pub before_occupancy_bytes: u64,
    pub before_asserted: bool,
    pub after_occupancy_bytes: u64,
    pub after_asserted: bool,
    pub emitted: Option<PfcControlAction>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PfcControlTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub queue_id: u64,
    pub controlled_link: LinkId,
    pub controller: NodeId,
    pub priority: u8,
    pub action: PfcControlAction,
    pub before_controllers: Vec<NodeId>,
    pub after_controllers: Vec<NodeId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SchedulerPacket {
    pub payload: PayloadId,
    pub flow: FlowId,
    pub size_bytes: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DrrTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub queue_id: u64,
    pub class_count: u64,
    pub quanta_bytes: Vec<u64>,
    pub before_deficits_bytes: Vec<u64>,
    pub before_current_class: u64,
    pub scan_steps: u128,
    pub eligible_packets: Vec<SchedulerPacket>,
    pub selected_payload: PayloadId,
    pub after_deficits_bytes: Vec<u64>,
    pub after_current_class: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WrrTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub queue_id: u64,
    pub class_count: u64,
    pub weights: Vec<u64>,
    pub before_packets_sent: Vec<u64>,
    pub before_current_class: u64,
    pub eligible_packets: Vec<SchedulerPacket>,
    pub selected_payload: PayloadId,
    pub after_packets_sent: Vec<u64>,
    pub after_current_class: u64,
}

/// Which exact WFQ transition a [`WfqTransitionRecord`] records, by the event that performs it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WfqTransitionKind {
    /// An admitted packet's arrival (phase 0): virtual time advances (or resets on an idle
    /// scheduler) and the packet gets its finish tag.
    Enqueue,
    /// A service start (`TxReady`, phase 2): the scheduler state is unchanged, and the served
    /// packet is the waiting packet with the least finish tag among those PFC does not pause.
    Select,
    /// A service completion (`TxComplete`, phase 1): advance through fluid departures,
    /// retire the physical packet and reset virtual time on physical idle.
    Complete,
}

/// The exact WFQ scheduler state a transition reads and writes. Virtual time and finish tags are
/// normalized by the queue's link rate (bits, not seconds), as in [`WfqSchedulerState`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WfqReplayState {
    pub virtual_time: ExactRational,
    pub last_updated_ns: u64,
    /// During a busy period a class contributes weight exactly while its last
    /// finish tag exceeds virtual time. Equal virtual departures leave together.
    pub finish_times: Vec<ExactRational>,
    /// Physical counts (waiting plus in service), used for the idle reset.
    pub active_packets: Vec<u64>,
}

impl WfqReplayState {
    pub fn of(state: &WfqSchedulerState) -> Self {
        Self {
            virtual_time: state.virtual_time.clone(),
            last_updated_ns: state.last_updated_ns,
            finish_times: state.finish_times.clone(),
            active_packets: state.active_packets.clone(),
        }
    }
}

/// One packet waiting at a WFQ service decision.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WfqQueuedPacket {
    pub packet: SchedulerPacket,
    /// The packet's PFC class (its flow's packet priority), which decides whether a paused
    /// priority holds it back. Zero on a queue without a PFC monitor.
    pub pfc_priority: u8,
    pub finish: ExactRational,
}

/// One exact WFQ transition of a switch egress queue (P16 L2; the `wfq` mode of LeanGuard's
/// `days_mechanisms_check`), recorded after the event from the executor's state.
///
/// The record carries the state after the transition only: the scheduler changes only at these
/// transitions, so [`wfq_transitions_csv`] writes each row's `before` state as the queue's state
/// after its previous row (for its first, the queue's state in the image the run starts from). A
/// change made between two rows would show in the second row's `after`, which the checker
/// recomputes from `before`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WfqTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub queue_id: u64,
    pub kind: WfqTransitionKind,
    /// The egress link's rate, which converts elapsed nanoseconds into virtual time.
    pub rate_bps: u64,
    pub weights: Vec<u64>,
    /// The packet enqueued, served, or completed.
    pub packet: SchedulerPacket,
    /// The enqueued packet's virtual start, `max(virtual time, its class's last finish tag)`.
    pub virtual_start: Option<ExactRational>,
    /// The packet's finish tag; `None` at a completion, whose tag the executor has dropped (the
    /// CSV writes the tag of the packet's selection).
    pub finish: Option<ExactRational>,
    pub after: WfqReplayState,
    /// At a selection: every packet waiting before it, the served one first and then the rest in
    /// queue order.
    pub queued_packets: Vec<WfqQueuedPacket>,
    /// At a selection: the PFC priorities paused at the queue's egress, ascending.
    pub paused_priorities: Vec<u8>,
    /// At an enqueue: the packet's PFC class (its flow's packet priority), zero on a queue
    /// without a PFC monitor. Zero on the other rows.
    pub pfc_priority: u8,
}

/// One observed transition at a switch FIFO egress.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FifoTransitionKind {
    Enqueue,
    Schedule { departure_time_ns: u64 },
    Depart,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FifoTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub queue_id: u64,
    pub kind: FifoTransitionKind,
    pub packet: SchedulerPacket,
    /// The flow's packet priority when a PFC monitor is present, zero otherwise.
    pub pfc_priority: u8,
    /// The PFC classes paused at the egress at this event, in ascending order.
    pub paused_priorities: Vec<u8>,
}

/// Which Static Priority transition an [`SpTransitionRecord`] records, by the event that performs
/// it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpTransitionKind {
    /// An admitted packet's arrival (phase 0).
    Enqueue,
    /// A service start (`TxReady`, phase 2), with the time its transmission completes.
    Schedule,
    /// A service completion (`TxComplete`, phase 1).
    Depart,
}

/// One Static Priority transition of a switch egress queue (P16 L2; LeanGuard's `days_sp_check`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SpTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub queue_id: u64,
    pub kind: SpTransitionKind,
    pub class_count: u64,
    pub packet: SchedulerPacket,
    /// `flow % class_count`.
    pub class_id: u64,
    /// The class's priority; a greater value is served first.
    pub priority: u64,
    /// The transmission's completion time, on `Schedule` and `Depart` rows.
    pub departure_time_ns: Option<u64>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollectiveActivationCause {
    LocalCompletion,
    InboundArrival,
}

/// Transport or timer that carries a dependency-gated stage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollectiveStageKind {
    /// A collective stage carried by an ordinary TCP generator.
    Tcp,
    /// A delay-only compute stage.
    Compute,
    /// A collective stage carried by a RoCE queue pair (P15; `qp-schema.md` Amendment 4).
    Roce,
    /// A same-server collective stage carried by a stage notify (P16 H2): its row writes the chunk
    /// as `packet_size_bytes`, the sender's lead as `interval_ns`, and the message delay (lead plus
    /// lane) as `duration_ns`.
    Notify,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CollectiveProgressRecord {
    pub key: EventKey,
    /// Distinguishes progress transitions caused by the same executor event.
    pub ordinal: u64,
    pub node: NodeId,
    pub flow: FlowId,
    pub cause: CollectiveActivationCause,
    pub cause_flow: FlowId,
    pub arrival_bytes: u64,
    /// Collective identity; the compute-group identity for a compute stage.
    pub collective_id: u64,
    /// `None` for a compute stage.
    pub algorithm: Option<CollectiveAlgorithm>,
    pub group_size: u32,
    pub declared_total_bytes: u64,
    pub rank: u32,
    /// `None` for a compute stage.
    pub phase: Option<CollectivePhase>,
    /// One-based collective step; zero for a compute stage.
    pub step: u32,
    pub chunk_offset_bytes: u64,
    pub chunk_bytes: u64,
    /// A transport stage's MSS or MTU, and a RoCE stage's pacing interval; zero for a compute
    /// stage (the certificate writer names its inbound predecessors' transport).
    pub packet_size_bytes: u64,
    pub interval_ns: u64,
    pub stop_time_ns: u64,
    /// The inbound requirement: the inbound predecessors' summed totals, zero without any.
    pub inbound_predecessor_bytes: u64,
    pub before_local_complete: bool,
    /// Local predecessors complete before this transition (a join counts several).
    pub before_local_completed: u32,
    pub before_inbound_complete: bool,
    pub before_inbound_bytes: u64,
    /// Whether this prerequisite transition unblocked the stage and emitted its first packet.
    pub activated: bool,
    pub after_local_complete: bool,
    pub after_local_completed: u32,
    pub after_inbound_complete: bool,
    pub after_inbound_bytes: u64,
    pub after_packets_emitted: u64,
    pub after_bytes_emitted: u64,
    pub after_status: GeneratorStatus,
    pub after_next_time_ns: u64,
    pub stage_kind: CollectiveStageKind,
    /// Compute interval of a delay-only stage; zero for every data stage.
    pub duration_ns: u64,
    /// Inbound rows: the arriving data segment `[segment_sequence, segment_sequence +
    /// segment_bytes)`, from a TCP sequence number or a RoCE PSN. Every segment of a pending
    /// inbound predecessor is logged, including ones that do not advance the receiver's in-order
    /// frontier. Zero on local rows.
    pub segment_sequence: u64,
    pub segment_bytes: u64,
    /// Local rows caused by a TCP or RoCE stage: the completing ACK's cumulative acknowledgment.
    /// Zero for a compute cause and on inbound rows.
    pub ack_number: u64,
    /// Local rows: when the completing signal originated. TCP: when the segment answered by the
    /// completing ACK was sent (the ACK echoes it). Compute: when the timer was armed. Zero on
    /// inbound rows.
    pub cause_origin_ns: u64,
    /// Local rows: TCP, the unloaded round trip of that segment (forward route) and the ACK
    /// (reverse route), a lower bound on `time - cause_origin_ns`; compute, the timer duration,
    /// met exactly. Zero on inbound rows.
    pub cause_delay_ns: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MechanismTransitionRecord {
    Rate(RateTransitionRecord),
    PfcThreshold(PfcThresholdTransitionRecord),
    PfcControl(PfcControlTransitionRecord),
    Drr(DrrTransitionRecord),
    Wrr(WrrTransitionRecord),
    Dcqcn(DcqcnTransitionRecord),
    Collective(CollectiveProgressRecord),
    /// A RoCE queue pair's reliability transition (P15; schema `qp-schema.md`).
    Roce(crate::RoceTransitionRecord),
    /// An exact WFQ transition (P16 L2), boxed so the enum keeps the size of its other variants.
    Wfq(Box<WfqTransitionRecord>),
    /// A Static Priority transition (P16 L2).
    Sp(SpTransitionRecord),
    /// A FIFO service transition under the egress queue's current PFC pause state.
    Fifo(FifoTransitionRecord),
}

impl MechanismTransitionRecord {
    pub const fn key(&self) -> EventKey {
        match self {
            Self::Rate(record) => record.key,
            Self::PfcThreshold(record) => record.key,
            Self::PfcControl(record) => record.key,
            Self::Drr(record) => record.key,
            Self::Wrr(record) => record.key,
            Self::Dcqcn(record) => record.key,
            Self::Collective(record) => record.key,
            Self::Roce(record) => record.key(),
            Self::Wfq(record) => record.key,
            Self::Sp(record) => record.key,
            Self::Fifo(record) => record.key,
        }
    }

    pub const fn canonical_order_key(&self) -> (EventKey, u8, u64) {
        let (tag, ordinal) = match self {
            Self::Rate(_) => (0, 0),
            Self::PfcThreshold(_) => (1, 0),
            Self::PfcControl(_) => (2, 0),
            Self::Drr(_) => (3, 0),
            Self::Wrr(_) => (4, 0),
            // A single host RESUME can advance several queue-pair controllers.
            Self::Dcqcn(record) => (5, record.flow.0),
            Self::Collective(record) => (6, record.ordinal),
            // A host RESUME yields one `resume` row per restarted queue pair at one key.
            Self::Roce(record) => (7, record.flow().0),
            Self::Wfq(_) => (8, 0),
            Self::Sp(_) => (9, 0),
            Self::Fifo(_) => (10, 0),
        };
        (self.key(), tag, ordinal)
    }
}

/// The collective progress CSV (P14's schema). RoCE stages write `stage_kind = roce` rows under
/// the same columns, as pinned by Amendment 4 of `days-gpu/plans/briefs/p15/qp-schema.md`: the MTU
/// and pacing interval in `packet_size_bytes` and `interval_ns`, the PSN in `segment_sequence`,
/// and the Go-back-N frontier's advance in `arrival_bytes`. A compute stage whose inbound
/// predecessors are RoCE queue pairs names their MTU and pacing interval there (Amendment 5).
///
/// P16 H1 (counted joins) replaces the single `local_predecessor_flow_id` and
/// `inbound_predecessor_flow_id` columns by predecessor lists and appends the operation columns,
/// read from `image`'s stage records: the row stage's `channel`, `chunk_policy` and
/// `channel_policy`; `local_predecessors` and `inbound_predecessors` (`;`-separated flow ids,
/// ascending) and `local_required`; the local completion count before and after; and
/// `cause_total_bytes`, the byte total of the cause flow (zero for a compute stage); and
/// `group_stages`, the stages of the row's collective or compute group in the image (a seeded
/// all-to-all has no stage for a pair of zero bytes); and `seeded_matrix`, a seeded all-to-all's
/// matrix parameters (`seed;matrix;group;transpose;experts;topk;tokens;bytes_per_copy;skew`),
/// from which LeanGuard re-derives every pair's bytes, empty on every other row; and
/// `cause_kind`, what carries the cause flow (`tcp`, `roce`, `notify` for a stage notify, or
/// `compute`), which decides how LeanGuard replays an arrival and binds a completion; and
/// `cause_collective_id`, a stage-notify cause's collective, empty for any other cause; and
/// `target_node`, the host the row's stage delivers to (a compute stage's own host), which binds
/// every stage that names it as an inbound predecessor to that host (the sendrecv-cert lane: a
/// Send/Recv's receiver has no stage of its own to place it); and `cause_target_node`, the host
/// the cause flow is delivered to (a compute cause's own host), which records an ungated root's
/// delivery host on the rows it causes, since it logs no row of its own (fix round 2).
///
/// P16 H1 fix round 2 (review N1): a stage notify is delay-only, delivered exactly its delay `d`
/// (its timer's lead plus its lane) after its release. Its delivery rows name that release and
/// delay, as timer completions do: `cause_origin_ns` = the delivery time minus `d`, and
/// `cause_delay_ns` = `d`. (The progress record keeps zero there on every inbound row; only the
/// certificate names the notify's.)
/// `inbound_predecessor_bytes` is the stage's
/// inbound requirement: the summed totals of its inbound predecessors, zero without any.
pub fn collective_transitions_csv(
    records: &[MechanismTransitionRecord],
    image: &crate::SimulationImage,
) -> Result<String, CollectiveTraceError> {
    // Every stage record, byte total and carrier by flow id, gathered once.
    let mut stages = vec![None; image.flows.len()];
    let mut totals = vec![(0_u64, Carrier::Compute); image.flows.len()];
    let mut group_stages = std::collections::BTreeMap::<(bool, u64), u64>::new();
    for state in &image.host_states {
        for (generator, stage) in state.generators_with_stages() {
            if let Some(stage) = stage {
                let group = match stage.role {
                    crate::StageRole::Collective(identity) => (false, identity.collective_id),
                    crate::StageRole::Compute(compute) => (true, compute.compute_id),
                };
                *group_stages.entry(group).or_default() += 1;
            }
            let Ok(index) = usize::try_from(generator.flow.0) else {
                continue;
            };
            if index < stages.len() {
                stages[index] = stage;
                totals[index] = match (generator.kind, stage.map(|stage| stage.role)) {
                    (crate::FlowGeneratorKind::Tcp(tcp), _) => (tcp.total_bytes, Carrier::Tcp),
                    (crate::FlowGeneratorKind::Roce(roce), _) => (
                        roce.pacer.total_bytes,
                        Carrier::Roce(roce.pacer.mtu_bytes, roce.pacer.pacing_interval_ns),
                    ),
                    // A stage notify (P16 H2) carries its chunk on a constant timer, delivered its
                    // lead plus its lane after its release.
                    (
                        crate::FlowGeneratorKind::Constant(constant),
                        Some(crate::StageRole::Collective(identity)),
                    ) => (
                        constant.packet_size_bytes,
                        Carrier::Notify {
                            delay_ns: constant
                                .interval_ns
                                .checked_add(constant.first_departure_ns)
                                .ok_or(CollectiveTraceError::NotifyTiming {
                                    flow: generator.flow,
                                })?,
                            collective_id: identity.collective_id,
                        },
                    ),
                    _ => (0, Carrier::Compute),
                };
            }
        }
    }
    let stage_of = |flow: FlowId| {
        usize::try_from(flow.0)
            .ok()
            .and_then(|index| stages.get(index).copied().flatten())
    };
    let totals_of = |flow: FlowId| {
        usize::try_from(flow.0)
            .ok()
            .and_then(|index| totals.get(index).copied())
            .unwrap_or((0, Carrier::Compute))
    };
    // Amendment 5: the one fabric transport of a compute stage's inbound predecessors; a stage
    // notify delivers its chunk whole and names none.
    let inbound_transport = |flow: FlowId, dependencies: crate::StageDependencies| {
        let mut transports = dependencies.inbound.iter(&image.stage_joins).filter_map(
            |predecessor| match totals_of(predecessor).1 {
                Carrier::Roce(mtu, interval) => Some((mtu, interval)),
                Carrier::Tcp => Some((0, 0)),
                Carrier::Notify { .. } | Carrier::Compute => None,
            },
        );
        let first = transports.next().unwrap_or_default();
        if transports.all(|transport| transport == first) {
            Ok(first)
        } else {
            Err(CollectiveTraceError::MixedInboundTransports { flow })
        }
    };
    let list = |predecessors: crate::StagePredecessors| {
        predecessors
            .iter(&image.stage_joins)
            .map(|flow| flow.0.to_string())
            .collect::<Vec<_>>()
            .join(";")
    };
    let mut records = records
        .iter()
        .filter_map(|record| match record {
            MechanismTransitionRecord::Collective(record) => Some(*record),
            _ => None,
        })
        .collect::<Vec<_>>();
    records.sort_by_key(|record| (record.key, record.ordinal));
    if let Some(duplicate) = records
        .windows(2)
        .find(|pair| (pair[0].key, pair[0].ordinal) == (pair[1].key, pair[1].ordinal))
    {
        return Err(CollectiveTraceError::Duplicate(MechanismTraceError {
            mechanism: "collective",
            duplicate_key: duplicate[0].key,
        }));
    }

    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,ordinal,node_id,flow_id,cause,cause_flow_id,arrival_bytes,collective_id,algorithm,group_size,declared_total_bytes,rank,collective_phase,step,chunk_offset_bytes,chunk_bytes,packet_size_bytes,interval_ns,stop_time_ns,inbound_predecessor_bytes,before_local_complete,before_inbound_complete,before_inbound_bytes,activated,after_local_complete,after_inbound_complete,after_inbound_bytes,after_packets_emitted,after_bytes_emitted,after_status,after_next_time_ns,stage_kind,duration_ns,segment_sequence,segment_bytes,ack_number,cause_origin_ns,cause_delay_ns,channel,chunk_policy,channel_policy,local_predecessors,inbound_predecessors,local_required,before_local_completed,after_local_completed,cause_total_bytes,group_stages,seeded_matrix,cause_kind,cause_collective_id,target_node,cause_target_node\n",
    );
    for record in records {
        let stage = stage_of(record.flow);
        let dependencies = stage.map(|stage| stage.dependencies);
        let identity = stage.and_then(|stage| match stage.role {
            crate::StageRole::Collective(identity) => Some(identity),
            crate::StageRole::Compute(_) => None,
        });
        let carrier = totals_of(record.cause_flow).1;
        // A stage notify's delivery names its release and delay (review N1).
        let (cause_origin_ns, cause_delay_ns) = match (record.cause, carrier) {
            (CollectiveActivationCause::InboundArrival, Carrier::Notify { delay_ns, .. }) => (
                record.key.time_ns.checked_sub(delay_ns).ok_or(
                    CollectiveTraceError::NotifyTiming {
                        flow: record.cause_flow,
                    },
                )?,
                delay_ns,
            ),
            _ => (record.cause_origin_ns, record.cause_delay_ns),
        };
        let (packet_size_bytes, interval_ns) = match (record.stage_kind, dependencies) {
            (CollectiveStageKind::Compute, Some(dependencies)) => {
                inbound_transport(record.flow, dependencies)?
            }
            _ => (record.packet_size_bytes, record.interval_ns),
        };
        writeln!(
            csv,
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.ordinal,
            record.node.0,
            record.flow.0,
            collective_cause(record.cause),
            record.cause_flow.0,
            record.arrival_bytes,
            record.collective_id,
            record.algorithm.map_or("", collective_algorithm),
            record.group_size,
            record.declared_total_bytes,
            record.rank,
            record.phase.map_or("", collective_phase),
            record.step,
            record.chunk_offset_bytes,
            record.chunk_bytes,
            packet_size_bytes,
            interval_ns,
            record.stop_time_ns,
            record.inbound_predecessor_bytes,
            bit(record.before_local_complete),
            bit(record.before_inbound_complete),
            record.before_inbound_bytes,
            bit(record.activated),
            bit(record.after_local_complete),
            bit(record.after_inbound_complete),
            record.after_inbound_bytes,
            record.after_packets_emitted,
            record.after_bytes_emitted,
            status(record.after_status),
            record.after_next_time_ns,
            collective_stage_kind(record.stage_kind),
            record.duration_ns,
            record.segment_sequence,
            record.segment_bytes,
            record.ack_number,
            cause_origin_ns,
            cause_delay_ns,
            identity.map_or(0, |identity| identity.channel),
            identity.map_or("", |identity| chunk_policy(identity.chunk_policy)),
            identity.map_or("", |identity| channel_policy(identity.channel_policy)),
            dependencies.map_or_else(String::new, |dependencies| list(dependencies.local)),
            dependencies.map_or_else(String::new, |dependencies| list(dependencies.inbound)),
            dependencies.map_or(0, |dependencies| dependencies.local.count()),
            record.before_local_completed,
            record.after_local_completed,
            totals_of(record.cause_flow).0,
            group_stages
                .get(&(
                    record.stage_kind == CollectiveStageKind::Compute,
                    record.collective_id
                ))
                .copied()
                .unwrap_or(0),
            identity
                .and_then(|identity| {
                    image
                        .seeded_all_to_alls
                        .binary_search_by_key(&identity.collective_id, |entry| {
                            entry.collective_id
                        })
                        .ok()
                })
                .map_or_else(String::new, |index| seeded_matrix(
                    &image.seeded_all_to_alls[index].matrix
                )),
            match carrier {
                Carrier::Tcp => "tcp",
                Carrier::Roce(..) => "roce",
                Carrier::Notify { .. } => "notify",
                Carrier::Compute => "compute",
            },
            match carrier {
                Carrier::Notify { collective_id, .. } => collective_id.to_string(),
                _ => String::new(),
            },
            image
                .flows
                .get(record.flow.0 as usize)
                .map_or(record.node.0, |flow| flow.target.0),
            image
                .flows
                .get(record.cause_flow.0 as usize)
                .map_or(record.node.0, |flow| flow.target.0),
        )
        .expect("writing to String cannot fail");
    }
    Ok(csv)
}

/// What carries a stage's bytes, as the certificate names a cause's (`cause_kind`).
#[derive(Clone, Copy)]
enum Carrier {
    Tcp,
    /// A RoCE queue pair's MTU and pacing interval.
    Roce(u64, u64),
    /// A stage notify (P16 H2): a same-server message of a collective, delivered whole its delay
    /// (its timer's lead plus its lane) after its release.
    Notify {
        delay_ns: u64,
        collective_id: u64,
    },
    Compute,
}

/// A seeded all-to-all's matrix parameters, `;`-separated:
/// `seed;matrix;group;transpose;experts;topk;tokens;bytes_per_copy;skew`.
pub fn seeded_matrix(matrix: &crate::SeededAllToAll) -> String {
    format!(
        "{};{};{};{};{};{};{};{};{}",
        matrix.seed,
        matrix.matrix,
        matrix.group,
        u8::from(matrix.transpose),
        matrix.experts,
        matrix.topk,
        matrix.tokens,
        matrix.bytes_per_copy,
        match matrix.skew {
            crate::RoutingSkew::Uniform => "uniform",
            crate::RoutingSkew::Zipf1 => "zipf1",
        }
    )
}

pub const fn chunk_policy(policy: crate::CollectiveChunkPolicy) -> &'static str {
    match policy {
        crate::CollectiveChunkPolicy::EqualRemainderLast => "equal_remainder_last",
        crate::CollectiveChunkPolicy::UniformFloor => "uniform_floor",
        crate::CollectiveChunkPolicy::Seeded => "seeded",
    }
}

pub const fn channel_policy(policy: crate::CollectiveChannelPolicy) -> &'static str {
    match policy {
        crate::CollectiveChannelPolicy::RingNext => "ring_next",
        crate::CollectiveChannelPolicy::Channels => "channels",
        crate::CollectiveChannelPolicy::AllPairs => "all_pairs",
        crate::CollectiveChannelPolicy::Pair => "pair",
    }
}

const fn collective_stage_kind(kind: CollectiveStageKind) -> &'static str {
    match kind {
        CollectiveStageKind::Tcp => "tcp",
        CollectiveStageKind::Roce => "roce",
        CollectiveStageKind::Compute => "compute",
        CollectiveStageKind::Notify => "notify",
    }
}

pub(crate) const fn collective_cause(cause: CollectiveActivationCause) -> &'static str {
    match cause {
        CollectiveActivationCause::LocalCompletion => "local_completion",
        CollectiveActivationCause::InboundArrival => "inbound_arrival",
    }
}

pub const fn collective_algorithm(algorithm: CollectiveAlgorithm) -> &'static str {
    match algorithm {
        CollectiveAlgorithm::RingAllReduce => "ring_allreduce",
        CollectiveAlgorithm::AllGather => "allgather",
        CollectiveAlgorithm::ReduceScatter => "reduce_scatter",
        CollectiveAlgorithm::AllToAll => "all_to_all",
        CollectiveAlgorithm::SendRecv => "send_recv",
    }
}

pub const fn collective_phase(phase: CollectivePhase) -> &'static str {
    match phase {
        CollectivePhase::ReduceScatter => "reduce_scatter",
        CollectivePhase::AllGather => "allgather",
        CollectivePhase::AllToAll => "all_to_all",
        CollectivePhase::SendRecv => "send_recv",
    }
}

/// The CNP arrivals at DCQCN reaction points, one row per arrival in `(time, flow, payload)`
/// order (P16 D1 fix round 1: the LeanGuard CNP join for unreliable flows, `days_dcqcn_check
/// trace`). Built from a full-observation result's arrival and packet planes: every arrival with
/// disposition `Feedback` of a `DcqcnCnp` packet, which the source host consumes whether or not
/// its controller is frozen. Columns: `time_ns,flow_id,payload`.
pub fn dcqcn_cnp_arrivals_csv(
    arrivals: &[crate::PacketArrivalObservation],
    packets: &[crate::PacketDescriptor],
) -> String {
    let cnp_flows = packets
        .iter()
        .filter(|packet| matches!(packet.kind, crate::PacketKind::DcqcnCnp(_)))
        .map(|packet| (packet.id, packet.flow))
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut rows = arrivals
        .iter()
        .filter(|arrival| arrival.disposition == crate::ArrivalDisposition::Feedback)
        .filter_map(|arrival| {
            cnp_flows
                .get(&arrival.payload)
                .map(|flow| (arrival.time_ns, flow.0, arrival.payload.0))
        })
        .collect::<Vec<_>>();
    rows.sort_unstable();
    let mut csv = String::from("time_ns,flow_id,payload\n");
    for (time_ns, flow, payload) in rows {
        writeln!(csv, "{time_ns},{flow},{payload}").expect("writing to String cannot fail");
    }
    csv
}

/// The Mellanox-form DCQCN controller transitions, one row per (event, flow) in `EventKey` order
/// (pinned schema `days-gpu/plans/briefs/p16/dcqcn-schema.md`). One event yields at most one row
/// per flow; a host RESUME can yield one `advance` row per queue pair it restarts.
pub fn dcqcn_transitions_csv(
    records: &[MechanismTransitionRecord],
) -> Result<String, MechanismTraceError> {
    let mut records = records
        .iter()
        .filter_map(|record| match record {
            MechanismTransitionRecord::Dcqcn(record) => Some(*record),
            _ => None,
        })
        .collect::<Vec<_>>();
    records.sort_unstable_by_key(|record| (record.key, record.flow));
    if let Some(pair) = records
        .windows(2)
        .find(|pair| pair[0].key == pair[1].key && pair[0].flow == pair[1].flow)
    {
        return Err(MechanismTraceError {
            mechanism: "DCQCN",
            duplicate_key: pair[0].key,
        });
    }
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,flow_id,kind,bound_ns,frozen,alpha_ticks,increase_fires,decrease_cuts,initial_rate_bps,minimum_rate_bps,maximum_rate_bps,additive_rate_bps,hyper_rate_bps,g_q63,alpha_interval_ns,decrease_interval_ns,increase_interval_ns,fast_recovery_steps,clamp_target_rate,before_alpha_q63,before_current_rate_bps,before_target_rate_bps,before_next_alpha_ns,before_next_decrease_ns,before_next_increase_ns,before_stage,before_armed,before_alpha_pending,before_decrease_pending,before_increase_armed,after_alpha_q63,after_current_rate_bps,after_target_rate_bps,after_next_alpha_ns,after_next_decrease_ns,after_next_increase_ns,after_stage,after_armed,after_alpha_pending,after_decrease_pending,after_increase_armed\n",
    );
    for record in records {
        debug_assert_eq!(record.before.config, record.after.config);
        write!(
            csv,
            "{},{},{},{},{},{},{},{},{},{},{},{}",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.node.0,
            record.flow.0,
            record.kind.label(),
            record.bound_ns,
            bit(record.frozen),
            record.advance.alpha_ticks,
            record.advance.increase_fires,
            record.advance.decrease_cuts,
        )
        .expect("writing to String cannot fail");
        write_dcqcn_controller(&mut csv, &record.before);
        write_dcqcn_state(&mut csv, &record.after);
        csv.push('\n');
    }
    Ok(csv)
}

pub(crate) fn write_dcqcn_controller(csv: &mut String, state: &DcqcnController) {
    let config = &state.config;
    write!(
        csv,
        ",{},{},{},{},{},{},{},{},{},{},{}",
        config.initial_rate_bps,
        config.minimum_rate_bps,
        config.maximum_rate_bps,
        config.additive_rate_bps,
        config.hyper_rate_bps,
        config.g_q63,
        config.alpha_interval_ns,
        config.decrease_interval_ns,
        config.increase_interval_ns,
        config.fast_recovery_steps,
        bit(config.clamp_target_rate),
    )
    .expect("writing to String cannot fail");
    write_dcqcn_state(csv, state);
}

fn write_dcqcn_state(csv: &mut String, state: &DcqcnController) {
    write!(
        csv,
        ",{},{},{},{},{},{},{},{},{},{},{}",
        state.alpha_q63,
        state.current_rate_bps,
        state.target_rate_bps,
        state.next_alpha_ns,
        state.next_decrease_ns,
        state.next_increase_ns,
        state.stage,
        bit(state.armed),
        bit(state.alpha_pending),
        bit(state.decrease_pending),
        bit(state.increase_armed),
    )
    .expect("writing to String cannot fail");
}

/// The sender transitions of RoCE queue pairs, one row per event in `EventKey` order (pinned
/// schema `days-gpu/plans/briefs/p15/qp-schema.md`, with Amendment 6: the ECN echo and the
/// window; P17's Amendment 7: the pair's congestion control, `dcqcn` or `none`, appended as
/// column 46; and P18's Amendment 8: the pacing grid's anchor is state, `first_pacing_time_ns` the
/// anchor before the transition and the appended column 47, `after_grid_anchor_ns`, the anchor
/// after it).
pub fn roce_sender_transitions_csv(
    records: &[MechanismTransitionRecord],
) -> Result<String, MechanismTraceError> {
    // Canonical order is (event key, flow): one event yields one sender row, except a host
    // RESUME, which yields one `resume` row per queue pair it restarts (schema Amendment 2).
    let mut records = records
        .iter()
        .filter_map(|record| match record {
            MechanismTransitionRecord::Roce(crate::RoceTransitionRecord::Sender(record)) => {
                Some(*record)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    records.sort_unstable_by_key(|record| (record.key, record.flow));
    if let Some(pair) = records.windows(2).find(|pair| {
        pair[0].key == pair[1].key
            && (pair[0].flow == pair[1].flow
                || pair[0].node != pair[1].node
                || pair[0].kind != crate::RoceSenderKind::Resume
                || pair[1].kind != crate::RoceSenderKind::Resume)
    }) {
        return Err(MechanismTraceError {
            mechanism: "RoCE sender",
            duplicate_key: pair[0].key,
        });
    }
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,flow_id,kind,class_paused,window_blocked,data_class,mtu_bytes,total_bytes,pacing_interval_ns,first_pacing_time_ns,rto_ns,window_bytes,variable_window,maximum_rate_bps,initial_rate_bps,rate_bps,input_acknowledgment,input_ce_echo,emitted,emitted_psn,emitted_bytes,emitted_retransmission,emitted_payload,before_next_psn,before_snd_una,before_bytes_emitted,before_packets_emitted,before_credit_quanta,before_rto_deadline_ns,before_pacer,before_next_tick_ns,before_status,after_next_psn,after_snd_una,after_bytes_emitted,after_packets_emitted,after_credit_quanta,after_rto_deadline_ns,after_pacer,after_next_tick_ns,after_status,congestion_control,after_grid_anchor_ns,controller_due_ns\n",
    );
    for record in records {
        let emitted = record.emitted;
        write!(
            csv,
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.node.0,
            record.flow.0,
            record.kind.label(),
            bit(record.class_paused),
            bit(record.window_blocked),
            record.data_class,
            record.mtu_bytes,
            record.total_bytes,
            record.pacing_interval_ns,
            record.before.grid_anchor_ns,
            record.rto_ns,
            record.window_bytes,
            bit(record.variable_window),
            record.maximum_rate_bps,
            record.initial_rate_bps,
            optional_u64(record.rate_bps),
            optional_u64(record.input_acknowledgment),
            optional_bit(record.input_ce_echo),
            bit(emitted.is_some()),
            optional_u64(emitted.map(|emission| emission.psn)),
            optional_u64(emitted.map(|emission| emission.bytes)),
            emitted.map_or_else(String::new, |emission| bit(emission.retransmission)
                .to_string()),
            optional_u64(emitted.map(|emission| emission.payload.0)),
        )
        .expect("writing to String cannot fail");
        for view in [record.before, record.after] {
            write!(
                csv,
                ",{},{},{},{},{},{},{},{},{}",
                view.next_psn,
                view.snd_una,
                view.bytes_emitted,
                view.packets_emitted,
                view.credit_quanta,
                optional_u64(view.rto_deadline_ns),
                view.pacer.label(),
                optional_u64(view.next_tick_ns),
                status(view.status),
            )
            .expect("writing to String cannot fail");
        }
        csv.push_str(match record.congestion_control {
            crate::RoceCongestionControl::Dcqcn => ",dcqcn",
            crate::RoceCongestionControl::None => ",none",
        });
        writeln!(
            csv,
            ",{},{}",
            record.after.grid_anchor_ns, record.controller_due_ns
        )
        .expect("writing to String cannot fail");
    }
    Ok(csv)
}

/// The receiver transitions of RoCE queue pairs: one row per data arrival in `EventKey` order
/// (pinned schema `days-gpu/plans/briefs/p15/qp-schema.md`, with Amendment 6: a queue pair's
/// receiver has no notification point, and each ACK or NACK echoes its packet's CE mark).
pub fn roce_receiver_transitions_csv(
    records: &[MechanismTransitionRecord],
) -> Result<String, MechanismTraceError> {
    let records = canonical(
        "RoCE receiver",
        records
            .iter()
            .filter_map(|record| match record {
                MechanismTransitionRecord::Roce(crate::RoceTransitionRecord::Receiver(record)) => {
                    Some((record.key, *record))
                }
                _ => None,
            })
            .collect(),
    )?;
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,flow_id,total_bytes,ack_every_packets,nack_interval_ns,duplicate_ack,ack_size_bytes,packet_psn,packet_bytes,packet_sent_time_ns,packet_retransmission,packet_ce,action,feedback_acknowledgment,feedback_payload,feedback_ce_echo,before_expected_psn,before_packets_since_ack,before_last_nack_psn,before_last_nack_time_ns,after_expected_psn,after_packets_since_ack,after_last_nack_psn,after_last_nack_time_ns\n",
    );
    for record in records {
        write!(
            csv,
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.node.0,
            record.flow.0,
            record.total_bytes,
            record.ack_every_packets,
            record.nack_interval_ns,
            bit(record.duplicate_ack),
            record.ack_size_bytes,
            record.packet_psn,
            record.packet_bytes,
            record.packet_sent_time_ns,
            bit(record.packet_retransmission),
            bit(record.packet_ce),
            record.action.label(),
            optional_u64(record.feedback_acknowledgment),
            optional_u64(record.feedback_payload.map(|payload| payload.0)),
            optional_bit(record.feedback_ce_echo),
        )
        .expect("writing to String cannot fail");
        for view in [record.before, record.after] {
            write!(
                csv,
                ",{},{},{},{}",
                view.expected_psn,
                view.packets_since_ack,
                optional_u64(view.last_nack_psn),
                optional_u64(view.last_nack_time_ns),
            )
            .expect("writing to String cannot fail");
        }
        csv.push('\n');
    }
    Ok(csv)
}

pub(crate) fn optional_u64(value: Option<u64>) -> String {
    value.map_or_else(String::new, |value| value.to_string())
}

fn optional_bit(value: Option<bool>) -> &'static str {
    match value {
        None => "",
        Some(false) => "0",
        Some(true) => "1",
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MechanismTraceError {
    pub mechanism: &'static str,
    pub duplicate_key: EventKey,
}

impl fmt::Display for MechanismTraceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "duplicate canonical {} transition key {:?}",
            self.mechanism, self.duplicate_key
        )
    }
}

impl std::error::Error for MechanismTraceError {}

/// Why the collective progress CSV cannot be written.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CollectiveTraceError {
    Duplicate(MechanismTraceError),
    /// A compute stage's inbound predecessors use different transports, which its one pair of
    /// Amendment 5 columns cannot name.
    MixedInboundTransports {
        flow: FlowId,
    },
    /// A stage notify's delay overflows, or a delivery precedes it (its release would be negative).
    NotifyTiming {
        flow: FlowId,
    },
}

impl fmt::Display for CollectiveTraceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Duplicate(error) => error.fmt(formatter),
            Self::MixedInboundTransports { flow } => write!(
                formatter,
                "compute stage {flow:?} has inbound predecessors of different transports"
            ),
            Self::NotifyTiming { flow } => write!(
                formatter,
                "stage notify {flow:?} has a delay or a delivery time its release cannot precede"
            ),
        }
    }
}

impl std::error::Error for CollectiveTraceError {}

fn canonical<T: Clone>(
    mechanism: &'static str,
    mut records: Vec<(EventKey, T)>,
) -> Result<Vec<T>, MechanismTraceError> {
    records.sort_by_key(|record| record.0);
    if let Some(duplicate_key) = records
        .windows(2)
        .find(|pair| pair[0].0 == pair[1].0)
        .map(|pair| pair[0].0)
    {
        return Err(MechanismTraceError {
            mechanism,
            duplicate_key,
        });
    }
    Ok(records.into_iter().map(|(_, record)| record).collect())
}

pub fn rate_transitions_csv(
    records: &[MechanismTransitionRecord],
) -> Result<String, MechanismTraceError> {
    let records = canonical(
        "rate",
        records
            .iter()
            .filter_map(|record| match record {
                MechanismTransitionRecord::Rate(record) => Some((record.key, *record)),
                _ => None,
            })
            .collect(),
    )?;
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,flow_id,payload_id,stop_time_ns,current_packet_size_bytes,pacing_interval_ns,packet_size_bytes,total_bytes,rate_numerator_bits_per_second,rate_denominator,before_packets_emitted,before_bytes_emitted,before_credit_quanta,before_status,before_next_time_ns,after_packets_emitted,after_bytes_emitted,after_credit_quanta,after_status,after_next_time_ns\n",
    );
    for record in records {
        writeln!(
            csv,
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.node.0,
            record.flow.0,
            record.payload.0,
            record.stop_time_ns,
            record.current_packet_size_bytes,
            record.config.pacing_interval_ns,
            record.config.packet_size_bytes,
            record.config.total_bytes,
            record.config.rate_numerator_bits_per_second,
            record.config.rate_denominator,
            record.before.packets_emitted,
            record.before.bytes_emitted,
            record.before.credit_quanta,
            status(record.before.status),
            record.before.next_time_ns,
            record.after.packets_emitted,
            record.after.bytes_emitted,
            record.after.credit_quanta,
            status(record.after.status),
            record.after.next_time_ns,
        )
        .expect("writing to String cannot fail");
    }
    Ok(csv)
}

pub fn pfc_transitions_csv(
    records: &[MechanismTransitionRecord],
) -> Result<String, MechanismTraceError> {
    let records = canonical(
        "PFC",
        records
            .iter()
            .filter_map(|record| match record {
                MechanismTransitionRecord::PfcThreshold(record) => {
                    Some((record.key, MechanismTransitionRecord::PfcThreshold(*record)))
                }
                MechanismTransitionRecord::PfcControl(record) => Some((
                    record.key,
                    MechanismTransitionRecord::PfcControl(record.clone()),
                )),
                _ => None,
            })
            .collect(),
    )?;
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,queue_id,kind,controlled_link,controller,priority,xon_bytes,xoff_bytes,buffer_capacity_bytes,amount_bytes,occupancy_action,before_occupancy_bytes,before_asserted,after_occupancy_bytes,after_asserted,control_action,before_controllers,after_controllers\n",
    );
    for record in records {
        match record {
            MechanismTransitionRecord::PfcThreshold(record) => writeln!(
                csv,
                "{},{},{},{},{},{},threshold,{},,{},{},{},{},{},{},{},{},{},{},{},,",
                record.key.time_ns,
                record.key.phase,
                record.key.origin_node.0,
                record.key.origin_seq,
                record.node.0,
                record.queue_id,
                record.controlled_link.0,
                record.priority,
                record.xon_bytes,
                record.xoff_bytes,
                record.buffer_capacity_bytes,
                record.amount_bytes,
                occupancy_action(record.action),
                record.before_occupancy_bytes,
                bit(record.before_asserted),
                record.after_occupancy_bytes,
                bit(record.after_asserted),
                optional_control(record.emitted),
            ),
            MechanismTransitionRecord::PfcControl(record) => writeln!(
                csv,
                "{},{},{},{},{},{},control,{},{},{},,,,,,,,,,{},{},{}",
                record.key.time_ns,
                record.key.phase,
                record.key.origin_node.0,
                record.key.origin_seq,
                record.node.0,
                record.queue_id,
                record.controlled_link.0,
                record.controller.0,
                record.priority,
                control(record.action),
                controllers(&record.before_controllers),
                controllers(&record.after_controllers),
            ),
            _ => unreachable!("PFC filter is closed"),
        }
        .expect("writing to String cannot fail");
    }
    Ok(csv)
}

pub fn drr_transitions_csv(
    records: &[MechanismTransitionRecord],
) -> Result<String, MechanismTraceError> {
    let records = canonical(
        "DRR",
        records
            .iter()
            .filter_map(|record| match record {
                MechanismTransitionRecord::Drr(record) => Some((record.key, record.clone())),
                _ => None,
            })
            .collect(),
    )?;
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,queue_id,class_count,quanta_bytes,before_deficits_bytes,before_current_class,scan_steps,eligible_packets,selected_payload,after_deficits_bytes,after_current_class\n",
    );
    for record in records {
        writeln!(
            csv,
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.node.0,
            record.queue_id,
            record.class_count,
            naturals(&record.quanta_bytes),
            naturals(&record.before_deficits_bytes),
            record.before_current_class,
            record.scan_steps,
            packets(&record.eligible_packets),
            record.selected_payload.0,
            naturals(&record.after_deficits_bytes),
            record.after_current_class,
        )
        .expect("writing to String cannot fail");
    }
    Ok(csv)
}

pub fn wrr_transitions_csv(
    records: &[MechanismTransitionRecord],
) -> Result<String, MechanismTraceError> {
    let records = canonical(
        "WRR",
        records
            .iter()
            .filter_map(|record| match record {
                MechanismTransitionRecord::Wrr(record) => Some((record.key, record.clone())),
                _ => None,
            })
            .collect(),
    )?;
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,queue_id,class_count,weights,before_packets_sent,before_current_class,eligible_packets,selected_payload,after_packets_sent,after_current_class\n",
    );
    for record in records {
        writeln!(
            csv,
            "{},{},{},{},{},{},{},{},{},{},{},{},{},{}",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.node.0,
            record.queue_id,
            record.class_count,
            naturals(&record.weights),
            naturals(&record.before_packets_sent),
            record.before_current_class,
            packets(&record.eligible_packets),
            record.selected_payload.0,
            naturals(&record.after_packets_sent),
            record.after_current_class,
        )
        .expect("writing to String cannot fail");
    }
    Ok(csv)
}

/// Why a switch scheduler certificate cannot be written.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SchedulerTraceError {
    Duplicate(MechanismTraceError),
    FullObservationRequired,
    /// The FIFO packet's descriptor, routed link or upstream transmission is absent.
    MissingTransmission {
        node: NodeId,
        payload: PayloadId,
    },
    /// A queue's starting state names a packet, flow, link or pending completion the image lacks.
    InitialState {
        node: NodeId,
        queue_id: u64,
    },
    /// A completion whose packet's finish tag neither its selection nor the starting state gives.
    MissingFinishTag {
        node: NodeId,
        payload: PayloadId,
    },
}

impl fmt::Display for SchedulerTraceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Duplicate(error) => error.fmt(formatter),
            Self::FullObservationRequired => {
                formatter.write_str("FIFO certificate requires full observation")
            }
            Self::MissingTransmission { node, payload } => write!(
                formatter,
                "missing routed transmission of {payload:?} at {node:?}"
            ),
            Self::InitialState { node, queue_id } => write!(
                formatter,
                "the starting state of queue {queue_id} of {node:?} is not in the image"
            ),
            Self::MissingFinishTag { node, payload } => write!(
                formatter,
                "no finish tag for the completion of {payload:?} at {node:?}"
            ),
        }
    }
}

impl std::error::Error for SchedulerTraceError {}

impl From<MechanismTraceError> for SchedulerTraceError {
    fn from(error: MechanismTraceError) -> Self {
        Self::Duplicate(error)
    }
}

/// Every switch egress queue of `image`, as `(node, queue slot, queue)`.
fn image_switch_queues(
    image: &SimulationImage,
) -> impl Iterator<Item = (NodeId, u64, &SwitchQueueState)> {
    image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
        .filter_map(|node| {
            image
                .switch_states
                .get(node.state_slot as usize)
                .map(|state| (node.id, state))
        })
        .flat_map(|(node, state)| {
            state
                .queues
                .iter()
                .enumerate()
                .map(move |(slot, queue)| (node, slot as u64, queue))
        })
}

/// One packet of a queue's starting state: its descriptor and PFC class.
fn initial_packet(
    image: &SimulationImage,
    queue: &SwitchQueueState,
    payload: PayloadId,
) -> Option<(PacketDescriptor, u8)> {
    let packet = *image
        .initial_packets
        .iter()
        .find(|packet| packet.id == payload)?;
    let class = if queue.pfc_state().is_some() {
        image
            .flows
            .iter()
            .find(|flow| flow.id == packet.flow)?
            .packet_priority(packet.kind)
    } else {
        0
    };
    Some((packet, class))
}

pub(crate) fn paused_priorities(queue: &SwitchQueueState) -> Vec<u8> {
    queue.pfc_state().map_or_else(Vec::new, |pfc| {
        (0..8_u8)
            .filter(|priority| pfc.is_paused(usize::from(*priority)))
            .collect()
    })
}

fn priorities_list(values: &[u8]) -> String {
    values
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(";")
}

fn wfq_queued_list(values: &[WfqQueuedPacket]) -> String {
    values
        .iter()
        .map(|queued| {
            format!(
                "{}:{}:{}:{}:{}",
                queued.packet.payload.0,
                queued.packet.flow.0,
                queued.packet.size_bytes,
                queued.pfc_priority,
                rational(&queued.finish)
            )
        })
        .collect::<Vec<_>>()
        .join(";")
}

/// The WFQ certificate of a run of `image`: one row per enqueue, service start and service
/// completion at a WFQ egress queue, in canonical event-key order (one row per event). Exact
/// rationals are written `numerator/denominator` in lowest terms; lists are `;`-separated; a
/// queued packet is `payload:flow:size_bytes:pfc_priority:finish`.
///
/// - A queue that does not start empty and idle (a run resumed from a checkpoint) opens with one
///   `initial` row, its event-key columns empty: its starting state (before and after), its
///   waiting packets in queue order with their PFC classes and finish tags, its in-service packet
///   (`payload`, `finish_tag`, `pfc_priority`; empty when none), and its paused priorities.
/// - A row's `before` state is its queue's state after its previous row (its starting state
///   before the first); a completion's finish tag is its packet's at selection, or in the starting
///   state (see [`WfqTransitionRecord`]).
/// - `pfc_monitor` is 1 on every row of a queue with a PFC monitor; `pfc_priority` is the packet's
///   PFC class on `enqueue` rows.
pub fn wfq_transitions_csv(
    records: &[MechanismTransitionRecord],
    image: &SimulationImage,
) -> Result<String, SchedulerTraceError> {
    let records = canonical(
        "WFQ",
        records
            .iter()
            .filter_map(|record| match record {
                MechanismTransitionRecord::Wfq(record) => Some((record.key, record.as_ref())),
                _ => None,
            })
            .collect(),
    )?;
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,kind,node_id,queue_id,rate_bps,weights,pfc_monitor,payload,flow_id,size_bytes,pfc_priority,virtual_start,finish_tag,before_virtual_time,before_last_updated_ns,before_finish_tags,before_active_packets,queued_packets,paused_priorities,after_virtual_time,after_last_updated_ns,after_finish_tags,after_active_packets\n",
    );
    // Each queue's PFC monitor, its state after its latest row, and its served packets' tags.
    let mut monitors = BTreeMap::<(NodeId, u64), bool>::new();
    let mut states = BTreeMap::<(NodeId, u64), WfqReplayState>::new();
    let mut served = BTreeMap::<(NodeId, u64, PayloadId), ExactRational>::new();
    for (node, queue_id, queue) in image_switch_queues(image) {
        let SchedulerKind::WeightedFairQueue(wfq) = &queue.scheduler else {
            continue;
        };
        monitors.insert((node, queue_id), queue.pfc_state().is_some());
        let state = WfqReplayState::of(wfq);
        let paused = paused_priorities(queue);
        let idle = state.virtual_time == ExactRational::from_integer(0_u8.into())
            && state.last_updated_ns == 0
            && state
                .finish_times
                .iter()
                .all(|tag| *tag == ExactRational::from_integer(0_u8.into()))
            && state.active_packets.iter().all(|active| *active == 0)
            && queue.queue.is_empty()
            && queue.in_service.is_none()
            && paused.is_empty();
        if idle {
            continue;
        }
        let invalid = SchedulerTraceError::InitialState { node, queue_id };
        let tag = |payload: PayloadId| wfq.packet_finish_times.get(&payload).cloned();
        let mut queued = Vec::with_capacity(queue.queue.len());
        for payload in &queue.queue {
            let (packet, class) = initial_packet(image, queue, *payload).ok_or(invalid)?;
            queued.push(WfqQueuedPacket {
                packet: SchedulerPacket {
                    payload: packet.id,
                    flow: packet.flow,
                    size_bytes: packet.size_bytes,
                },
                pfc_priority: class,
                finish: tag(packet.id).ok_or(invalid)?,
            });
        }
        let in_service = match queue.in_service {
            None => None,
            Some(payload) => {
                let (packet, class) = initial_packet(image, queue, payload).ok_or(invalid)?;
                let finish = tag(payload).ok_or(invalid)?;
                served.insert((node, queue_id, payload), finish.clone());
                Some((packet, class, finish))
            }
        };
        let rate_bps = queue
            .egress_link
            .and_then(|link| image.links.iter().find(|candidate| candidate.id == link))
            .ok_or(invalid)?
            .rate_bps;
        let (payload, flow, size, class, finish) =
            in_service.map_or_else(Default::default, |(packet, class, finish)| {
                (
                    packet.id.0.to_string(),
                    packet.flow.0.to_string(),
                    packet.size_bytes.to_string(),
                    class.to_string(),
                    rational(&finish),
                )
            });
        writeln!(
            csv,
            ",,,,initial,{},{queue_id},{rate_bps},{},{},{payload},{flow},{size},{class},,{finish},{},{},{},{},{},{},{},{},{},{}",
            node.0,
            naturals(&wfq.weights),
            u8::from(queue.pfc_state().is_some()),
            rational(&state.virtual_time),
            state.last_updated_ns,
            rationals(&state.finish_times),
            naturals(&state.active_packets),
            wfq_queued_list(&queued),
            priorities_list(&paused),
            rational(&state.virtual_time),
            state.last_updated_ns,
            rationals(&state.finish_times),
            naturals(&state.active_packets),
        )
        .expect("writing to String cannot fail");
        states.insert((node, queue_id), state);
    }
    for record in records {
        let queue = (record.node, record.queue_id);
        let before = states
            .insert(queue, record.after.clone())
            .unwrap_or_else(|| {
                let zero = ExactRational::from_integer(0_u8.into());
                WfqReplayState {
                    virtual_time: zero.clone(),
                    last_updated_ns: 0,
                    finish_times: vec![zero; record.weights.len()],
                    active_packets: vec![0; record.weights.len()],
                }
            });
        let served_key = (record.node, record.queue_id, record.packet.payload);
        let finish = match record.kind {
            WfqTransitionKind::Select => {
                let finish = record.finish.clone();
                if let Some(tag) = &finish {
                    served.insert(served_key, tag.clone());
                }
                finish
            }
            WfqTransitionKind::Complete => Some(served.remove(&served_key).ok_or(
                SchedulerTraceError::MissingFinishTag {
                    node: record.node,
                    payload: record.packet.payload,
                },
            )?),
            WfqTransitionKind::Enqueue => record.finish.clone(),
        };
        let (kind, class) = match record.kind {
            WfqTransitionKind::Enqueue => ("enqueue", record.pfc_priority.to_string()),
            WfqTransitionKind::Select => ("select", String::new()),
            WfqTransitionKind::Complete => ("complete", String::new()),
        };
        writeln!(
            csv,
            "{},{},{},{},{kind},{},{},{},{},{},{},{},{},{class},{},{},{},{},{},{},{},{},{},{},{},{}",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.node.0,
            record.queue_id,
            record.rate_bps,
            naturals(&record.weights),
            u8::from(monitors.get(&queue).copied().unwrap_or(false)),
            record.packet.payload.0,
            record.packet.flow.0,
            record.packet.size_bytes,
            record.virtual_start.as_ref().map_or_else(String::new, rational),
            finish.as_ref().map_or_else(String::new, rational),
            rational(&before.virtual_time),
            before.last_updated_ns,
            rationals(&before.finish_times),
            naturals(&before.active_packets),
            wfq_queued_list(&record.queued_packets),
            priorities_list(&record.paused_priorities),
            rational(&record.after.virtual_time),
            record.after.last_updated_ns,
            rationals(&record.after.finish_times),
            naturals(&record.after.active_packets),
        )
        .expect("writing to String cannot fail");
    }
    Ok(csv)
}

/// The FIFO certificate for switch egress queues. Each queue declares its link rate, PFC monitor
/// and initial pause state. Checkpoint packets precede the canonical, event-keyed transitions.
/// An enqueue names its routed ingress and a departure names its route-selected successor LP.
/// External departure witnesses come from the Full departure plane. A remote arrival already
/// pending at the checkpoint can instead carry its initial event key when its departure predates
/// the observed run. An unmonitored checkpoint queue also declares each resident packet's
/// flow-derived priority independently of the zero placeholder used on its timed rows.
/// On a non-FIFO fabric the same companion instead supplies TailDrop with the selected
/// payloads and physical delivery witnesses, without asserting FIFO order.
pub fn fifo_transitions_csv(
    result: &crate::RunResult,
    image: &SimulationImage,
) -> Result<String, SchedulerTraceError> {
    let diagnostics = result
        .diagnostics
        .as_ref()
        .ok_or(SchedulerTraceError::FullObservationRequired)?;
    let records = canonical(
        "FIFO",
        diagnostics
            .mechanism_transitions
            .iter()
            .filter_map(|record| match record {
                MechanismTransitionRecord::Fifo(record) => Some((record.key, record)),
                _ => None,
            })
            .collect(),
    )?;
    let mut csv = String::from(
        "time_ns,event_phase,event_origin_node,event_origin_sequence,kind,node_id,queue_id,rate_bps,pfc_monitor,payload,flow_id,size_bytes,pfc_priority,paused_priorities,departure_time_ns,egress_link,ready_time_ns,ingress_link,next_node,propagation_ns,initial_packet_priority\n",
    );
    let links: BTreeMap<_, _> = image.links.iter().map(|link| (link.id, link)).collect();
    // TxReady identifies its egress via the token packet's route. That packet need not be the
    // first waiting packet when the event fires.
    let ready_times: BTreeMap<_, _> = image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::TxReady)
        .filter_map(|event| {
            let link = crate::validate::event_egress(image, event)?;
            Some(((event.target, link), event.key.time_ns))
        })
        .collect();
    let mut configs = BTreeMap::new();
    let mut egress_to_queue = BTreeMap::new();
    let mut fifo_links = BTreeSet::new();
    for (node, queue_id, queue) in image_switch_queues(image) {
        let (SchedulerKind::Fifo, Some(egress)) = (&queue.scheduler, queue.egress_link) else {
            continue;
        };
        let invalid = SchedulerTraceError::InitialState { node, queue_id };
        let link = links.get(&egress).ok_or(invalid)?;
        let rate = link.rate_bps;
        let monitor = bit(queue.pfc_state().is_some());
        let ready_time = ready_times.get(&(node, egress)).copied();
        if queue.tx_ready_pending != ready_time.is_some() {
            return Err(invalid);
        }
        configs.insert((node, queue_id), (egress, rate, monitor));
        egress_to_queue.insert(egress, (node, queue_id));
        fifo_links.insert(egress);
        writeln!(
            csv,
            ",,,,initial,{},{queue_id},{rate},{monitor},,,,,{},,{},{},,,{},",
            node.0,
            priorities_list(&paused_priorities(queue)),
            egress.0,
            optional_u64(ready_time),
            link.propagation_ns
        )
        .expect("writing to String cannot fail");

        let mut initial = |kind: &str, payload, departure| -> Result<(), SchedulerTraceError> {
            let (packet, priority) = initial_packet(image, queue, payload).ok_or(invalid)?;
            let initial_priority = if queue.pfc_state().is_none() {
                let flow = image
                    .flows
                    .get(packet.flow.0 as usize)
                    .filter(|flow| flow.id == packet.flow)
                    .ok_or(invalid)?;
                Some(u64::from(flow.packet_priority(packet.kind)))
            } else {
                None
            };
            let ingress = if kind == "initial_queued" {
                Some(
                    crate::validate::packet_incoming_link_at(image, &packet, node)
                        .ok_or(invalid)?
                        .0,
                )
            } else {
                None
            };
            writeln!(
                csv,
                ",,,,{kind},{},{queue_id},{rate},{monitor},{},{},{},{priority},,{},,,{},,,{}",
                node.0,
                payload.0,
                packet.flow.0,
                packet.size_bytes,
                optional_u64(departure),
                optional_u64(ingress),
                optional_u64(initial_priority)
            )
            .expect("writing to String cannot fail");
            Ok(())
        };
        if let Some(payload) = queue.in_service {
            let completion = image
                .initial_events
                .iter()
                .find(|event| {
                    event.kind == EventKind::TxComplete
                        && event.target == node
                        && event.payload == payload
                })
                .ok_or(invalid)?;
            initial("initial_in_service", payload, Some(completion.key.time_ns))?;
        }
        for &payload in &queue.queue {
            initial("initial_queued", payload, None)?;
        }
    }
    // The compiler uses one discipline throughout the fabric. Keep the standalone
    // FIFO projection (including its external boundaries) on mixed image fixtures.
    let service_only = fifo_links.is_empty();
    if service_only {
        for (node, queue_id, queue) in image_switch_queues(image) {
            let Some(egress) = queue.egress_link else {
                continue;
            };
            let link = links
                .get(&egress)
                .ok_or(SchedulerTraceError::InitialState { node, queue_id })?;
            egress_to_queue.insert(egress, (node, queue_id));
            writeln!(
                csv,
                ",,,,{},{},{queue_id},{},{},,,,,,,{},,,,{},",
                queue.scheduler.label(),
                node.0,
                link.rate_bps,
                bit(queue.pfc_state().is_some()),
                egress.0,
                link.propagation_ns
            )
            .expect("writing to String cannot fail");
        }
        for record in &diagnostics.mechanism_transitions {
            use MechanismTransitionRecord as M;
            let (node, queue_id, payload) = match record {
                M::Drr(r) => (r.node, r.queue_id, r.selected_payload),
                M::Wrr(r) => (r.node, r.queue_id, r.selected_payload),
                M::Wfq(r) if r.kind == WfqTransitionKind::Select => {
                    (r.node, r.queue_id, r.packet.payload)
                }
                M::Sp(r) if r.kind == SpTransitionKind::Schedule => {
                    (r.node, r.queue_id, r.packet.payload)
                }
                _ => continue,
            };
            let key = record.key();
            writeln!(
                csv,
                "{},{},{},{},select,{},{queue_id},,,{},,,,,,,,,,,",
                key.time_ns, key.phase, key.origin_node.0, key.origin_seq, node.0, payload.0
            )
            .expect("writing to String cannot fail");
        }
    }
    // Serialization takes positive time, so a payload's successive physical departures are
    // distinct even across a zero-propagation handoff.
    let mut departures: BTreeSet<_> = result
        .departures
        .iter()
        .map(|d| (d.payload, d.time_ns))
        .collect();
    let mut imported: BTreeSet<_> = image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::RemoteArrival)
        .map(|event| (event.key, event.target, event.payload))
        .collect();
    let mut boundary = String::new();
    for record in records {
        let (egress, rate, monitor) = configs.get(&(record.node, record.queue_id)).ok_or(
            SchedulerTraceError::InitialState {
                node: record.node,
                queue_id: record.queue_id,
            },
        )?;
        let key = record.key;
        let payload = record.packet.payload;
        let missing = SchedulerTraceError::MissingTransmission {
            node: record.node,
            payload,
        };
        let descriptor = || {
            result
                .observed_packets
                .binary_search_by_key(&payload, |p| p.id)
                .ok()
                .map(|i| &result.observed_packets[i])
                .ok_or(missing)
        };
        let mut ingress = None;
        let mut next = None;
        let (kind, departure) = match record.kind {
            FifoTransitionKind::Enqueue => {
                let packet = descriptor()?;
                let link_id = crate::validate::packet_incoming_link_at(image, packet, record.node)
                    .ok_or(missing)?;
                let link = links.get(&link_id).ok_or(missing)?;
                if link.source != key.origin_node {
                    return Err(missing);
                }
                ingress = Some(link_id.0);
                let sent = key
                    .time_ns
                    .checked_sub(link.propagation_ns)
                    .filter(|time| departures.remove(&(payload, *time)));
                let witness = match sent {
                    Some(_) if fifo_links.contains(&link_id) => None,
                    Some(time) => Some(("external_depart", format!("{time},,{},", link.source.0))),
                    None if imported.remove(&(key, record.node, payload)) => Some((
                        "checkpoint_arrival",
                        format!(
                            "{},{},{},{}",
                            key.time_ns, key.phase, key.origin_node.0, key.origin_seq
                        ),
                    )),
                    None => return Err(missing),
                };
                if let Some((kind, event_fields)) = witness {
                    let flow = image
                        .flows
                        .get(packet.flow.0 as usize)
                        .filter(|flow| flow.id == packet.flow)
                        .ok_or(missing)?;
                    writeln!(
                        boundary,
                        "{event_fields},{kind},{},{},,,{},{},{},{},,,,,{},,{},",
                        record.node.0,
                        record.queue_id,
                        payload.0,
                        packet.flow.0,
                        packet.size_bytes,
                        flow.packet_priority(packet.kind),
                        link_id.0,
                        link.propagation_ns,
                    )
                    .expect("writing to String cannot fail");
                }
                ("enqueue", None)
            }
            FifoTransitionKind::Schedule { departure_time_ns } => {
                ("schedule", Some(departure_time_ns))
            }
            FifoTransitionKind::Depart => {
                next = Some(
                    crate::validate::packet_target_after_link(image, descriptor()?, *egress)
                        .ok_or(missing)?
                        .0,
                );
                ("depart", Some(key.time_ns))
            }
        };
        writeln!(
            csv,
            "{},{},{},{},{kind},{},{},{rate},{monitor},{},{},{},{},{},{},,,{},{},,",
            key.time_ns,
            key.phase,
            key.origin_node.0,
            key.origin_seq,
            record.node.0,
            record.queue_id,
            record.packet.payload.0,
            record.packet.flow.0,
            record.packet.size_bytes,
            record.pfc_priority,
            priorities_list(&record.paused_priorities),
            optional_u64(departure),
            optional_u64(ingress),
            optional_u64(next)
        )
        .expect("writing to String cannot fail");
    }
    // Full arrival dispositions cover the drops absent from the scheduler logs and,
    // on non-FIFO fabrics, the admissions absent from the FIFO projection.
    let mut initial_switch_egress: BTreeMap<PayloadId, LinkId> = BTreeMap::new();
    for (_, _, queue) in image_switch_queues(image) {
        if let Some(egress) = queue.egress_link {
            if let Some(payload) = queue.in_service {
                initial_switch_egress.insert(payload, egress);
            }
            for &payload in &queue.queue {
                initial_switch_egress.insert(payload, egress);
            }
        }
    }
    let mut imported_target: BTreeMap<PayloadId, NodeId> = BTreeMap::new();
    for event in &image.initial_events {
        if event.kind == EventKind::RemoteArrival {
            imported_target.insert(event.payload, event.target);
        }
    }
    let mut arrival_counts: BTreeMap<PayloadId, usize> = BTreeMap::new();
    for arrival in &result.arrivals {
        let count = arrival_counts.entry(arrival.payload).or_insert(0);
        let arrival_index = *count;
        *count += 1;
        let kind = match arrival.disposition {
            crate::ArrivalDisposition::Dropped => "external_drop",
            crate::ArrivalDisposition::Admitted if service_only => "external_depart",
            _ => continue,
        };
        let payload = arrival.payload;
        let packet = result
            .observed_packets
            .binary_search_by_key(&payload, |p| p.id)
            .ok()
            .map(|i| &result.observed_packets[i])
            .ok_or(SchedulerTraceError::MissingTransmission {
                node: NodeId(0),
                payload,
            })?;
        let flow = image
            .flows
            .get(packet.flow.0 as usize)
            .filter(|flow| flow.id == packet.flow)
            .ok_or(SchedulerTraceError::MissingTransmission {
                node: NodeId(0),
                payload,
            })?;
        let route = crate::validate::packet_route(flow, packet.kind);
        let start_hop = if let Some(&target) = imported_target.get(&payload) {
            crate::validate::packet_incoming_link_at(image, packet, target)
                .and_then(|link_id| route.iter().position(|hop| *hop == link_id))
                .unwrap_or(0)
        } else if let Some(&egress) = initial_switch_egress.get(&payload) {
            route.iter().position(|hop| *hop == egress).unwrap_or(0)
        } else {
            0
        };
        let hop_index = start_hop + arrival_index;
        let (Some(&link_id), Some(&egress_id)) = (route.get(hop_index), route.get(hop_index + 1))
        else {
            continue;
        };
        let Some((receiver_node, receiver_queue)) = egress_to_queue.get(&egress_id).copied() else {
            continue;
        };
        let missing = SchedulerTraceError::MissingTransmission {
            node: receiver_node,
            payload,
        };
        let link = links.get(&link_id).ok_or(missing)?;
        let sent = arrival
            .time_ns
            .checked_sub(link.propagation_ns)
            .filter(|time| departures.remove(&(payload, *time)));
        match sent {
            Some(_) if fifo_links.contains(&link_id) => {}
            Some(time) => {
                writeln!(
                    boundary,
                    "{time},,{},,{kind},{},{},,,{},{},{},{},,,,,{},,{},",
                    link.source.0,
                    receiver_node.0,
                    receiver_queue,
                    payload.0,
                    packet.flow.0,
                    packet.size_bytes,
                    flow.packet_priority(packet.kind),
                    link_id.0,
                    link.propagation_ns,
                )
                .expect("writing to String cannot fail");
            }
            None => {
                let checkpoint_key = imported
                    .iter()
                    .find(|(key, target, id)| {
                        key.time_ns == arrival.time_ns
                            && key.origin_node == link.source
                            && *target == receiver_node
                            && *id == payload
                    })
                    .map(|(key, _, _)| *key);
                if let Some(key) = checkpoint_key {
                    imported.remove(&(key, receiver_node, payload));
                } else {
                    return Err(missing);
                }
            }
        }
    }
    csv.push_str(&boundary);
    Ok(csv)
}

/// The Static Priority certificate `days_sp_check` reads for a run of `image`: one row per enqueue,
/// schedule and depart at an SP egress queue, in canonical event-key order. `days_sp_check` keys a
/// scheduler by one natural, so `scheduler_id` is `node_id * 2^32 + queue_id`; the `node_id` and
/// `queue_id` columns repeat it for readers. A packet is identified by `(flow_id, packet_id)`, its
/// payload. A queue that starts non-empty (a run resumed from a checkpoint) opens with an
/// `initial_in_service` row for the packet it is transmitting, with the time of its pending
/// `TxComplete`, and an `initial_queued` row per waiting packet in queue order; their event-key
/// columns are empty. On monitored images the last two fields are the physical
/// PFC class and bit rate. Only effective changes in the pause set affect eligibility.
pub fn sp_transitions_csv(
    records: &[MechanismTransitionRecord],
    image: &SimulationImage,
) -> Result<String, SchedulerTraceError> {
    let monitored: BTreeMap<_, _> = image_switch_queues(image)
        .filter(|(_, _, q)| {
            q.pfc_state().is_some() && matches!(q.scheduler, SchedulerKind::StaticPriority { .. })
        })
        .filter_map(|(node, slot, q)| {
            let link = image.links.get(q.egress_link?.0 as usize)?;
            Some(((node, slot), link))
        })
        .collect();
    let records = canonical(
        "SP",
        records
            .iter()
            .filter_map(|r| match r {
                MechanismTransitionRecord::Sp(_) => Some((r.key(), r)),
                MechanismTransitionRecord::PfcControl(c)
                    if monitored.contains_key(&(c.node, c.queue_id))
                        && c.before_controllers.is_empty() != c.after_controllers.is_empty() =>
                {
                    Some((r.key(), r))
                }
                _ => None,
            })
            .collect(),
    )?;
    let mut csv = String::from(
        "time_ns,event_phase,origin_node,origin_seq,kind,scheduler_id,class_count,packet_id,flow_id,class_id,priority,size_bytes,departure_time_ns,node_id,queue_id",
    );
    if !monitored.is_empty() {
        csv.push_str(",pfc_priority,rate_bps");
    }
    csv.push('\n');
    let start = |csv: &mut String, key: Option<EventKey>, kind: &str, node: NodeId, slot: u64| {
        if let Some(k) = key {
            write!(
                csv,
                "{},{},{},{}",
                k.time_ns, k.phase, k.origin_node.0, k.origin_seq
            )
            .expect("writing to String cannot fail");
        } else {
            csv.push_str(",,,");
        }
        let id = (u128::from(node.0) << 32) + u128::from(slot);
        write!(csv, ",{kind},{id}").expect("writing to String cannot fail");
    };
    let pause = |csv: &mut String, key, kind: &str, node, slot, class| {
        start(csv, key, kind, node, slot);
        let rate = monitored[&(node, slot)].rate_bps;
        writeln!(csv, ",,,,,,,,{},{slot},{class},{rate}", node.0)
            .expect("writing to String cannot fail");
    };
    let row = |csv: &mut String,
               key: Option<EventKey>,
               kind: &str,
               node: NodeId,
               queue_id: u64,
               priorities: usize,
               packet: SchedulerPacket,
               class_id: u64,
               priority: u64,
               departure_time_ns: Option<u64>| {
        start(csv, key, kind, node, queue_id);
        write!(
            csv,
            ",{priorities},{},{},{class_id},{priority},{},{},{},{queue_id}",
            packet.payload.0,
            packet.flow.0,
            packet.size_bytes,
            departure_time_ns.map_or_else(String::new, |time| time.to_string()),
            node.0,
        )
        .expect("writing to String cannot fail");
        if let Some(link) = monitored.get(&(node, queue_id)) {
            // A switch egress belongs to only one direction of this flow's path.
            let flow = &image.flows[packet.flow.0 as usize];
            let pfc = if flow.feedback_priority != flow.priority
                && flow.reverse_route.contains(&link.id)
            {
                flow.feedback_priority
            } else {
                flow.priority
            };
            write!(csv, ",{pfc},{}", link.rate_bps).expect("writing to String cannot fail");
        } else if !monitored.is_empty() {
            csv.push_str(",,");
        }
        csv.push('\n');
    };
    for (node, queue_id, queue) in image_switch_queues(image) {
        let SchedulerKind::StaticPriority { priorities } = &queue.scheduler else {
            continue;
        };
        for priority in paused_priorities(queue) {
            pause(&mut csv, None, "initial_pause", node, queue_id, priority);
        }
        let invalid = SchedulerTraceError::InitialState { node, queue_id };
        let class_count = u64::try_from(priorities.len()).unwrap_or(u64::MAX);
        let class_of = |packet: &PacketDescriptor| {
            let class = packet.flow.0.checked_rem(class_count).ok_or(invalid)?;
            Ok::<_, SchedulerTraceError>((class, priorities[class as usize]))
        };
        let scheduler_packet = |packet: PacketDescriptor| SchedulerPacket {
            payload: packet.id,
            flow: packet.flow,
            size_bytes: packet.size_bytes,
        };
        if let Some(payload) = queue.in_service {
            let (packet, _) = initial_packet(image, queue, payload).ok_or(invalid)?;
            let departure = image
                .initial_events
                .iter()
                .find(|event| {
                    event.kind == EventKind::TxComplete
                        && event.target == node
                        && event.payload == payload
                })
                .ok_or(invalid)?
                .key
                .time_ns;
            let (class, priority) = class_of(&packet)?;
            row(
                &mut csv,
                None,
                "initial_in_service",
                node,
                queue_id,
                priorities.len(),
                scheduler_packet(packet),
                class,
                priority,
                Some(departure),
            );
        }
        for payload in &queue.queue {
            let (packet, _) = initial_packet(image, queue, *payload).ok_or(invalid)?;
            let (class, priority) = class_of(&packet)?;
            row(
                &mut csv,
                None,
                "initial_queued",
                node,
                queue_id,
                priorities.len(),
                scheduler_packet(packet),
                class,
                priority,
                None,
            );
        }
    }
    for record in records {
        let record = match record {
            MechanismTransitionRecord::Sp(record) => record,
            MechanismTransitionRecord::PfcControl(c) => {
                pause(
                    &mut csv,
                    Some(c.key),
                    control(c.action),
                    c.node,
                    c.queue_id,
                    c.priority,
                );
                continue;
            }
            _ => unreachable!("SP filter is closed"),
        };
        let kind = match record.kind {
            SpTransitionKind::Enqueue => "enqueue",
            SpTransitionKind::Schedule => "schedule",
            SpTransitionKind::Depart => "depart",
        };
        row(
            &mut csv,
            Some(record.key),
            kind,
            record.node,
            record.queue_id,
            usize::try_from(record.class_count).unwrap_or(usize::MAX),
            record.packet,
            record.class_id,
            record.priority,
            record.departure_time_ns,
        );
    }
    Ok(csv)
}

/// An exact rational in lowest terms, `numerator/denominator`.
pub(crate) fn rational(value: &ExactRational) -> String {
    format!("{}/{}", value.numer(), value.denom())
}

pub(crate) fn rationals(values: &[ExactRational]) -> String {
    values.iter().map(rational).collect::<Vec<_>>().join(";")
}

pub(crate) const fn status(status: GeneratorStatus) -> &'static str {
    match status {
        GeneratorStatus::Scheduled => "scheduled",
        GeneratorStatus::Blocked => "blocked",
        GeneratorStatus::Finished => "finished",
        GeneratorStatus::Stopped => "stopped",
    }
}

const fn bit(value: bool) -> u8 {
    if value { 1 } else { 0 }
}

const fn occupancy_action(action: PfcOccupancyAction) -> &'static str {
    match action {
        PfcOccupancyAction::Admit => "admit",
        PfcOccupancyAction::Drain => "drain",
    }
}

const fn control(action: PfcControlAction) -> &'static str {
    match action {
        PfcControlAction::Pause => "pause",
        PfcControlAction::Resume => "resume",
    }
}

fn optional_control(action: Option<PfcControlAction>) -> &'static str {
    action.map_or("", control)
}

pub(crate) fn naturals(values: &[u64]) -> String {
    values
        .iter()
        .map(u64::to_string)
        .collect::<Vec<_>>()
        .join(";")
}

fn controllers(values: &[NodeId]) -> String {
    values
        .iter()
        .map(|value| value.0.to_string())
        .collect::<Vec<_>>()
        .join(";")
}

fn packets(values: &[SchedulerPacket]) -> String {
    values
        .iter()
        .map(|packet| {
            format!(
                "{}:{}:{}",
                packet.payload.0, packet.flow.0, packet.size_bytes
            )
        })
        .collect::<Vec<_>>()
        .join(";")
}
