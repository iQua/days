//! Canonical serial priority-queue execution.

pub(crate) mod credit;
mod dcqcn;
mod host;
pub(crate) mod hpcc;
mod pfc;
mod qp;
mod queue;
mod record;
mod residency;
mod round_robin;
mod selective;
mod source;
mod sp;
mod stage;
mod swift;
mod switch;
mod tcp;
pub(crate) mod wfq;

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use pfc::order::PfcClassOrder;

use crate::fel::{
    FutureEvents, PendingHeap, RadixFutureEvents, RadixStorage, ScalarFutureEvents, TimerMap,
};
use crate::packet_store::{PacketStore, Resident};
use crate::stage_index::{HostStageIndex, HostStageSlot, ProbedTable, StageScanProbe, stage_at};
use crate::{
    Event, EventKey, EventKind, FlowGeneratorKind, FlowId, GeneratorStatus, GeneratorTermination,
    HostState, LinkId, NodeDescriptor, NodeId, NodeKind, PacketDescriptor, PacketKind, PayloadId,
    SchedulerKind, SimulationImage, SwitchState, TcpAckHeader, TcpCongestionControl, TcpDataHeader,
    TcpReceiveRange, TcpTimerState, TimeError, TransitionHandler, event_phase, resolve_transition,
};

/// Outcome of one remote packet arrival at a switch queue or sink host.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArrivalDisposition {
    Admitted,
    Dropped,
    Delivered,
    Feedback,
}

/// One completed non-preemptive transmission.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PacketDeparture {
    pub payload: PayloadId,
    /// Serialization completion time. Propagation begins after this logical departure.
    pub time_ns: u64,
}

/// One processed remote packet arrival.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PacketArrivalObservation {
    pub payload: PayloadId,
    pub time_ns: u64,
    pub disposition: ArrivalDisposition,
}

/// Congestion-control input retained for exact LeanGuard transition replay.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TcpTransitionInput {
    NewAck {
        acknowledged_bytes: u64,
        rtt_sample_ns: u64,
        flight_size_bytes: u64,
        acknowledgment: u64,
    },
    DuplicateAck {
        flight_size_bytes: u64,
        recovery_high_sequence: u64,
    },
    Timeout {
        flight_size_bytes: u64,
        recovery_high_sequence: u64,
    },
    DctcpAck {
        acknowledged_bytes: u64,
        rtt_sample_ns: u64,
        flight_size_bytes: u64,
        acknowledgment: u64,
        ece: bool,
    },
}

/// One scalar congestion-state transition, keyed by the event that caused it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    pub flow: FlowId,
    pub mss_bytes: u64,
    pub input: TcpTransitionInput,
    pub before: TcpCongestionControl,
    pub after: TcpCongestionControl,
}

/// Closed admission result retained by an exact AQM transition certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AqmTransitionAction {
    Enqueue,
    Mark,
    Drop,
}

/// One ECN-ramp enqueue decision, keyed by the event that caused it. The policy is immutable, so
/// one copy names it; LeanGuard recomputes the decision and its draw from the row and the image
/// seed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AqmTransitionRecord {
    pub key: EventKey,
    pub node: NodeId,
    /// Stable index of the queue within the node-owned switch state.
    pub queue_id: u64,
    pub payload: PayloadId,
    pub queued_bytes_before: u64,
    pub packet_size_bytes: u64,
    pub ecn_before: bool,
    pub ecn_after: bool,
    pub policy: crate::EcnRampPolicy,
    pub action: AqmTransitionAction,
}

/// Whether the scalar oracle retains complete per-packet observations.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ObservationMode {
    #[default]
    Summary,
    Full,
}

/// Constant-space counters accumulated regardless of observation mode.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RunSummary {
    pub sourced_packets: u128,
    pub sourced_bytes: u128,
    pub departed_packets: u128,
    pub departed_bytes: u128,
    pub admitted_packets: u128,
    pub admitted_bytes: u128,
    pub received_packets: u128,
    pub received_bytes: u128,
    pub dropped_packets: u128,
    pub dropped_bytes: u128,
    pub feedback_packets: u128,
    pub feedback_bytes: u128,
}

/// Exact transition records retained by reference-lane full observation.
///
/// Device backends intentionally omit these diagnostic planes while still returning complete
/// state and measurement planes. [`RunResult::diagnostics`] therefore distinguishes an omitted
/// diagnostic plane from a present plane containing no records.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DiagnosticPlanes {
    /// Exact TCP control transitions retained in full observation mode.
    pub tcp_transitions: Vec<TcpTransitionRecord>,
    /// Exact RED/ECN enqueue transitions retained in full observation mode.
    pub aqm_transitions: Vec<AqmTransitionRecord>,
    /// Exact rate/PFC/DRR/WRR/collective transitions retained in full observation mode.
    pub mechanism_transitions: Vec<crate::MechanismTransitionRecord>,
}

/// Complete normalized scalar state after reaching a configured endpoint or execution horizon.
#[derive(Clone, Eq, PartialEq)]
pub struct RunResult {
    pub host_states: Vec<HostState>,
    pub switch_states: Vec<SwitchState>,
    pub summary: RunSummary,
    /// Packet data required to resume execution.
    ///
    /// In addition to descriptors referenced by live packet positions, this includes canonical
    /// TCP segment-ledger seeds. On reload, constructors seed `(flow, sequence, size_bytes)` and
    /// apply each sender's `highest_ack` with the same partial-segment split used for live ACKs.
    /// Unreferenced TCP data descriptors are ledger-only and are not installed as resident packets.
    pub resident_packets: Vec<PacketDescriptor>,
    /// Complete packet descriptors referenced by full-mode observations.
    pub observed_packets: Box<[PacketDescriptor]>,
    pub departures: Vec<PacketDeparture>,
    pub arrivals: Vec<PacketArrivalObservation>,
    /// Reference-lane diagnostics, present only for scalar/CPU full observation.
    pub diagnostics: Option<DiagnosticPlanes>,
    /// Live unprocessed events in canonical `EventKey` order.
    ///
    /// Each backend removes a superseded retransmission timeout from the future-event list during
    /// the transition that disarms it, even if its deadline is still ahead. Validation also accepts
    /// imported timeouts that no armed timer owns. Those remain pending until they fire.
    pub pending_events: Vec<Event>,
    /// Per-packet spraying ordinals, feedback state, and live packet choices (R26);
    /// `None` and omitted from `Debug` on static images.
    pub spray: Option<Box<crate::SprayRunState>>,
}

impl fmt::Debug for RunResult {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("RunResult");
        debug
            .field("host_states", &self.host_states)
            .field("switch_states", &self.switch_states)
            .field("summary", &self.summary)
            .field("resident_packets", &self.resident_packets)
            .field("observed_packets", &self.observed_packets)
            .field("departures", &self.departures)
            .field("arrivals", &self.arrivals)
            .field("diagnostics", &self.diagnostics)
            .field("pending_events", &self.pending_events);
        if let Some(spray) = &self.spray {
            debug.field("spray", spray);
        }
        debug.finish()
    }
}

/// Failure while executing an assumed-accepted image.
///
/// Callers validate serialized or externally constructed images before execution. These errors
/// retain checked runtime arithmetic and immediate transition preconditions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExecutionError {
    DuplicateEventKey(EventKey),
    UnknownNode(NodeId),
    InvalidStateSlot {
        node: NodeId,
        kind: NodeKind,
        state_slot: u32,
    },
    UnsupportedTransition {
        node: NodeId,
        kind: NodeKind,
        event_kind: EventKind,
    },
    UnknownLink(LinkId),
    LinkSourceMismatch {
        link: LinkId,
        expected_source: NodeId,
        actual_source: NodeId,
    },
    UnknownPacket(PayloadId),
    DuplicatePayload(PayloadId),
    UnknownFlow(FlowId),
    UnknownGenerator {
        node: NodeId,
        flow: FlowId,
    },
    /// An imported timeout carried a generator token to a different host.
    TimeoutOwnerMismatch {
        payload: PayloadId,
        flow: FlowId,
        owner: NodeId,
        target: NodeId,
    },
    UnexpectedGeneratorEmission {
        node: NodeId,
        flow: FlowId,
        payload: PayloadId,
    },
    MissingTcpSegment {
        flow: FlowId,
        sequence: u64,
    },
    InconsistentTcpSegment {
        flow: FlowId,
        sequence: u64,
        original_size_bytes: u64,
        replacement_size_bytes: u64,
    },
    PayloadSequenceOverflow(NodeId),
    GeneratorTimeOverflow(FlowId),
    FlowRouteMiss {
        flow: FlowId,
        node: NodeId,
    },
    MissingSwitchQueue {
        node: NodeId,
        egress_link: Option<LinkId>,
    },
    InvalidSchedulerState(NodeId),
    MissingWfqFinishTag {
        node: NodeId,
        payload: PayloadId,
    },
    NonMonotoneWfqTime {
        node: NodeId,
        previous_ns: u64,
        current_ns: u64,
    },
    HostAlreadyTransmitting(NodeId),
    SwitchAlreadyTransmitting {
        node: NodeId,
        link: LinkId,
    },
    UnexpectedTxComplete {
        node: NodeId,
        expected: Option<PayloadId>,
        actual: PayloadId,
    },
    CounterOverflow(NodeId),
    OriginSequenceOverflow(NodeId),
    NonPositiveLookahead,
    RemoteEventBeforeHorizon {
        key: EventKey,
        exclusive_horizon_ns: u128,
    },
    EventBelowHorizonAfterDrain {
        key: EventKey,
        exclusive_horizon_ns: u128,
    },
    InvalidCpuConfig(&'static str),
    WorkerFailed {
        worker: usize,
        round: u64,
    },
    WorkerPanicked {
        worker: usize,
    },
    WorkerChannelDisconnected,
    OutboxCapacityExceeded {
        node: NodeId,
        capacity: usize,
    },
    NonMonotoneChild {
        parent: EventKey,
        child: EventKey,
    },
    /// An event inserted into Scalar's monotone future-event list preceded its timestamp floor.
    NonMonotoneEventTime {
        floor_ns: u64,
        key: EventKey,
    },
    /// A superseded retransmission timer had no scheduled event to remove.
    ///
    /// The live-state contract requires every armed timer to own exactly one pending event, so
    /// this reports a corrupted future-event index rather than a modelling condition.
    SupersededTimerMissing {
        node: NodeId,
        payload: PayloadId,
        deadline_ns: u64,
    },
    /// A source's packet does not have the size of its flow's next packet.
    InconsistentSourcePacket {
        flow: FlowId,
        payload: PayloadId,
    },
    /// A RoCE packet disagrees with its queue pair: data beyond the flow's total, or an ACK or
    /// NACK beyond the bytes the sender has sent.
    InconsistentRocePacket {
        flow: FlowId,
        payload: PayloadId,
    },
    /// A partitioned run's configuration or map is invalid.
    InvalidPartition(&'static str),
    /// A cross-partition frame or channel record is malformed, or names an event a channel record
    /// cannot carry.
    InvalidFrame(&'static str),
    Time(TimeError),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PendingCollectiveProgress {
    flow: FlowId,
    cause: crate::CollectiveActivationCause,
    cause_flow: FlowId,
    arrival_bytes: u64,
    /// Local predecessors complete before this transition.
    before_local_completed: u32,
    before_inbound_complete: bool,
    before_inbound_bytes: u64,
    /// Inbound rows: the arriving data segment `[segment_sequence, segment_sequence + segment_bytes)`.
    segment_sequence: u64,
    segment_bytes: u64,
    /// Local rows: the signal that completed the local predecessor.
    completion: CompletionSignal,
}

/// The event that completed a local predecessor, as certified in its successor's progress row.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct CompletionSignal {
    /// TCP: the completing ACK's cumulative acknowledgment. Zero for a compute timer.
    ack_number: u64,
    /// TCP: when the segment this ACK answers was sent (echoed by the ACK). Compute: when the
    /// timer was armed.
    origin_ns: u64,
    /// TCP: that segment's and this ACK's unloaded round trip, a lower bound on the completion
    /// time's distance from `origin_ns`. Compute: the timer duration, met exactly.
    delay_ns: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct CollectiveProgressContext {
    key: EventKey,
    ordinal: u64,
    node: NodeId,
    stop_time_ns: u64,
    activated: bool,
}

/// Transport stages record the TCP MSS or RoCE MTU. RoCE stages also record the pacing interval.
/// Compute stages leave both fields zero. The certificate writer reads their predecessors'
/// transport settings from the image.
fn collective_progress_record(
    context: CollectiveProgressContext,
    cause: PendingCollectiveProgress,
    generator: &crate::FlowGeneratorState,
    stage: crate::CollectiveStage,
) -> Option<crate::CollectiveProgressRecord> {
    let dependencies = stage.dependencies;
    let record = crate::CollectiveProgressRecord {
        key: context.key,
        ordinal: context.ordinal,
        node: context.node,
        flow: generator.flow,
        cause: cause.cause,
        cause_flow: cause.cause_flow,
        arrival_bytes: cause.arrival_bytes,
        collective_id: 0,
        algorithm: None,
        group_size: 0,
        declared_total_bytes: 0,
        rank: 0,
        phase: None,
        step: 0,
        chunk_offset_bytes: 0,
        chunk_bytes: 0,
        packet_size_bytes: 0,
        interval_ns: 0,
        stop_time_ns: context.stop_time_ns,
        inbound_predecessor_bytes: dependencies.inbound_predecessor_bytes,
        before_local_complete: cause.before_local_completed == dependencies.local.count(),
        before_local_completed: cause.before_local_completed,
        before_inbound_complete: cause.before_inbound_complete,
        before_inbound_bytes: cause.before_inbound_bytes,
        activated: context.activated,
        after_local_complete: dependencies.local_complete(),
        after_local_completed: dependencies.local_completed,
        after_inbound_complete: dependencies.inbound_complete(),
        after_inbound_bytes: dependencies.inbound_bytes_received,
        after_packets_emitted: generator.packets_emitted,
        after_bytes_emitted: generator.bytes_emitted,
        after_status: generator.next_emission.status,
        after_next_time_ns: generator.next_emission.departure_time_ns,
        stage_kind: crate::CollectiveStageKind::Tcp,
        duration_ns: 0,
        segment_sequence: cause.segment_sequence,
        segment_bytes: cause.segment_bytes,
        ack_number: cause.completion.ack_number,
        cause_origin_ns: cause.completion.origin_ns,
        cause_delay_ns: cause.completion.delay_ns,
    };
    match (generator.kind, stage.role) {
        (FlowGeneratorKind::Tcp(tcp), crate::StageRole::Collective(identity)) => {
            Some(crate::CollectiveProgressRecord {
                collective_id: identity.collective_id,
                algorithm: Some(identity.algorithm),
                group_size: identity.group_size,
                declared_total_bytes: identity.declared_total_bytes,
                rank: identity.rank,
                phase: Some(identity.phase),
                step: identity.step,
                chunk_offset_bytes: identity.chunk_offset_bytes,
                chunk_bytes: identity.chunk_bytes,
                packet_size_bytes: tcp.mss_bytes,
                ..record
            })
        }
        (FlowGeneratorKind::Roce(roce), crate::StageRole::Collective(identity)) => {
            Some(crate::CollectiveProgressRecord {
                collective_id: identity.collective_id,
                algorithm: Some(identity.algorithm),
                group_size: identity.group_size,
                declared_total_bytes: identity.declared_total_bytes,
                rank: identity.rank,
                phase: Some(identity.phase),
                step: identity.step,
                chunk_offset_bytes: identity.chunk_offset_bytes,
                chunk_bytes: identity.chunk_bytes,
                packet_size_bytes: roce.pacer.mtu_bytes,
                interval_ns: roce.pacer.pacing_interval_ns,
                stage_kind: crate::CollectiveStageKind::Roce,
                ..record
            })
        }
        (FlowGeneratorKind::Constant(constant), crate::StageRole::Collective(identity)) => {
            Some(crate::CollectiveProgressRecord {
                collective_id: identity.collective_id,
                algorithm: Some(identity.algorithm),
                group_size: identity.group_size,
                declared_total_bytes: identity.declared_total_bytes,
                rank: identity.rank,
                phase: Some(identity.phase),
                step: identity.step,
                chunk_offset_bytes: identity.chunk_offset_bytes,
                chunk_bytes: identity.chunk_bytes,
                packet_size_bytes: constant.packet_size_bytes,
                interval_ns: constant.interval_ns,
                stage_kind: crate::CollectiveStageKind::Notify,
                duration_ns: constant.interval_ns + constant.first_departure_ns,
                ..record
            })
        }
        (FlowGeneratorKind::Constant(_), crate::StageRole::Compute(compute)) => {
            Some(crate::CollectiveProgressRecord {
                collective_id: compute.compute_id,
                group_size: compute.group_size,
                rank: compute.rank,
                stage_kind: crate::CollectiveStageKind::Compute,
                duration_ns: compute.duration_ns,
                ..record
            })
        }
        _ => None,
    }
}

/// A host's state as the stage path may touch it.
///
/// The stage handlers and helpers listed in `xtask` receive this view from `host_parts_mut`.
/// Its three `ProbedTable`s count scans. The stage-path audit rejects raw access to `HostState`.
/// The other fields are the host's own, borrowed in place.
struct HostView<'a> {
    generators: ProbedTable<'a, crate::FlowGeneratorState>,
    /// The host's stage table, parallel to `generators` or empty; read by generator position.
    stages: ProbedTable<'a, Option<crate::CollectiveStage>>,
    tcp_receivers: ProbedTable<'a, crate::TcpReceiverState>,
    queue: &'a mut std::collections::VecDeque<PayloadId>,
    in_service: &'a mut Option<PayloadId>,
    tx_ready_pending: &'a mut bool,
    next_payload_seq: &'a mut u64,
    next_origin_seq: &'a mut u64,
    packets: &'a PacketStore<ResidentPacket>,
    sourced_packets: &'a mut u64,
    received_packets: &'a mut u64,
    /// Egress link owned by this host.
    egress_link: LinkId,
    /// Egress pause state under host-link PFC, or `None`.
    pfc: &'a mut Option<Box<crate::HostPfcState>>,
    /// Target-owned RoCE queue-pair receivers, read by binary search on the flow (never scanned).
    roce_receivers: &'a mut Option<Box<[crate::RoceReceiverState]>>,
    /// Owner-local selective-recovery RoCE state, read by binary search on the flow.
    roce_selective: &'a mut Option<Box<crate::HostSelectiveRoceState>>,
    /// Target-owned Swift queue-pair receivers, read by binary search on the flow.
    swift_receivers: &'a mut Option<Box<crate::SwiftHostReceivers>>,
}

/// One source of a host and the host state its tick writes, from `source_mut`.
struct SourceView<'a> {
    generator: &'a mut crate::FlowGeneratorState,
    next_payload_seq: &'a mut u64,
    sourced_packets: &'a mut u64,
    /// Egress pause state under host-link PFC, or `None`.
    pfc: &'a mut Option<Box<crate::HostPfcState>>,
    /// The host's selective-recovery state, or `None`.
    selective: &'a mut Option<Box<crate::HostSelectiveRoceState>>,
    port: HostPort<'a>,
}

/// A host's transmit port: where a sourced packet waits, and the cursor of the events it causes.
struct HostPort<'a> {
    queue: &'a mut std::collections::VecDeque<PayloadId>,
    packets: &'a PacketStore<ResidentPacket>,
    in_service: Option<PayloadId>,
    tx_ready_pending: &'a mut bool,
    next_origin_seq: &'a mut u64,
}

/// The source a pacing token belongs to when the token does not name its own transition.
#[derive(Clone, Copy)]
enum TickSource {
    Compute,
    Dcqcn,
    Rate,
}

/// The collective progress one event produced, taken by flow in push order.
///
/// The stage path pushes causes here as it records them, and reads them back only through `take`
/// and `next_remaining`, which count what they examine. `take` replaces
/// `causes.iter().position(|cause| cause.flow == flow)` followed by `causes.remove`: it returns the
/// first cause for `flow` not yet taken, which is the first match the shrinking vector held.
/// `next_remaining` yields the causes never taken in push order, the order the shrinking vector
/// kept.
#[derive(Default)]
struct PendingCauses {
    causes: Vec<Option<PendingCollectiveProgress>>,
    /// `(flow, push position)` of every cause; sorted by flow and then push position before the
    /// first `take` after a push.
    by_flow: Vec<(FlowId, usize)>,
    sorted: bool,
}

impl PendingCauses {
    fn push(&mut self, cause: PendingCollectiveProgress) {
        self.by_flow.push((cause.flow, self.causes.len()));
        self.causes.push(Some(cause));
        self.sorted = false;
    }

    fn is_empty(&self) -> bool {
        self.causes.is_empty()
    }

    fn take(
        &mut self,
        flow: FlowId,
        probe: &mut StageScanProbe,
    ) -> Option<PendingCollectiveProgress> {
        if !self.sorted {
            // Push positions are unique, so the unstable sort is deterministic.
            self.by_flow.sort_unstable();
            self.sorted = true;
        }
        let mut at = first_cause(&self.by_flow, flow);
        let by_flow = &self.by_flow;
        let (cause, examined) = stage::take(&mut self.causes, flow, move || {
            if at == by_flow.len() {
                return None;
            }
            at += 1;
            Some(by_flow[at - 1])
        });
        probe.note(examined);
        cause
    }

    /// The next cause never taken, in push order. `cursor` starts at zero.
    fn next_remaining(&mut self, cursor: &mut usize) -> Option<PendingCollectiveProgress> {
        while *cursor < self.causes.len() && self.causes[*cursor].is_none() {
            *cursor += 1;
        }
        if *cursor == self.causes.len() {
            return None;
        }
        let cause = self.causes[*cursor];
        *cursor += 1;
        cause
    }
}

/// The first entry of `flow` or of a later flow in a list sorted by flow.
fn first_cause(by_flow: &[(FlowId, usize)], flow: FlowId) -> usize {
    let mut low = 0;
    let mut high = by_flow.len();
    while low < high {
        let middle = low + (high - low) / 2;
        if by_flow[middle].0.0 < flow.0 {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// Marks every stage whose local predecessor is `completed` as locally complete.
///
/// Causes are pushed in canonical `FlowId` order, the order of the host's generator table: the
/// index lists exactly the stages naming `completed` as their local predecessor, in table order.
fn complete_local_successors(
    generators: ProbedTable<'_, crate::FlowGeneratorState>,
    mut stages: ProbedTable<'_, Option<crate::CollectiveStage>>,
    index: &mut HostStageIndex,
    completed: FlowId,
    completion: CompletionSignal,
    causes: &mut PendingCauses,
) {
    let Some((successors, releasable)) = index.local_successors_of(completed) else {
        return;
    };
    let mut i = 0;
    while i < successors.len() {
        let position = successors[i];
        let flow = generators[position].flow;
        let stage = stages.stage(position);
        if let Some((cause, stage)) = complete_stage(stage, flow, completed, completion) {
            stages.set(position, Some(stage));
            causes.push(cause);
            releasable.refresh(position, Some(stage));
        }
        i += 1;
    }
}

/// A stage after one of its local predecessors completed, or `None` if that changes nothing.
// The library model has no `?` for `Option`, and a closure cannot return the stage it borrows.
#[allow(clippy::question_mark, clippy::manual_map)]
#[inline(always)]
fn complete_stage(
    stage: Option<crate::CollectiveStage>,
    flow: FlowId,
    completed: FlowId,
    completion: CompletionSignal,
) -> Option<(PendingCollectiveProgress, crate::CollectiveStage)> {
    let Some(mut stage) = stage else {
        return None;
    };
    match stage::complete(&mut stage.dependencies, flow, completed, completion) {
        Some(cause) => Some((cause, stage)),
        None => None,
    }
}

/// How delivery of an inbound predecessor's bytes was observed at this host.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum InboundProgress {
    /// One data segment `[sequence, sequence + bytes)` arrived and the receiver's in-order
    /// frontier advanced by `advance` bytes (zero for a duplicate or out-of-order segment).
    /// `sequence` is the segment's first byte: a TCP sequence number, or a RoCE PSN (a byte
    /// offset). Retransmitted or out-of-order bytes count only once the frontier covers them: a
    /// TCP receiver fills holes, a Go-back-N receiver advances only on the packet at its frontier.
    Segment {
        sequence: u64,
        bytes: u64,
        advance: u64,
    },
}

/// Advances every stage waiting on `inbound` as its inbound predecessor, in table order.
///
/// Force-inlined: every TCP data arrival calls it, and a host without stages returns at the stage
/// index's first test, so an out-of-line call would cost every TCP segment of every image a call.
#[inline(always)]
fn record_inbound_progress(
    generators: ProbedTable<'_, crate::FlowGeneratorState>,
    mut stages: ProbedTable<'_, Option<crate::CollectiveStage>>,
    index: &mut HostStageIndex,
    inbound: FlowId,
    progress: InboundProgress,
    node: NodeId,
    causes: &mut PendingCauses,
) -> Result<(), ExecutionError> {
    let Some((successors, releasable)) = index.inbound_successors_of(inbound) else {
        return Ok(());
    };
    let mut i = 0;
    while i < successors.len() {
        let position = successors[i];
        let flow = generators[position].flow;
        let stage = stages.stage(position);
        match receive_stage(stage, flow, inbound, progress, node) {
            Ok(Some((cause, stage))) => {
                stages.set(position, Some(stage));
                causes.push(cause);
                releasable.refresh(position, Some(stage));
            }
            Ok(None) => {}
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(())
}

/// A stage after bytes of its inbound predecessor arrived, or `None` if that changes nothing.
#[inline(always)]
fn receive_stage(
    stage: Option<crate::CollectiveStage>,
    flow: FlowId,
    inbound: FlowId,
    progress: InboundProgress,
    node: NodeId,
) -> Result<Option<(PendingCollectiveProgress, crate::CollectiveStage)>, ExecutionError> {
    let Some(mut stage) = stage else {
        return Ok(None);
    };
    match stage::receive(&mut stage.dependencies, flow, inbound, progress, node) {
        Ok(Some(cause)) => Ok(Some((cause, stage))),
        Ok(None) => Ok(None),
        Err(error) => Err(error),
    }
}

impl fmt::Display for ExecutionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateEventKey(key) => write!(formatter, "duplicate event key {key:?}"),
            Self::UnknownNode(node) => write!(formatter, "event targets unknown node {node:?}"),
            Self::InvalidStateSlot {
                node,
                kind,
                state_slot,
            } => write!(
                formatter,
                "node {node:?} has invalid {kind:?} state slot {state_slot}"
            ),
            Self::UnsupportedTransition {
                node,
                kind,
                event_kind,
            } => write!(
                formatter,
                "node {node:?} does not support {event_kind:?} as {kind:?}"
            ),
            Self::UnknownLink(link) => write!(formatter, "unknown link {link:?}"),
            Self::LinkSourceMismatch {
                link,
                expected_source,
                actual_source,
            } => write!(
                formatter,
                "link {link:?} source is {actual_source:?}, expected {expected_source:?}"
            ),
            Self::UnknownPacket(payload) => write!(formatter, "unknown packet {payload:?}"),
            Self::DuplicatePayload(payload) => {
                write!(formatter, "duplicate generated packet identity {payload:?}")
            }
            Self::UnknownFlow(flow) => write!(formatter, "unknown flow {flow:?}"),
            Self::UnknownGenerator { node, flow } => {
                write!(
                    formatter,
                    "host node {node:?} does not own generator for flow {flow:?}"
                )
            }
            Self::TimeoutOwnerMismatch {
                payload,
                flow,
                owner,
                target,
            } => write!(
                formatter,
                "RetransmissionTimeout for flow {flow:?} token {payload:?} targets {target:?}, but its generator owner is {owner:?}"
            ),
            Self::UnexpectedGeneratorEmission {
                node,
                flow,
                payload,
            } => write!(
                formatter,
                "host node {node:?} generator for flow {flow:?} did not schedule payload {payload:?}"
            ),
            Self::MissingTcpSegment { flow, sequence } => write!(
                formatter,
                "TCP flow {flow:?} has no recorded original segment at sequence {sequence}"
            ),
            Self::InconsistentTcpSegment {
                flow,
                sequence,
                original_size_bytes,
                replacement_size_bytes,
            } => write!(
                formatter,
                "TCP flow {flow:?} sequence {sequence} changed segment size from \
                 {original_size_bytes} to {replacement_size_bytes} bytes"
            ),
            Self::PayloadSequenceOverflow(node) => {
                write!(
                    formatter,
                    "payload identity sequence exhausted at node {node:?}"
                )
            }
            Self::GeneratorTimeOverflow(flow) => {
                write!(formatter, "generator time overflow for flow {flow:?}")
            }
            Self::FlowRouteMiss { flow, node } => {
                write!(
                    formatter,
                    "flow {flow:?} has no route step at node {node:?}"
                )
            }
            Self::MissingSwitchQueue { node, egress_link } => write!(
                formatter,
                "switch {node:?} has no queue for egress link {egress_link:?}"
            ),
            Self::InvalidSchedulerState(node) => {
                write!(formatter, "switch {node:?} has invalid scheduler state")
            }
            Self::MissingWfqFinishTag { node, payload } => write!(
                formatter,
                "switch {node:?} WFQ queue has no finish tag for waiting packet {payload:?}"
            ),
            Self::NonMonotoneWfqTime {
                node,
                previous_ns,
                current_ns,
            } => write!(
                formatter,
                "switch {node:?} WFQ time moved backward from {previous_ns} ns to {current_ns} ns"
            ),
            Self::HostAlreadyTransmitting(node) => {
                write!(
                    formatter,
                    "host {node:?} received TxReady while transmitting"
                )
            }
            Self::SwitchAlreadyTransmitting { node, link } => write!(
                formatter,
                "switch {node:?} received TxReady while link {link:?} is transmitting"
            ),
            Self::UnexpectedTxComplete {
                node,
                expected,
                actual,
            } => write!(
                formatter,
                "node {node:?} completed {actual:?}, expected {expected:?}"
            ),
            Self::CounterOverflow(node) => {
                write!(formatter, "state counter overflow at node {node:?}")
            }
            Self::OriginSequenceOverflow(node) => {
                write!(formatter, "origin sequence overflow at node {node:?}")
            }
            Self::NonPositiveLookahead => {
                write!(
                    formatter,
                    "safe-horizon execution requires every declared channel delay to be positive"
                )
            }
            Self::RemoteEventBeforeHorizon {
                key,
                exclusive_horizon_ns,
            } => write!(
                formatter,
                "remote event {key:?} precedes exclusive safe horizon {exclusive_horizon_ns}"
            ),
            Self::EventBelowHorizonAfterDrain {
                key,
                exclusive_horizon_ns,
            } => write!(
                formatter,
                "LP still has event {key:?} below exclusive safe horizon \
                 {exclusive_horizon_ns} after its drain"
            ),
            Self::InvalidCpuConfig(message) => {
                write!(formatter, "invalid CPU executor configuration: {message}")
            }
            Self::WorkerFailed { worker, round } => {
                write!(formatter, "CPU worker {worker} failed during round {round}")
            }
            Self::WorkerPanicked { worker } => {
                write!(formatter, "CPU worker {worker} panicked")
            }
            Self::WorkerChannelDisconnected => {
                write!(formatter, "CPU worker channel disconnected")
            }
            Self::OutboxCapacityExceeded { node, capacity } => write!(
                formatter,
                "LP {node:?} exceeded its configured outbox capacity of {capacity} events"
            ),
            Self::NonMonotoneChild { parent, child } => {
                write!(
                    formatter,
                    "child key {child:?} does not advance parent {parent:?}"
                )
            }
            Self::NonMonotoneEventTime { floor_ns, key } => {
                write!(
                    formatter,
                    "event key {key:?} precedes Scalar future-event floor {floor_ns} ns"
                )
            }
            Self::SupersededTimerMissing {
                node,
                payload,
                deadline_ns,
            } => write!(
                formatter,
                "node {node:?} has no pending retransmission timeout for attempt {payload:?} at {deadline_ns} ns"
            ),
            Self::InconsistentSourcePacket { flow, payload } => write!(
                formatter,
                "packet {payload:?} does not have the size of the next packet of flow {flow:?}"
            ),
            Self::InconsistentRocePacket { flow, payload } => write!(
                formatter,
                "RoCE packet {payload:?} is inconsistent with flow {flow:?}'s queue pair"
            ),
            Self::InvalidPartition(message) => {
                write!(formatter, "invalid partitioned run: {message}")
            }
            Self::InvalidFrame(message) => write!(formatter, "invalid partition frame: {message}"),
            Self::Time(error) => error.fmt(formatter),
        }
    }
}

impl Error for ExecutionError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Time(error) => Some(error),
            _ => None,
        }
    }
}

impl From<TimeError> for ExecutionError {
    fn from(error: TimeError) -> Self {
        Self::Time(error)
    }
}

/// Runs the canonical scalar executor through the image's inclusive simulation stop.
///
/// `exclusive_horizon_ns` optionally limits a partial run to events strictly before that horizon.
/// The horizon is a safety boundary, unlike the scenario endpoint, so the two comparisons remain
/// intentionally distinct.
pub fn run_scalar(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
) -> Result<RunResult, ExecutionError> {
    run_scalar_with_observations(image, exclusive_horizon_ns, ObservationMode::Summary)
}

/// Runs the scalar executor with explicit full-record retention for oracle comparisons.
pub fn run_scalar_with_observations(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    observation_mode: ObservationMode,
) -> Result<RunResult, ExecutionError> {
    let (transitions, pending_events) =
        run_scalar_event_loop::<true>(image, exclusive_horizon_ns, observation_mode, |_, _, _| {})?;
    Ok(transitions.finish(pending_events))
}

/// Runs the Summary oracle and counts dispatched events. Superseded timers leave the
/// future-event list without dispatching, so they never contribute to this count.
pub fn run_scalar_with_event_count(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
) -> Result<(RunResult, u128), ExecutionError> {
    run_scalar_with_progress(image, exclusive_horizon_ns, ObservationMode::Summary, None)
}

/// Count dispatched events and sample at most once per 65,536 dispatches.
/// Select the counting loop before execution when there is no observer.
pub fn run_scalar_with_progress(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    observation_mode: ObservationMode,
    progress: Option<&mut dyn crate::Progress>,
) -> Result<(RunResult, u128), ExecutionError> {
    let mut count = 0_u128;
    let (transitions, pending_events) = match progress {
        None => run_scalar_event_loop::<true>(
            image,
            exclusive_horizon_ns,
            observation_mode,
            |_, _, _| count += 1,
        ),
        Some(progress) => run_scalar_event_loop::<true>(
            image,
            exclusive_horizon_ns,
            observation_mode,
            |_, event, _| {
                count += 1;
                if count.is_multiple_of(65_536) && progress.ready() {
                    progress.update(event.key.time_ns, count);
                }
            },
        ),
    }?;
    Ok((transitions.finish(pending_events), count))
}

/// Runs the Scalar event loop with a callback after each dispatch.
pub(crate) fn run_scalar_events<'image>(
    image: &'image SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    observation_mode: ObservationMode,
    after_dispatch: impl FnMut(&TransitionState<'image>, Event, &[Event]),
) -> Result<(TransitionState<'image>, Vec<Event>), ExecutionError> {
    run_scalar_event_loop::<false>(
        image,
        exclusive_horizon_ns,
        observation_mode,
        after_dispatch,
    )
}

/// The Scalar event loop, handing `after_dispatch` the transition state, the dispatched event, and
/// the child events emitted by that dispatch before the loop drains them into the event queue.
///
/// Select the pop at compile time. Passing the hot method as a function item to both
/// ordinary loops leaves an out-of-line Fn shim on each dispatch. Capture keeps its
/// original pop, shared with the round executors.
/// Returns whether `image` contains any Swift generator, receiver, or packet.
/// Checked once per run so non-Swift runs specialize to the zero-cost `HAS_SWIFT = false` loop.
pub(crate) fn image_has_swift(image: &SimulationImage) -> bool {
    swift::image_has_swift(image)
}

fn run_scalar_event_loop<'image, const HOT_POP: bool>(
    image: &'image SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    observation_mode: ObservationMode,
    after_dispatch: impl FnMut(&TransitionState<'image>, Event, &[Event]),
) -> Result<(TransitionState<'image>, Vec<Event>), ExecutionError> {
    // The one choice between the static, Swift, HPCC and sprayed handlers of this run. Admission
    // refuses an image that needs two of them.
    let run = if image_has_swift(image) {
        run_scalar_event_loop_inner::<HOT_POP, false, false, true>
    } else if image_has_hpcc(image) {
        run_scalar_event_loop_inner::<HOT_POP, true, false, false>
    } else if image.has_spray() {
        run_scalar_event_loop_inner::<HOT_POP, false, true, false>
    } else {
        run_scalar_event_loop_inner::<HOT_POP, false, false, false>
    };
    run(
        image,
        exclusive_horizon_ns,
        observation_mode,
        after_dispatch,
    )
}

fn run_scalar_event_loop_inner<
    'image,
    const HOT_POP: bool,
    const HPCC: bool,
    const SPRAY: bool,
    const SWIFT: bool,
>(
    image: &'image SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    observation_mode: ObservationMode,
    mut after_dispatch: impl FnMut(&TransitionState<'image>, Event, &[Event]),
) -> Result<(TransitionState<'image>, Vec<Event>), ExecutionError> {
    let mut run = ScalarRun::<HPCC, SPRAY, SWIFT>(TransitionState::new(image, observation_mode)?);
    let mut events = initial_event_queue(image)?;
    drive::<HOT_POP, _, _, _>(
        &mut events,
        &image.nodes,
        image.stop_time_ns,
        exclusive_horizon_ns,
        &mut run,
        |run, event, children| after_dispatch(&run.0, event, children),
        ScalarFutureEvents::promotion_buffers,
    )?;

    // The drain reuses the heap's buffer; the result keeps exactly its events, not the run's
    // largest event list as spare capacity.
    let mut pending_events = events.into_sorted_vec()?;
    pending_events.shrink_to_fit();
    Ok((run.0, pending_events))
}

/// The two outputs of a Scalar transition are written into reusable buffers.
/// Each call replaces the previous batch. The observer sees the children before
/// the timer requests leave the transition state.
trait ScalarDispatch {
    fn dispatch_into(
        &mut self,
        node: NodeDescriptor,
        handler: TransitionHandler,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError>;
    fn take_timers_into(&mut self, timers: &mut Vec<SupersededTimer>);
}

/// A Scalar run's transition state with the HPCC, spraying and Swift handlers fixed for the whole
/// run, so `drive` dispatches an image with none of them through handlers that contain none.
#[repr(transparent)]
struct ScalarRun<'image, const HPCC: bool, const SPRAY: bool, const SWIFT: bool>(
    TransitionState<'image>,
);

impl<const HPCC: bool, const SPRAY: bool, const SWIFT: bool> ScalarDispatch
    for ScalarRun<'_, HPCC, SPRAY, SWIFT>
{
    #[inline]
    fn dispatch_into(
        &mut self,
        node: NodeDescriptor,
        handler: TransitionHandler,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        children.clear();
        if SWIFT {
            self.0
                .dispatch_swift_selected(node, handler, parent, children)
        } else {
            self.0
                .dispatch_selected::<HPCC, SPRAY>(node, handler, parent, children, None)
        }
    }

    #[inline]
    fn take_timers_into(&mut self, timers: &mut Vec<SupersededTimer>) {
        timers.clear();
        self.0.take_superseded_timers(timers);
    }
}

#[inline]
fn drive<const HOT_POP: bool, H: PendingHeap, M: TimerMap + TimerSearch, S: ScalarDispatch>(
    events: &mut ScalarFutureEvents<H, M>,
    nodes: &[NodeDescriptor],
    stop_time_ns: u64,
    exclusive_horizon_ns: Option<u64>,
    transitions: &mut S,
    mut after_dispatch: impl FnMut(&S, Event, &[Event]),
    allocate: impl Copy + FnOnce() -> (FutureEvents<H, M>, Box<RadixFutureEvents<H, M>>),
) -> Result<(), ExecutionError>
where
    RadixFutureEvents<H, M>: RadixStorage,
{
    let mut children = Vec::new();
    let mut superseded = Vec::new();

    while events.peek_min_time_ns().is_some_and(|time_ns| {
        time_ns <= stop_time_ns
            && exclusive_horizon_ns.is_none_or(|horizon_ns| time_ns < horizon_ns)
    }) {
        let event = if HOT_POP {
            events.pop_hot()
        } else {
            events.pop()
        }?
        .expect("peek_min_time_ns established a pending event");
        let (node, handler) = dispatch_target(nodes, event)?;
        transitions.dispatch_into(node, handler, event, &mut children)?;
        after_dispatch(transitions, event, &children);
        transitions.take_timers_into(&mut superseded);
        retire_timers(events, &superseded)?;
        insert_children(events, &children, allocate)?;
    }
    Ok(())
}

#[inline]
fn retire_timers<H, M: TimerSearch>(
    events: &mut ScalarFutureEvents<H, M>,
    timers: &[SupersededTimer],
) -> Result<(), ExecutionError> {
    let mut i = 0;
    while i < timers.len() {
        events.remove_superseded_timer(timers[i])?;
        i += 1;
    }
    Ok(())
}

#[inline]
fn insert_children<H: PendingHeap, M: TimerMap>(
    events: &mut ScalarFutureEvents<H, M>,
    children: &[Event],
    allocate: impl Copy + FnOnce() -> (FutureEvents<H, M>, Box<RadixFutureEvents<H, M>>),
) -> Result<(), ExecutionError> {
    let mut i = 0;
    while i < children.len() {
        events.insert_with(children[i], allocate)?;
        i += 1;
    }
    Ok(())
}

/// Whether `image` carries any HPCC sender, receiver, or participating INT switch egress.
/// Decided once per image before the event loop so non-HPCC runs pay zero HPCC overhead.
pub(crate) fn image_has_hpcc(image: &SimulationImage) -> bool {
    hosts_have_hpcc(&image.host_states) || switches_have_int(&image.switch_states)
}

fn hosts_have_hpcc(hosts: &[HostState]) -> bool {
    let mut host = 0;
    while host < hosts.len() {
        if hosts[host].hpcc_state().is_some() {
            return true;
        }
        host += 1;
    }
    false
}

fn switches_have_int(switches: &[SwitchState]) -> bool {
    let mut switch = 0;
    while switch < switches.len() {
        if queues_have_int(&switches[switch].queues) {
            return true;
        }
        switch += 1;
    }
    false
}

fn queues_have_int(queues: &[crate::SwitchQueueState]) -> bool {
    let mut queue = 0;
    while queue < queues.len() {
        if queues[queue].int_state().is_some() {
            return true;
        }
        queue += 1;
    }
    false
}

/// Test hook: a Scalar run with the number of events it dispatched and the number of
/// generator-table, TCP-receiver-table, index and pending-cause entries its stage path examined.
///
/// The run itself is `run_scalar_with_observations`; the probe only counts.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn run_scalar_counting_stage_scans_for_testing(
    image: &SimulationImage,
    observation_mode: ObservationMode,
) -> Result<(RunResult, u64, u64), ExecutionError> {
    let (transitions, pending_events) =
        run_scalar_events(image, None, observation_mode, |_, _, _| {})?;
    let dispatches = transitions.stage_probe.dispatches();
    let visits = transitions
        .hosts
        .slices()
        .1
        .iter()
        .map(HostStageSlot::visits)
        .fold(transitions.stage_probe.visits(), u64::saturating_add);
    Ok((transitions.finish(pending_events), dispatches, visits))
}

/// Test hook: a Scalar run with the service decisions made at PFC switch queues and the queued
/// entries the PFC service paths read (`PfcServiceProbe`).
///
/// The run itself is `run_scalar_with_observations`; the probe only counts.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn run_scalar_counting_pfc_service_for_testing(
    image: &SimulationImage,
    observation_mode: ObservationMode,
) -> Result<(RunResult, PfcServiceCounts), ExecutionError> {
    let (transitions, pending_events) =
        run_scalar_events(image, None, observation_mode, |_, _, _| {})?;
    let counts = transitions.pfc_service_probe.counts;
    Ok((transitions.finish(pending_events), counts))
}

/// Proves that the keyed stage path answers every query as the retired scans did, on `image`
/// and after every event of a Scalar run over it.
///
/// Check each host's initial index against `stage_index::legacy_scans` for every flow.
/// After each event, rebuild the index for the target host, the only host the event can change.
/// Its maintained index must match the rebuilt one and agree with the scans for every flow in
/// its tables. Check up to the optional `exclusive_horizon_ns` or the first event the executor
/// rejects. Return the first disagreement or the run's outcome for the caller to compare with
/// `run_scalar_with_observations`.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn assert_scalar_stage_index_equivalent_for_testing(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
) -> Result<Result<RunResult, ExecutionError>, String> {
    use crate::stage_index::check_host_index;

    let image_flows = image.flows.iter().map(|flow| flow.id).collect::<Vec<_>>();
    let initial = match TransitionState::new(image, ObservationMode::Full) {
        Ok(initial) => initial,
        Err(error) => return Ok(Err(error)),
    };
    let (states, indices) = initial.hosts.slices();
    for (slot, (state, index)) in states.iter().zip(indices).enumerate() {
        check_host_index(
            state,
            &image.stage_joins,
            index.index(),
            image_flows.iter().copied(),
        )
        .map_err(|mismatch| format!("host slot {slot} of the image: {mismatch}"))?;
    }
    let mut first_mismatch = None;
    let run = run_scalar_events(
        image,
        exclusive_horizon_ns,
        ObservationMode::Full,
        |transitions, event, _| {
            if first_mismatch.is_some() {
                return;
            }
            let Ok(node) = transitions.node(event.target) else {
                return;
            };
            if node.kind != NodeKind::Host {
                return;
            }
            let slot = node.state_slot as usize;
            let (states, indices) = transitions.hosts.slices();
            if let Err(mismatch) =
                check_host_index(&states[slot], &image.stage_joins, indices[slot].index(), [])
            {
                first_mismatch = Some(format!(
                    "host {:?} after event {:?}: {mismatch}",
                    node.id, event.key
                ));
            }
        },
    );
    if let Some(mismatch) = first_mismatch {
        return Err(mismatch);
    }
    Ok(run.map(|(transitions, pending_events)| transitions.finish(pending_events)))
}

/// One host's semantic state and the executor-local stage index derived from it, held together
/// by a CPU host LP.
struct HostEntry {
    state: HostState,
    /// Keyed views of `state`'s generator and TCP-receiver tables; derived on construction and
    /// never serialized.
    index: HostStageSlot,
}

/// CPU host LP holding Swift generators: keeps the 130-entry config-time scaling tables out of
/// non-Swift `HostEntry` allocations so non-Swift runs pay zero bytes and zero allocations.
struct SwiftHostEntry {
    entry: HostEntry,
    tables: Vec<Option<crate::swift::SwiftScaleTable>>,
    positions: Vec<usize>,
}

/// Every host's semantic state, and the stage index derived from each, held by the Scalar LP as
/// two parallel tables.
struct HostTables {
    /// The image's host states, cloned whole; `finish` hands this table back as the result's.
    states: Vec<HostState>,
    /// Keyed views of each state's generator and TCP-receiver tables, by state slot; derived on
    /// construction and never serialized.
    indices: Vec<HostStageSlot>,
}

/// Scalar LP holding Swift generators: keeps config-time scaling tables out of non-Swift runs.
struct SwiftHostTables {
    tables: HostTables,
    swift_tables: Vec<Vec<Option<crate::swift::SwiftScaleTable>>>,
    swift_positions: Vec<Vec<usize>>,
}

/// The hosts a `TransitionState` owns, with their stage indices, shaped for the executor that owns
/// it.
///
/// A CPU LP owns at most one host: a host LP holds state and index in one allocation, and a switch
/// LP holds nothing. The Scalar LP owns every host in two tables, so its state table is the one it
/// cloned from the image and the result takes it back without a copy. All three present the same
/// parallel slices through [`HostStore::slices`], indexed by state slot. The store is two words,
/// which keeps `TransitionState` at `main`'s size.
enum HostStore {
    /// A switch LP of the CPU executor.
    Empty,
    /// A host LP of the CPU executor without Swift generators.
    Local(Box<HostEntry>),
    /// The Scalar executor's LP without Swift generators.
    Table(Box<HostTables>),
    /// A host LP of the CPU executor with at least one Swift generator.
    LocalSwift(Box<SwiftHostEntry>),
    /// The Scalar executor's LP with at least one Swift generator.
    TableSwift(Box<SwiftHostTables>),
}

impl HostStore {
    /// The Scalar LP's store: the image's host states and an index built from each.
    fn tables(states: Vec<HostState>, joins: &[FlowId]) -> Self {
        let mut indices = Vec::with_capacity(states.len());
        let mut has_swift = false;
        let mut slot = 0;
        while slot < states.len() {
            indices.push(HostStageSlot::build(&states[slot], joins));
            has_swift = has_swift || swift::host_has_swift(&states[slot]);
            slot += 1;
        }
        let tables = HostTables { states, indices };
        if !has_swift {
            return Self::Table(Box::new(tables));
        }
        let mut swift_tables = Vec::with_capacity(tables.states.len());
        let mut swift_positions = Vec::with_capacity(tables.states.len());
        let mut slot = 0;
        while slot < tables.states.len() {
            swift_tables.push(swift::build_host_swift_tables(&tables.states[slot]));
            swift_positions.push(swift::host_swift_positions(&tables.states[slot]));
            slot += 1;
        }
        Self::TableSwift(Box::new(SwiftHostTables {
            tables,
            swift_tables,
            swift_positions,
        }))
    }

    /// A CPU host LP's store: its one host and the index built from it.
    fn local(state: HostState, joins: &[FlowId]) -> Self {
        let index = HostStageSlot::build(&state, joins);
        let has_swift = swift::host_has_swift(&state);
        let entry = HostEntry { state, index };
        if has_swift {
            let tables = swift::build_host_swift_tables(&entry.state);
            let positions = swift::host_swift_positions(&entry.state);
            Self::LocalSwift(Box::new(SwiftHostEntry {
                entry,
                tables,
                positions,
            }))
        } else {
            Self::Local(Box::new(entry))
        }
    }

    /// The host states and their indices, as parallel slices indexed by state slot.
    #[inline(always)]
    fn slices(&self) -> (&[HostState], &[HostStageSlot]) {
        match self {
            Self::Empty => (&[], &[]),
            Self::Local(entry) => (
                std::slice::from_ref(&entry.state),
                std::slice::from_ref(&entry.index),
            ),
            Self::Table(tables) => (&tables.states, &tables.indices),
            Self::LocalSwift(_) | Self::TableSwift(_) => self.swift_slices(),
        }
    }

    #[cold]
    #[inline(never)]
    fn swift_slices(&self) -> (&[HostState], &[HostStageSlot]) {
        match self {
            Self::LocalSwift(swift) => (
                std::slice::from_ref(&swift.entry.state),
                std::slice::from_ref(&swift.entry.index),
            ),
            Self::TableSwift(swift) => (&swift.tables.states, &swift.tables.indices),
            _ => (&[], &[]),
        }
    }

    /// One host's state.
    #[inline(always)]
    fn state(&self, slot: usize) -> Option<&HostState> {
        let state = match self {
            Self::Local(entry) => &entry.state,
            Self::LocalSwift(swift) => &swift.entry.state,
            Self::Table(tables) => return tables.states.get(slot),
            Self::TableSwift(swift) => return swift.tables.states.get(slot),
            Self::Empty => return None,
        };
        if slot == 0 { Some(state) } else { None }
    }

    /// One host's state and index, writable.
    #[inline(always)]
    fn entry_mut(&mut self, slot: usize) -> Option<(&mut HostState, &mut HostStageSlot)> {
        match self {
            Self::Empty => None,
            Self::Local(entry) => {
                if slot == 0 {
                    let HostEntry { state, index } = &mut **entry;
                    Some((state, index))
                } else {
                    None
                }
            }
            Self::Table(tables) => {
                let HostTables { states, indices } = &mut **tables;
                if slot < states.len() && slot < indices.len() {
                    Some((&mut states[slot], &mut indices[slot]))
                } else {
                    None
                }
            }
            Self::LocalSwift(_) | Self::TableSwift(_) => self.swift_entry_mut(slot),
        }
    }

    #[cold]
    #[inline(never)]
    fn swift_entry_mut(&mut self, slot: usize) -> Option<(&mut HostState, &mut HostStageSlot)> {
        match self {
            Self::LocalSwift(swift) => {
                if slot == 0 {
                    let HostEntry { state, index } = &mut swift.entry;
                    Some((state, index))
                } else {
                    None
                }
            }
            Self::TableSwift(swift) => {
                let HostTables { states, indices } = &mut swift.tables;
                if slot < states.len() && slot < indices.len() {
                    Some((&mut states[slot], &mut indices[slot]))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// The config-time Swift scaling table for `(state_slot, generator_position)`.
    fn swift_table(
        &self,
        state_slot: usize,
        generator_position: usize,
    ) -> Option<&crate::swift::SwiftScaleTable> {
        let tables = match self {
            Self::LocalSwift(host) if state_slot == 0 => &host.tables,
            Self::TableSwift(hosts) if state_slot < hosts.swift_tables.len() => {
                &hosts.swift_tables[state_slot]
            }
            _ => return None,
        };
        match tables.get(generator_position) {
            Some(Some(table)) => Some(table),
            _ => None,
        }
    }

    /// Swift generator positions owned by `state_slot`, in canonical generator order.
    fn swift_positions(&self, state_slot: usize) -> &[usize] {
        match self {
            Self::LocalSwift(swift) if state_slot == 0 => &swift.positions,
            Self::TableSwift(swift) if state_slot < swift.swift_positions.len() => {
                &swift.swift_positions[state_slot]
            }
            _ => &[],
        }
    }

    /// A CPU host LP's one host state.
    fn into_local_state(self) -> Option<HostState> {
        match self {
            Self::Local(entry) => Some(entry.state),
            Self::LocalSwift(swift) => Some(swift.entry.state),
            Self::Empty | Self::Table(_) | Self::TableSwift(_) => None,
        }
    }

    /// The host states in slot order; the Scalar LP's table is moved out as it is.
    fn into_states(self) -> Vec<HostState> {
        match self {
            Self::Empty => Vec::new(),
            Self::Local(entry) => vec![entry.state],
            Self::Table(tables) => tables.states,
            Self::LocalSwift(swift) => vec![swift.entry.state],
            Self::TableSwift(swift) => swift.tables.states,
        }
    }
}

#[derive(Clone, Copy)]
struct SprayPacketEntry {
    payload: PayloadId,
    value: u32,
}

impl SprayPacketEntry {
    fn of(choice: crate::SprayPacketChoice) -> Self {
        Self {
            payload: choice.payload,
            value: choice.value,
        }
    }
}

impl Resident for SprayPacketEntry {
    #[inline]
    fn payload(&self) -> PayloadId {
        self.payload
    }
}

enum SprayFlowStore {
    /// Switch LP of CPU executor: owns no mutable flow state.
    Empty,
    /// Scalar LP: dense tables indexed by `FlowId.0`.
    Dense {
        flows: Vec<crate::SprayFlowState>,
        caches: Vec<crate::SprayEpochCache>,
    },
    /// CPU host LP: only flows whose source is this host, sorted by ascending `FlowId`.
    Local {
        ids: Vec<FlowId>,
        flows: Vec<crate::SprayFlowState>,
        caches: Vec<crate::SprayEpochCache>,
    },
}

impl SprayFlowStore {
    /// The flows `source` sends, in the image's order.
    fn sourced(network: &SimulationImage, plan: &crate::SprayImage, source: NodeId) -> Self {
        let mut ids = Vec::new();
        let mut flows = Vec::new();
        let mut i = 0;
        while i < network.flows.len() && i < plan.flows.len() {
            if network.flows[i].source == source {
                ids.push(network.flows[i].id);
                flows.push(plan.flows[i].clone());
            }
            i += 1;
        }
        let caches = vec![crate::SprayEpochCache::default(); flows.len()];
        Self::Local { ids, flows, caches }
    }

    fn flow_mut(
        &mut self,
        flow: FlowId,
    ) -> Option<(&mut crate::SprayFlowState, &mut crate::SprayEpochCache)> {
        match self {
            Self::Empty => None,
            Self::Dense { flows, caches } => {
                let idx = flow.0 as usize;
                if idx < flows.len() && idx < caches.len() {
                    Some((&mut flows[idx], &mut caches[idx]))
                } else {
                    None
                }
            }
            Self::Local { ids, flows, caches } => {
                let idx = sorted_position(ids, flow);
                if idx < ids.len() && ids[idx] == flow {
                    Some((&mut flows[idx], &mut caches[idx]))
                } else {
                    None
                }
            }
        }
    }
}

/// LP-local runtime spraying state, allocated only on spray images behind `Option<Box<_>>`.
struct SprayRuntime {
    flows: SprayFlowStore,
    packets: PacketStore<SprayPacketEntry>,
    /// Full observation only: choices whose packet has left this LP.
    departed: Vec<crate::SprayPacketChoice>,
}

impl SprayRuntime {
    #[cold]
    #[inline(never)]
    fn for_scalar(plan: &crate::SprayImage) -> Self {
        let mut packets = PacketStore::new();
        let mut i = 0;
        while i < plan.packet_choices.len() {
            packets.insert(SprayPacketEntry::of(plan.packet_choices[i]));
            i += 1;
        }
        Self {
            flows: SprayFlowStore::Dense {
                flows: plan.flows.clone(),
                caches: vec![crate::SprayEpochCache::default(); plan.flows.len()],
            },
            packets,
            departed: Vec::new(),
        }
    }

    /// A CPU LP's runtime: the flows its host sources and the choices of its resident packets.
    #[cold]
    #[inline(never)]
    fn for_local(
        network: &SimulationImage,
        plan: &crate::SprayImage,
        node: NodeDescriptor,
        resident: &PacketStore<ResidentPacket>,
    ) -> Self {
        let mut packets = PacketStore::new();
        let mut i = 0;
        while i < plan.packet_choices.len() {
            let choice = plan.packet_choices[i];
            if resident.contains_key(&choice.payload) {
                packets.insert(SprayPacketEntry::of(choice));
            }
            i += 1;
        }
        Self {
            flows: match node.kind {
                NodeKind::Switch => SprayFlowStore::Empty,
                NodeKind::Host => SprayFlowStore::sourced(network, plan, node.id),
            },
            packets,
            departed: Vec::new(),
        }
    }
}

pub(crate) struct TransitionState<'image> {
    hosts: HostStore,
    switch_states: Vec<SwitchState>,
    /// Executor-local redundant state, derived on construction and never serialized.
    switch_queue_bytes: Box<[Vec<u64>]>,
    /// Executor-local class orders of the FIFO PFC queues that have had a class paused, by state
    /// slot and queue slot (`PfcClassOrder`); `None` until the first such queue, so an image whose
    /// queues are never paused carries one empty pointer and nothing else. Never serialized.
    switch_pfc_orders: Option<Box<PfcClassOrders>>,
    /// Executor-local per-packet spraying runtime state (R26); `None` on static images
    /// (zero allocations, never serialized).
    spray: Option<Box<SprayRuntime>>,
    local_node: Option<NodeDescriptor>,
    packets: PacketStore<ResidentPacket>,
    observation_mode: ObservationMode,
    has_selective_roce: bool,
    summary: RunSummary,
    observed_packets: BTreeMap<PayloadId, PacketDescriptor>,
    departures: Vec<(EventKey, PacketDeparture)>,
    arrivals: Vec<(EventKey, PacketArrivalObservation)>,
    tcp_transitions: Vec<TcpTransitionRecord>,
    aqm_transitions: Vec<AqmTransitionRecord>,
    mechanism_transitions: Vec<crate::MechanismTransitionRecord>,
    tcp_sent_segments: crate::tcp_ledger::TcpSegmentLedger,
    /// Retransmission timers superseded by the transition currently in flight.
    ///
    /// The transition owns sender state; the event queue is owned by the driving backend. This
    /// buffer carries the eager-removal obligation across that boundary and is drained by the
    /// queue owner immediately after every dispatch.
    superseded_timers: Vec<SupersededTimer>,
    /// Test-only dispatch and pending-cause counts; empty in production builds.
    stage_probe: StageScanProbe,
    /// Test-only PFC service-decision counts; empty in production builds.
    pfc_service_probe: PfcServiceProbe,
    /// Declared last: in the extracted Lean a field named `image` hides the module of that name
    /// from the fields after it.
    image: &'image SimulationImage,
}

/// Identity of a retransmission-timeout event that stopped being a flow's armed timer.
///
/// The identity is exactly the tuple the lazy pop-skip used to compare, so eager removal and the
/// retired recognition classify the same events. `origin_node` equals `target` for every
/// retransmission timeout, which bounds the ordered-map search to one canonical key range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SupersededTimer {
    pub target: NodeId,
    pub payload: PayloadId,
    pub deadline_ns: u64,
}

impl SupersededTimer {
    /// Returns the inclusive `EventKey` bounds that can hold this timer's event.
    fn key_bounds(self) -> (EventKey, EventKey) {
        let lower = EventKey {
            time_ns: self.deadline_ns,
            phase: event_phase(EventKind::RetransmissionTimeout),
            origin_node: self.target,
            origin_seq: 0,
        };
        let upper = EventKey {
            origin_seq: u64::MAX,
            ..lower
        };
        (lower, upper)
    }

    /// Returns whether `event` is a candidate carrier of this timer identity.
    fn matches(self, candidate: Event) -> bool {
        candidate.kind == EventKind::RetransmissionTimeout
            && candidate.target == self.target
            && candidate.payload == self.payload
    }
}

/// Ordered map access for eager cancellation. The caller supplies both inclusive bounds
/// and the carrier predicate. A match does not modify the map.
pub(crate) trait TimerSearch {
    fn first_matching(
        &self,
        lower: EventKey,
        upper: EventKey,
        predicate: impl Fn(Event) -> bool,
    ) -> Option<EventKey>;
    fn remove_key(&mut self, key: EventKey) -> Option<Event>;
}

impl TimerSearch for BTreeMap<EventKey, Event> {
    #[inline]
    fn first_matching(
        &self,
        lower: EventKey,
        upper: EventKey,
        predicate: impl Fn(Event) -> bool,
    ) -> Option<EventKey> {
        self.range(lower..=upper)
            .find(|(_, event)| predicate(**event))
            .map(|(key, _)| *key)
    }

    #[inline]
    fn remove_key(&mut self, key: EventKey) -> Option<Event> {
        self.remove(&key)
    }
}

/// Removes the event carrying a superseded timer identity from one ordered future-event map: the
/// retransmission-timeout map of a `FutureEvents`, or a Scalar-rounds LP's whole map.
///
/// The canonical owner of a timer identity is the minimum-`EventKey` event carrying it, which is
/// also the event the lazy recognition would have consumed first. Removal is therefore exact even
/// when a legacy image supplied indistinguishable duplicates.
pub(crate) fn remove_superseded_timer(
    events: &mut impl TimerSearch,
    timer: SupersededTimer,
) -> Result<Event, ExecutionError> {
    let (lower, upper) = timer.key_bounds();
    let key = events
        .first_matching(lower, upper, |candidate| timer.matches(candidate))
        .ok_or(ExecutionError::SupersededTimerMissing {
            node: timer.target,
            payload: timer.payload,
            deadline_ns: timer.deadline_ns,
        })?;
    Ok(events
        .remove_key(key)
        .expect("range search established the key"))
}

#[derive(Clone, Copy)]
struct ResidentPacket {
    descriptor: PacketDescriptor,
    source_time_ns: Option<u64>,
    transmitters: u64,
    terminal: bool,
}

impl Resident for ResidentPacket {
    #[inline]
    fn payload(&self) -> PayloadId {
        self.descriptor.id
    }
}

/// A set of payloads.
impl Resident for PayloadId {
    #[inline]
    fn payload(&self) -> PayloadId {
        *self
    }
}

pub(crate) enum LocalNodeState {
    Host(HostState),
    Switch(SwitchState),
}

pub(crate) struct LocalTransitionResult {
    pub node: NodeDescriptor,
    pub state: LocalNodeState,
    pub summary: RunSummary,
    pub resident_packets: Vec<PacketDescriptor>,
    pub tcp_segment_ledger: Vec<PacketDescriptor>,
    pub observed_packets: Vec<PacketDescriptor>,
    pub departures: Vec<(EventKey, PacketDeparture)>,
    pub arrivals: Vec<(EventKey, PacketArrivalObservation)>,
    pub tcp_transitions: Vec<TcpTransitionRecord>,
    pub aqm_transitions: Vec<AqmTransitionRecord>,
    pub mechanism_transitions: Vec<crate::MechanismTransitionRecord>,
    pub spray_flows: Vec<(FlowId, crate::SprayFlowState)>,
    pub spray_packets: Vec<crate::SprayPacketChoice>,
    pub spray_departed: Vec<crate::SprayPacketChoice>,
}

#[derive(Clone, Copy)]
struct ChildEmission {
    target: NodeId,
    kind: EventKind,
    payload: PayloadId,
    time_ns: u64,
}

#[derive(Clone, Copy)]
struct PfcFramePlan {
    channel_index: u32,
    flow: FlowId,
    header: crate::PfcHeader,
}

#[derive(Clone, Copy)]
struct CreditReturnPlan {
    channel_index: u32,
    flow: FlowId,
    header: crate::CreditReturnHeader,
}

/// A packet's step across a port: its PFC class, the link it came by and the LP it goes to.
struct PacketStep {
    class: usize,
    incoming: Option<LinkId>,
    target: Result<NodeId, ExecutionError>,
}

/// The packet a PFC queue serves: its queue position, record, PFC class and incoming link.
#[derive(Clone, Copy)]
struct PfcSelection {
    position: usize,
    packet: PacketDescriptor,
    priority: usize,
    incoming_link: Option<LinkId>,
}

/// The class orders of a `TransitionState`'s FIFO PFC queues, by (state slot, queue slot); boxed
/// behind one pointer so that `TransitionState` does not grow (`transition_state_keeps_main_size`).
#[derive(Default)]
struct PfcClassOrders(BTreeMap<(usize, usize), PfcClassOrder>);

impl PfcClassOrders {
    fn entry_mut(
        orders: &mut Option<Box<Self>>,
        state_slot: usize,
        queue_slot: usize,
    ) -> Option<&mut PfcClassOrder> {
        match orders {
            Some(orders) => orders.0.get_mut(&(state_slot, queue_slot)),
            None => None,
        }
    }
}

/// Test-only count of the service decisions made at PFC switch queues and of the queued entries
/// they read.
///
/// An entry is *read* when the decision looks up its packet record (and from it the flow's PFC
/// class or the packet's incoming link): that per-entry work is what a whole-queue plan repeats on
/// every decision. Without the test hooks the probe is empty and `note` compiles to nothing, so the
/// count can neither cost a production run anything nor influence it.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct PfcServiceProbe {
    #[cfg(feature = "planner-test-hooks")]
    counts: PfcServiceCounts,
}

/// What `PfcServiceProbe` counts (test hooks only).
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PfcServiceCounts {
    /// `TxReady` decisions at PFC switch queues.
    pub decisions: u64,
    /// Queued entries the PFC service paths read.
    pub reads: u64,
    /// First-eligible decisions (FIFO, static priority and WFQ queues) that served a packet behind
    /// the queue head, past a paused class.
    pub past_head: u64,
}

impl PfcServiceProbe {
    /// Records one `TxReady` decision at a PFC queue that read `entries` queued entries and
    /// served the packet at queue position `served` (`None` when nothing was eligible).
    #[inline]
    fn note_decision(&mut self, entries: usize, served: Option<usize>) {
        let _ = served;
        #[cfg(feature = "planner-test-hooks")]
        {
            self.counts.decisions = self.counts.decisions.saturating_add(1);
            if served.is_some_and(|position| position > 0) {
                self.counts.past_head = self.counts.past_head.saturating_add(1);
            }
        }
        self.note_reads(entries);
    }

    /// Records a `TxReady` decision that read `reads` queued entries to find the `first` eligible
    /// packet, and then its record.
    #[inline]
    fn note_first(&mut self, first: Option<(usize, PayloadId)>, reads: usize) {
        match first {
            Some((position, _)) => self.note_decision(reads.saturating_add(1), Some(position)),
            None => self.note_decision(reads, None),
        }
    }

    /// Records `entries` queued entries read outside a `TxReady` decision: the first-eligible
    /// search after a transmission completes and on a PFC control frame.
    #[inline]
    fn note_reads(&mut self, entries: usize) {
        let _ = entries;
        #[cfg(feature = "planner-test-hooks")]
        {
            self.counts.reads = self
                .counts
                .reads
                .saturating_add(u64::try_from(entries).unwrap_or(u64::MAX));
        }
    }
}

pub(crate) const fn scheduler_packet(packet: PacketDescriptor) -> crate::SchedulerPacket {
    crate::SchedulerPacket {
        payload: packet.id,
        flow: packet.flow,
        size_bytes: packet.size_bytes,
    }
}

/// Shared by the initial certificate rows and live SP records.
pub(crate) fn sp_packet(
    node: NodeId,
    priorities: &[u64],
    packet: PacketDescriptor,
) -> Result<(crate::SchedulerPacket, u64, u64), ExecutionError> {
    let class = scheduler_class(packet.flow, priorities.len())
        .ok_or(ExecutionError::InvalidSchedulerState(node))?;
    Ok((scheduler_packet(packet), class as u64, priorities[class]))
}

/// The SP record of one transition of `packet` at an SP queue with class `priorities`.
fn sp_record(
    kind: crate::SpTransitionKind,
    key: EventKey,
    node: NodeId,
    queue_slot: usize,
    priorities: &[u64],
    packet: PacketDescriptor,
    departure_time_ns: Option<u64>,
) -> Result<crate::MechanismTransitionRecord, ExecutionError> {
    let (packet, class_id, priority) = sp_packet(node, priorities, packet)?;
    Ok(crate::MechanismTransitionRecord::Sp(
        crate::SpTransitionRecord {
            key,
            node,
            queue_id: u64::try_from(queue_slot).unwrap_or(u64::MAX),
            kind,
            class_count: u64::try_from(priorities.len()).unwrap_or(u64::MAX),
            packet,
            class_id,
            priority,
            departure_time_ns,
        },
    ))
}

/// Whether a discipline always selects position zero of the eligible packets.
///
/// FIFO, static priority and weighted fair queueing all maintain their service order in the queue
/// itself, which is exactly why `scheduler_select_position` answers position zero for all three;
/// deficit and weighted round robin choose by class and need the eligible-packet list. The match
/// is deliberately exhaustive: a new discipline must be classified here before it can compile,
/// rather than silently being served from the head.
fn scheduler_serves_head<Fair>(scheduler: &SchedulerKind<Fair>) -> bool {
    match scheduler {
        SchedulerKind::Fifo
        | SchedulerKind::StaticPriority { .. }
        | SchedulerKind::WeightedFairQueue(_) => true,
        SchedulerKind::DeficitRoundRobin(_) | SchedulerKind::WeightedRoundRobin(_) => false,
    }
}

struct TcpSendPlan {
    packets: Vec<PacketDescriptor>,
    timer: Option<TcpTimerState>,
}

/// The payloads some event, queue or transmitter places on a wire. Only such placements seed TCP
/// wire state. Scalar also accepts unvalidated inputs here, so walk the tables directly without
/// indexing them by a potentially invalid node slot.
fn tcp_wire_payloads(network: &SimulationImage) -> PacketStore<PayloadId> {
    let mut live = PacketStore::new();
    let mut i = 0;
    while i < network.initial_events.len() {
        let arrival = network.initial_events[i];
        if let EventKind::PacketArrival | EventKind::RemoteArrival = arrival.kind {
            live.insert(arrival.payload);
        }
        i += 1;
    }
    let mut slot = 0;
    while slot < network.host_states.len() {
        let state = &network.host_states[slot];
        place_payloads(&mut live, state.queue.as_slices(), state.in_service);
        slot += 1;
    }
    let mut slot = 0;
    while slot < network.switch_states.len() {
        let queues = &network.switch_states[slot].queues;
        let mut q = 0;
        while q < queues.len() {
            place_payloads(&mut live, queues[q].queue.as_slices(), queues[q].in_service);
            q += 1;
        }
        slot += 1;
    }
    live
}

/// Adds the packets of one egress port: its waiting packets and the one in service.
fn place_payloads(
    live: &mut PacketStore<PayloadId>,
    waiting: (&[PayloadId], &[PayloadId]),
    in_service: Option<PayloadId>,
) {
    let (left, right) = waiting;
    let mut i = 0;
    while i < left.len() {
        live.insert(left[i]);
        i += 1;
    }
    let mut i = 0;
    while i < right.len() {
        live.insert(right[i]);
        i += 1;
    }
    if let Some(payload) = in_service {
        live.insert(payload);
    }
}

fn has_tcp_data(packets: &[PacketDescriptor]) -> bool {
    let mut i = 0;
    while i < packets.len() {
        if matches!(packets[i].kind, PacketKind::TcpData(_)) {
            return true;
        }
        i += 1;
    }
    false
}

/// The packets a run starts with: all of the image's, except the TCP segments no wire carries.
fn import_packets(
    network: &SimulationImage,
    packets: &mut PacketStore<ResidentPacket>,
) -> Result<(), ExecutionError> {
    let live = if has_tcp_data(&network.initial_packets) {
        tcp_wire_payloads(network)
    } else {
        PacketStore::new()
    };
    let mut i = 0;
    while i < network.initial_packets.len() {
        let packet = network.initial_packets[i];
        if !matches!(packet.kind, PacketKind::TcpData(_)) || live.contains_key(&packet.id) {
            load_packet(packets, packet)?;
        }
        i += 1;
    }
    Ok(())
}

/// Makes `descriptor` resident with no transmission in progress. A failed construction is
/// discarded, so one store access is enough: it need not look for a duplicate first.
fn load_packet(
    packets: &mut PacketStore<ResidentPacket>,
    descriptor: PacketDescriptor,
) -> Result<(), ExecutionError> {
    let packet = ResidentPacket {
        descriptor,
        source_time_ns: None,
        transmitters: 0,
        terminal: false,
    };
    if packets.insert(packet).is_some() {
        return Err(ExecutionError::DuplicatePayload(descriptor.id));
    }
    Ok(())
}

fn enter_packets(
    packets: &mut PacketStore<ResidentPacket>,
    mut packet: impl FnMut() -> Option<PacketDescriptor>,
) -> Result<(), ExecutionError> {
    while let Some(descriptor) = packet() {
        load_packet(packets, descriptor)?;
    }
    Ok(())
}

/// Counts the transmission in progress at each host.
fn start_hosts(
    packets: &mut PacketStore<ResidentPacket>,
    node: NodeId,
    hosts: &[HostState],
) -> Result<(), ExecutionError> {
    let mut slot = 0;
    while slot < hosts.len() {
        let in_service = hosts[slot].in_service;
        if let Some(payload) = in_service {
            residency::start(packets, node, payload)?;
        }
        slot += 1;
    }
    Ok(())
}

/// Counts the transmission in progress at each switch queue.
fn start_switches(
    packets: &mut PacketStore<ResidentPacket>,
    node: NodeId,
    switches: &[SwitchState],
) -> Result<(), ExecutionError> {
    let mut slot = 0;
    while slot < switches.len() {
        start_queues(packets, node, &switches[slot].queues)?;
        slot += 1;
    }
    Ok(())
}

fn start_queues(
    packets: &mut PacketStore<ResidentPacket>,
    node: NodeId,
    queues: &[crate::SwitchQueueState],
) -> Result<(), ExecutionError> {
    let mut q = 0;
    while q < queues.len() {
        let in_service = queues[q].in_service;
        if let Some(payload) = in_service {
            residency::start(packets, node, payload)?;
        }
        q += 1;
    }
    Ok(())
}

fn owns_selective_roce(hosts: &[HostState]) -> bool {
    let mut slot = 0;
    while slot < hosts.len() {
        if hosts[slot].has_selective_roce() {
            return true;
        }
        slot += 1;
    }
    false
}

impl<'image> TransitionState<'image> {
    /// The state over `network` before any LP or packet is loaded.
    fn blank(
        network: &'image SimulationImage,
        local_node: Option<NodeDescriptor>,
        observation_mode: ObservationMode,
    ) -> Self {
        Self {
            image: network,
            hosts: HostStore::Empty,
            switch_states: Vec::new(),
            switch_queue_bytes: Vec::new().into_boxed_slice(),
            switch_pfc_orders: None,
            spray: None,
            local_node,
            packets: PacketStore::new(),
            observation_mode,
            has_selective_roce: false,
            summary: RunSummary::default(),
            observed_packets: BTreeMap::new(),
            departures: Vec::new(),
            arrivals: Vec::new(),
            tcp_transitions: Vec::new(),
            aqm_transitions: Vec::new(),
            mechanism_transitions: Vec::new(),
            tcp_sent_segments: BTreeMap::new(),
            superseded_timers: Vec::new(),
            stage_probe: StageScanProbe::default(),
            pfc_service_probe: PfcServiceProbe::default(),
        }
    }

    pub(crate) fn new(
        network: &'image SimulationImage,
        observation_mode: ObservationMode,
    ) -> Result<Self, ExecutionError> {
        let mut state = Self::blank(network, None, observation_mode);
        state.tcp_sent_segments = seeded(crate::tcp_ledger::seed_image(network))?;
        import_packets(network, &mut state.packets)?;
        start_hosts(&mut state.packets, NodeId(0), &network.host_states)?;
        start_switches(&mut state.packets, NodeId(0), &network.switch_states)?;
        state.has_selective_roce = owns_selective_roce(&network.host_states);
        state.hosts = HostStore::tables(network.host_states.clone(), &network.stage_joins);
        state.switch_states = network.switch_states.clone();
        if let Some(plan) = &network.spray {
            state.spray = Some(Box::new(SprayRuntime::for_scalar(plan)));
        }
        state.derive_switch_queues()?;
        Ok(state)
    }

    /// The state of one CPU LP. `packet` yields the packets resident at it, `tcp_segments` are the
    /// segments its host's flows have sent.
    pub(crate) fn new_local(
        network: &'image SimulationImage,
        node: NodeDescriptor,
        packet: impl FnMut() -> Option<PacketDescriptor>,
        tcp_segments: &[PacketDescriptor],
        observation_mode: ObservationMode,
    ) -> Result<Self, ExecutionError> {
        let slot = node.state_slot as usize;
        let absent = ExecutionError::InvalidStateSlot {
            node: node.id,
            kind: node.kind,
            state_slot: node.state_slot,
        };
        let mut state = Self::blank(network, Some(node), observation_mode);
        match node.kind {
            NodeKind::Host => {
                if slot >= network.host_states.len() {
                    return Err(absent);
                }
                let host = &network.host_states[slot];
                state.has_selective_roce = host.has_selective_roce();
                state.hosts = HostStore::local(host.clone(), &network.stage_joins);
            }
            NodeKind::Switch => {
                if slot >= network.switch_states.len() {
                    return Err(absent);
                }
                state.switch_states = vec![network.switch_states[slot].clone()];
            }
        }
        enter_packets(&mut state.packets, packet)?;
        match node.kind {
            NodeKind::Host => {
                let host = &network.host_states[slot..slot + 1];
                state.tcp_sent_segments =
                    seeded(crate::tcp_ledger::seed_packets(host, tcp_segments))?;
                start_hosts(&mut state.packets, node.id, host)?;
            }
            NodeKind::Switch => {
                start_switches(&mut state.packets, node.id, &state.switch_states)?;
            }
        }
        if let Some(plan) = &network.spray {
            let runtime = SprayRuntime::for_local(network, plan, node, &state.packets);
            state.spray = Some(Box::new(runtime));
        }
        state.derive_switch_queues()?;
        Ok(state)
    }

    /// Derives each switch queue's waiting byte count, and the class order of each FIFO PFC queue
    /// the image pauses.
    fn derive_switch_queues(&mut self) -> Result<(), ExecutionError> {
        let owners = match self.local_node {
            Some(node) => vec![Some(node.id); self.switch_states.len()],
            None => switch_owners(&self.image.nodes, self.switch_states.len()),
        };
        let mut paused = Vec::new();
        let bytes = switch_bytes(&self.packets, &owners, &self.switch_states, &mut paused)?;
        self.switch_queue_bytes = bytes.into_boxed_slice();
        if !paused.is_empty() {
            let orders = class_orders(self.image, &self.packets, &self.switch_states, &paused)?;
            self.switch_pfc_orders = Some(Box::new(PfcClassOrders(orders)));
        }
        Ok(())
    }

    /// Drains the eager-removal obligations produced by the last dispatch.
    ///
    /// Queue owners apply these before indexing the transition's children so a re-arm at the same
    /// deadline cannot collide with the identity it replaced.
    pub(crate) fn take_superseded_timers(&mut self, sink: &mut Vec<SupersededTimer>) {
        sink.append(&mut self.superseded_timers);
    }

    pub(crate) fn install_packet(
        &mut self,
        descriptor: PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        if let Some(existing) = self.packets.get(&descriptor.id) {
            return if existing.descriptor == descriptor {
                Ok(())
            } else {
                Err(ExecutionError::DuplicatePayload(descriptor.id))
            };
        }
        self.packets.insert(ResidentPacket {
            descriptor,
            source_time_ns: None,
            transmitters: 0,
            terminal: false,
        });
        Ok(())
    }

    pub(crate) fn packet_descriptor(
        &self,
        payload: PayloadId,
    ) -> Result<PacketDescriptor, ExecutionError> {
        self.packet(payload)
    }

    pub(crate) fn node_descriptor(&self, id: NodeId) -> Result<NodeDescriptor, ExecutionError> {
        self.node(id)
    }

    pub(crate) fn switch_state_ref(
        &self,
        node: NodeDescriptor,
    ) -> Result<&SwitchState, ExecutionError> {
        self.switch_state(node)
    }

    pub(crate) fn host_state_ref(
        &self,
        node: NodeDescriptor,
    ) -> Result<&HostState, ExecutionError> {
        self.host_state(node)
    }

    // Read-only views for the opt-in dispatch observer. No trace fields on TransitionState.
    pub(crate) fn capture_states(&self) -> (&[HostState], &[SwitchState]) {
        (self.hosts.slices().0, &self.switch_states)
    }

    pub(crate) fn capture_ledger(&self) -> &crate::tcp_ledger::TcpSegmentLedger {
        &self.tcp_sent_segments
    }

    pub(crate) fn capture_cancellations(&self) -> &[SupersededTimer] {
        &self.superseded_timers
    }

    pub(crate) fn capture_mechanisms(&self) -> &[crate::MechanismTransitionRecord] {
        &self.mechanism_transitions
    }

    pub(crate) fn observed_packet(&self, payload: PayloadId) -> Option<PacketDescriptor> {
        self.observed_packets.get(&payload).copied()
    }

    pub(crate) fn last_arrival(&self) -> Option<(EventKey, PacketArrivalObservation)> {
        self.arrivals.last().copied()
    }

    pub(crate) fn last_departure(&self) -> Option<(EventKey, PacketDeparture)> {
        self.departures.last().copied()
    }

    #[inline(always)]
    pub(crate) fn has_spray(&self) -> bool {
        self.spray.is_some()
    }

    #[inline(always)]
    pub(crate) fn spray_packet_choice(&self, payload: PayloadId) -> Option<u32> {
        match &self.spray {
            Some(spray) => spray.packets.get(&payload).map(|entry| entry.value),
            None => None,
        }
    }

    pub(crate) fn install_spray_choice(&mut self, payload: PayloadId, value: u32) {
        if let Some(spray) = &mut self.spray {
            spray.packets.insert(SprayPacketEntry { payload, value });
        }
    }

    #[cold]
    #[inline(never)]
    pub(super) fn spray_commit_injection(
        &mut self,
        flow: FlowId,
        payload: PayloadId,
        now: u64,
    ) -> Result<(), ExecutionError> {
        let (Some(image_spray), Some(runtime)) = (&self.image.spray, &mut self.spray) else {
            return Ok(());
        };
        // Avoid double-assigning if a checkpointed preloaded packet already had a choice.
        if runtime.packets.get(&payload).is_some() {
            return Ok(());
        }
        let Some((sf, cache)) = runtime.flows.flow_mut(flow) else {
            return Ok(());
        };
        if !sf.routed {
            return Ok(());
        }
        let fabric = &image_spray.fabric;
        let cfg = image_spray.config;
        let src_sw = fabric.host_switch[sf.src_slot as usize];
        let dst_sw = fabric.host_switch[sf.dst_slot as usize];
        let m = crate::spray::candidate_count(
            fabric.kind,
            fabric.param_a,
            fabric.param_b,
            src_sw,
            dst_sw,
        );
        let (choice, next_j) = match cfg.mode {
            crate::SprayMode::Random => {
                crate::spray::select_random(self.image.seed, sf.flow_key, m, sf.send_ordinal)
            }
            crate::SprayMode::Permute => crate::spray::select_permute(
                self.image.seed,
                sf.flow_key,
                m,
                sf.send_ordinal,
                cache,
            ),
            crate::SprayMode::Ecmp => crate::spray::select_ecmp(
                self.image.seed,
                sf.flow_key,
                cfg.entropy_count,
                sf.send_ordinal,
                cache,
            ),
            crate::SprayMode::Feedback => {
                let Some(fb) = &mut sf.feedback else {
                    return Err(ExecutionError::InvalidSchedulerState(NodeId(0)));
                };
                crate::spray::feedback_select(
                    self.image.seed,
                    sf.flow_key,
                    cfg.entropy_count,
                    cfg.saturated_pct,
                    now,
                    sf.send_ordinal,
                    fb,
                    cache,
                )
            }
        }
        .ok_or(ExecutionError::GeneratorTimeOverflow(flow))?;
        sf.send_ordinal = next_j;
        runtime.packets.insert(SprayPacketEntry {
            payload,
            value: choice,
        });
        Ok(())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn spray_record_marked_feedback(
        &mut self,
        flow: FlowId,
        now: u64,
        ev: u32,
    ) -> Result<(), ExecutionError> {
        let Some(image_spray) = &self.image.spray else {
            return Ok(());
        };
        if image_spray.config.mode != crate::SprayMode::Feedback {
            return Ok(());
        }
        let Some(runtime) = &mut self.spray else {
            return Ok(());
        };
        let Some((sf, _)) = runtime.flows.flow_mut(flow) else {
            return Ok(());
        };
        if !sf.routed {
            return Ok(());
        }
        let Some(fb) = sf.feedback.as_mut() else {
            return Err(ExecutionError::InvalidSchedulerState(NodeId(0)));
        };
        if !crate::spray::feedback_penalize(fb, image_spray.config.hold_ns, now, ev) {
            return Err(ExecutionError::GeneratorTimeOverflow(flow));
        }
        Ok(())
    }

    // Aeneas has no model of `?` on an `Option`.
    #[allow(clippy::question_mark)]
    #[cold]
    #[inline(never)]
    fn spray_decoded_data_path(&self, packet: PacketDescriptor) -> Option<crate::DecodedPath> {
        if !packet.kind.is_data() {
            return None;
        }
        let (Some(plan), Some(runtime)) = (&self.image.spray, &self.spray) else {
            return None;
        };
        let flow = packet.flow.0 as usize;
        if flow >= plan.flows.len() || !plan.flows[flow].routed {
            return None;
        }
        let sf = &plan.flows[flow];
        let choice = match runtime.packets.get(&packet.id) {
            Some(entry) => entry.value,
            // A Full run records a packet after its transmission has finished.
            None => match departed_choice(&runtime.departed, packet.id) {
                Some(choice) => choice,
                None => return None,
            },
        };
        let fabric = &plan.fabric;
        let src_sw = fabric.host_switch[sf.src_slot as usize];
        let dst_sw = fabric.host_switch[sf.dst_slot as usize];
        let Some(rank) = crate::spray::choice_to_rank(
            fabric.kind,
            fabric.param_a,
            fabric.param_b,
            plan.config.mode,
            self.image.seed,
            sf.flow_key,
            src_sw,
            dst_sw,
            choice,
        ) else {
            return None;
        };
        crate::spray::decode_path_links(fabric, sf.src_slot as usize, sf.dst_slot as usize, rank)
    }

    pub(crate) fn packet_egress_link(
        &self,
        packet: PacketDescriptor,
        node: NodeId,
    ) -> Result<Option<LinkId>, ExecutionError> {
        let flow = self.flow(packet.flow)?;
        let sprayed = self.spray_decoded_data_path(packet);
        let (route, terminal) = match &sprayed {
            Some(path) => (&path.links[..path.len as usize], flow.target),
            None if packet.kind.is_data() => (&flow.route[..], flow.target),
            None => (&flow.reverse_route[..], flow.source),
        };
        let position = route_position(&self.image.links, route, node)?;
        if position < route.len() {
            Ok(Some(route[position]))
        } else if terminal == node {
            Ok(None)
        } else {
            Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node,
            })
        }
    }

    pub(crate) fn packet_incoming_link(
        &self,
        packet: PacketDescriptor,
        node: NodeId,
    ) -> Result<Option<LinkId>, ExecutionError> {
        let flow = self.flow(packet.flow)?;
        if self.has_spray() {
            self.packet_ingress::<true>(flow, packet, node, None)
        } else {
            self.packet_ingress::<false>(flow, packet, node, None)
        }
    }

    pub(crate) fn finish(mut self, pending_events: Vec<Event>) -> RunResult {
        debug_assert!(self.local_node.is_none());
        let host_states = self.hosts.into_states();
        let spray = self.spray.map(|spray| {
            let SprayRuntime {
                flows,
                packets,
                departed,
            } = *spray;
            let flows = match flows {
                SprayFlowStore::Dense { flows, .. } => flows,
                _ => Vec::new(),
            };
            let mut live_injected = BTreeSet::new();
            for host in &host_states {
                live_injected.extend(host.queue.iter().copied());
                if let Some(id) = host.in_service {
                    live_injected.insert(id);
                }
            }
            for switch in &self.switch_states {
                for queue in &switch.queues {
                    live_injected.extend(queue.queue.iter().copied());
                    if let Some(id) = queue.in_service {
                        live_injected.insert(id);
                    }
                }
            }
            for event in &pending_events {
                if event.kind == EventKind::RemoteArrival {
                    live_injected.insert(event.payload);
                }
            }
            let mut packet_choices: Vec<_> = packets
                .into_sorted()
                .into_iter()
                .map(|entry| crate::SprayPacketChoice {
                    payload: entry.payload,
                    value: entry.value,
                })
                .collect();
            let moved: BTreeSet<_> = (self.departures.iter().map(|(_, row)| row.payload))
                .chain(self.arrivals.iter().map(|(_, row)| row.payload))
                .filter(|id| {
                    self.observed_packets
                        .get(id)
                        .is_some_and(|p| p.kind.is_data())
                })
                .collect();
            let observed_choices = crate::spray::observed_choices(
                departed.into_iter().chain(packet_choices.iter().copied()),
                |id| moved.contains(&id),
            );
            packet_choices.retain(|choice| live_injected.contains(&choice.payload));
            Box::new(crate::SprayRunState {
                flows,
                packet_choices,
                observed_choices,
            })
        });
        let resident_packets = resumable_packets(
            self.image,
            &host_states,
            &pending_events,
            self.packets,
            &self.tcp_sent_segments,
        );
        let observed_packets = self.observed_packets.into_values().collect();
        self.departures.sort_unstable_by_key(|(key, _)| *key);
        self.arrivals.sort_unstable_by_key(|(key, _)| *key);
        self.tcp_transitions
            .sort_unstable_by_key(|record| record.key);
        self.aqm_transitions
            .sort_unstable_by_key(|record| record.key);
        self.mechanism_transitions
            .sort_unstable_by_key(crate::MechanismTransitionRecord::canonical_order_key);
        RunResult {
            host_states,
            switch_states: self.switch_states,
            summary: self.summary,
            resident_packets,
            observed_packets,
            departures: self
                .departures
                .into_iter()
                .map(|(_, departure)| departure)
                .collect(),
            arrivals: self
                .arrivals
                .into_iter()
                .map(|(_, arrival)| arrival)
                .collect(),
            diagnostics: (self.observation_mode == ObservationMode::Full).then_some(
                DiagnosticPlanes {
                    tcp_transitions: self.tcp_transitions,
                    aqm_transitions: self.aqm_transitions,
                    mechanism_transitions: self.mechanism_transitions,
                },
            ),
            pending_events,
            spray,
        }
    }

    pub(crate) fn finish_local(mut self) -> LocalTransitionResult {
        let node = self
            .local_node
            .expect("finish_local requires node-local transition state");
        let (spray_flows, spray_packets, spray_departed) = match self.spray {
            None => (Vec::new(), Vec::new(), Vec::new()),
            Some(spray) => {
                let SprayRuntime {
                    flows,
                    packets,
                    departed,
                } = *spray;
                let spray_flows = match flows {
                    SprayFlowStore::Local { ids, flows, .. } => {
                        ids.into_iter().zip(flows).collect()
                    }
                    _ => Vec::new(),
                };
                let spray_packets = packets
                    .into_sorted()
                    .into_iter()
                    .map(|entry| crate::SprayPacketChoice {
                        payload: entry.payload,
                        value: entry.value,
                    })
                    .collect();
                (spray_flows, spray_packets, departed)
            }
        };
        self.departures.sort_unstable_by_key(|(key, _)| *key);
        self.arrivals.sort_unstable_by_key(|(key, _)| *key);
        self.tcp_transitions
            .sort_unstable_by_key(|record| record.key);
        self.aqm_transitions
            .sort_unstable_by_key(|record| record.key);
        self.mechanism_transitions
            .sort_unstable_by_key(crate::MechanismTransitionRecord::canonical_order_key);
        let state = match node.kind {
            NodeKind::Host => LocalNodeState::Host(
                self.hosts
                    .into_local_state()
                    .expect("local host transition state owns one host"),
            ),
            NodeKind::Switch => LocalNodeState::Switch(
                self.switch_states
                    .pop()
                    .expect("local switch transition state owns one switch"),
            ),
        };
        LocalTransitionResult {
            node,
            state,
            summary: self.summary,
            resident_packets: self
                .packets
                .into_sorted()
                .into_iter()
                .map(|packet| packet.descriptor)
                .collect(),
            tcp_segment_ledger: self
                .tcp_sent_segments
                .into_values()
                .flat_map(BTreeMap::into_values)
                .collect(),
            observed_packets: self.observed_packets.into_values().collect(),
            departures: self.departures,
            arrivals: self.arrivals,
            tcp_transitions: self.tcp_transitions,
            aqm_transitions: self.aqm_transitions,
            mechanism_transitions: self.mechanism_transitions,
            spray_flows,
            spray_packets,
            spray_departed,
        }
    }

    pub(crate) fn has_hpcc(&self) -> bool {
        image_has_hpcc(self.image)
    }

    #[cfg(test)]
    pub(crate) fn dispatch(
        &mut self,
        event: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if self.has_swift() {
            self.dispatch_inner::<false, false, true>(event, children, None)
        } else if image_has_hpcc(self.image) {
            self.dispatch_inner::<true, false, false>(event, children, None)
        } else if self.has_spray() {
            self.dispatch_inner::<false, true, false>(event, children, None)
        } else {
            self.dispatch_inner::<false, false, false>(event, children, None)
        }
    }

    /// Whether this LP owns any Swift generator or receiver (O(1) enum-tag check).
    #[inline(always)]
    pub(crate) fn has_swift(&self) -> bool {
        matches!(
            self.hosts,
            HostStore::LocalSwift(_) | HostStore::TableSwift(_)
        )
    }

    pub(crate) fn dispatch_inner<const HPCC: bool, const SPRAY: bool, const SWIFT: bool>(
        &mut self,
        event: Event,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        let (node, handler) = dispatch_target(&self.image.nodes, event)?;
        if SWIFT {
            self.dispatch_swift_selected(node, handler, event, children)
        } else {
            self.dispatch_selected::<HPCC, SPRAY>(node, handler, event, children, hpcc_outbound)
        }
    }

    fn dispatch_selected<const HPCC: bool, const SPRAY: bool>(
        &mut self,
        node: NodeDescriptor,
        handler: TransitionHandler,
        parent: Event,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        self.stage_probe.note_dispatch();
        match handler {
            TransitionHandler::HostPacketArrival => {
                self.host_packet_arrival::<SPRAY>(node, parent, children)
            }
            TransitionHandler::HostTxReady => {
                self.host_tx_ready::<HPCC, SPRAY>(node, parent, children, hpcc_outbound)
            }
            TransitionHandler::HostTxComplete => {
                self.host_tx_complete::<HPCC, SPRAY>(node, parent, children)
            }
            #[rustfmt::skip]
            TransitionHandler::HostRemoteArrival =>
                self.host_remote_arrival::<HPCC, SPRAY>(node, parent, children, #[cfg(feature = "viz")] &mut ()),
            TransitionHandler::SwitchTxReady => {
                self.switch_tx_ready_with::<HPCC, SPRAY>(node, parent, children, hpcc_outbound)
            }
            TransitionHandler::SwitchTxComplete => {
                self.switch_tx_complete::<SPRAY>(node, parent, children)
            }
            #[rustfmt::skip]
            TransitionHandler::SwitchRemoteArrival =>
                self.switch_remote_arrival::<HPCC, SPRAY>(node, parent, children, #[cfg(feature = "viz")] &mut ()),
            TransitionHandler::HostRetransmissionTimeout => {
                self.dispatch_host_retransmission_timeout::<HPCC, SPRAY>(node, parent, children)
            }
            TransitionHandler::HostPacingTimer => {
                self.dispatch_host_pacing_timer::<HPCC, SPRAY>(node, parent, children)
            }
        }
    }

    /// Dispatch for an LP with Swift flows: handles Swift transitions out of line and delegates
    /// every shared transition to the static `dispatch_selected::<false, false>`.
    #[inline(never)]
    fn dispatch_swift_selected(
        &mut self,
        node: NodeDescriptor,
        handler: TransitionHandler,
        parent: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if node.kind == NodeKind::Host {
            match parent.kind {
                EventKind::TxReady => {
                    let start = children.len();
                    self.dispatch_selected::<false, false>(node, handler, parent, children, None)?;
                    if let Some(first) = children.get(start) {
                        self.stamp_swift_tx_ready(node.id, first.payload, parent.key.time_ns)?;
                    }
                    return Ok(());
                }
                EventKind::RemoteArrival => {
                    let packet = self.packet(parent.payload)?;
                    match packet.kind {
                        PacketKind::SwiftData(header) => {
                            self.stage_probe.note_dispatch();
                            return self
                                .host_swift_data_arrival(node, parent, packet, header, children);
                        }
                        PacketKind::SwiftAck(header) => {
                            self.stage_probe.note_dispatch();
                            return self.host_swift_feedback_arrival(
                                node,
                                parent,
                                packet,
                                crate::SwiftFeedbackKind::Ack,
                                header,
                                children,
                            );
                        }
                        PacketKind::SwiftNack(header) => {
                            self.stage_probe.note_dispatch();
                            return self.host_swift_feedback_arrival(
                                node,
                                parent,
                                packet,
                                crate::SwiftFeedbackKind::Nack,
                                header,
                                children,
                            );
                        }
                        PacketKind::SwiftResourceNack(header) => {
                            self.stage_probe.note_dispatch();
                            return self.host_swift_feedback_arrival(
                                node,
                                parent,
                                packet,
                                crate::SwiftFeedbackKind::ResourceNack,
                                header,
                                children,
                            );
                        }
                        PacketKind::Pfc(header) => {
                            let was_paused = self.host_pfc_class_paused(node, header.priority)?;
                            self.dispatch_selected::<false, false>(
                                node, handler, parent, children, None,
                            )?;
                            if was_paused && !self.host_pfc_class_paused(node, header.priority)? {
                                self.host_swift_resume_pfc(
                                    node,
                                    parent,
                                    header.priority,
                                    children,
                                )?;
                            }
                            return Ok(());
                        }
                        PacketKind::CreditReturn(_) => {
                            self.dispatch_selected::<false, false>(
                                node, handler, parent, children, None,
                            )?;
                            return self.host_swift_resume_credit(node, parent, children);
                        }
                        _ => {}
                    }
                }
                EventKind::PacingTimer => {
                    let packet = self.packet(parent.payload)?;
                    match packet.kind {
                        PacketKind::SwiftPacingTimer => {
                            self.stage_probe.note_dispatch();
                            return self.host_swift_pacing_timer(node, parent, packet, children);
                        }
                        PacketKind::SwiftDrainTimer => {
                            self.stage_probe.note_dispatch();
                            return self.host_swift_drain_timer(node, parent, packet, children);
                        }
                        _ => {}
                    }
                }
                EventKind::RetransmissionTimeout
                    if self.packets.get(&parent.payload).is_some_and(|resident| {
                        matches!(resident.descriptor.kind, PacketKind::SwiftPacingTimer)
                    }) =>
                {
                    self.stage_probe.note_dispatch();
                    return self.host_swift_timeout(node, parent, children);
                }
                _ => {}
            }
        }
        self.dispatch_selected::<false, false>(node, handler, parent, children, None)
    }

    fn insert_child(
        parent: Event,
        child: Event,
        children: &mut Vec<Event>,
    ) -> Result<(), ExecutionError> {
        if child.key <= parent.key {
            return Err(ExecutionError::NonMonotoneChild {
                parent: parent.key,
                child: child.key,
            });
        }
        children.push(child);
        Ok(())
    }

    fn node(&self, id: NodeId) -> Result<NodeDescriptor, ExecutionError> {
        node_descriptor(&self.image.nodes, id)
    }

    // The library model of `?` drops the borrow that this function returns.
    #[allow(clippy::question_mark)]
    fn host_state_mut(&mut self, node: NodeDescriptor) -> Result<&mut HostState, ExecutionError> {
        let state_slot = match self.local_state_slot(node) {
            Ok(slot) => slot,
            Err(error) => return Err(error),
        };
        match self.hosts.entry_mut(state_slot) {
            Some((state, _)) => Ok(state),
            None => Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            }),
        }
    }

    /// One source of a host and the host state its tick writes. It exposes no table, so a tick can
    /// scan none.
    // The library model of `?` drops the borrow that this function returns.
    #[allow(clippy::question_mark)]
    #[inline(always)]
    fn source_mut(
        &mut self,
        node: NodeDescriptor,
        position: usize,
    ) -> Result<SourceView<'_>, ExecutionError> {
        let state_slot = match self.local_state_slot(node) {
            Ok(slot) => slot,
            Err(error) => return Err(error),
        };
        let packets = &self.packets;
        let Some((state, _)) = self.hosts.entry_mut(state_slot) else {
            return Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            });
        };
        Ok(source_view(state, packets, position))
    }

    /// The first source of `flow` at this host and its position, or `None`.
    // The library model of `?` drops the borrow that this function returns.
    #[allow(clippy::question_mark)]
    #[inline(always)]
    fn flow_source_mut(
        &mut self,
        node: NodeDescriptor,
        flow: FlowId,
    ) -> Result<Option<(usize, SourceView<'_>)>, ExecutionError> {
        let state_slot = match self.local_state_slot(node) {
            Ok(slot) => slot,
            Err(error) => return Err(error),
        };
        let packets = &self.packets;
        let Some((state, slot)) = self.hosts.entry_mut(state_slot) else {
            return Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            });
        };
        match slot.parts_mut().0.first_generator(flow) {
            Some(position) => Ok(Some((position, source_view(state, packets, position)))),
            None => Ok(None),
        }
    }

    /// The position of the first source of `flow` at this host, or `None`.
    #[inline(always)]
    fn source_position(
        &mut self,
        node: NodeDescriptor,
        flow: FlowId,
    ) -> Result<Option<usize>, ExecutionError> {
        let state_slot = self.local_state_slot(node)?;
        let Some((_, slot)) = self.hosts.entry_mut(state_slot) else {
            return Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            });
        };
        Ok(slot.parts_mut().0.first_generator(flow))
    }

    /// A host's transmit port and its count of sourced packets.
    // The library model of `?` drops the borrow that this function returns.
    #[allow(clippy::question_mark)]
    #[inline(always)]
    fn port_mut(
        &mut self,
        node: NodeDescriptor,
    ) -> Result<(HostPort<'_>, &mut u64), ExecutionError> {
        let state_slot = match self.local_state_slot(node) {
            Ok(slot) => slot,
            Err(error) => return Err(error),
        };
        let packets = &self.packets;
        let Some((state, _)) = self.hosts.entry_mut(state_slot) else {
            return Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            });
        };
        let port = HostPort {
            queue: &mut state.queue,
            packets,
            in_service: state.in_service,
            tx_ready_pending: &mut state.tx_ready_pending,
            next_origin_seq: &mut state.next_origin_seq,
        };
        Ok((port, &mut state.sourced_packets))
    }

    /// The source that ticks for `flow` at this host and the position of the flow's first owner,
    /// which every handler uses.
    #[inline(always)]
    fn tick_owner(
        &mut self,
        node: NodeDescriptor,
        flow: FlowId,
    ) -> Result<Option<(TickSource, usize)>, ExecutionError> {
        let state_slot = self.local_state_slot(node)?;
        let Some((state, slot)) = self.hosts.entry_mut(state_slot) else {
            return Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            });
        };
        let owners = slot.parts_mut().0.generators_of(flow);
        if owners.is_empty() {
            return Ok(None);
        }
        let source = tick_source(owners, &state.generators, &state.stages);
        Ok(Some((source, owners[0].1)))
    }

    /// The stage view of a host, and the host's stage index, borrowed disjointly.
    ///
    /// Fails exactly where `host_state_mut` fails: the indices are built one per host state. Always
    /// inlined, so the view is taken apart at each call site into the field accesses it names.
    // The library model of `?` drops the borrow that this function returns.
    #[allow(clippy::question_mark)]
    #[inline(always)]
    fn host_parts_mut(
        &mut self,
        node: NodeDescriptor,
    ) -> Result<(HostView<'_>, &mut HostStageIndex), ExecutionError> {
        let state_slot = match self.local_state_slot(node) {
            Ok(slot) => slot,
            Err(error) => return Err(error),
        };
        let Some((state, slot)) = self.hosts.entry_mut(state_slot) else {
            return Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            });
        };
        let (index, generator_reads, stage_reads, receiver_reads) = slot.parts_mut();
        let HostState {
            egress_link,
            queue,
            in_service,
            tx_ready_pending,
            generators,
            stages,
            tcp_receivers,
            next_payload_seq,
            next_origin_seq,
            sourced_packets,
            received_packets,
            pfc,
            roce_receivers,
            roce_selective,
            swift_receivers,
            ..
        } = state;
        let view = HostView {
            packets: &self.packets,
            generators: ProbedTable::new(generators, generator_reads),
            stages: ProbedTable::new(stages, stage_reads),
            tcp_receivers: ProbedTable::new(tcp_receivers, receiver_reads),
            queue,
            in_service,
            tx_ready_pending,
            next_payload_seq,
            next_origin_seq,
            sourced_packets,
            received_packets,
            egress_link: *egress_link,
            pfc,
            roce_receivers,
            roce_selective,
            swift_receivers,
        };
        Ok((view, index))
    }

    fn host_state(&self, node: NodeDescriptor) -> Result<&HostState, ExecutionError> {
        let state_slot = self.local_state_slot(node)?;
        self.hosts
            .state(state_slot)
            .ok_or(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            })
    }

    fn switch_state(&self, node: NodeDescriptor) -> Result<&SwitchState, ExecutionError> {
        let (_, state) = self.switch_slot_and_state(node)?;
        Ok(state)
    }

    fn switch_slot_and_state(
        &self,
        node: NodeDescriptor,
    ) -> Result<(usize, &SwitchState), ExecutionError> {
        let state_slot = self.local_state_slot(node)?;
        if state_slot < self.switch_states.len() {
            Ok((state_slot, &self.switch_states[state_slot]))
        } else {
            Err(ExecutionError::InvalidStateSlot {
                node: node.id,
                kind: node.kind,
                state_slot: node.state_slot,
            })
        }
    }

    /// The state slot of a switch and the slot of the queue that `payload` takes there. A switch
    /// with one queue has no other, so the packet and its route are not read.
    #[inline(always)]
    fn switch_port(
        &self,
        node: NodeDescriptor,
        payload: PayloadId,
    ) -> Result<(usize, usize), ExecutionError> {
        let (state_slot, state) = self.switch_slot_and_state(node)?;
        if state.queues.len() == 1 {
            Ok((state_slot, 0))
        } else {
            self.routed_port(node, state_slot, payload)
        }
    }

    /// Only an unvalidated image gives a switch several queues, or none. The route of the packet
    /// names the one it takes.
    #[cold]
    #[inline(never)]
    fn routed_port(
        &self,
        node: NodeDescriptor,
        state_slot: usize,
        payload: PayloadId,
    ) -> Result<(usize, usize), ExecutionError> {
        let egress_link = self.packet_egress_link(self.packet(payload)?, node.id)?;
        let queues = &self.switch_states[state_slot].queues;
        let queue_slot = port_slot(queues, egress_link);
        if queue_slot < queues.len() {
            Ok((state_slot, queue_slot))
        } else {
            Err(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link,
            })
        }
    }

    /// The switch, queue slot and egress link of the queue `packet` uses at `node`, when `node`
    /// is a switch; `None` at a host.
    fn scheduler_queue_of(
        &self,
        node: NodeId,
        packet: PacketDescriptor,
    ) -> Result<Option<(NodeDescriptor, usize, LinkId)>, ExecutionError> {
        let node = self.node(node)?;
        if node.kind != NodeKind::Switch {
            return Ok(None);
        }
        let Some(egress_link) = self.packet_egress_link(packet, node.id)? else {
            return Ok(None);
        };
        let queues = &self.switch_state(node)?.queues;
        let queue_slot = egress_slot(queues, egress_link);
        if queue_slot >= queues.len() {
            return Err(ExecutionError::MissingSwitchQueue {
                node: node.id,
                egress_link: Some(egress_link),
            });
        }
        Ok(Some((node, queue_slot, egress_link)))
    }

    /// Snapshot the PFC class and pause state while the event is current.
    fn fifo_record(
        &self,
        kind: crate::FifoTransitionKind,
        key: EventKey,
        node: NodeId,
        queue_slot: usize,
        queue: &crate::SwitchQueueState,
        packet: PacketDescriptor,
    ) -> Result<crate::MechanismTransitionRecord, ExecutionError> {
        let monitor = match queue.pfc_state() {
            Some(pfc) => Some((
                self.flow(packet.flow)?.packet_priority(packet.kind),
                pfc::reception::mask(&pfc.paused_by_controller),
            )),
            None => None,
        };
        Ok(record::fifo(kind, key, node, queue_slot, monitor, packet))
    }

    /// Full observation only: records an admitted packet's enqueue at a
    /// FIFO, WFQ or SP queue, after the enqueue. A WFQ record carries the packet's finish tag and its
    /// virtual start, the tag less its service `size_bytes * 8 / weight`.
    #[cold]
    #[inline(never)]
    fn observe_scheduler_enqueue(
        &mut self,
        node: NodeId,
        key: EventKey,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        let Some((node, queue_slot, _)) = self.scheduler_queue_of(node, packet)? else {
            return Ok(());
        };
        let queue = &self.switch_state(node)?.queues[queue_slot];
        let record = match &queue.scheduler {
            SchedulerKind::Fifo => self.fifo_record(
                crate::FifoTransitionKind::Enqueue,
                key,
                node.id,
                queue_slot,
                queue,
                packet,
            )?,
            SchedulerKind::StaticPriority { priorities } => {
                let kind = crate::SpTransitionKind::Enqueue;
                sp_record(kind, key, node.id, queue_slot, priorities, packet, None)?
            }
            SchedulerKind::WeightedFairQueue(wfq) => {
                let egress_link = queue
                    .egress_link
                    .ok_or(ExecutionError::InvalidSchedulerState(node.id))?;
                let pfc_priority = if queue.pfc_state().is_some() {
                    self.flow(packet.flow)?.packet_priority(packet.kind)
                } else {
                    0
                };
                crate::MechanismTransitionRecord::Wfq(Box::new(wfq::record::<wfq::Exact>(
                    crate::WfqTransitionKind::Enqueue,
                    key,
                    node.id,
                    queue_slot,
                    self.link(egress_link)?.rate_bps,
                    wfq,
                    packet,
                    pfc_priority,
                    Vec::new(),
                    Vec::new(),
                )?))
            }
            _ => return Ok(()),
        };
        self.mechanism_transitions.push(record);
        Ok(())
    }

    /// A packet and the PFC class that a WFQ record lists for it: zero without a PFC monitor.
    fn listed_class(
        &self,
        monitored: bool,
        packet: PacketDescriptor,
    ) -> Result<(PacketDescriptor, u8), ExecutionError> {
        let class = if monitored {
            self.flow(packet.flow)?.packet_priority(packet.kind)
        } else {
            0
        };
        Ok((packet, class))
    }

    /// Full mode records the selected packet and its completion time.
    /// WFQ also lists the remaining queue in order, with tags and PFC classes.
    #[cold]
    #[inline(never)]
    fn observe_service_start(
        &mut self,
        node: NodeDescriptor,
        queue_slot: usize,
        key: EventKey,
        selected: &PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        let queue = &self.switch_state(node)?.queues[queue_slot];
        if !scheduler_serves_head(&queue.scheduler) {
            return Ok(());
        }
        let (Some(served), Some(egress_link)) = (queue.in_service, queue.egress_link) else {
            return Err(ExecutionError::InvalidSchedulerState(node.id));
        };
        debug_assert_eq!(served, selected.id);
        let selected = *selected;
        let link = self.link(egress_link)?;
        let departure_time_ns = link
            .arrival_time_ns(key.time_ns, selected.size_bytes)?
            .checked_sub(link.propagation_ns)
            .ok_or(ExecutionError::Time(TimeError::ArrivalOverflow))?;
        let record = match &queue.scheduler {
            SchedulerKind::Fifo => self.fifo_record(
                crate::FifoTransitionKind::Schedule { departure_time_ns },
                key,
                node.id,
                queue_slot,
                queue,
                selected,
            )?,
            SchedulerKind::StaticPriority { priorities } => {
                let kind = crate::SpTransitionKind::Schedule;
                sp_record(
                    kind,
                    key,
                    node.id,
                    queue_slot,
                    priorities,
                    selected,
                    Some(departure_time_ns),
                )?
            }
            SchedulerKind::WeightedFairQueue(wfq) => {
                let monitored = queue.pfc_state().is_some();
                let queued_packets = wfq::listing::<wfq::Exact>(
                    &wfq.packet_finish_times,
                    node.id,
                    Some(self.listed_class(monitored, selected)?),
                    queue.queue.as_slices(),
                    |id| self.listed_class(monitored, self.packet(id)?),
                )?;
                crate::MechanismTransitionRecord::Wfq(Box::new(wfq::record::<wfq::Exact>(
                    crate::WfqTransitionKind::Select,
                    key,
                    node.id,
                    queue_slot,
                    link.rate_bps,
                    wfq,
                    selected,
                    0,
                    queued_packets,
                    crate::mechanism_trace::paused_priorities(queue),
                )?))
            }
            _ => return Ok(()),
        };
        self.mechanism_transitions.push(record);
        Ok(())
    }

    /// Full observation only: records a service completion at a FIFO, WFQ or SP
    /// queue, after the completion.
    #[cold]
    #[inline(never)]
    fn observe_scheduler_completion(
        &mut self,
        node: NodeId,
        key: EventKey,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        let Some((node, queue_slot, egress_link)) = self.scheduler_queue_of(node, packet)? else {
            return Ok(());
        };
        let queue = &self.switch_state(node)?.queues[queue_slot];
        let record = match &queue.scheduler {
            SchedulerKind::Fifo => self.fifo_record(
                crate::FifoTransitionKind::Depart,
                key,
                node.id,
                queue_slot,
                queue,
                packet,
            )?,
            SchedulerKind::StaticPriority { priorities } => {
                let kind = crate::SpTransitionKind::Depart;
                sp_record(
                    kind,
                    key,
                    node.id,
                    queue_slot,
                    priorities,
                    packet,
                    Some(key.time_ns),
                )?
            }
            SchedulerKind::WeightedFairQueue(wfq) => {
                crate::MechanismTransitionRecord::Wfq(Box::new(wfq::record::<wfq::Exact>(
                    crate::WfqTransitionKind::Complete,
                    key,
                    node.id,
                    queue_slot,
                    self.link(egress_link)?.rate_bps,
                    wfq,
                    packet,
                    0,
                    Vec::new(),
                    Vec::new(),
                )?))
            }
            _ => return Ok(()),
        };
        self.mechanism_transitions.push(record);
        Ok(())
    }
    #[inline(always)]
    fn switch_sp_insertion_position(
        &self,
        node: NodeDescriptor,
        queue: &crate::SwitchQueueState,
        priorities: &[u64],
        incoming_flow: FlowId,
    ) -> Result<usize, ExecutionError> {
        let packets = &self.packets;
        let (left, right) = queue.queue.as_slices();
        // Inline the lookup: the search makes one for each waiter it reads.
        sp::rank(
            node.id,
            priorities,
            incoming_flow,
            left,
            right,
            #[inline(always)]
            |id| packets.get(&id).map(|packet| packet.descriptor.flow),
        )
    }

    fn local_state_slot(&self, node: NodeDescriptor) -> Result<usize, ExecutionError> {
        state_slot(self.local_node, node)
    }

    fn swift_scale_table(
        &self,
        node: NodeDescriptor,
        position: usize,
        sender: &crate::SwiftGenerator,
    ) -> Result<crate::swift::SwiftScaleTable, ExecutionError> {
        let slot = self.local_state_slot(node)?;
        match self.hosts.swift_table(slot, position) {
            Some(table) => Ok(*table),
            None => Ok(crate::swift::build_scale_table(
                sender.min_cwnd_q16,
                sender.max_cwnd_packets * crate::swift::SWIFT_Q16,
                sender.flow_scale_ns,
            )),
        }
    }

    fn swift_generator_positions(
        &self,
        node: NodeDescriptor,
    ) -> Result<Vec<usize>, ExecutionError> {
        let slot = self.local_state_slot(node)?;
        Ok(self.hosts.swift_positions(slot).to_vec())
    }

    /// Checks the byte counter and the class order of a queue against its contents, in debug
    /// builds with the test hooks.
    #[inline(always)]
    fn debug_assert_switch_queue_aux(
        &self,
        node: NodeDescriptor,
        state_slot: usize,
        queue_slot: usize,
    ) {
        let _ = (node, state_slot, queue_slot);
        #[cfg(all(debug_assertions, any(test, feature = "planner-test-hooks")))]
        self.check_switch_queue_aux(node, state_slot, queue_slot);
    }

    #[cfg(all(debug_assertions, any(test, feature = "planner-test-hooks")))]
    fn check_switch_queue_aux(&self, node: NodeDescriptor, state_slot: usize, queue_slot: usize) {
        let queue = &self.switch_states[state_slot].queues[queue_slot];
        let derived = queue.queue.iter().try_fold(0_u64, |total, payload| {
            total.checked_add(self.packets.get(payload)?.descriptor.size_bytes)
        });
        debug_assert_eq!(
            derived,
            Some(self.switch_queue_bytes[state_slot][queue_slot]),
            "switch {:?} queue {queue_slot} byte counter diverged from its contents",
            node.id,
        );
        if let Some(order) = self.pfc_order(state_slot, queue_slot) {
            // The keys, merged, list the queue's classes in queue order, below the next key.
            let mut keyed = order
                .classes
                .iter()
                .enumerate()
                .flat_map(|(class, keys)| keys.iter().map(move |key| (*key, class)))
                .collect::<Vec<_>>();
            keyed.sort_unstable();
            debug_assert!(keyed.windows(2).all(|pair| pair[0].0 < pair[1].0));
            debug_assert!(
                order
                    .classes
                    .iter()
                    .all(|keys| keys.iter().is_sorted_by(|a, b| a < b)),
                "switch {:?} queue {queue_slot} class order is not increasing",
                node.id,
            );
            debug_assert!(keyed.last().is_none_or(|(key, _)| *key < order.next_seq));
            let classes = queue
                .queue
                .iter()
                .map(|payload| {
                    self.packet(*payload)
                        .and_then(|packet| self.packet_pfc_class(packet))
                        .ok()
                })
                .collect::<Option<Vec<_>>>();
            debug_assert_eq!(
                Some(
                    keyed
                        .into_iter()
                        .map(|(_, class)| class)
                        .collect::<Vec<_>>()
                ),
                classes,
                "switch {:?} queue {queue_slot} class order diverged from its contents",
                node.id,
            );
        }
    }

    /// A packet's PFC class: its flow's priority, or the flow's feedback class for a CNP, ACK or
    /// NACK (`FlowDescriptor::packet_priority`).
    #[cfg(debug_assertions)]
    fn packet_pfc_class(&self, packet: PacketDescriptor) -> Result<usize, ExecutionError> {
        Ok(usize::from(
            self.flow(packet.flow)?.packet_priority(packet.kind),
        ))
    }

    /// The class order of a FIFO PFC queue that has had a class paused.
    fn pfc_order(&self, state_slot: usize, queue_slot: usize) -> Option<&PfcClassOrder> {
        match &self.switch_pfc_orders {
            Some(orders) => orders.0.get(&(state_slot, queue_slot)),
            None => None,
        }
    }

    /// Deliver an HPCC INT prefix emitted across an LP boundary.
    /// In Scalar (`hpcc_outbound.is_none()`), installs directly into the target LP's `live_int`.
    /// In CPU (`hpcc_outbound.is_some()`), appends to the caller's round outbox.
    #[cold]
    #[inline(never)]
    pub(super) fn deliver_hpcc_int(
        &mut self,
        target: NodeId,
        packet: PacketDescriptor,
        record: crate::HpccPacketInt,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
    ) -> Result<(), ExecutionError> {
        if let Some(out) = hpcc_outbound {
            out.push(hpcc::OutboundHpccInt {
                target,
                packet,
                record,
            });
            return Ok(());
        }
        let target_node = self.node(target)?;
        self.install_hpcc_int_at(target_node, packet, record)
    }

    /// Install an inbound HPCC INT prefix on the local LP (CPU batch merge).
    #[cold]
    #[inline(never)]
    pub(crate) fn install_hpcc_int(
        &mut self,
        packet: PacketDescriptor,
        record: crate::HpccPacketInt,
    ) -> Result<(), ExecutionError> {
        let local = self
            .local_node
            .ok_or(ExecutionError::UnknownNode(NodeId(0)))?;
        self.install_hpcc_int_at(local, packet, record)
    }

    fn install_hpcc_int_at(
        &mut self,
        target_node: NodeDescriptor,
        packet: PacketDescriptor,
        record: crate::HpccPacketInt,
    ) -> Result<(), ExecutionError> {
        let inconsistent = ExecutionError::InconsistentRocePacket {
            flow: packet.flow,
            payload: packet.id,
        };
        let state_slot = self.local_state_slot(target_node)?;
        match target_node.kind {
            NodeKind::Host => {
                let Some((host, _)) = self.hosts.entry_mut(state_slot) else {
                    return Err(invalid_slot(target_node));
                };
                let Some(state) = host.hpcc_state_mut() else {
                    return Err(inconsistent);
                };
                if !crate::hpcc::live_int_insert(&mut state.live_int, record) {
                    return Err(ExecutionError::DuplicatePayload(packet.id));
                }
                Ok(())
            }
            NodeKind::Switch => {
                let egress_link = self.packet_egress_link(packet, target_node.id)?;
                let queues = &mut self.switch_states[state_slot].queues;
                let queue_slot = match egress_link {
                    Some(link) => egress_slot(queues, link),
                    None => queues.len(),
                };
                if queue_slot >= queues.len() {
                    return Err(ExecutionError::MissingSwitchQueue {
                        node: target_node.id,
                        egress_link,
                    });
                }
                let Some(int) = queues[queue_slot].int_state_mut() else {
                    return Err(inconsistent);
                };
                if !crate::hpcc::live_int_insert(&mut int.live_int, record) {
                    return Err(ExecutionError::DuplicatePayload(packet.id));
                }
                Ok(())
            }
        }
    }

    #[cfg_attr(feature = "viz", inline(always))]
    fn link(&self, id: LinkId) -> Result<&'image crate::LinkDescriptor, ExecutionError> {
        indexed_lookup(&self.image.links, id.0, |link| link.id == id)
            .ok_or(ExecutionError::UnknownLink(id))
    }

    fn packet(&self, id: PayloadId) -> Result<PacketDescriptor, ExecutionError> {
        resident_packet(&self.packets, id)
    }

    fn flow(&self, id: FlowId) -> Result<&'image crate::FlowDescriptor, ExecutionError> {
        image_flow(self.image, id)
    }

    /// The step of `packet` across a port, by the ids of the route's links: the packet's PFC class,
    /// the link before `egress` on the route and the LP behind it.
    #[inline(always)]
    fn packet_step<const SPRAY: bool>(
        &self,
        packet: PacketDescriptor,
        egress: LinkId,
    ) -> Result<PacketStep, ExecutionError> {
        let flow = self.flow(packet.flow)?;
        let sprayed = if SPRAY {
            self.spray_decoded_data_path(packet)
        } else {
            None
        };
        let route = match &sprayed {
            Some(path) => &path.links[..path.len as usize],
            None if packet.kind.is_data() => &flow.route[..],
            None => &flow.reverse_route[..],
        };
        let position = link_position(route, egress);
        Ok(PacketStep {
            class: usize::from(flow.packet_priority(packet.kind)),
            incoming: if position > 0 && position < route.len() {
                Some(route[position - 1])
            } else {
                None
            },
            target: self.lp_behind(flow, packet.kind, route, position, egress),
        })
    }

    /// The LP behind `position` on a route: the source of the next link, or the packet's endpoint.
    #[inline(always)]
    fn lp_behind(
        &self,
        flow: &crate::FlowDescriptor,
        kind: PacketKind,
        route: &[LinkId],
        position: usize,
        egress: LinkId,
    ) -> Result<NodeId, ExecutionError> {
        if position >= route.len() {
            return Err(ExecutionError::FlowRouteMiss {
                flow: flow.id,
                node: self.link(egress)?.source,
            });
        }
        let next = if position + 1 < route.len() {
            Some(route[position + 1])
        } else {
            None
        };
        self.route_target(flow, kind, next)
    }

    /// The link that brings `packet` of `flow` to `node`. `egress` is the link it leaves by: the
    /// link before it on the route is the answer, found by link id alone. Without an egress the
    /// route ends here, and an unchecked route can start here: then the next link's source names
    /// the port that a link reaches.
    #[inline(always)]
    fn packet_ingress<const SPRAY: bool>(
        &self,
        flow: &crate::FlowDescriptor,
        packet: PacketDescriptor,
        node: NodeId,
        egress: Option<LinkId>,
    ) -> Result<Option<LinkId>, ExecutionError> {
        let sprayed = if SPRAY {
            self.spray_decoded_data_path(packet)
        } else {
            None
        };
        let (route, terminal) = match &sprayed {
            Some(path) => (&path.links[..path.len as usize], flow.target),
            None if packet.kind.is_data() => (&flow.route[..], flow.target),
            None => (&flow.reverse_route[..], flow.source),
        };
        let mut position = match egress {
            Some(link) => link_position(route, link),
            None => route.len(),
        };
        if position == 0 || position == route.len() {
            position = 1 + arrival_position(&self.image.links, route, terminal, node)?;
        }
        Ok(if position <= route.len() {
            Some(route[position - 1])
        } else {
            None
        })
    }

    #[inline(always)]
    fn packet_remote_target_for_mode<const SPRAY: bool>(
        &self,
        packet: PacketDescriptor,
        egress: LinkId,
    ) -> Result<NodeId, ExecutionError> {
        if SPRAY {
            if let Some(decoded) = self.spray_decoded_data_path(packet) {
                let flow = self.flow(packet.flow)?;
                let route = &decoded.links[..decoded.len as usize];
                return self.next_lp(flow, packet.kind, route, egress);
            }
        }
        self.packet_remote_target_for(packet, egress)
    }

    #[inline(always)]
    fn packet_remote_target_for(
        &self,
        packet: PacketDescriptor,
        egress: LinkId,
    ) -> Result<NodeId, ExecutionError> {
        let flow = self.flow(packet.flow)?;
        let route = if packet.kind.is_data() {
            &flow.route
        } else {
            &flow.reverse_route
        };
        self.next_lp(flow, packet.kind, route, egress)
    }

    /// The LP behind `egress` on `route`: the source of the next link, or the packet's endpoint.
    #[inline(always)]
    fn next_lp(
        &self,
        flow: &crate::FlowDescriptor,
        kind: PacketKind,
        route: &[LinkId],
        egress: LinkId,
    ) -> Result<NodeId, ExecutionError> {
        self.lp_behind(flow, kind, route, link_position(route, egress), egress)
    }

    #[inline]
    fn route_target(
        &self,
        flow: &crate::FlowDescriptor,
        kind: PacketKind,
        next: Option<LinkId>,
    ) -> Result<NodeId, ExecutionError> {
        if let Some(next) = next {
            return Ok(self.link(next)?.source);
        }
        Ok(if kind.is_data() {
            flow.target
        } else {
            flow.source
        })
    }

    fn insert_packet(
        &mut self,
        packet: PacketDescriptor,
        source_time_ns: Option<u64>,
    ) -> Result<(), ExecutionError> {
        residency::enter(&mut self.packets, packet, source_time_ns)
    }

    /// The resident packet `payload` leaves its source at `time_ns`: records the time and reads the
    /// descriptor in one lookup.
    fn source_packet(
        &mut self,
        payload: PayloadId,
        time_ns: u64,
    ) -> Result<PacketDescriptor, ExecutionError> {
        let Some(packet) = self.packets.get_mut(&payload) else {
            return Err(ExecutionError::UnknownPacket(payload));
        };
        packet.source_time_ns = Some(time_ns);
        Ok(packet.descriptor)
    }

    fn set_source_time(&mut self, payload: PayloadId, time_ns: u64) -> Result<(), ExecutionError> {
        let Some(packet) = self.packets.get_mut(&payload) else {
            return Err(ExecutionError::UnknownPacket(payload));
        };
        packet.source_time_ns = Some(time_ns);
        Ok(())
    }

    fn start_transmission(
        &mut self,
        node: NodeId,
        payload: PayloadId,
    ) -> Result<PacketDescriptor, ExecutionError> {
        residency::start(&mut self.packets, node, payload)
    }

    fn finish_transmission(
        &mut self,
        node: NodeId,
        payload: PayloadId,
    ) -> Result<PacketDescriptor, ExecutionError> {
        residency::finish(&mut self.packets, node, payload, self.local_node.is_some())
    }

    #[inline(always)]
    fn finish_transmission_mode<const SPRAY: bool>(
        &mut self,
        node: NodeId,
        payload: PayloadId,
    ) -> Result<PacketDescriptor, ExecutionError> {
        let packet = self.finish_transmission(node, payload)?;
        if SPRAY && self.packets.get(&payload).is_none() {
            self.drop_spray_choice(payload);
        }
        Ok(packet)
    }

    fn drop_spray_choice(&mut self, payload: PayloadId) {
        let full = self.observation_mode == ObservationMode::Full;
        if let Some(runtime) = &mut self.spray {
            if let Some(SprayPacketEntry { value, .. }) = runtime.packets.remove(&payload) {
                if full {
                    runtime
                        .departed
                        .push(crate::SprayPacketChoice { payload, value });
                }
            }
        }
    }

    #[inline(always)]
    fn mark_terminal_mode<const SPRAY: bool>(
        &mut self,
        payload: PayloadId,
    ) -> Result<(), ExecutionError> {
        self.mark_terminal(payload)?;
        if SPRAY && self.packets.get(&payload).is_none() {
            self.drop_spray_choice(payload);
        }
        Ok(())
    }

    fn mark_terminal(&mut self, payload: PayloadId) -> Result<(), ExecutionError> {
        residency::terminal(&mut self.packets, payload)
    }
}

fn seeded(
    ledger: Result<crate::tcp_ledger::TcpSegmentLedger, crate::tcp_ledger::TcpSegmentConflict>,
) -> Result<crate::tcp_ledger::TcpSegmentLedger, ExecutionError> {
    match ledger {
        Ok(ledger) => Ok(ledger),
        Err(conflict) => Err(tcp_segment_conflict_error(conflict)),
    }
}

pub(crate) fn tcp_segment_conflict_error(
    conflict: crate::tcp_ledger::TcpSegmentConflict,
) -> ExecutionError {
    ExecutionError::InconsistentTcpSegment {
        flow: conflict.flow,
        sequence: conflict.sequence,
        original_size_bytes: conflict.original_size_bytes,
        replacement_size_bytes: conflict.replacement_size_bytes,
    }
}

/// A wakeup retains its own descriptor, but only the live wire copy carries CE.
pub(crate) fn tcp_ready_token(image: &SimulationImage, id: PayloadId) -> Option<PacketDescriptor> {
    let packet = crate::validate::packet(image, id)?;
    matches!(packet.kind, PacketKind::TcpData(_)).then_some(PacketDescriptor {
        ecn_marked: false,
        ..*packet
    })
}

#[derive(Default)]
struct ReadyFlow {
    head: Option<(u64, u64)>,
    last_wire_start: Option<u64>,
    lengths: BTreeMap<u64, ReadyLength>,
}

struct ReadyLength {
    bytes: u64,
    on_wire: bool,
}

/// Resolve all surviving TCP wakeups against the same sender ledger at
/// the cut. Nothing is allocated for runs without a pending TCP wakeup.
#[derive(Default)]
pub(crate) struct TcpReadyTokens {
    tokens: Vec<PacketDescriptor>,
    flows: BTreeMap<FlowId, ReadyFlow>,
}

impl TcpReadyTokens {
    pub(crate) fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    pub(crate) fn push(&mut self, token: PacketDescriptor) {
        let PacketKind::TcpData(header) = token.kind else {
            unreachable!()
        };
        let flow = self.flows.entry(token.flow).or_default();
        flow.lengths.entry(header.sequence).or_insert(ReadyLength {
            bytes: token.size_bytes,
            on_wire: false,
        });
        self.tokens.push(token);
    }

    pub(crate) fn set_heads(&mut self, head: impl Fn(FlowId) -> Option<(u64, u64)>) {
        for (&id, flow) in &mut self.flows {
            flow.head = head(id);
        }
    }

    pub(crate) fn record_segment(&mut self, packet: &PacketDescriptor) {
        let Some(flow) = self.flows.get_mut(&packet.flow) else {
            return;
        };
        let PacketKind::TcpData(header) = packet.kind else {
            unreachable!("only TCP data in the sender ledger")
        };
        if flow.head.is_none_or(|(seq, _)| header.sequence < seq) {
            flow.head = Some((header.sequence, packet.size_bytes));
        }
    }

    /// Each sender owns its ledger and the controls for that flow.
    /// A real wire copy in any slice takes precedence at assembly.
    pub(crate) fn finish<'a>(
        mut self,
        image: &SimulationImage,
        resident: &BTreeMap<PayloadId, PacketDescriptor>,
        host: impl Fn(usize) -> Option<&'a HostState>,
    ) -> impl Iterator<Item = PacketDescriptor> {
        if !self.tokens.is_empty() {
            for packet in resident.values() {
                let PacketKind::TcpData(h) = packet.kind else {
                    continue;
                };
                let Some(flow) = self.flows.get_mut(&packet.flow) else {
                    continue;
                };
                if let Some(length) = flow.lengths.get_mut(&h.sequence) {
                    length.bytes = packet.size_bytes;
                    length.on_wire = true;
                }
                if flow.head.is_some_and(|(ack, _)| h.sequence < ack) {
                    flow.last_wire_start = flow.last_wire_start.max(Some(h.sequence));
                }
            }
        }
        self.flows.retain(|&id, flow| {
            let Some(mss) = crate::validate::tcp_sender_mss(image, id, &host) else {
                return false;
            };
            for (&start, length) in &mut flow.lengths {
                if length.on_wire {
                    continue;
                }
                if let Some((ack, size)) = flow.head {
                    let prefix = ack.saturating_sub(start);
                    if prefix == 0 || length.bytes.checked_sub(prefix) == Some(size) {
                        continue;
                    }
                    // A later wire predecessor within this segment owns
                    // the trim on reload. A subsequent MSS cannot extend
                    // the lifetime of an already retired segment.
                    if prefix < length.bytes.min(mss)
                        && flow.last_wire_start.is_some_and(|seq| seq > start)
                    {
                        continue;
                    }
                }
                // Only the identity is needed for dispatch. Keep the first
                // acknowledged byte, the smallest legal TCP data descriptor.
                // Saving the whole prefix instead would change the length
                // again on the next ACK and make restarting observable.
                length.bytes = 1;
            }
            true
        });
        self.tokens.into_iter().filter_map(move |mut token| {
            let PacketKind::TcpData(h) = token.kind else {
                unreachable!()
            };
            token.size_bytes = self.flows.get(&token.flow)?.lengths[&h.sequence].bytes;
            Some(token)
        })
    }
}

fn resumable_packets(
    image: &SimulationImage,
    host_states: &[HostState],
    pending: &[Event],
    packets: PacketStore<ResidentPacket>,
    tcp_sent_segments: &crate::tcp_ledger::TcpSegmentLedger,
) -> Vec<PacketDescriptor> {
    let mut descriptors = packets
        .into_sorted()
        .into_iter()
        .map(|packet| (packet.descriptor.id, packet.descriptor))
        .collect::<BTreeMap<_, _>>();
    let mut ready = TcpReadyTokens::default();
    for event in pending
        .iter()
        .filter(|event| event.kind == EventKind::TxReady)
    {
        if let Some(token) = tcp_ready_token(image, event.payload) {
            ready.push(token);
        }
    }
    ready.set_heads(|flow| {
        let (&ack, packet) = tcp_sent_segments.get(&flow)?.first_key_value()?;
        Some((ack, packet.size_bytes))
    });
    for token in ready.finish(image, &descriptors, |slot| host_states.get(slot)) {
        descriptors.entry(token.id).or_insert(token);
    }
    for packet in tcp_sent_segments.values().flat_map(BTreeMap::values) {
        descriptors.entry(packet.id).or_insert(*packet);
    }
    descriptors.into_values().collect()
}

/// Predict one tick without accruing its credit. DCQCN validation requires denominator one,
/// so both products fit in u128, including for a short final packet.
fn dcqcn_tick_status(rate: &crate::RateGenerator, size_bytes: u64) -> GeneratorStatus {
    let tick =
        u128::from(rate.rate_numerator_bits_per_second) * u128::from(rate.pacing_interval_ns);
    let cost = u128::from(size_bytes) * 8 * 1_000_000_000;
    if rate
        .credit_quanta
        .checked_add(tick)
        .is_some_and(|credit| credit >= cost)
    {
        GeneratorStatus::Scheduled
    } else {
        GeneratorStatus::Blocked
    }
}

/// Credit quanta per bit of a paced packet: `rate_denominator * 10^9`.
///
/// The rate and DCQCN pacers, and the RoCE queue-pair pacer, share this arithmetic: one tick adds
/// [`pacing_tick_credit`] quanta, and a packet is emitted when the credit covers
/// [`paced_packet_cost`]. Every expression is exact in `u128`; `None` is an overflow.
#[inline(always)]
pub(crate) fn pacing_credit_scale(rate_denominator: u64) -> Option<u128> {
    u128::from(rate_denominator).checked_mul(1_000_000_000)
}

/// Credit quanta one pacing tick adds: `rate_bps * pacing_interval_ns`.
#[inline(always)]
pub(crate) fn pacing_tick_credit(rate_bps: u64, pacing_interval_ns: u64) -> Option<u128> {
    u128::from(rate_bps).checked_mul(u128::from(pacing_interval_ns))
}

/// Credit quanta a packet of `size_bytes` costs at `scale` quanta per bit.
#[inline(always)]
pub(crate) fn paced_packet_cost(size_bytes: u64, scale: u128) -> Option<u128> {
    u128::from(size_bytes)
        .checked_mul(8)
        .and_then(|bits| bits.checked_mul(scale))
}

pub(crate) fn scheduler_class(flow: FlowId, class_count: usize) -> Option<usize> {
    if class_count == 0 {
        return None;
    }
    // The remainder is strictly smaller than the usize divisor.
    Some((flow.0 % class_count as u64) as usize)
}

pub(crate) fn scheduler_select_position<Fair>(
    scheduler: &mut SchedulerKind<Fair>,
    packets: &[PacketDescriptor],
    node: NodeId,
) -> Result<Option<(usize, u128)>, ExecutionError> {
    if packets.is_empty() {
        return Ok(None);
    }
    match scheduler {
        // The three head-serving disciplines. `scheduler_serves_head` classifies exactly this
        // set, and the two must be changed together.
        SchedulerKind::Fifo
        | SchedulerKind::StaticPriority { .. }
        | SchedulerKind::WeightedFairQueue(_) => Ok(Some((0, 0))),
        SchedulerKind::DeficitRoundRobin(state) => round_robin::drr(state, packets, node),
        SchedulerKind::WeightedRoundRobin(state) => round_robin::wrr(state, packets, node),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum QueueAdmissionAction {
    Enqueue,
    Mark,
    Drop,
}

/// The switch LP of each state slot. If nodes share a slot, the last one owns it.
fn switch_owners(nodes: &[NodeDescriptor], slots: usize) -> Vec<Option<NodeId>> {
    let mut owners = vec![None; slots];
    let mut i = 0;
    while i < nodes.len() {
        let slot = nodes[i].state_slot as usize;
        if let NodeKind::Switch = nodes[i].kind {
            if slot < slots {
                owners[slot] = Some(nodes[i].id);
            }
        }
        i += 1;
    }
    owners
}

/// The waiting byte count of each switch queue, by state slot and queue slot. Appends to `paused`
/// the queues that need a class order now.
fn switch_bytes(
    packets: &PacketStore<ResidentPacket>,
    owners: &[Option<NodeId>],
    switches: &[SwitchState],
    paused: &mut Vec<(usize, usize)>,
) -> Result<Vec<Vec<u64>>, ExecutionError> {
    let mut bytes = Vec::with_capacity(switches.len());
    let mut slot = 0;
    while slot < switches.len() {
        let owner = owners[slot];
        let Some(node) = owner else {
            return Err(ExecutionError::UnknownNode(NodeId(slot as u64)));
        };
        let queues = &switches[slot].queues;
        bytes.push(queue_bytes(packets, node, slot, queues, paused)?);
        slot += 1;
    }
    Ok(bytes)
}

/// `switch_bytes` for the queues of the switch at state slot `slot`.
fn queue_bytes(
    packets: &PacketStore<ResidentPacket>,
    node: NodeId,
    slot: usize,
    queues: &[crate::SwitchQueueState],
    paused: &mut Vec<(usize, usize)>,
) -> Result<Vec<u64>, ExecutionError> {
    let mut bytes = Vec::with_capacity(queues.len());
    let mut q = 0;
    while q < queues.len() {
        let (waiting, build) = restore_queue(packets, node, &queues[q])?;
        if build {
            paused.push((slot, q));
        }
        bytes.push(waiting);
        q += 1;
    }
    Ok(bytes)
}

fn restore_queue(
    packets: &PacketStore<ResidentPacket>,
    node: NodeId,
    queue: &crate::SwitchQueueState,
) -> Result<(u64, bool), ExecutionError> {
    let sets = match &queue.pfc {
        Some(crate::SwitchLinkControl::Pfc(pfc)) => Some(&pfc.paused_by_controller),
        _ => None,
    };
    pfc::order::restore(
        node,
        matches!(queue.scheduler, SchedulerKind::Fifo),
        sets,
        queue.queue.as_slices(),
        |id| packets.get(&id).map(|packet| packet.descriptor.size_bytes),
    )
}

/// The class order of each queue in `queues`, a list of (state slot, queue slot).
fn class_orders(
    network: &SimulationImage,
    packets: &PacketStore<ResidentPacket>,
    switches: &[SwitchState],
    queues: &[(usize, usize)],
) -> Result<BTreeMap<(usize, usize), PfcClassOrder>, ExecutionError> {
    let mut orders = BTreeMap::new();
    let mut i = 0;
    while i < queues.len() {
        let (slot, queue) = queues[i];
        let waiting = switches[slot].queues[queue].queue.as_slices();
        orders.insert((slot, queue), class_order(network, packets, waiting)?);
        i += 1;
    }
    Ok(orders)
}

fn class_order(
    network: &SimulationImage,
    packets: &PacketStore<ResidentPacket>,
    waiting: (&[PayloadId], &[PayloadId]),
) -> Result<PfcClassOrder, ExecutionError> {
    let (left, right) = waiting;
    PfcClassOrder::build(Default::default(), left, right, |id| {
        let packet = resident_packet(packets, id)?;
        let flow = image_flow(network, packet.flow)?;
        Ok(usize::from(flow.packet_priority(packet.kind)))
    })
}

/// The ECN ramp's decision for one arrival (`crate::ecn_ramp`); the draw, keyed by the image
/// seed, the switch LP, the queue slot and the arrival's payload, is computed only inside the ramp
/// for ECN-capable data.
fn ecn_ramp_action(
    policy: &crate::EcnRampPolicy,
    queued_bytes: u64,
    packet: PacketDescriptor,
    seed: u64,
    node: NodeId,
    queue_id: u64,
    payload: PayloadId,
) -> QueueAdmissionAction {
    use crate::ecn_ramp::{EcnRampAction, ecn_draw, ecn_queue_key, ecn_ramp_decision};
    match ecn_ramp_decision(
        policy,
        queued_bytes,
        packet.size_bytes,
        packet.kind.is_data(),
        || ecn_draw(ecn_queue_key(seed, node.0, queue_id), payload.0),
    ) {
        EcnRampAction::Enqueue => QueueAdmissionAction::Enqueue,
        EcnRampAction::Mark => QueueAdmissionAction::Mark,
        EcnRampAction::Drop => QueueAdmissionAction::Drop,
    }
}

/// Tail drop at the queue's packet capacity (zero is unbounded); an arrival whose byte total is
/// unrepresentable also drops.
fn taildrop_action(
    capacity_packets: u64,
    queued_packets: u64,
    queued_bytes: u64,
    packet_size_bytes: u64,
    node: NodeId,
) -> Result<QueueAdmissionAction, ExecutionError> {
    let post_packets = queued_packets
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(
        if queued_bytes.checked_add(packet_size_bytes).is_none()
            || capacity_packets != 0 && post_packets > capacity_packets
        {
            QueueAdmissionAction::Drop
        } else {
            QueueAdmissionAction::Enqueue
        },
    )
}

/// RFC 9293 §3.10.7.4: a segment beyond RCV.NXT is held, and RCV.NXT advances over every byte
/// received in sequence. Validation admits only canonical ranges (sorted, nonempty, beyond the
/// frontier and separated by a missing byte), so one ordered pass merges the segment into them.
/// An in-order segment with nothing held allocates nothing.
fn tcp_receive_range(receiver: &mut crate::TcpReceiverState, start: u64, end: u64) {
    let frontier = receiver.next_expected_sequence;
    if end <= start || end <= frontier {
        return;
    }
    let ranges = &receiver.out_of_order;
    let mut kept = Vec::new();
    let mut index = 0;
    // Held ranges before the segment, with a missing byte between, stay.
    while index < ranges.len() && ranges[index].end < start {
        kept.push(ranges[index]);
        index += 1;
    }
    // Held ranges that overlap or touch the segment join it.
    let mut low = start;
    let mut high = end;
    while index < ranges.len() && ranges[index].start <= high {
        low = low.min(ranges[index].start);
        high = high.max(ranges[index].end);
        index += 1;
    }
    let next = if low <= frontier {
        high
    } else {
        kept.push(TcpReceiveRange {
            start: low,
            end: high,
        });
        frontier
    };
    while index < ranges.len() {
        kept.push(ranges[index]);
        index += 1;
    }
    receiver.next_expected_sequence = next;
    receiver.out_of_order = kept;
}

#[inline]
fn dispatch_target(
    nodes: &[NodeDescriptor],
    event: Event,
) -> Result<(NodeDescriptor, TransitionHandler), ExecutionError> {
    let node = node_descriptor(nodes, event.target)?;
    let handler =
        resolve_transition(node.kind, event.kind).ok_or(ExecutionError::UnsupportedTransition {
            node: node.id,
            kind: node.kind,
            event_kind: event.kind,
        })?;
    Ok((node, handler))
}

#[inline]
fn state_slot(
    local_node: Option<NodeDescriptor>,
    node: NodeDescriptor,
) -> Result<usize, ExecutionError> {
    match local_node {
        Some(local) if local == node => Ok(0),
        Some(_) => Err(ExecutionError::UnknownNode(node.id)),
        None => Ok(node.state_slot as usize),
    }
}

fn invalid_slot(node: NodeDescriptor) -> ExecutionError {
    ExecutionError::InvalidStateSlot {
        node: node.id,
        kind: node.kind,
        state_slot: node.state_slot,
    }
}

#[inline]
fn node_descriptor(nodes: &[NodeDescriptor], id: NodeId) -> Result<NodeDescriptor, ExecutionError> {
    match indexed_lookup(nodes, id.0, |node| node.id == id) {
        Some(node) => Ok(*node),
        None => Err(ExecutionError::UnknownNode(id)),
    }
}

fn indexed_lookup<T>(table: &[T], id: u64, matches_id: impl Fn(&T) -> bool) -> Option<&T> {
    if let Ok(index) = usize::try_from(id) {
        if index < table.len() && matches_id(&table[index]) {
            return Some(&table[index]);
        }
    }

    // Validated images always return above. The fallback preserves `run_scalar` behavior and
    // checked `Unknown*` errors for legacy hand-built callers that intentionally skip validation.
    let mut i = 0;
    while i < table.len() && !matches_id(&table[i]) {
        i += 1;
    }
    table.get(i)
}

/// The image's initial events as the run's future-event list. A duplicate key is refused here, at
/// the first event in image order that repeats an earlier key, as the ordered map refused it.
fn initial_event_queue(image: &SimulationImage) -> Result<ScalarFutureEvents, ExecutionError> {
    let mut keys = BTreeSet::new();
    let mut events = ScalarFutureEvents::with_capacity(image.initial_events.len());
    let mut source = image.initial_events.iter().copied();
    load_events(|| source.next(), |key| keys.insert(key), &mut |event| {
        events.insert(event)
    })?;
    Ok(events)
}

#[inline]
fn load_events(
    mut next: impl FnMut() -> Option<Event>,
    mut fresh: impl FnMut(EventKey) -> bool,
    insert: &mut impl FnMut(Event) -> Result<(), ExecutionError>,
) -> Result<(), ExecutionError> {
    while let Some(event) = next() {
        if !fresh(event.key) {
            return Err(ExecutionError::DuplicateEventKey(event.key));
        }
        insert(event)?;
    }
    Ok(())
}

fn allocate_payload_id(source: NodeId, node_count: u64, sequence: u64) -> Option<PayloadId> {
    PayloadId::from_node_sequence(source, node_count, sequence)
}

/// A transition of a DCQCN flow or queue pair at exclusive bound `bound` first
/// applies its controller's due rate-increase and rate-decrease instants. Returns the controller
/// before and what was applied, or `None` when nothing was due (the common case: one comparison)
/// or the flow is complete and its controller frozen.
#[inline(always)]
fn dcqcn_materialize(
    controller: &mut crate::DcqcnController,
    frozen: bool,
    bound: u64,
) -> Option<(crate::DcqcnController, crate::DcqcnAdvance)> {
    if frozen || controller.due_ns() >= bound {
        return None;
    }
    let before = *controller;
    Some((before, controller.materialize(bound)))
}

/// Record one DCQCN controller transition for the certificate trace.
#[allow(clippy::too_many_arguments)]
const fn dcqcn_record(
    key: EventKey,
    node: NodeId,
    flow: FlowId,
    kind: crate::DcqcnTransitionKind,
    bound_ns: u64,
    advance: crate::DcqcnAdvance,
    frozen: bool,
    before: crate::DcqcnController,
    after: crate::DcqcnController,
) -> crate::DcqcnTransitionRecord {
    crate::DcqcnTransitionRecord {
        key,
        node,
        flow,
        kind,
        bound_ns,
        advance,
        frozen,
        before,
        after,
    }
}

/// Settle the queue pair's status and mirror its outstanding bytes in both feedback counters.
fn settle_roce_sender(
    generator: &mut crate::FlowGeneratorState,
    sender: &crate::RoceGenerator,
    parked_status: GeneratorStatus,
) {
    generator.next_emission.status = crate::roce::settled_status(sender, parked_status);
    let outstanding = generator.bytes_emitted - sender.snd_una;
    generator.feedback.outstanding_bytes = outstanding;
    generator.feedback.unacknowledged_bytes = outstanding;
}

#[cfg(feature = "planner-test-hooks")]
std::thread_local! {
    /// Count control-packet insertions into host queues on this thread, the packets inspected and
    /// the deepest queue encountered.
    static CONTROL_INSERTS: std::cell::Cell<ControlInsertScans> =
        const { std::cell::Cell::new(ControlInsertScans { inserts: 0, inspected: 0, deepest_queue: 0 }) };
}

/// Work to enqueue RoCE ACKs, RoCE NACKs and DCQCN CNPs on this thread.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ControlInsertScans {
    /// Control packets placed in a host queue.
    pub inserts: u64,
    /// Queued packets inspected to place them.
    pub inspected: u64,
    /// The longest queue one was placed in.
    pub deepest_queue: u64,
}

#[cfg(feature = "planner-test-hooks")]
fn note_control_insert(inspected: u64, queue_len: usize) {
    CONTROL_INSERTS.with(|cell| {
        let mut scans = cell.get();
        scans.inserts += 1;
        scans.inspected += inspected;
        scans.deepest_queue = scans.deepest_queue.max(queue_len as u64);
        cell.set(scans);
    });
}

/// Return and reset this thread's control-packet insertion counters.
#[cfg(feature = "planner-test-hooks")]
#[doc(hidden)]
pub fn take_control_insert_scans_for_testing() -> ControlInsertScans {
    CONTROL_INSERTS.take()
}

#[cfg(test)]
thread_local! {
    /// Check that the windowless fixture skips both helpers without pauses or timeouts.
    static ROCE_RESTART_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static ROCE_CLOSING_PARK_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Check whether a send that closes a window can park the pacer until feedback. Keep the second
/// `window_bound` check and its 128-bit division out of the windowless pacing path.
#[cold]
#[inline(never)]
fn closing_send_should_park(sender: &crate::RoceGenerator, floor: u64) -> bool {
    #[cfg(test)]
    ROCE_CLOSING_PARK_CALLS.with(|calls| calls.set(calls.get() + 1));
    crate::roce::window_bound(sender)
        && !(sender.variable_window && sender.controller.due_ns() <= floor)
        && !(sender.rto_ns != 0 && sender.rto_deadline_ns == floor)
}

/// Recheck the next controller deadline after feedback arrives at or before the window floor.
/// Return the tick by value so the unparked path can keep `tick_ns` in a register.
#[cold]
#[inline(never)]
fn recheck_window_park_due(
    generator: &mut crate::FlowGeneratorState,
    roce: &mut crate::RoceGenerator,
    now_ns: u64,
    stop_time_ns: u64,
) -> Option<u64> {
    let floor = generator.next_emission.departure_time_ns;
    if roce.variable_window && now_ns <= floor && roce.controller.due_ns() <= floor {
        roce.window_parked = false;
        if floor <= stop_time_ns {
            roce.pacer_armed = true;
            return Some(floor);
        }
        generator.next_emission.status = GeneratorStatus::Stopped;
    }
    None
}

/// Restart on the next grid point after `now_ns` unless a fresh ACK or a NACK at or above
/// `snd_una` arrives during a window park.
///
/// At or before the floor stored in `departure_time_ns`, stay parked if the window still binds and
/// no variable-window rate change is due by the floor. Otherwise re-arm at the floor on the
/// existing grid. Feedback strictly after the floor starts a new grid with a tick at `now_ns`.
///
/// Return the next tick or `None` if no tick is scheduled. A restart past the stop time leaves the
/// generator `Stopped`.
fn restart_roce_pacer(
    generator: &mut crate::FlowGeneratorState,
    sender: &mut crate::RoceGenerator,
    now_ns: u64,
    stop_time_ns: u64,
    feedback: bool,
) -> Result<Option<u64>, ExecutionError> {
    #[cfg(test)]
    ROCE_RESTART_CALLS.with(|calls| calls.set(calls.get() + 1));
    // Every restart attempt ends a window park, except feedback at or before the floor
    // that finds the window still bound with no due variable-window rate change.
    let window_parked = std::mem::replace(&mut sender.window_parked, false);
    if sender.pacer_armed
        || sender.next_psn >= sender.pacer.total_bytes
        || sender.snd_una >= sender.pacer.total_bytes
    {
        return Ok(None);
    }
    if feedback && window_parked {
        let floor = generator.next_emission.departure_time_ns;
        if now_ns <= floor {
            if crate::roce::window_bound(sender)
                && !(sender.variable_window && sender.controller.due_ns() <= floor)
            {
                sender.window_parked = true;
                return Ok(None);
            }
            if floor <= stop_time_ns {
                sender.pacer_armed = true;
                return Ok(Some(floor));
            }
            generator.next_emission.status = GeneratorStatus::Stopped;
            return Ok(None);
        }
    }
    let time_ns = if feedback && window_parked {
        // The tick runs at the feedback's instant, after it (a pacing timer is phase 1), and
        // credits one interval as every tick does. The floor (a window-blocked tick or a closing
        // send's would-be next tick) lay at least one interval after the last crediting tick, and
        // `now_ns > floor`, so crediting ticks stay at least one interval apart.
        sender.pacer.first_pacing_time_ns = now_ns;
        now_ns
    } else {
        crate::roce::restart_time_ns(sender, now_ns)
            .ok_or(ExecutionError::GeneratorTimeOverflow(generator.flow))?
    };
    generator.next_emission.departure_time_ns = time_ns;
    if time_ns <= stop_time_ns {
        sender.pacer_armed = true;
        Ok(Some(time_ns))
    } else {
        generator.next_emission.status = GeneratorStatus::Stopped;
        Ok(None)
    }
}

/// The unloaded round trip of `flow`'s data packet of `data_bytes` and the ACK of `ack_bytes`
/// that answers it: every link of the forward and reverse routes serializes and propagates each
/// once, a lower bound on the time from the data's send to the ACK's arrival. Read from the image
/// in place (no executor borrow, no route copy).
fn unloaded_round_trip_ns(
    network: &SimulationImage,
    flow: FlowId,
    data_bytes: u64,
    ack_bytes: u64,
) -> Result<u64, ExecutionError> {
    let descriptor = indexed_lookup(&network.flows, flow.0, |candidate| candidate.id == flow)
        .ok_or(ExecutionError::UnknownFlow(flow))?;
    let there = route_delay_ns(network, flow, &descriptor.route, data_bytes)?;
    let back = route_delay_ns(network, flow, &descriptor.reverse_route, ack_bytes)?;
    there
        .checked_add(back)
        .ok_or(ExecutionError::GeneratorTimeOverflow(flow))
}

/// The delay of `bytes` over every link of a route in turn, with nothing else on them.
fn route_delay_ns(
    network: &SimulationImage,
    flow: FlowId,
    links: &[LinkId],
    bytes: u64,
) -> Result<u64, ExecutionError> {
    let overflow = ExecutionError::GeneratorTimeOverflow(flow);
    let mut total = 0_u64;
    let mut i = 0;
    while i < links.len() {
        let id = links[i];
        let Some(link) = indexed_lookup(&network.links, id.0, |link| link.id == id) else {
            return Err(ExecutionError::UnknownLink(id));
        };
        let Ok(delay) = link.delay_ns(bytes) else {
            return Err(overflow);
        };
        total = match total.checked_add(delay) {
            Some(total) => total,
            None => return Err(overflow),
        };
        i += 1;
    }
    Ok(total)
}

fn resident_packet(
    packets: &PacketStore<ResidentPacket>,
    id: PayloadId,
) -> Result<PacketDescriptor, ExecutionError> {
    packets
        .get(&id)
        .map(|packet| packet.descriptor)
        .ok_or(ExecutionError::UnknownPacket(id))
}

fn image_flow(
    network: &SimulationImage,
    flow: FlowId,
) -> Result<&crate::FlowDescriptor, ExecutionError> {
    indexed_lookup(&network.flows, flow.0, |descriptor| descriptor.id == flow)
        .ok_or(ExecutionError::UnknownFlow(flow))
}

/// The position of the route's link that leaves `node`, or the route's length. The link's source
/// names the logical port, even when a physical switch has several egress processes.
fn route_position(
    links: &[crate::LinkDescriptor],
    route: &[LinkId],
    node: NodeId,
) -> Result<usize, ExecutionError> {
    let mut unknown = None;
    let mut position = 0;
    while position < route.len() {
        let id = route[position];
        match indexed_lookup(links, id.0, |link| link.id == id) {
            Some(link) if link.source != node => position += 1,
            Some(_) => break,
            None => {
                unknown = Some(id);
                break;
            }
        }
    }
    match unknown {
        Some(id) => Err(ExecutionError::UnknownLink(id)),
        None => Ok(position),
    }
}

/// The position of `link` on the route, or the route's length.
#[inline(always)]
fn link_position(route: &[LinkId], link: LinkId) -> usize {
    let mut position = 0;
    while position < route.len() && route[position] != link {
        position += 1;
    }
    position
}

/// The first position of a sorted list whose flow is at least `flow`, or the list's length.
fn sorted_position(ids: &[FlowId], flow: FlowId) -> usize {
    let mut low = 0;
    let mut high = ids.len();
    while low < high {
        let middle = low + (high - low) / 2;
        if ids[middle].0 < flow.0 {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// The newest path choice recorded for `payload` among the packets that left.
fn departed_choice(choices: &[crate::SprayPacketChoice], payload: PayloadId) -> Option<u32> {
    let mut end = choices.len();
    while end > 0 && choices[end - 1].payload != payload {
        end -= 1;
    }
    if end > 0 {
        Some(choices[end - 1].value)
    } else {
        None
    }
}

/// The position of the route's link that reaches `node`, or the route's length. A link reaches the
/// port that the next link leaves, and the last one reaches the `terminal`.
#[cold]
#[inline(never)]
fn arrival_position(
    links: &[crate::LinkDescriptor],
    route: &[LinkId],
    terminal: NodeId,
    node: NodeId,
) -> Result<usize, ExecutionError> {
    let mut unknown = None;
    let mut position = 0;
    while position < route.len() {
        let reached = if position + 1 < route.len() {
            let id = route[position + 1];
            match indexed_lookup(links, id.0, |link| link.id == id) {
                Some(link) => link.source,
                None => {
                    unknown = Some(id);
                    break;
                }
            }
        } else {
            terminal
        };
        if reached == node {
            break;
        }
        position += 1;
    }
    match unknown {
        Some(id) => Err(ExecutionError::UnknownLink(id)),
        None => Ok(position),
    }
}

/// The generator at `position` and the host fields its tick writes.
#[inline(always)]
fn source_view<'a>(
    state: &'a mut HostState,
    packets: &'a PacketStore<ResidentPacket>,
    position: usize,
) -> SourceView<'a> {
    SourceView {
        generator: &mut state.generators[position],
        next_payload_seq: &mut state.next_payload_seq,
        sourced_packets: &mut state.sourced_packets,
        pfc: &mut state.pfc,
        selective: &mut state.roce_selective,
        port: HostPort {
            queue: &mut state.queue,
            packets,
            in_service: state.in_service,
            tx_ready_pending: &mut state.tx_ready_pending,
            next_origin_seq: &mut state.next_origin_seq,
        },
    }
}

/// The source that ticks among the owners of a flow. Even on unchecked duplicate flows, any compute
/// stage takes precedence, then any DCQCN sender.
#[inline(always)]
fn tick_source(
    owners: &[(FlowId, usize)],
    generators: &[crate::FlowGeneratorState],
    stages: &[Option<crate::CollectiveStage>],
) -> TickSource {
    let mut compute = false;
    let mut dcqcn = false;
    let mut i = 0;
    while i < owners.len() {
        let position = owners[i].1;
        compute = compute || is_compute(stage_at(stages, position));
        dcqcn = dcqcn || is_dcqcn(&generators[position].kind);
        i += 1;
    }
    if compute {
        TickSource::Compute
    } else if dcqcn {
        TickSource::Dcqcn
    } else {
        TickSource::Rate
    }
}

#[inline(always)]
fn is_compute(stage: Option<crate::CollectiveStage>) -> bool {
    match stage {
        Some(stage) => matches!(stage.role, crate::StageRole::Compute(_)),
        None => false,
    }
}

#[inline(always)]
fn is_dcqcn(kind: &FlowGeneratorKind) -> bool {
    matches!(kind, FlowGeneratorKind::Dcqcn(_))
}

/// The slot of the queue that feeds `link`, or the number of queues.
fn egress_slot(queues: &[crate::SwitchQueueState], link: LinkId) -> usize {
    let mut slot = 0;
    while slot < queues.len() && queues[slot].egress_link != Some(link) {
        slot += 1;
    }
    slot
}

/// The slot of the queue that feeds `link`, or the number of queues. Without a link it is the queue
/// that takes the packets that end at the switch.
fn port_slot(queues: &[crate::SwitchQueueState], link: Option<LinkId>) -> usize {
    if let Some(link) = link {
        return egress_slot(queues, link);
    }
    let mut slot = 0;
    while slot < queues.len() && queues[slot].egress_link.is_some() {
        slot += 1;
    }
    slot
}

/// The PFC class of a packet of `flow` (`FlowDescriptor::packet_priority`).
#[inline]
fn flow_class(
    network: &SimulationImage,
    flow: FlowId,
    kind: PacketKind,
) -> Result<usize, ExecutionError> {
    Ok(usize::from(
        image_flow(network, flow)?.packet_priority(kind),
    ))
}

/// The priority class of a resident packet.
fn resident_class(
    network: &SimulationImage,
    packets: &PacketStore<ResidentPacket>,
    id: PayloadId,
) -> Result<usize, ExecutionError> {
    let packet = resident_packet(packets, id)?;
    flow_class(network, packet.flow, packet.kind)
}

/// A flow's data priority, read from the image (no executor borrow).
fn image_flow_priority(network: &SimulationImage, flow: FlowId) -> Result<u8, ExecutionError> {
    Ok(image_flow(network, flow)?.priority)
}

/// A queue-pair sender record of the pinned schema.
#[allow(clippy::too_many_arguments)]
fn roce_sender_record(
    key: EventKey,
    node: NodeId,
    flow: FlowId,
    kind: crate::RoceSenderKind,
    park: Option<crate::roce::TickPark>,
    data_class: u8,
    sender: &crate::RoceGenerator,
    rate_bps: Option<u64>,
    input: Option<crate::RoceAckHeader>,
    emitted: Option<crate::RoceEmission>,
    before: crate::RoceSenderView,
    after: crate::RoceSenderView,
) -> crate::MechanismTransitionRecord {
    crate::MechanismTransitionRecord::Roce(crate::RoceTransitionRecord::Sender(
        crate::RoceSenderRecord {
            key,
            node,
            flow,
            kind,
            class_paused: matches!(park, Some(crate::roce::TickPark::ClassPaused)),
            window_blocked: matches!(park, Some(crate::roce::TickPark::WindowBlocked)),
            data_class,
            mtu_bytes: sender.pacer.mtu_bytes,
            total_bytes: sender.pacer.total_bytes,
            pacing_interval_ns: sender.pacer.pacing_interval_ns,
            rto_ns: sender.rto_ns,
            window_bytes: sender.window_bytes,
            variable_window: sender.variable_window,
            maximum_rate_bps: sender.controller.config.maximum_rate_bps,
            initial_rate_bps: sender.controller.config.initial_rate_bps,
            congestion_control: sender.congestion_control,
            rate_bps,
            input_acknowledgment: input.map(|header| header.acknowledgment),
            input_ce_echo: input.map(|header| header.ce_echo),
            emitted,
            before,
            after,
            controller_due_ns: sender.controller.due_ns(),
        },
    ))
}

/// Record the feedback arrival. Constant generators need no further action. The TCP caller
/// handles cumulative acknowledgment and refills the congestion window after this hook.
fn apply_generator_feedback(
    generator: &mut crate::FlowGeneratorState,
    node: NodeId,
) -> Result<(), ExecutionError> {
    generator.feedback.arrivals = generator
        .feedback
        .arrivals
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(())
}

/// Host state that belongs to one flow, in tables sorted by flow.
trait OfFlow {
    fn flow(&self) -> FlowId;
}

impl OfFlow for crate::RoceReceiverState {
    #[inline(always)]
    fn flow(&self) -> FlowId {
        self.flow
    }
}

impl OfFlow for crate::DcqcnReceiverState {
    #[inline(always)]
    fn flow(&self) -> FlowId {
        self.flow
    }
}

impl OfFlow for crate::RoceSelectiveSenderState {
    #[inline(always)]
    fn flow(&self) -> FlowId {
        self.flow
    }
}

impl OfFlow for crate::RoceSelectiveReceiverState {
    #[inline(always)]
    fn flow(&self) -> FlowId {
        self.flow
    }
}

impl OfFlow for crate::SwiftReceiverState {
    #[inline(always)]
    fn flow(&self) -> FlowId {
        self.flow
    }
}

/// The position of `flow` in a table that is sorted by flow.
#[inline(always)]
fn flow_position<T: OfFlow>(items: &[T], flow: FlowId) -> Option<usize> {
    let mut low = 0;
    let mut high = items.len();
    while low < high {
        let middle = low + (high - low) / 2;
        if items[middle].flow().0 < flow.0 {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    if low < items.len() && items[low].flow() == flow {
        Some(low)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::TransitionState;
    use crate::stage_index::StageScanProbe;

    #[test]
    fn tcp_arrival_checks_all_endpoint_bits_in_both_profiles() {
        use crate::{ExecutionError, FlowId, NodeId};

        let flow = FlowId(17);
        let node = NodeId(9);
        for dctcp in [false, true] {
            assert_eq!(
                super::tcp::arrival_profile(node, node, flow, dctcp),
                Ok(dctcp)
            );
            for bit in 0..64 {
                let other = NodeId(node.0 ^ (1 << bit));
                assert_eq!(
                    super::tcp::arrival_profile(node, other, flow, dctcp),
                    Err(ExecutionError::FlowRouteMiss { flow, node })
                );
            }
        }
    }

    /// The merge before the ordered pass: sort, join touching ranges, absorb at the frontier.
    fn sorting_receive_range(receiver: &mut crate::TcpReceiverState, start: u64, end: u64) {
        use crate::TcpReceiveRange;
        if end <= start || end <= receiver.next_expected_sequence {
            return;
        }
        receiver.out_of_order.push(TcpReceiveRange { start, end });
        receiver
            .out_of_order
            .sort_unstable_by_key(|range| (range.start, range.end));
        let mut merged = Vec::<TcpReceiveRange>::with_capacity(receiver.out_of_order.len());
        for range in receiver.out_of_order.drain(..) {
            if let Some(last) = merged.last_mut() {
                if range.start <= last.end {
                    last.end = last.end.max(range.end);
                    continue;
                }
            }
            merged.push(range);
        }
        let mut next = receiver.next_expected_sequence;
        let mut keep = Vec::with_capacity(merged.len());
        for range in merged {
            if range.start <= next {
                next = next.max(range.end);
            } else {
                keep.push(range);
            }
        }
        receiver.next_expected_sequence = next;
        receiver.out_of_order = keep;
    }

    /// Every canonical receiver over bytes 0..8 (frontier, then the held bytes beyond the first
    /// missing one) and every segment within 0..9 give the same state as the sorting merge.
    #[test]
    fn ordered_receive_merge_matches_the_sorting_merge_on_canonical_states() {
        const BYTES: u64 = 8;
        let mut cases = 0;
        for frontier in 0..BYTES {
            for held in 0_u64..1 << (BYTES - frontier - 1) {
                let mut receiver = crate::TcpReceiverState::new(crate::FlowId(0), 1);
                receiver.next_expected_sequence = frontier;
                for byte in frontier + 1..BYTES {
                    if held >> (byte - frontier - 1) & 1 == 1 {
                        match receiver.out_of_order.last_mut() {
                            Some(last) if last.end == byte => last.end += 1,
                            _ => receiver.out_of_order.push(crate::TcpReceiveRange {
                                start: byte,
                                end: byte + 1,
                            }),
                        }
                    }
                }
                for start in 0..=BYTES {
                    for end in 0..=BYTES + 1 {
                        let mut ordered = receiver.clone();
                        let mut sorting = receiver.clone();
                        super::tcp_receive_range(&mut ordered, start, end);
                        sorting_receive_range(&mut sorting, start, end);
                        assert_eq!(ordered, sorting, "{receiver:?} receives {start}..{end}");
                        cases += 1;
                    }
                }
            }
        }
        assert_eq!(cases, 255 * 90);
    }

    #[test]
    fn scalar_run_and_dispatch_count_use_the_inlined_pop() {
        let source = include_str!("scalar.rs")
            .split("#[cfg(test)]\nmod tests")
            .next()
            .unwrap();
        // Plain, counted and progress-enabled dispatch all use the inlined pop.
        assert_eq!(source.matches("run_scalar_event_loop::<true>(").count(), 3);
        // The unobserved counting loop must have no progress poll per event.
        assert!(source.contains("|_, _, _| count += 1,"));
        assert!(source.contains("if HOT_POP {\n            events.pop_hot()"));
    }

    /// TCP and RoCE both call `record_inbound_progress`. Force it inline so a TCP data arrival at a
    /// host without stages can return immediately without paying for a call.
    #[test]
    fn record_inbound_progress_is_force_inlined() {
        let source = include_str!("scalar.rs");
        assert!(
            source.contains("#[inline(always)]\nfn record_inbound_progress("),
            "`record_inbound_progress` must be #[inline(always)]"
        );
    }

    /// See `switch_pfc_remote_arrival`: the PFC and credit handlers stay out of `dispatch`.
    #[test]
    fn switch_pfc_remote_arrival_stays_out_of_line() {
        let switch = include_str!("scalar/switch.rs");
        assert!(
            switch.contains("    #[inline(never)]\n    fn switch_pfc_remote_arrival("),
            "`switch_pfc_remote_arrival` must be #[inline(never)]"
        );
        assert!(
            include_str!("scalar/pfc/order.rs").contains("#[inline(never)]\nfn paused<"),
            "the paused queue search must stay #[inline(never)]"
        );
        for sig in [
            "    #[inline(never)]\n    fn switch_credit_remote_arrival<const HPCC: bool, const SPRAY: bool>(",
            "    #[inline(never)]\n    fn switch_credit_return_arrival(",
            "    #[inline(never)]\n    fn switch_credit_next_eligible(",
            "    #[inline(never)]\n    fn switch_credit_claim_and_emit(",
            "    #[inline(never)]\n    fn switch_credit_tx_ready<const HPCC: bool, const SPRAY: bool>(",
            "    #[inline(never)]\n    fn emit_credit_return(",
        ] {
            assert!(switch.contains(sig), "`{sig}` must stay #[inline(never)]");
        }
        assert!(
            include_str!("scalar/host.rs")
                .contains("    #[inline(never)]\n    fn host_credit_return_arrival("),
            "`host_credit_return_arrival` must stay #[inline(never)]"
        );
        let source = include_str!("scalar.rs");
        assert!(
            source.contains("    #[inline(always)]\n    fn switch_sp_insertion_position("),
            "`switch_sp_insertion_position` must stay #[inline(always)]"
        );
        assert!(
            source.contains("    #[inline(always)]\n    fn packet_remote_target_for("),
            "`packet_remote_target_for` must stay #[inline(always)]"
        );
        let queue = include_str!("scalar/queue.rs");
        for sig in [
            "#[inline(always)]\npub(in crate::scalar) fn decide(",
            "#[inline(always)]\npub(in crate::scalar) fn arrive<",
            "#[inline(always)]\npub(in crate::scalar) fn head(",
            "        #[inline(always)]\n        move || {",
        ] {
            assert!(queue.contains(sig), "`{sig}` must stay #[inline(always)]");
        }
        let record = include_str!("scalar/record.rs");
        for sig in [
            "#[inline(always)]\npub(in crate::scalar) fn sourced(",
            "#[inline(always)]\npub(in crate::scalar) fn arrival(",
            "#[inline(always)]\npub(in crate::scalar) fn departure(",
            "#[inline(always)]\npub(in crate::scalar) fn decided(",
            "#[inline(always)]\nfn count(",
            "#[cold]\n#[inline(never)]\nfn arrived(",
            "#[cold]\n#[inline(never)]\nfn departed(",
            "#[cold]\n#[inline(never)]\nfn observe(",
        ] {
            assert!(
                record.contains(sig),
                "`{sig}` must keep its inline attribute"
            );
        }
        let residency = include_str!("scalar/residency.rs");
        for sig in [
            "#[inline(always)]\npub(in crate::scalar) fn enter(",
            "#[inline(always)]\npub(in crate::scalar) fn start(",
            "#[inline(always)]\npub(in crate::scalar) fn finish(",
            "#[inline(always)]\npub(in crate::scalar) fn terminal(",
        ] {
            assert!(
                residency.contains(sig),
                "`{sig}` must stay #[inline(always)]"
            );
        }
    }

    /// On windowless RoCE (`window_bytes = 0`), the floor rule must cost
    /// nothing on the hot path — armed feedback skips `restart_roce_pacer`, and the closing-send
    /// park check lives in a `#[cold] #[inline(never)]` helper behind `roce.window_bytes != 0`.
    #[test]
    fn roce_floor_park_stays_off_the_windowless_hot_path() {
        assert!(
            include_str!("scalar/qp.rs").contains(
                "if !roce.pacer_armed {\n            if roce.next_psn < total && roce.snd_una < total {\n                tick_ns = restart_roce_pacer("
            ),
            "host_roce_feedback_arrival must skip restart_roce_pacer when roce.pacer_armed or complete"
        );
        let source = include_str!("scalar.rs");
        assert!(
            source.contains("#[cold]\n#[inline(never)]\nfn closing_send_should_park("),
            "`closing_send_should_park` must be #[cold] #[inline(never)]"
        );
        assert!(
            source.contains("#[cold]\n#[inline(never)]\nfn recheck_window_park_due("),
            "`recheck_window_park_due` must be #[cold] #[inline(never)]"
        );
    }

    /// A `window_bytes = 0` RoCE run (no pause, no timeout) never enters
    /// `restart_roce_pacer` or `closing_send_should_park`, while the same image with a 1-packet
    /// window enters both.
    #[test]
    fn windowless_roce_run_never_enters_restart_or_closing_park() {
        use std::collections::VecDeque;

        let build_image = |window_bytes: u64| {
            let h0 = crate::NodeId(0);
            let h1 = crate::NodeId(1);
            let l01 = crate::LinkId(0);
            let l10 = crate::LinkId(1);
            let flow = crate::FlowId(0);
            let token = crate::PayloadId(0);
            let rate_bps = 1_000_000_000_u64;
            let mtu_bytes = 1_000_u64;
            let total_bytes = 10_000_u64;
            let ack_size_bytes = 64_u64;
            let propagation_ns = 1_000_u64;
            let pacing_interval_ns = 8_000_u64;
            let min_data_delay =
                crate::link_arrival_time_ns(0, mtu_bytes, rate_bps, propagation_ns)
                    .expect("data link delay");
            let min_ack_delay =
                crate::link_arrival_time_ns(0, ack_size_bytes, rate_bps, propagation_ns)
                    .expect("ack link delay");
            let controller = crate::DcqcnController::pristine(crate::DcqcnControllerConfig {
                initial_rate_bps: rate_bps,
                minimum_rate_bps: 10_000_000,
                maximum_rate_bps: rate_bps,
                additive_rate_bps: 5_000_000,
                hyper_rate_bps: 50_000_000,
                g_q63: 1_u64 << 55,
                alpha_interval_ns: 55_000,
                decrease_interval_ns: 50_000,
                increase_interval_ns: 50_000,
                fast_recovery_steps: 5,
                clamp_target_rate: false,
            });
            crate::SimulationImage {
                stop_time_ns: 10_000_000,
                nodes: vec![
                    crate::NodeDescriptor {
                        id: h0,
                        kind: crate::NodeKind::Host,
                        state_slot: 0,
                    },
                    crate::NodeDescriptor {
                        id: h1,
                        kind: crate::NodeKind::Host,
                        state_slot: 1,
                    },
                ],
                host_states: vec![
                    crate::HostState {
                        egress_link: l01,
                        queue: VecDeque::new(),
                        in_service: None,
                        tx_ready_pending: false,
                        generators: vec![crate::FlowGeneratorState {
                            flow,
                            packets_emitted: 0,
                            bytes_emitted: 0,
                            next_emission: crate::ScheduledEmission {
                                departure_time_ns: 0,
                                payload: token,
                                status: crate::GeneratorStatus::Scheduled,
                            },
                            rng_state: 0,
                            feedback: crate::GeneratorFeedbackState {
                                arrivals: 0,
                                outstanding_bytes: 0,
                                unacknowledged_bytes: 0,
                            },
                            kind: crate::FlowGeneratorKind::Roce(crate::RoceGenerator {
                                pacer: crate::RocePacer {
                                    first_pacing_time_ns: 0,
                                    pacing_interval_ns,
                                    mtu_bytes,
                                    total_bytes,
                                    credit_quanta: 0,
                                },
                                controller,
                                pacing_timer_payload: token,
                                next_psn: 0,
                                snd_una: 0,
                                rto_deadline_ns: 0,
                                rto_ns: 0,
                                window_bytes,
                                pacer_armed: true,
                                variable_window: false,
                                window_parked: false,
                                congestion_control: crate::RoceCongestionControl::Dcqcn,
                            }),
                        }],
                        stages: Vec::new(),
                        tcp_receivers: crate::TcpReceivers::new(),
                        dcqcn_receivers: None,
                        roce_receivers: None,
                        roce_selective: None,
                        swift_receivers: None,
                        pfc: None,
                        next_origin_seq: 1,
                        next_payload_seq: 1,
                        sourced_packets: 0,
                        departed_packets: 0,
                        received_packets: 0,
                    },
                    crate::HostState {
                        egress_link: l10,
                        queue: VecDeque::new(),
                        in_service: None,
                        tx_ready_pending: false,
                        generators: Vec::new(),
                        stages: Vec::new(),
                        tcp_receivers: crate::TcpReceivers::new(),
                        dcqcn_receivers: None,
                        roce_receivers: Some(Box::new([crate::RoceReceiverState {
                            flow,
                            total_bytes,
                            expected_psn: 0,
                            ack_every_packets: 1,
                            packets_since_ack: 0,
                            ack_size_bytes,
                            nack_interval_ns: 1,
                            last_nack: None,
                            duplicate_ack: false,
                        }])),
                        roce_selective: None,
                        swift_receivers: None,
                        pfc: None,
                        next_origin_seq: 0,
                        next_payload_seq: 0,
                        sourced_packets: 0,
                        departed_packets: 0,
                        received_packets: 0,
                    },
                ],
                switch_states: Vec::new(),
                flows: vec![crate::FlowDescriptor {
                    id: flow,
                    source: h0,
                    target: h1,
                    priority: 3,
                    feedback_priority: 0,
                    dctcp: false,
                    route: vec![l01],
                    reverse_route: vec![l10],
                }],
                initial_packets: vec![crate::PacketDescriptor {
                    id: token,
                    flow,
                    size_bytes: 0,
                    ecn_marked: false,
                    kind: crate::PacketKind::RocePacingTimer,
                }],
                links: vec![
                    crate::LinkDescriptor {
                        id: l01,
                        source: h0,
                        target: h1,
                        rate_bps,
                        propagation_ns,
                    },
                    crate::LinkDescriptor {
                        id: l10,
                        source: h1,
                        target: h0,
                        rate_bps,
                        propagation_ns,
                    },
                ],
                channels: vec![
                    crate::RemoteChannel {
                        source: h0,
                        target: h1,
                        link: l01,
                        event_kind: crate::EventKind::RemoteArrival,
                        min_delay_ns: min_data_delay,
                    },
                    crate::RemoteChannel {
                        source: h1,
                        target: h0,
                        link: l10,
                        event_kind: crate::EventKind::RemoteArrival,
                        min_delay_ns: min_ack_delay,
                    },
                ],
                initial_events: vec![crate::Event {
                    key: crate::EventKey {
                        time_ns: 0,
                        phase: crate::event_phase(crate::EventKind::PacingTimer),
                        origin_node: h0,
                        origin_seq: 0,
                    },
                    target: h0,
                    kind: crate::EventKind::PacingTimer,
                    payload: token,
                }],
                seed: 42,
                stage_joins: Vec::new(),
                seeded_all_to_alls: Vec::new(),
                stage_streams: Box::default(),
                spray: None,
            }
        };

        // Windowless run: completes all 10 packets without entering restart or closing-send park.
        let windowless = build_image(0);
        super::ROCE_RESTART_CALLS.with(|c| c.set(0));
        super::ROCE_CLOSING_PARK_CALLS.with(|c| c.set(0));
        let run = super::run_scalar(&windowless, None).expect("windowless RoCE image runs");
        let restart_calls = super::ROCE_RESTART_CALLS.with(std::cell::Cell::get);
        let closing_calls = super::ROCE_CLOSING_PARK_CALLS.with(std::cell::Cell::get);
        let (generator, _) = run.host_states[0]
            .generators_with_stages()
            .next()
            .expect("the RoCE generator");
        let crate::FlowGeneratorKind::Roce(roce) = generator.kind else {
            unreachable!()
        };
        assert_eq!(
            (
                run.host_states[0].sourced_packets,
                run.host_states[1].received_packets,
                generator.feedback.arrivals,
                roce.snd_una,
            ),
            (10, 10, 10, 10_000),
            "windowless flow emits 10 data packets and processes 10 ACKs"
        );
        assert_eq!(
            restart_calls, 0,
            "windowless RoCE must never enter restart_roce_pacer"
        );
        assert_eq!(
            closing_calls, 0,
            "windowless RoCE must never enter closing_send_should_park"
        );

        // Windowed contrast: 1-packet window enters both closing-send park and feedback restart.
        let windowed = build_image(1_000);
        super::ROCE_RESTART_CALLS.with(|c| c.set(0));
        super::ROCE_CLOSING_PARK_CALLS.with(|c| c.set(0));
        let run = super::run_scalar(&windowed, None).expect("windowed RoCE image runs");
        let restart_calls = super::ROCE_RESTART_CALLS.with(std::cell::Cell::get);
        let closing_calls = super::ROCE_CLOSING_PARK_CALLS.with(std::cell::Cell::get);
        let (generator, _) = run.host_states[0]
            .generators_with_stages()
            .next()
            .expect("the RoCE generator");
        let crate::FlowGeneratorKind::Roce(roce) = generator.kind else {
            unreachable!()
        };
        assert_eq!(
            (
                run.host_states[0].sourced_packets,
                run.host_states[1].received_packets,
                generator.feedback.arrivals,
                roce.snd_una,
            ),
            (10, 10, 10, 10_000),
            "windowed flow emits 10 data packets and processes 10 ACKs"
        );
        assert!(
            restart_calls > 0,
            "windowed contrast must enter restart_roce_pacer"
        );
        assert!(
            closing_calls > 0,
            "windowed contrast must enter closing_send_should_park"
        );
    }

    /// The CPU stores a `TransitionState` inline per LP. On 64-bit targets, a separate stage-index
    /// vector here would add 24 bytes per LP before alignment, even on a host without stages. Keep
    /// the production state within 512 bytes and account for test probes separately.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn transition_state_keeps_main_size() {
        const MAIN_TRANSITION_STATE_BYTES: usize = 512;
        // The probes are zero-sized in production. Include their trailing padding
        // when instrumentation is enabled, leaving the production budget unchanged.
        let probes =
            std::mem::size_of::<StageScanProbe>() + std::mem::size_of::<super::PfcServiceProbe>();
        let bound = MAIN_TRANSITION_STATE_BYTES
            + probes.next_multiple_of(std::mem::align_of::<TransitionState<'static>>());
        let size = std::mem::size_of::<TransitionState<'static>>();
        assert!(
            size <= bound,
            "TransitionState grew to {size} B, above {bound} B: keep per-host executor state in \
             the host's own entry"
        );
    }
}

#[cfg(feature = "viz")]
impl TransitionState<'_> {
    // Every source insertion, including feedback, calls record::sourced.
    pub(crate) fn viz_sourced(&self) -> u128 {
        self.summary.sourced_bytes
    }
    pub(crate) fn viz_departed(&self) -> u128 {
        self.summary.departed_bytes
    }
    pub(crate) fn viz_wait(&self) -> u64 {
        self.switch_queue_bytes[0][0]
    }

    // Only remote arrivals can change pause state or mark admission. Share the
    // ordinary dispatch for every other kind to preserve handler inlining.
    #[inline(always)]
    pub(crate) fn dispatch_observed<const HPCC: bool, const SPRAY: bool, const SWIFT: bool>(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        hpcc_outbound: Option<&mut Vec<hpcc::OutboundHpccInt>>,
        tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        if event.kind == EventKind::RemoteArrival {
            self.stage_probe.note_dispatch();
            match node.kind {
                NodeKind::Host if SWIFT => {
                    self.host_swift_remote_arrival_observed(node, event, children, tap)
                }
                NodeKind::Host => {
                    self.host_remote_arrival::<HPCC, SPRAY>(node, event, children, tap)
                }
                NodeKind::Switch => {
                    self.switch_remote_arrival::<HPCC, SPRAY>(node, event, children, tap)
                }
            }
        } else {
            self.dispatch_inner::<HPCC, SPRAY, SWIFT>(event, children, hpcc_outbound)
        }
    }

    #[inline(never)]
    fn host_swift_remote_arrival_observed(
        &mut self,
        node: NodeDescriptor,
        event: Event,
        children: &mut Vec<Event>,
        tap: &mut impl crate::viz::Drain,
    ) -> Result<(), ExecutionError> {
        let packet = self.packet(event.payload)?;
        match packet.kind {
            PacketKind::SwiftData(header) => {
                self.host_swift_data_arrival(node, event, packet, header, children)
            }
            PacketKind::SwiftAck(header) => self.host_swift_feedback_arrival(
                node,
                event,
                packet,
                crate::SwiftFeedbackKind::Ack,
                header,
                children,
            ),
            PacketKind::SwiftNack(header) => self.host_swift_feedback_arrival(
                node,
                event,
                packet,
                crate::SwiftFeedbackKind::Nack,
                header,
                children,
            ),
            PacketKind::SwiftResourceNack(header) => self.host_swift_feedback_arrival(
                node,
                event,
                packet,
                crate::SwiftFeedbackKind::ResourceNack,
                header,
                children,
            ),
            PacketKind::Pfc(header) => {
                let was_paused = self.host_pfc_class_paused(node, header.priority)?;
                self.host_remote_arrival::<false, false>(node, event, children, tap)?;
                if was_paused && !self.host_pfc_class_paused(node, header.priority)? {
                    self.host_swift_resume_pfc(node, event, header.priority, children)?;
                }
                Ok(())
            }
            PacketKind::CreditReturn(_) => {
                self.host_remote_arrival::<false, false>(node, event, children, tap)?;
                self.host_swift_resume_credit(node, event, children)
            }
            _ => self.host_remote_arrival::<false, false>(node, event, children, tap),
        }
    }
}
