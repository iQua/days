//! Opt-in Scalar certificate capture for LeanGuard.
//!
//! Capture runs through [`crate::scalar::run_scalar_events`] without adding any fields,
//! branches, or allocations to normal Scalar, CPU, Metal, or CUDA execution. The original
//! TailDrop and ECMP formats require from-zero images. Use [`run_scalar_with_witnesses`]
//! to include the boundary state of a checkpoint.

mod boundaries;
mod transport;
mod witnesses;

pub use transport::TransportWitnesses;
pub use witnesses::{ProducerWitnesses, run_scalar_with_witnesses};

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt::{self, Write};

use crate::scalar::run_scalar_events;
use crate::{
    ArrivalDisposition, DcqcnController, DropMarkPolicy, DrrSchedulerState, Event, EventKey,
    EventKind, ExecutionError, FlowGeneratorKind, FlowId, GeneratorFeedbackState, GeneratorStatus,
    GeneratorTermination, LinkId, NodeId, NodeKind, ObservationMode, PacketDescriptor, PacketKind,
    PayloadId, RunResult, SchedulerKind, SimulationImage, StageRole, ValidationError,
    WfqSchedulerState, WrrSchedulerState,
};

/// Which opt-in certificate planes to record during a Scalar capture run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CaptureRequest {
    pub taildrop: bool,
    pub ecmp: bool,
}

impl CaptureRequest {
    pub const fn taildrop_only() -> Self {
        Self {
            taildrop: true,
            ecmp: false,
        }
    }

    pub const fn ecmp_only() -> Self {
        Self {
            taildrop: false,
            ecmp: true,
        }
    }

    pub const fn both() -> Self {
        Self {
            taildrop: true,
            ecmp: true,
        }
    }
}

/// Failure while capturing or formatting a TailDrop or ECMP certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CertificateCaptureError {
    /// The supplied image has an invalid node layout.
    Validation(ValidationError),
    /// Underlying Scalar execution failed.
    Execution(ExecutionError),
    /// Resumed or checkpoint images are outside the from-zero capture contract.
    ResumedImageUnsupported { reason: &'static str },
    /// The TailDrop and ECMP formats require one waiting queue and a fixed frame size per hop.
    TrimmingUnsupported,
    /// Fixed routes in the ECMP manifest cannot describe per-packet labels.
    PlbManifestUnsupported,
    /// NSCC has no traffic key in the ECMP manifest grammar.
    NsccManifestUnsupported,
    /// The capture did not request the plane required for formatting.
    PlaneNotCaptured { plane: &'static str },
    /// An internal reconciliation check failed between Scalar events and `RunResult`.
    CaptureInvariant { detail: String },
}

impl fmt::Display for CertificateCaptureError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Validation(error) => write!(formatter, "invalid scalar capture image: {error}"),
            Self::Execution(error) => write!(formatter, "scalar capture execution error: {error}"),
            Self::ResumedImageUnsupported { reason } => {
                write!(
                    formatter,
                    "certificate capture requires a from-zero image: {reason}"
                )
            }
            Self::NsccManifestUnsupported => {
                write!(formatter, "ECMP manifest witnesses do not support NSCC")
            }
            Self::PlbManifestUnsupported => {
                write!(formatter, "ECMP manifest witnesses do not support PLB")
            }
            Self::TrimmingUnsupported => write!(
                formatter,
                "TailDrop and ECMP certificates do not support switch.trim"
            ),
            Self::PlaneNotCaptured { plane } => {
                write!(formatter, "certificate plane `{plane}` was not captured")
            }
            Self::CaptureInvariant { detail } => {
                write!(formatter, "certificate capture invariant failed: {detail}")
            }
        }
    }
}

impl Error for CertificateCaptureError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Validation(error) => Some(error),
            Self::Execution(error) => Some(error),
            _ => None,
        }
    }
}

impl From<ExecutionError> for CertificateCaptureError {
    fn from(error: ExecutionError) -> Self {
        Self::Execution(error)
    }
}

/// Admission outcome recorded at a switch queue `RemoteArrival`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TailDropDisposition {
    Admit,
    Drop,
}

/// One switch queue arrival or service-start drain captured for TailDrop replay.
///
/// Does not record a Rust-derived PFC class; Lean derives the class from the declared flow's
/// `data_priority` and `feedback_priority` together with `packet_kind` and `pfc_monitor`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TailDropEventRecord {
    Arrival {
        key: EventKey,
        node: NodeId,
        queue_id: u64,
        ingress_link: LinkId,
        payload: PayloadId,
        flow: FlowId,
        packet_kind: PacketKind,
        size_bytes: u64,
        disposition: TailDropDisposition,
    },
    Drain {
        key: EventKey,
        node: NodeId,
        queue_id: u64,
        ingress_link: LinkId,
        payload: PayloadId,
        flow: FlowId,
        packet_kind: PacketKind,
        size_bytes: u64,
    },
}

/// One upstream physical transmission delivering a packet to a switch queue (admitted or dropped).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TailDropUpstreamTxRecord {
    pub arrival_key: EventKey,
    pub departure_time_ns: u64,
    pub target_node: NodeId,
    pub link: LinkId,
    pub payload: PayloadId,
    pub flow: FlowId,
    pub packet_kind: PacketKind,
    pub size_bytes: u64,
}

impl TailDropEventRecord {
    pub const fn key(&self) -> EventKey {
        match *self {
            Self::Arrival { key, .. } | Self::Drain { key, .. } => key,
        }
    }
}

/// One physical transmission started at a host or switch `TxReady`, with its exact emitted children.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpTxStartRecord {
    pub key: EventKey,
    pub sender_lp: NodeId,
    pub egress_link: LinkId,
    pub remote_target_lp: NodeId,
    pub payload: PayloadId,
    pub flow: FlowId,
    pub packet_kind: PacketKind,
    pub size_bytes: u64,
    pub tx_complete_time_ns: u64,
    pub tx_complete_seq: u64,
    pub remote_arrival_time_ns: u64,
    pub remote_arrival_seq: u64,
}

/// One completed physical transmission (`TxComplete`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpTxCompleteRecord {
    pub key: EventKey,
    pub sender_lp: NodeId,
    pub payload: PayloadId,
    pub flow: FlowId,
    pub packet_kind: PacketKind,
    pub size_bytes: u64,
}

/// One dispatched physical `RemoteArrival` at a host or switch.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpRemoteArrivalRecord {
    pub key: EventKey,
    pub remote_target_lp: NodeId,
    pub payload: PayloadId,
    pub flow: FlowId,
    pub packet_kind: PacketKind,
    pub size_bytes: u64,
    pub disposition: ArrivalDisposition,
}

/// Kind of outstanding event at a prefix boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EcmpPendingKind {
    TxComplete,
    RemoteArrival,
}

/// One outstanding physical transmission or arrival remaining in `RunResult::pending_events`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpPendingEventRecord {
    pub key: EventKey,
    pub target_lp: NodeId,
    pub payload: PayloadId,
    pub flow: FlowId,
    pub packet_kind: PacketKind,
    pub size_bytes: u64,
    pub kind: EcmpPendingKind,
}

/// Opt-in Scalar capture outputs, confined to certificate generation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScalarCertificateCapture {
    pub request: CaptureRequest,
    pub taildrop_events: Vec<TailDropEventRecord>,
    pub taildrop_upstream_txs: Vec<TailDropUpstreamTxRecord>,
    pub ecmp_tx_starts: Vec<EcmpTxStartRecord>,
    pub ecmp_tx_completes: Vec<EcmpTxCompleteRecord>,
    pub ecmp_remote_arrivals: Vec<EcmpRemoteArrivalRecord>,
    pub ecmp_pending_events: Vec<EcmpPendingEventRecord>,
    pub total_departures: usize,
}

/// Checks node ownership and verifies `image` starts with no checkpointed queues, counters, pauses,
/// progressed generators/stages/receivers/schedulers, or consumed/in-flight events.
pub fn ensure_from_zero_image(image: &SimulationImage) -> Result<(), CertificateCaptureError> {
    crate::validate::validate_node_layout(image).map_err(CertificateCaptureError::Validation)?;

    let mut initial_seqs_by_node: BTreeMap<NodeId, Vec<u64>> = BTreeMap::new();
    for event in &image.initial_events {
        if !matches!(
            event.kind,
            EventKind::PacketArrival | EventKind::PacingTimer
        ) {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "initial_events contains in-flight or service event",
            });
        }
        if event.target != event.key.origin_node {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "initial_events contains cross-node event",
            });
        }
        initial_seqs_by_node
            .entry(event.key.origin_node)
            .or_default()
            .push(event.key.origin_seq);
    }

    for packet in &image.initial_packets {
        if packet.kind.is_feedback() {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "initial_packets contains feedback or control packet",
            });
        }
    }

    for node in &image.nodes {
        let mut seqs = initial_seqs_by_node.remove(&node.id).unwrap_or_default();
        seqs.sort_unstable();
        match node.kind {
            NodeKind::Host => {
                let host = &image.host_states[node.state_slot as usize];
                if host.next_origin_seq != seqs.len() as u64
                    || seqs
                        .iter()
                        .enumerate()
                        .any(|(expected, &actual)| actual != expected as u64)
                {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "host next_origin_seq disagrees with contiguous initial_events",
                    });
                }
            }
            NodeKind::Switch => {
                let switch = &image.switch_states[node.state_slot as usize];
                if switch.next_origin_seq != 0 || !seqs.is_empty() {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "switch has nonzero next_origin_seq or initial_events",
                    });
                }
            }
        }
    }
    if !initial_seqs_by_node.is_empty() {
        return Err(CertificateCaptureError::ResumedImageUnsupported {
            reason: "initial_events references unknown origin node",
        });
    }

    let zero_feedback = GeneratorFeedbackState {
        arrivals: 0,
        outstanding_bytes: 0,
        unacknowledged_bytes: 0,
    };

    for host in &image.host_states {
        if !host.queue.is_empty() {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "host queue is non-empty",
            });
        }
        if host.in_service.is_some() {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "host has packet in service",
            });
        }
        if host.tx_ready_pending {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "host has pending TxReady",
            });
        }
        if host.sourced_packets != 0 || host.departed_packets != 0 || host.received_packets != 0 {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "host packet counters are nonzero",
            });
        }
        if let Some(pfc) = &host.pfc {
            if pfc.paused_by_controller.iter().any(|set| !set.is_empty())
                || pfc.waiting.iter().any(|set| !set.is_empty())
                || pfc.next != 0
            {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: if pfc.has_credit() {
                        "host credit state is non-zero"
                    } else {
                        "host PFC state is non-zero"
                    },
                });
            }
            if let Some(credit) = pfc.credit_state() {
                if credit.available_credits != credit.initial_credits {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "host credit state is not pristine",
                    });
                }
            }
            if let Some(hpcc) = pfc.hpcc_state() {
                if !hpcc.live_int.is_empty() || hpcc.histories.iter().any(|h| !h.entries.is_empty())
                {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "host HPCC state is not pristine",
                    });
                }
            }
        }
        for (generator, stage) in host.generators_with_stages() {
            if generator.packets_emitted != 0 || generator.bytes_emitted != 0 {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "host generator already emitted packets or bytes",
                });
            }
            if generator.feedback != zero_feedback {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "host generator feedback state is non-zero",
                });
            }
            if let Some(stage) = stage {
                if stage.dependencies.inbound_bytes_received != 0
                    || stage.dependencies.local_completed != 0
                {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "host stage dependencies already have progress",
                    });
                }
                let is_gated = stage.dependencies.inbound.count() != 0
                    || stage.dependencies.local.count() != 0;
                if is_gated && stage.activated {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "gated host stage is already activated",
                    });
                }
                if matches!(stage.role, StageRole::Compute(_))
                    && generator.next_emission.status == GeneratorStatus::Finished
                {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "host compute stage is already finished",
                    });
                }
            }
            match generator.kind {
                FlowGeneratorKind::Constant(c) => {
                    if generator.next_emission.status == GeneratorStatus::Finished
                        && (stage.is_some() || c.termination != GeneratorTermination::Bytes(0))
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "constant generator is already finished",
                        });
                    }
                    if stage.is_none()
                        && generator.next_emission.status == GeneratorStatus::Scheduled
                        && generator.next_emission.departure_time_ns != c.first_departure_ns
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "constant generator next departure progressed past initial time",
                        });
                    }
                }
                FlowGeneratorKind::Tcp(tcp) => {
                    if tcp.next_sequence != 0
                        || tcp.highest_ack != 0
                        || tcp.bytes_in_flight != 0
                        || tcp.duplicate_acks != 0
                        || tcp.recovery_high_sequence != 0
                        || tcp.timer_generation != 0
                        || tcp.active_timer.is_some()
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "TCP generator state is not pristine",
                        });
                    }
                    if tcp.total_bytes != 0
                        && generator.next_emission.status == GeneratorStatus::Finished
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "TCP generator is already finished",
                        });
                    }
                }
                FlowGeneratorKind::Roce(roce) => {
                    if let Some(c) = host
                        .nscc()
                        .and_then(|table| table.senders.get(&generator.flow))
                    {
                        if c.state
                            != crate::nscc::NsccState::new(
                                &c.config,
                                roce.pacer.first_pacing_time_ns,
                            )
                            || c.resent
                                .iter()
                                .chain(&c.resent_often)
                                .any(|&word| word != 0)
                        {
                            return Err(CertificateCaptureError::ResumedImageUnsupported {
                                reason: "NSCC sender state is not pristine",
                            });
                        }
                    }
                    if roce.next_psn != 0
                        || roce.snd_una != 0
                        || roce.rto_deadline_ns != 0
                        || roce.controller != DcqcnController::pristine(roce.controller.config)
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "RoCE generator state is not pristine",
                        });
                    }
                    if roce.pacer_armed
                        && generator.next_emission.status == GeneratorStatus::Scheduled
                        && generator.next_emission.departure_time_ns
                            != roce.pacer.first_pacing_time_ns
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "RoCE generator pacer progressed past first tick",
                        });
                    }
                    if roce.pacer.total_bytes != 0
                        && generator.next_emission.status == GeneratorStatus::Finished
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "RoCE generator is already finished",
                        });
                    }
                }
                FlowGeneratorKind::Swift(swift) => {
                    if swift.next_psn != 0
                        || swift.snd_una != 0
                        || swift.rto_deadline_ns != 0
                        || swift.has_sample
                        || swift.has_sent
                        || swift.in_retransmit
                        || swift.retransmit_count != 0
                        || swift.smoothed_rtt_ns != 0
                        || swift.smoothed_delay_ns != 0
                        || swift.inter_packet_gap_ns != 0
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "Swift generator state is not pristine",
                        });
                    }
                    if swift.total_bytes != 0
                        && generator.next_emission.status == GeneratorStatus::Finished
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "Swift generator is already finished",
                        });
                    }
                }
                FlowGeneratorKind::Falcon(_) => {
                    let fresh = |sender: &crate::falcon::FalconSender| {
                        *sender == crate::falcon::new_sender(sender.control, sender.config)
                    };
                    let ends = host.falcon();
                    if !ends
                        .and_then(|ends| ends.senders.get(&generator.flow))
                        .is_some_and(fresh)
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "Falcon sender state is not pristine",
                        });
                    }
                }
                FlowGeneratorKind::Hpcc(hpcc_gen) => {
                    if hpcc_gen.next_psn != 0
                        || hpcc_gen.snd_una != 0
                        || hpcc_gen.rto_deadline_ns != 0
                        || hpcc_gen.control_state()
                            != crate::hpcc::initial_control_state(hpcc_gen.config)
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "HPCC generator state is not pristine",
                        });
                    }
                    if hpcc_gen.pacer_armed
                        && generator.next_emission.status == GeneratorStatus::Scheduled
                        && generator.next_emission.departure_time_ns
                            != hpcc_gen.pacer.first_pacing_time_ns
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "HPCC generator pacer progressed past first tick",
                        });
                    }
                    if hpcc_gen.pacer.total_bytes != 0
                        && generator.next_emission.status == GeneratorStatus::Finished
                    {
                        return Err(CertificateCaptureError::ResumedImageUnsupported {
                            reason: "HPCC generator is already finished",
                        });
                    }
                }
            }
        }
        if host
            .tcp_receivers
            .iter()
            .any(|rx| rx.next_expected_sequence != 0 || !rx.out_of_order.is_empty())
        {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "TCP receiver state is non-zero",
            });
        }
        if let Some(receivers) = &host.roce_receivers {
            if receivers.iter().any(|rx| {
                rx.expected_psn != 0 || rx.packets_since_ack != 0 || rx.last_nack.is_some()
            }) {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "RoCE receiver state is non-zero",
                });
            }
        }
        if let Some(swift) = &host.swift_receivers {
            if swift.receivers.iter().any(|rx| {
                rx.expected_psn != 0
                    || rx.packets_since_ack != 0
                    || rx.last_nack.is_some()
                    || rx.used_packets != 0
                    || rx.used_bytes != 0
                    || rx.ema_packets_q16 != 0
                    || rx.ema_bytes_q16 != 0
                    || rx.last_finish_ns != 0
                    || rx.drain_armed
                    || rx.ring_len != 0
            }) {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "Swift receiver state is non-zero",
                });
            }
        }
        if let Some(ends) = host.falcon() {
            if ends.receivers.values().any(|rx| rx.t2_ns != 0) {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "Falcon receiver state is non-zero",
                });
            }
        }
        if let Some(selective) = &host.roce_selective {
            if selective.senders.iter().any(|s| {
                s.una_ord != 0
                    || s.high_ord != 0
                    || s.pending_repair_count != 0
                    || s.repair_cursor != 0
                    || s.timer_generation != 0
                    || s.active_timer_generation != 0
                    || s.retry_count != 0
                    || s.exhausted
                    || s.first_send_time_ns.is_some()
                    || s.acked.iter().any(|&w| w != 0)
                    || s.pending_repairs.iter().any(|&w| w != 0)
            }) {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "selective RoCE sender state is non-zero",
                });
            }
            if selective
                .nscc()
                .is_some_and(|t| t.received.values().any(|&bytes| bytes != 0))
            {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "NSCC receiver state is non-zero",
                });
            }
            if selective.receivers.iter().any(|rx| {
                rx.expected_ord != 0
                    || rx.expected_psn != 0
                    || rx.high_ord != 0
                    || rx.received.iter().any(|&w| w != 0)
            }) {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "selective RoCE receiver state is non-zero",
                });
            }
        }
    }

    for switch in &image.switch_states {
        if switch.arrived_packets != 0
            || switch.dropped_packets != 0
            || switch.departed_packets != 0
        {
            return Err(CertificateCaptureError::ResumedImageUnsupported {
                reason: "switch packet counters are nonzero",
            });
        }
        for queue in &switch.queues {
            if !queue.queue.is_empty() {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "switch queue is non-empty",
                });
            }
            if queue.in_service.is_some() {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "switch queue has packet in service",
                });
            }
            if queue.tx_ready_pending {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "switch queue has pending TxReady",
                });
            }
            let scheduler_pristine = match &queue.scheduler {
                SchedulerKind::Fifo | SchedulerKind::StaticPriority { .. } => true,
                SchedulerKind::WeightedFairQueue(wfq) => {
                    wfq == &WfqSchedulerState::new(wfq.weights.clone())
                }
                SchedulerKind::DeficitRoundRobin(drr) => {
                    drr == &DrrSchedulerState::new(drr.quanta_bytes.clone())
                }
                SchedulerKind::WeightedRoundRobin(wrr) => {
                    wrr == &WrrSchedulerState::new(wrr.weights.clone())
                }
            };
            if !scheduler_pristine {
                return Err(CertificateCaptureError::ResumedImageUnsupported {
                    reason: "switch scheduler state is not pristine",
                });
            }
            if let Some(pfc) = queue.pfc_state() {
                if pfc.paused_by_controller.iter().any(|set| !set.is_empty())
                    || pfc.ingresses.iter().any(|ingress| {
                        ingress.occupancy_bytes != [0; 8] || ingress.pause_asserted != [false; 8]
                    })
                {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "switch PFC state is non-zero",
                    });
                }
            }
            if let Some(credit) = queue.credit_state() {
                if credit
                    .egress
                    .is_some_and(|egress| egress.available_credits != egress.initial_credits)
                    || credit.ingresses.iter().any(|ingress| {
                        ingress.occupancy_units != 0 || ingress.pending_return_units != 0
                    })
                {
                    return Err(CertificateCaptureError::ResumedImageUnsupported {
                        reason: "switch credit state is not pristine",
                    });
                }
            }
        }
    }

    Ok(())
}

/// Runs the Scalar oracle in `ObservationMode::Full` with opt-in TailDrop and/or ECMP capture.
///
/// The returned `RunResult` is identical to `run_scalar_with_observations(image,
/// exclusive_horizon_ns, ObservationMode::Full)`. Resumed or checkpoint images are refused.
#[cold]
pub fn run_scalar_with_certificate_capture(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    request: CaptureRequest,
) -> Result<(RunResult, ScalarCertificateCapture), CertificateCaptureError> {
    ensure_from_zero_image(image)?;
    if request.ecmp && image.has_nscc() {
        return Err(CertificateCaptureError::NsccManifestUnsupported);
    }
    if (request.taildrop || request.ecmp) && image.trim_config().is_some() {
        return Err(CertificateCaptureError::TrimmingUnsupported);
    }

    let mut taildrop_events = Vec::new();
    let mut taildrop_upstream_txs = Vec::new();
    let mut ecmp_tx_starts = Vec::new();
    let mut ecmp_tx_completes = Vec::new();
    let mut ecmp_remote_arrivals = Vec::new();
    let mut in_flight_links: BTreeMap<(EventKey, NodeId, PayloadId), (LinkId, u64)> =
        BTreeMap::new();
    let mut admitted_ingresses: BTreeMap<(NodeId, u64, PayloadId), LinkId> = BTreeMap::new();
    let mut capture_error: Option<CertificateCaptureError> = None;

    let (transitions, pending_events) = run_scalar_events(
        image,
        exclusive_horizon_ns,
        ObservationMode::Full,
        |transitions, event, children| {
            if capture_error.is_some() {
                return;
            }
            let step = (|| -> Result<(), CertificateCaptureError> {
                let node = transitions.node_descriptor(event.target)?;
                match (node.kind, event.kind) {
                    (NodeKind::Host, EventKind::TxReady) => {
                        let Some((tx_complete, remote_arrival)) =
                            extract_tx_children(event, children)?
                        else {
                            return Ok(());
                        };
                        let payload = tx_complete.payload;
                        let host = transitions.host_state_ref(node)?;
                        let egress_link = host.egress_link;
                        let packet = transitions
                            .packet_descriptor(payload)
                            .ok()
                            .or_else(|| transitions.observed_packet(payload))
                            .ok_or_else(|| CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "missing packet descriptor for host TxReady payload {:?}",
                                    payload
                                ),
                            })?;
                        if in_flight_links
                            .insert(
                                (remote_arrival.key, remote_arrival.target, payload),
                                (egress_link, tx_complete.key.time_ns),
                            )
                            .is_some()
                        {
                            return Err(CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "duplicate in-flight remote arrival key {:?}",
                                    remote_arrival.key
                                ),
                            });
                        }
                        if request.ecmp {
                            ecmp_tx_starts.push(EcmpTxStartRecord {
                                key: event.key,
                                sender_lp: node.id,
                                egress_link,
                                remote_target_lp: remote_arrival.target,
                                payload,
                                flow: packet.flow,
                                packet_kind: packet.kind,
                                size_bytes: packet.size_bytes,
                                tx_complete_time_ns: tx_complete.key.time_ns,
                                tx_complete_seq: tx_complete.key.origin_seq,
                                remote_arrival_time_ns: remote_arrival.key.time_ns,
                                remote_arrival_seq: remote_arrival.key.origin_seq,
                            });
                        }
                    }
                    (NodeKind::Switch, EventKind::TxReady) => {
                        let Some((tx_complete, remote_arrival)) =
                            extract_tx_children(event, children)?
                        else {
                            return Ok(());
                        };
                        let payload = tx_complete.payload;
                        let switch = transitions.switch_state_ref(node)?;
                        let (queue_slot, queue) = switch
                            .queues
                            .iter()
                            .enumerate()
                            .find(|(_, queue)| queue.in_service == Some(payload))
                            .ok_or_else(|| CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "switch {:?} TxReady selected payload {:?} not found in_service",
                                    node.id, payload
                                ),
                            })?;
                        let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
                        let egress_link = queue.egress_link.ok_or_else(|| {
                            CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "switch {:?} queue {queue_id} transmitting without egress link",
                                    node.id
                                ),
                            }
                        })?;
                        let packet = transitions
                            .packet_descriptor(payload)
                            .ok()
                            .or_else(|| transitions.observed_packet(payload))
                            .ok_or_else(|| CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "missing packet descriptor for switch TxReady payload {:?}",
                                    payload
                                ),
                            })?;
                        if in_flight_links
                            .insert(
                                (remote_arrival.key, remote_arrival.target, payload),
                                (egress_link, tx_complete.key.time_ns),
                            )
                            .is_some()
                        {
                            return Err(CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "duplicate in-flight remote arrival key {:?}",
                                    remote_arrival.key
                                ),
                            });
                        }
                        if request.taildrop {
                            let ingress_link = admitted_ingresses
                                .remove(&(node.id, queue_id, payload))
                                .ok_or_else(|| CertificateCaptureError::CaptureInvariant {
                                    detail: format!(
                                        "switch {:?} queue {queue_id} drained payload {:?} without prior admission",
                                        node.id, payload
                                    ),
                                })?;
                            taildrop_events.push(TailDropEventRecord::Drain {
                                key: event.key,
                                node: node.id,
                                queue_id,
                                ingress_link,
                                payload,
                                flow: packet.flow,
                                packet_kind: packet.kind,
                                size_bytes: packet.size_bytes,
                            });
                        }
                        if request.ecmp {
                            ecmp_tx_starts.push(EcmpTxStartRecord {
                                key: event.key,
                                sender_lp: node.id,
                                egress_link,
                                remote_target_lp: remote_arrival.target,
                                payload,
                                flow: packet.flow,
                                packet_kind: packet.kind,
                                size_bytes: packet.size_bytes,
                                tx_complete_time_ns: tx_complete.key.time_ns,
                                tx_complete_seq: tx_complete.key.origin_seq,
                                remote_arrival_time_ns: remote_arrival.key.time_ns,
                                remote_arrival_seq: remote_arrival.key.origin_seq,
                            });
                        }
                    }
                    (NodeKind::Host | NodeKind::Switch, EventKind::TxComplete) => {
                        if request.ecmp {
                            let Some((key, departure)) = transitions.last_departure() else {
                                return Err(CertificateCaptureError::CaptureInvariant {
                                    detail: format!(
                                        "TxComplete {:?} recorded no departure",
                                        event.key
                                    ),
                                });
                            };
                            if key != event.key || departure.payload != event.payload {
                                return Err(CertificateCaptureError::CaptureInvariant {
                                    detail: format!(
                                        "TxComplete {:?} disagreed with last departure {:?}",
                                        event.key, key
                                    ),
                                });
                            }
                            let packet =
                                transitions.observed_packet(event.payload).ok_or_else(|| {
                                    CertificateCaptureError::CaptureInvariant {
                                        detail: format!(
                                            "missing observed packet for TxComplete {:?}",
                                            event.payload
                                        ),
                                    }
                                })?;
                            ecmp_tx_completes.push(EcmpTxCompleteRecord {
                                key: event.key,
                                sender_lp: node.id,
                                payload: event.payload,
                                flow: packet.flow,
                                packet_kind: packet.kind,
                                size_bytes: packet.size_bytes,
                            });
                        }
                    }
                    (NodeKind::Host, EventKind::RemoteArrival) => {
                        let Some((key, obs)) = transitions.last_arrival() else {
                            return Ok(());
                        };
                        if key != event.key {
                            // PFC control frame or StageNotify (no arrival observation recorded).
                            return Ok(());
                        }
                        if obs.payload != event.payload {
                            return Err(CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "host RemoteArrival {:?} disagreed with observed payload {:?}",
                                    event.payload, obs.payload
                                ),
                            });
                        }
                        let _ingress = in_flight_links
                            .remove(&(event.key, event.target, event.payload))
                            .ok_or_else(|| CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "host RemoteArrival {:?} at {:?} had no matching TxReady emission",
                                    event.key, event.target
                                ),
                            })?;
                        if request.ecmp {
                            let packet =
                                transitions.observed_packet(event.payload).ok_or_else(|| {
                                    CertificateCaptureError::CaptureInvariant {
                                        detail: format!(
                                            "missing observed packet for host RemoteArrival {:?}",
                                            event.payload
                                        ),
                                    }
                                })?;
                            ecmp_remote_arrivals.push(EcmpRemoteArrivalRecord {
                                key: event.key,
                                remote_target_lp: node.id,
                                payload: event.payload,
                                flow: packet.flow,
                                packet_kind: packet.kind,
                                size_bytes: packet.size_bytes,
                                disposition: obs.disposition,
                            });
                        }
                    }
                    (NodeKind::Switch, EventKind::RemoteArrival) => {
                        let Some((key, obs)) = transitions.last_arrival() else {
                            return Ok(());
                        };
                        if key != event.key {
                            // PFC control frame at switch: no arrival observation recorded.
                            return Ok(());
                        }
                        if obs.payload != event.payload {
                            return Err(CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "switch RemoteArrival {:?} disagreed with observed payload {:?}",
                                    event.payload, obs.payload
                                ),
                            });
                        }
                        let (ingress_link, departure_time_ns) = in_flight_links
                            .remove(&(event.key, event.target, event.payload))
                            .ok_or_else(|| CertificateCaptureError::CaptureInvariant {
                                detail: format!(
                                    "switch RemoteArrival {:?} at {:?} had no matching TxReady emission",
                                    event.key, event.target
                                ),
                            })?;
                        let packet =
                            transitions.observed_packet(event.payload).ok_or_else(|| {
                                CertificateCaptureError::CaptureInvariant {
                                    detail: format!(
                                        "missing observed packet for switch RemoteArrival {:?}",
                                        event.payload
                                    ),
                                }
                            })?;
                        if request.taildrop {
                            let egress_link = transitions.packet_egress_link(packet, node.id)?;
                            let switch = transitions.switch_state_ref(node)?;
                            let (queue_slot, queue) = switch
                                .queues
                                .iter()
                                .enumerate()
                                .find(|(_, queue)| queue.egress_link == egress_link)
                                .ok_or_else(|| CertificateCaptureError::CaptureInvariant {
                                    detail: format!(
                                        "switch {:?} missing queue for egress {:?}",
                                        node.id, egress_link
                                    ),
                                })?;
                            let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
                            let expected_incoming =
                                transitions.packet_incoming_link(packet, node.id)?;
                            if expected_incoming != Some(ingress_link) {
                                return Err(CertificateCaptureError::CaptureInvariant {
                                    detail: format!(
                                        "switch {:?} payload {:?} actual ingress {:?} != routed incoming {:?}",
                                        node.id, event.payload, ingress_link, expected_incoming
                                    ),
                                });
                            }
                            let disposition = match obs.disposition {
                                ArrivalDisposition::Admitted => {
                                    if !queue.queue.contains(&event.payload) {
                                        return Err(CertificateCaptureError::CaptureInvariant {
                                            detail: format!(
                                                "admitted payload {:?} absent from switch {:?} queue {queue_id}",
                                                event.payload, node.id
                                            ),
                                        });
                                    }
                                    if admitted_ingresses
                                        .insert((node.id, queue_id, event.payload), ingress_link)
                                        .is_some()
                                    {
                                        return Err(CertificateCaptureError::CaptureInvariant {
                                            detail: format!(
                                                "duplicate waiting payload {:?} at switch {:?} queue {queue_id}",
                                                event.payload, node.id
                                            ),
                                        });
                                    }
                                    TailDropDisposition::Admit
                                }
                                ArrivalDisposition::Dropped => TailDropDisposition::Drop,
                                other => {
                                    return Err(CertificateCaptureError::CaptureInvariant {
                                        detail: format!(
                                            "unexpected switch arrival disposition {other:?}"
                                        ),
                                    });
                                }
                            };
                            taildrop_upstream_txs.push(TailDropUpstreamTxRecord {
                                arrival_key: event.key,
                                departure_time_ns,
                                target_node: node.id,
                                link: ingress_link,
                                payload: event.payload,
                                flow: packet.flow,
                                packet_kind: packet.kind,
                                size_bytes: packet.size_bytes,
                            });
                            taildrop_events.push(TailDropEventRecord::Arrival {
                                key: event.key,
                                node: node.id,
                                queue_id,
                                ingress_link,
                                payload: event.payload,
                                flow: packet.flow,
                                packet_kind: packet.kind,
                                size_bytes: packet.size_bytes,
                                disposition,
                            });
                        }
                        if request.ecmp {
                            ecmp_remote_arrivals.push(EcmpRemoteArrivalRecord {
                                key: event.key,
                                remote_target_lp: node.id,
                                payload: event.payload,
                                flow: packet.flow,
                                packet_kind: packet.kind,
                                size_bytes: packet.size_bytes,
                                disposition: obs.disposition,
                            });
                        }
                    }
                    _ => {}
                }
                Ok(())
            })();
            if let Err(error) = step {
                capture_error = Some(error);
            }
        },
    )?;

    if let Some(error) = capture_error {
        return Err(error);
    }

    let result = transitions.finish(pending_events);
    let packet_map: BTreeMap<PayloadId, PacketDescriptor> = result
        .resident_packets
        .iter()
        .chain(&result.observed_packets)
        .map(|packet| (packet.id, *packet))
        .collect();

    let mut ecmp_pending_events = Vec::new();
    for event in &result.pending_events {
        match event.kind {
            EventKind::TxComplete if request.ecmp => {
                let packet = packet_map.get(&event.payload).copied().ok_or_else(|| {
                    CertificateCaptureError::CaptureInvariant {
                        detail: format!(
                            "missing packet descriptor for pending TxComplete {:?}",
                            event.payload
                        ),
                    }
                })?;
                ecmp_pending_events.push(EcmpPendingEventRecord {
                    key: event.key,
                    target_lp: event.target,
                    payload: event.payload,
                    flow: packet.flow,
                    packet_kind: packet.kind,
                    size_bytes: packet.size_bytes,
                    kind: EcmpPendingKind::TxComplete,
                });
            }
            EventKind::RemoteArrival => {
                let was_in_flight = in_flight_links
                    .remove(&(event.key, event.target, event.payload))
                    .is_some();
                if was_in_flight && request.ecmp {
                    let packet = packet_map.get(&event.payload).copied().ok_or_else(|| {
                        CertificateCaptureError::CaptureInvariant {
                            detail: format!(
                                "missing packet descriptor for pending RemoteArrival {:?}",
                                event.payload
                            ),
                        }
                    })?;
                    ecmp_pending_events.push(EcmpPendingEventRecord {
                        key: event.key,
                        target_lp: event.target,
                        payload: event.payload,
                        flow: packet.flow,
                        packet_kind: packet.kind,
                        size_bytes: packet.size_bytes,
                        kind: EcmpPendingKind::RemoteArrival,
                    });
                }
            }
            _ => {}
        }
    }

    if !in_flight_links.is_empty() {
        return Err(CertificateCaptureError::CaptureInvariant {
            detail: format!(
                "{} emitted physical RemoteArrival event(s) were neither dispatched nor pending",
                in_flight_links.len()
            ),
        });
    }

    if request.taildrop {
        let mut arrived_by_switch: BTreeMap<NodeId, (u64, u64)> = BTreeMap::new();
        let mut total_admitted: u128 = 0;
        let mut total_dropped: u128 = 0;
        for record in &taildrop_events {
            if let TailDropEventRecord::Arrival {
                node, disposition, ..
            } = *record
            {
                let counts = arrived_by_switch.entry(node).or_insert((0, 0));
                counts.0 += 1;
                match disposition {
                    TailDropDisposition::Admit => total_admitted += 1,
                    TailDropDisposition::Drop => {
                        counts.1 += 1;
                        total_dropped += 1;
                    }
                }
            }
        }
        if total_admitted != result.summary.admitted_packets
            || total_dropped != result.summary.dropped_packets
        {
            return Err(CertificateCaptureError::CaptureInvariant {
                detail: format!(
                    "TailDrop arrival counts (admitted={total_admitted}, dropped={total_dropped}) \
                     disagree with RunSummary (admitted={}, dropped={})",
                    result.summary.admitted_packets, result.summary.dropped_packets
                ),
            });
        }
        let mut expected_waiting: BTreeSet<(NodeId, u64, PayloadId)> = BTreeSet::new();
        for node in &image.nodes {
            if node.kind != NodeKind::Switch {
                continue;
            }
            let state = &result.switch_states[node.state_slot as usize];
            let (arrived, dropped) = arrived_by_switch.get(&node.id).copied().unwrap_or((0, 0));
            if arrived != state.arrived_packets || dropped != state.dropped_packets {
                return Err(CertificateCaptureError::CaptureInvariant {
                    detail: format!(
                        "switch {:?} captured counts ({arrived}, {dropped}) disagree with final \
                         SwitchState ({}, {})",
                        node.id, state.arrived_packets, state.dropped_packets
                    ),
                });
            }
            for (queue_slot, queue) in state.queues.iter().enumerate() {
                let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
                for &payload in &queue.queue {
                    expected_waiting.insert((node.id, queue_id, payload));
                }
            }
        }
        let captured_waiting: BTreeSet<_> = admitted_ingresses.keys().copied().collect();
        if captured_waiting != expected_waiting {
            return Err(CertificateCaptureError::CaptureInvariant {
                detail: format!(
                    "captured waiting payloads ({}) disagree with final SwitchState waiting queues ({})",
                    captured_waiting.len(),
                    expected_waiting.len()
                ),
            });
        }
    }

    if request.ecmp && ecmp_tx_completes.len() != result.departures.len() {
        return Err(CertificateCaptureError::CaptureInvariant {
            detail: format!(
                "ECMP captured {} TxComplete events but RunResult has {} departures",
                ecmp_tx_completes.len(),
                result.departures.len()
            ),
        });
    }

    let total_departures = result.departures.len();
    Ok((
        result,
        ScalarCertificateCapture {
            request,
            taildrop_events,
            taildrop_upstream_txs,
            ecmp_tx_starts,
            ecmp_tx_completes,
            ecmp_remote_arrivals,
            ecmp_pending_events,
            total_departures,
        },
    ))
}

fn extract_tx_children(
    parent: Event,
    children: &[Event],
) -> Result<Option<(Event, Event)>, CertificateCaptureError> {
    let mut tx_complete = None;
    for &child in children {
        if child.kind == EventKind::TxComplete {
            if tx_complete.is_some() {
                return Err(CertificateCaptureError::CaptureInvariant {
                    detail: format!(
                        "TxReady {:?} emitted multiple TxComplete children",
                        parent.key
                    ),
                });
            }
            tx_complete = Some(child);
        }
    }
    let Some(tx_complete) = tx_complete else {
        return Ok(None);
    };
    let mut remote_arrival = None;
    for &child in children {
        if child.kind == EventKind::RemoteArrival && child.payload == tx_complete.payload {
            if remote_arrival.is_some() {
                return Err(CertificateCaptureError::CaptureInvariant {
                    detail: format!(
                        "TxReady {:?} emitted multiple RemoteArrival children for payload {:?}",
                        parent.key, tx_complete.payload
                    ),
                });
            }
            remote_arrival = Some(child);
        }
    }
    let remote_arrival =
        remote_arrival.ok_or_else(|| CertificateCaptureError::CaptureInvariant {
            detail: format!(
                "TxReady {:?} emitted TxComplete {:?} without matching RemoteArrival",
                parent.key, tx_complete.payload
            ),
        })?;
    Ok(Some((tx_complete, remote_arrival)))
}

const fn packet_kind_name(kind: PacketKind) -> &'static str {
    match kind {
        PacketKind::Data => "data",
        PacketKind::Feedback => "feedback",
        PacketKind::TcpData(_) => "tcp_data",
        PacketKind::TcpAck(_) => "tcp_ack",
        PacketKind::Pfc(_) => "pfc",
        PacketKind::RoceData(_) => "roce_data",
        PacketKind::RoceAck(_) => "roce_ack",
        PacketKind::RoceNack(_) => "roce_nack",
        PacketKind::RoceSelectiveAck(_) => "roce_selective_ack",
        PacketKind::RoceSelectiveNack(_) => "roce_selective_nack",
        PacketKind::RocePacingTimer => "roce_pacing_timer",
        PacketKind::StageNotify => "stage_notify",
        PacketKind::CreditReturn(_) => "credit_return",
        PacketKind::SwiftData(_) => "swift_data",
        PacketKind::SwiftAck(_) => "swift_ack",
        PacketKind::SwiftNack(_) => "swift_nack",
        PacketKind::SwiftResourceNack(_) => "swift_resource_nack",
        PacketKind::SwiftPacingTimer => "swift_pacing_timer",
        PacketKind::SwiftDrainTimer => "swift_drain_timer",
        PacketKind::HpccData(_) => "hpcc_data",
        PacketKind::HpccAck(_) => "hpcc_ack",
        PacketKind::HpccNack(_) => "hpcc_nack",
        PacketKind::HpccPacingTimer => "hpcc_pacing_timer",
        PacketKind::RoceTrimmed(_) => "roce_trimmed",
        PacketKind::RoceNsccAck(_) => "roce_nscc_ack",
        PacketKind::TcpSackAck(_) => "tcp_sack_ack",
        PacketKind::FalconData(_) => "falcon_data",
        PacketKind::FalconAck(_) => "falcon_ack",
        PacketKind::FalconExtendedAck(_) => "falcon_eack",
        PacketKind::FalconNack(_) => "falcon_nack",
        PacketKind::FalconPacingTimer => "falcon_pacing_timer",
        PacketKind::FalconAckTimer => "falcon_ack_timer",
        PacketKind::TcpPacingTimer => "tcp_pacing_timer",
    }
}

const fn bit(value: bool) -> u8 {
    if value { 1 } else { 0 }
}

const TAILDROP_HEADER: &str = "time_ns,event_phase,event_origin_node,event_origin_sequence,kind,node_id,queue_id,policy,capacity_packets,capacity_bytes,pfc_monitor,ingress_link,pfc_priority,xoff_bytes,buffer_capacity_bytes,payload,flow_id,packet_kind,size_bytes,disposition,final_arrived_packets,final_dropped_packets,final_waiting_packets,final_waiting_bytes,data_priority,feedback_priority,departure_time_ns,propagation_ns\n";

/// Serializes the TailDrop admission/drain certificate for LeanGuard (`days_mechanisms_check
/// taildrop`).
///
/// The CSV carries queue, active PFC ingress, and raw per-flow priority declarations from `image`,
/// every switch arrival (admitted or dropped) and successful switch drain in canonical `EventKey`
/// order, upstream physical transmission witnesses reconciled against `result.departures` and
/// `image.links`, and final waiting-payload and per-switch/per-queue reconciliation rows from
/// `result`. Neither occupancy nor derived PFC class is reported on timed rows; Lean rebuilds
/// occupancy and derives PFC classes independently from the declared inputs.
pub fn taildrop_transitions_csv(
    capture: &ScalarCertificateCapture,
    result: &RunResult,
    image: &SimulationImage,
) -> Result<String, CertificateCaptureError> {
    if !capture.request.taildrop {
        return Err(CertificateCaptureError::PlaneNotCaptured { plane: "taildrop" });
    }
    let mut csv = String::from(TAILDROP_HEADER);
    let mut switch_nodes: Vec<(NodeId, usize)> = image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Switch)
        .map(|node| (node.id, node.state_slot as usize))
        .collect();
    switch_nodes.sort_by_key(|(id, _)| *id);

    let mut declared_switches = BTreeSet::new();
    for &(node, slot) in &switch_nodes {
        let state = image.switch_states.get(slot).ok_or_else(|| {
            CertificateCaptureError::CaptureInvariant {
                detail: format!("switch {node:?} has no image state at slot {slot}"),
            }
        })?;
        for (queue_slot, queue) in state.queues.iter().enumerate() {
            let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
            declared_switches.insert((node, slot));
            let (policy, cap_packets, cap_bytes) = match queue.drop_mark {
                DropMarkPolicy::TailDrop => (
                    "taildrop",
                    queue.queue_capacity_packets.to_string(),
                    String::new(),
                ),
                DropMarkPolicy::EcnRamp(ecn) | DropMarkPolicy::EcnRampAtDeparture(ecn) => {
                    ("ecn_ramp", String::new(), ecn.capacity_bytes.to_string())
                }
            };
            let monitor = bit(queue.pfc_state().is_some());
            writeln!(
                csv,
                ",,,,queue,{},{queue_id},{policy},{cap_packets},{cap_bytes},{monitor},,,,,,,,,,,,,,,,,",
                node.0
            )
            .expect("writing to String cannot fail");

            if let Some(pfc) = queue.pfc_state() {
                let mut ingresses: Vec<_> = pfc.ingresses.iter().collect();
                ingresses.sort_by_key(|ingress| ingress.controlled_link);
                for ingress in ingresses {
                    for priority in 0..8 {
                        let xoff = ingress.xoff_threshold_bytes[priority];
                        if xoff != 0 {
                            writeln!(
                                csv,
                                ",,,,pfc_ingress,{},{queue_id},,,,,{},{priority},{xoff},{},,,,,,,,,,,,,",
                                node.0,
                                ingress.controlled_link.0,
                                ingress.buffer_capacity_bytes[priority]
                            )
                            .expect("writing to String cannot fail");
                        }
                    }
                }
            }
        }
    }

    // Export raw flow data and feedback priorities directly from `image.flows` without calling
    // `FlowDescriptor::packet_priority`; Lean derives the per-packet class independently.
    let mut flows: Vec<_> = image.flows.iter().collect();
    flows.sort_by_key(|flow| flow.id);
    for flow in flows {
        writeln!(
            csv,
            ",,,,flow,,,,,,,,,,,,{},,,,,,,,{},{},,",
            flow.id.0, flow.priority, flow.feedback_priority
        )
        .expect("writing to String cannot fail");
    }

    let mut events = capture.taildrop_events.clone();
    events.sort_by_key(TailDropEventRecord::key);
    for pair in events.windows(2) {
        if pair[0].key() == pair[1].key() {
            return Err(CertificateCaptureError::CaptureInvariant {
                detail: format!("duplicate TailDrop event key {:?}", pair[0].key()),
            });
        }
    }
    for event in &events {
        match *event {
            TailDropEventRecord::Arrival {
                key,
                node,
                queue_id,
                ingress_link,
                payload,
                flow,
                packet_kind,
                size_bytes,
                disposition,
            } => {
                let disp = match disposition {
                    TailDropDisposition::Admit => "admit",
                    TailDropDisposition::Drop => "drop",
                };
                writeln!(
                    csv,
                    "{},{},{},{},arrival,{},{queue_id},,,,,{},,,,{},{},{},{size_bytes},{disp},,,,,,,,",
                    key.time_ns,
                    key.phase,
                    key.origin_node.0,
                    key.origin_seq,
                    node.0,
                    ingress_link.0,
                    payload.0,
                    flow.0,
                    packet_kind_name(packet_kind),
                )
                .expect("writing to String cannot fail");
            }
            TailDropEventRecord::Drain {
                key,
                node,
                queue_id,
                ingress_link,
                payload,
                flow,
                packet_kind,
                size_bytes,
            } => {
                writeln!(
                    csv,
                    "{},{},{},{},drain,{},{queue_id},,,,,{},,,,{},{},{},{size_bytes},,,,,,,,,",
                    key.time_ns,
                    key.phase,
                    key.origin_node.0,
                    key.origin_seq,
                    node.0,
                    ingress_link.0,
                    payload.0,
                    flow.0,
                    packet_kind_name(packet_kind),
                )
                .expect("writing to String cannot fail");
            }
        }
    }

    // Reconcile and emit upstream physical transmission witnesses for every switch arrival
    // (both admitted and dropped) against `result.departures` and `image.links`.
    let links_by_id: BTreeMap<LinkId, &crate::LinkDescriptor> =
        image.links.iter().map(|link| (link.id, link)).collect();
    let departures: BTreeSet<(PayloadId, u64)> = result
        .departures
        .iter()
        .map(|dep| (dep.payload, dep.time_ns))
        .collect();
    let mut upstream_txs = capture.taildrop_upstream_txs.clone();
    upstream_txs.sort_by_key(|tx| (tx.arrival_key, tx.link, tx.payload));
    for tx in &upstream_txs {
        let link = links_by_id.get(&tx.link).copied().ok_or_else(|| {
            CertificateCaptureError::CaptureInvariant {
                detail: format!("TailDrop upstream_tx references unknown link {:?}", tx.link),
            }
        })?;
        if link.source != tx.arrival_key.origin_node {
            return Err(CertificateCaptureError::CaptureInvariant {
                detail: format!(
                    "TailDrop upstream_tx link {:?} source {:?} != arrival origin {:?}",
                    tx.link, link.source, tx.arrival_key.origin_node
                ),
            });
        }
        if tx.departure_time_ns.checked_add(link.propagation_ns) != Some(tx.arrival_key.time_ns) {
            return Err(CertificateCaptureError::CaptureInvariant {
                detail: format!(
                    "TailDrop upstream_tx departure {} + prop {} != arrival {}",
                    tx.departure_time_ns, link.propagation_ns, tx.arrival_key.time_ns
                ),
            });
        }
        if !departures.contains(&(tx.payload, tx.departure_time_ns)) {
            return Err(CertificateCaptureError::CaptureInvariant {
                detail: format!(
                    "TailDrop upstream_tx for payload {:?} at {} ns missing in RunResult::departures",
                    tx.payload, tx.departure_time_ns
                ),
            });
        }
        writeln!(
            csv,
            "{},{},{},{},upstream_tx,{},,,,,,{},,,,{},{},{},{},,,,,,,,{},{}",
            tx.arrival_key.time_ns,
            tx.arrival_key.phase,
            tx.arrival_key.origin_node.0,
            tx.arrival_key.origin_seq,
            tx.target_node.0,
            tx.link.0,
            tx.payload.0,
            tx.flow.0,
            packet_kind_name(tx.packet_kind),
            tx.size_bytes,
            tx.departure_time_ns,
            link.propagation_ns,
        )
        .expect("writing to String cannot fail");
    }

    let packet_map: BTreeMap<PayloadId, PacketDescriptor> = result
        .resident_packets
        .iter()
        .chain(&result.observed_packets)
        .map(|packet| (packet.id, *packet))
        .collect();

    for &(node, slot) in &declared_switches {
        let state = result.switch_states.get(slot).ok_or_else(|| {
            CertificateCaptureError::CaptureInvariant {
                detail: format!("switch {node:?} has no result state at slot {slot}"),
            }
        })?;
        for (queue_slot, queue) in state.queues.iter().enumerate() {
            let queue_id = u64::try_from(queue_slot).unwrap_or(u64::MAX);
            let mut waiting_payloads: Vec<PayloadId> = queue.queue.iter().copied().collect();
            waiting_payloads.sort();
            let mut waiting_bytes: u64 = 0;
            for payload in &waiting_payloads {
                let packet = packet_map.get(payload).copied().ok_or_else(|| {
                    CertificateCaptureError::CaptureInvariant {
                        detail: format!(
                            "final waiting payload {:?} at switch {:?} queue {queue_id} missing descriptor",
                            payload, node
                        ),
                    }
                })?;
                waiting_bytes = waiting_bytes
                    .checked_add(packet.size_bytes)
                    .ok_or_else(|| CertificateCaptureError::CaptureInvariant {
                        detail: format!("final waiting byte sum overflow at switch {:?}", node),
                    })?;
                writeln!(
                    csv,
                    ",,,,final_waiting,{},{queue_id},,,,,,,,,{},{},{},{},,,,,,,,,",
                    node.0,
                    payload.0,
                    packet.flow.0,
                    packet_kind_name(packet.kind),
                    packet.size_bytes,
                )
                .expect("writing to String cannot fail");
            }
            writeln!(
                csv,
                ",,,,queue_final,{},{queue_id},,,,,,,,,,,,,,,,{},{waiting_bytes},,,,",
                node.0,
                waiting_payloads.len(),
            )
            .expect("writing to String cannot fail");
        }
        writeln!(
            csv,
            ",,,,switch_final,{},,,,,,,,,,,,,,,{},{},,,,,,",
            node.0, state.arrived_packets, state.dropped_packets
        )
        .expect("writing to String cannot fail");
    }

    Ok(csv)
}

const ECMP_HEADER: &str = "kind,time_ns,event_phase,event_origin_node,event_origin_sequence,sender_lp,egress_link,remote_target_lp,payload,flow_id,packet_kind,size_bytes,tx_complete_time_ns,tx_complete_seq,remote_arrival_time_ns,remote_arrival_seq,status,count\n";

/// Serializes the ECMP forwarding-witness certificate for LeanGuard (`days_mechanisms_check ecmp`).
pub fn ecmp_transitions_csv(
    capture: &ScalarCertificateCapture,
    result: &RunResult,
) -> Result<String, CertificateCaptureError> {
    if !capture.request.ecmp {
        return Err(CertificateCaptureError::PlaneNotCaptured { plane: "ecmp" });
    }
    let mut csv = String::from(ECMP_HEADER);

    let mut tx_starts = capture.ecmp_tx_starts.clone();
    tx_starts.sort_by_key(|row| row.key);
    for row in &tx_starts {
        writeln!(
            csv,
            "tx_start,{},{},{},{},{},{},{},{},{},{},{},{},{},{},{},,",
            row.key.time_ns,
            row.key.phase,
            row.key.origin_node.0,
            row.key.origin_seq,
            row.sender_lp.0,
            row.egress_link.0,
            row.remote_target_lp.0,
            row.payload.0,
            row.flow.0,
            packet_kind_name(row.packet_kind),
            row.size_bytes,
            row.tx_complete_time_ns,
            row.tx_complete_seq,
            row.remote_arrival_time_ns,
            row.remote_arrival_seq,
        )
        .expect("writing to String cannot fail");
    }

    let mut tx_completes = capture.ecmp_tx_completes.clone();
    tx_completes.sort_by_key(|row| row.key);
    for row in &tx_completes {
        writeln!(
            csv,
            "tx_complete,{},{},{},{},{},,,{},{},{},{},,,,,completed,",
            row.key.time_ns,
            row.key.phase,
            row.key.origin_node.0,
            row.key.origin_seq,
            row.sender_lp.0,
            row.payload.0,
            row.flow.0,
            packet_kind_name(row.packet_kind),
            row.size_bytes,
        )
        .expect("writing to String cannot fail");
    }

    let mut remote_arrivals = capture.ecmp_remote_arrivals.clone();
    remote_arrivals.sort_by_key(|row| row.key);
    for row in &remote_arrivals {
        let status = match row.disposition {
            ArrivalDisposition::Admitted => "admitted",
            ArrivalDisposition::Dropped => "dropped",
            ArrivalDisposition::Delivered => "delivered",
            ArrivalDisposition::Feedback => "feedback",
            ArrivalDisposition::Trimmed => "trimmed",
        };
        writeln!(
            csv,
            "remote_arrival,{},{},{},{},,,{},{},{},{},{},,,,,{status},",
            row.key.time_ns,
            row.key.phase,
            row.key.origin_node.0,
            row.key.origin_seq,
            row.remote_target_lp.0,
            row.payload.0,
            row.flow.0,
            packet_kind_name(row.packet_kind),
            row.size_bytes,
        )
        .expect("writing to String cannot fail");
    }

    let mut pending = capture.ecmp_pending_events.clone();
    pending.sort_by_key(|row| row.key);
    for row in &pending {
        match row.kind {
            EcmpPendingKind::TxComplete => {
                writeln!(
                    csv,
                    "pending_event,{},{},{},{},{},,,{},{},{},{},,,,,pending_tx_complete,",
                    row.key.time_ns,
                    row.key.phase,
                    row.key.origin_node.0,
                    row.key.origin_seq,
                    row.target_lp.0,
                    row.payload.0,
                    row.flow.0,
                    packet_kind_name(row.packet_kind),
                    row.size_bytes,
                )
                .expect("writing to String cannot fail");
            }
            EcmpPendingKind::RemoteArrival => {
                writeln!(
                    csv,
                    "pending_event,{},{},{},{},,,{},{},{},{},{},,,,,pending_remote_arrival,",
                    row.key.time_ns,
                    row.key.phase,
                    row.key.origin_node.0,
                    row.key.origin_seq,
                    row.target_lp.0,
                    row.payload.0,
                    row.flow.0,
                    packet_kind_name(row.packet_kind),
                    row.size_bytes,
                )
                .expect("writing to String cannot fail");
            }
        }
    }

    writeln!(
        csv,
        "summary,,,,,,,,,,,,,,,,total_departures,{}",
        result.departures.len()
    )
    .expect("writing to String cannot fail");

    Ok(csv)
}
