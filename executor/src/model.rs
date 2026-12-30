//! Closed model choices supported by the v1 simulation image.

use std::collections::BTreeMap;

use num_bigint::BigUint;
use num_rational::Ratio;

use crate::{EventKind, PayloadId};

/// Semantic role of a logical process in the heterogeneous image.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum NodeKind {
    Host = 0,
    Switch = 1,
}

/// Exact nonnegative rational used by the WFQ semantic state.
///
/// Both components are arbitrary-precision integers. Normal construction keeps the denominator
/// positive and reduces the fraction without floating-point rounding; image validation rejects
/// malformed `Ratio::new_raw` values with a zero denominator.
pub type ExactRational = Ratio<BigUint>;

/// Mutable exact state of one Weighted Fair Queue.
///
/// `virtual_time` and `finish_times` are normalized by the queue's link rate. This removes the
/// common `rate_bps` denominator from packet finish increments while retaining the exact
/// mathematical ordering of the legacy recurrence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WfqSchedulerState<Tags = BTreeMap<PayloadId, ExactRational>, Fraction = ExactRational> {
    pub weights: Vec<u64>,
    pub virtual_time: Fraction,
    pub last_updated_ns: u64,
    pub finish_times: Vec<Fraction>,
    /// Queued plus in-service packets by class, matching legacy active-set accounting.
    pub active_packets: Vec<u64>,
    /// Finish tags for waiting plus in-service packets. Selection retains the chosen packet's tag
    /// until completion so checkpoint validation can close its class finish history exactly.
    pub packet_finish_times: Tags,
}

/// Mutable exact state of one Deficit Round Robin scheduler.
///
/// Quanta and deficits are bytes. The cursor stays on the last class served.
/// Starting on the last index makes class zero the first to receive a quantum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DrrSchedulerState {
    pub quanta_bytes: Vec<u64>,
    pub deficits_bytes: Vec<u64>,
    pub current_class: u64,
}

impl DrrSchedulerState {
    /// Convert relative weights to byte quanta, checking the product before division.
    // An explicit match keeps Option's Try implementation out of the extraction.
    #[allow(clippy::question_mark)]
    pub fn from_weights(mut weights: Vec<u64>) -> Option<Self> {
        let mut minimum = u64::MAX;
        let mut i = 0;
        while i < weights.len() {
            if weights[i] < minimum {
                minimum = weights[i];
            }
            i += 1;
        }
        if weights.is_empty() {
            return None;
        }
        let mut i = 0;
        while i < weights.len() {
            match 1_500_u64
                .checked_mul(weights[i])
                .and_then(|bytes| bytes.checked_div(minimum))
            {
                Some(quantum) => weights[i] = quantum,
                None => return None,
            }
            i += 1;
        }
        Some(Self::new(weights))
    }

    pub fn new(quanta_bytes: Vec<u64>) -> Self {
        Self {
            deficits_bytes: vec![0; quanta_bytes.len()],
            current_class: (quanta_bytes.len() as u64).saturating_sub(1),
            quanta_bytes,
        }
    }
}

/// Mutable exact state of one packet-count Weighted Round Robin scheduler.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WrrSchedulerState {
    pub weights: Vec<u64>,
    pub packets_sent_in_round: Vec<u64>,
    pub current_class: u64,
}

impl WrrSchedulerState {
    pub fn new(weights: Vec<u64>) -> Self {
        Self {
            packets_sent_in_round: vec![0; weights.len()],
            weights,
            current_class: 0,
        }
    }
}

/// At enqueue, the Kmin/Kmax/Pmax ramp uses the instantaneous byte depth to decide whether to
/// mark a packet. See [`crate::ecn_ramp`] for the integer arithmetic and stateless draw. Setting
/// `kmin_bytes == kmax_bytes` and `pmax = 1` gives a step function.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcnRampPolicy {
    /// Tail drop: an arrival whose post-admission byte depth exceeds this is dropped.
    pub capacity_bytes: u64,
    pub kmin_bytes: u64,
    pub kmax_bytes: u64,
    /// `Pmax = pmax_numerator / pmax_denominator`, in lowest terms, `0 < Pmax <= 1`.
    pub pmax_numerator: u64,
    pub pmax_denominator: u64,
}

/// Queue capacity is tested on arrival. The ramp runs at the selected mark point.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum DropMarkPolicy {
    /// Tail drop at the queue's packet capacity (`SwitchQueueState::queue_capacity_packets`).
    #[default]
    TailDrop,
    /// ECN marking on the ramp, with tail drop at its byte capacity (`crate::ecn_ramp`).
    EcnRamp(EcnRampPolicy),
    /// Same capacity and draw, using the bytes behind the packet at service start.
    EcnRampAtDeparture(EcnRampPolicy),
}

impl WfqSchedulerState {
    pub fn new(weights: Vec<u64>) -> Self {
        crate::scalar::wfq::initial::<crate::scalar::wfq::Exact, _>(weights)
    }
}

/// Scheduling discipline and discipline-owned state for a node-owned queue.
///
/// Admission/marking is an orthogonal closed selector in `SwitchQueueState::drop_mark`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SchedulerKind<Fair = WfqSchedulerState> {
    Fifo,
    StaticPriority { priorities: Vec<u64> },
    WeightedFairQueue(Fair),
    DeficitRoundRobin(DrrSchedulerState),
    WeightedRoundRobin(WrrSchedulerState),
}

impl<Fair> SchedulerKind<Fair> {
    /// The same service table drives live placement and the checkpoint certificate.
    #[inline]
    pub(crate) fn sp_priorities(&self) -> Option<&[u64]> {
        match self {
            Self::StaticPriority { priorities } => Some(priorities),
            _ => None,
        }
    }
}

impl SchedulerKind {
    pub fn static_priority(priorities: Vec<u64>) -> Self {
        Self::StaticPriority { priorities }
    }

    pub fn weighted_fair_queue(weights: Vec<u64>) -> Self {
        Self::WeightedFairQueue(WfqSchedulerState::new(weights))
    }

    pub fn deficit_round_robin(quanta_bytes: Vec<u64>) -> Self {
        Self::DeficitRoundRobin(DrrSchedulerState::new(quanta_bytes))
    }

    pub fn weighted_round_robin(weights: Vec<u64>) -> Self {
        Self::WeightedRoundRobin(WrrSchedulerState::new(weights))
    }

    /// Stable device-facing tag shared by the Metal and CUDA scheduler planes.
    pub const fn code(&self) -> u8 {
        match self {
            Self::Fifo => 0,
            Self::StaticPriority { .. } => 1,
            Self::WeightedFairQueue(_) => 2,
            Self::DeficitRoundRobin(_) => 3,
            Self::WeightedRoundRobin(_) => 4,
        }
    }

    pub const fn label(&self) -> &'static str {
        match self {
            Self::Fifo => "FIFO",
            Self::StaticPriority { .. } => "SP",
            Self::WeightedFairQueue(_) => "WFQ",
            Self::DeficitRoundRobin(_) => "DRR",
            Self::WeightedRoundRobin(_) => "WRR",
        }
    }
}

/// Symbolic transition selected by `(NodeKind, EventKind)`.
///
/// This enum defines the closed dispatch shape only. It contains no callback or handler body.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransitionHandler {
    HostPacketArrival = 0,
    HostTxReady = 1,
    HostTxComplete = 2,
    HostRemoteArrival = 3,
    SwitchTxReady = 4,
    SwitchTxComplete = 5,
    SwitchRemoteArrival = 6,
    HostRetransmissionTimeout = 7,
    HostPacingTimer = 8,
}

/// Resolves a role/event pair to its supported v1 transition handler.
///
/// A precomputed `PacketArrival` is host injection and is therefore rejected for switches.
/// Image validation checks event targets against this table.
pub const fn resolve_transition(
    node_kind: NodeKind,
    event_kind: EventKind,
) -> Option<TransitionHandler> {
    match (node_kind, event_kind) {
        (NodeKind::Host, EventKind::PacketArrival) => Some(TransitionHandler::HostPacketArrival),
        (NodeKind::Host, EventKind::TxReady) => Some(TransitionHandler::HostTxReady),
        (NodeKind::Host, EventKind::TxComplete) => Some(TransitionHandler::HostTxComplete),
        (NodeKind::Host, EventKind::RemoteArrival) => Some(TransitionHandler::HostRemoteArrival),
        (NodeKind::Host, EventKind::RetransmissionTimeout) => {
            Some(TransitionHandler::HostRetransmissionTimeout)
        }
        (NodeKind::Host, EventKind::PacingTimer) => Some(TransitionHandler::HostPacingTimer),
        (NodeKind::Switch, EventKind::PacketArrival) => None,
        (NodeKind::Switch, EventKind::TxReady) => Some(TransitionHandler::SwitchTxReady),
        (NodeKind::Switch, EventKind::TxComplete) => Some(TransitionHandler::SwitchTxComplete),
        (NodeKind::Switch, EventKind::RemoteArrival) => {
            Some(TransitionHandler::SwitchRemoteArrival)
        }
        (NodeKind::Switch, EventKind::RetransmissionTimeout) => None,
        (NodeKind::Switch, EventKind::PacingTimer) => None,
    }
}
