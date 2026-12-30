//! Packet trimming (R31). A switch that has no room for a data packet cuts it down to its headers
//! and sends these on in a class of their own, `high`, together with the packets without data. The
//! receiver answers with a NACK that names the packet, and the sender sends it again.
//!
//! Follows Ultra Ethernet Specification 1.1 (October 2026) §§3.5.8.2, 3.5.12.7, 3.5.15, 3.6.12 and
//! 4.1. `proofs/Proof/Trim/Spec.lean` states the rules and the differences from the source.
//!
//! A repair is that of selective recovery ([`crate::roce_selective::apply_selective_nack`]), and a
//! blocked path that of spraying ([`crate::spray::feedback_penalize`]).

use std::collections::VecDeque;

use crate::ecn_ramp::EcnRampAction;
use crate::roce_selective::{
    RoceSelectiveReceiverState, RoceSelectiveSenderState, ring_test, size_of_ord,
};
use crate::{
    PayloadId, RoceDataHeader, RoceNackReason, RoceSelectiveNackHeader, RoceTrimmedHeader,
};

/// The smallest Ethernet frame. It holds the headers of Ethernet, IPv4 and the transport.
pub const MIN_TRIM_SIZE_BYTES: u64 = 64;

/// `[switch.trim]`, for every egress queue of every switch.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TrimConfig {
    /// The size of a trimmed packet.
    pub size_bytes: u64,
    /// With a trimmed packet, the class `high` holds at most this.
    pub trimmed_capacity_bytes: u64,
    /// With a packet without data, the class `high` holds at most this.
    pub control_capacity_bytes: u64,
}

/* =========================================================================
 * Admission of a scenario
 * ========================================================================= */

/// What the rest of an image must tell for [`refusal`]. `validate::trim::facts` reads it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TrimScenario {
    /// Some link has PFC or credits.
    pub lossless: bool,
    /// Some switch has the discipline WFQ.
    pub weighted_fair: bool,
    /// Some pair with selective recovery has the controller DCQCN.
    pub dcqcn: bool,
    /// Some data queue has no limit (`capacity = 0` without a ramp).
    pub unlimited_data: bool,
    /// The smallest byte capacity of a data queue with a ramp of marks.
    pub ramp_capacity_bytes: Option<u64>,
    /// The smallest packet size of a pair with selective recovery. `None` without such a pair.
    pub smallest_trimmable_bytes: Option<u64>,
    /// The largest data packet of all flows.
    pub largest_data_bytes: u64,
    /// The largest packet without data of all flows.
    pub largest_control_bytes: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TrimRefusal {
    /// Queues that lose no packet trim none.
    LosslessLinks,
    /// The clock of WFQ assumes the whole link, and the class `high` takes a part of it.
    WeightedFairQueue,
    /// No sender could use a trimmed packet.
    NoSelectivePair,
    /// DCQCN reads marks only, so a trim would not slow it down.
    DcqcnPair,
    /// The headers do not fit.
    SizeTooSmall,
    /// Trimming would not make the packets of some pair smaller.
    SizeNotSmaller,
    /// Without a limit nothing is ever trimmed.
    UnlimitedData,
    /// Some data packet would not fit even into an empty queue.
    DataNeverFits,
    /// No trimmed packet would ever fit.
    TrimmedNeverFits,
    /// The limit of packets without data is below that of trimmed packets or below the largest
    /// such packet.
    ControlTooSmall,
}

/// The checks of `[switch.trim]`, in the order of the specification. Its last one, a limit above
/// `2^64 - 1`, cannot fail here.
pub fn refusal(scenario: &TrimScenario, config: &TrimConfig) -> Option<TrimRefusal> {
    if scenario.lossless {
        return Some(TrimRefusal::LosslessLinks);
    }
    if scenario.weighted_fair {
        return Some(TrimRefusal::WeightedFairQueue);
    }
    let Some(smallest) = scenario.smallest_trimmable_bytes else {
        return Some(TrimRefusal::NoSelectivePair);
    };
    if scenario.dcqcn {
        return Some(TrimRefusal::DcqcnPair);
    }
    if config.size_bytes < MIN_TRIM_SIZE_BYTES {
        return Some(TrimRefusal::SizeTooSmall);
    }
    if smallest <= config.size_bytes {
        return Some(TrimRefusal::SizeNotSmaller);
    }
    if scenario.unlimited_data {
        return Some(TrimRefusal::UnlimitedData);
    }
    if let Some(capacity) = scenario.ramp_capacity_bytes {
        if capacity < scenario.largest_data_bytes {
            return Some(TrimRefusal::DataNeverFits);
        }
    }
    if config.trimmed_capacity_bytes < config.size_bytes {
        return Some(TrimRefusal::TrimmedNeverFits);
    }
    if config.control_capacity_bytes < config.trimmed_capacity_bytes
        || config.control_capacity_bytes < scenario.largest_control_bytes
    {
        return Some(TrimRefusal::ControlTooSmall);
    }
    None
}

/* =========================================================================
 * The switch
 * ========================================================================= */

/// The class `high` of one egress port: trimmed packets and packets without data, in the order of
/// arrival. The data waits in the port's own queue, whose limits count data only.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TrimQueueState {
    pub config: TrimConfig,
    pub high: VecDeque<PayloadId>,
    /// The bytes that wait in `high`.
    pub high_bytes: u64,
    /// The packets that this port trimmed and kept.
    pub trimmed_packets: u64,
}

impl TrimQueueState {
    pub fn new(config: TrimConfig) -> Self {
        Self {
            config,
            high: VecDeque::default(),
            high_bytes: 0,
            trimmed_packets: 0,
        }
    }
}

/// A packet that arrives at a port with trimming.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TrimArrival {
    /// Data that no switch has trimmed yet.
    Data {
        /// What tail drop or the ramp decides from the data that waits.
        decision: EcnRampAction,
        /// The packet belongs to a pair with selective recovery. Read only if `decision` is a drop.
        trimmable: bool,
    },
    /// Data that an earlier switch trimmed.
    Trimmed,
    /// A packet without data: ACK, NACK or CNP.
    Control,
}

/// What becomes of an arrival. [`arrive`] has done all that concerns the class `high`; the caller
/// does the rest.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TrimOutcome {
    /// The packet joins the data queue as it came.
    Queued,
    /// The packet joins the data queue with a mark.
    Marked,
    /// The packet waits in `high` as it came.
    High,
    /// The packet waits in `high`. It now has this size and the kind of [`trimmed_header`], and
    /// keeps its mark.
    Trimmed { size_bytes: u64 },
    /// The packet is gone.
    Dropped,
}

/// A packet joins the class `high` if it then holds at most `limit` bytes.
fn join_high(port: &mut TrimQueueState, payload: PayloadId, size_bytes: u64, limit: u64) -> bool {
    if size_bytes > limit || port.high_bytes > limit - size_bytes {
        return false;
    }
    port.high.push_back(payload);
    port.high_bytes += size_bytes;
    true
}

/// One arrival. A trimmed packet and a packet without data go to `high`: never trimmed (again) and
/// never marked. Data meets the usual decision of its queue. If this is a drop, trimmable data is
/// cut down and goes to `high`.
pub fn arrive(
    port: &mut TrimQueueState,
    payload: PayloadId,
    size_bytes: u64,
    arrival: TrimArrival,
) -> TrimOutcome {
    match arrival {
        TrimArrival::Trimmed => {
            let limit = port.config.trimmed_capacity_bytes;
            if join_high(port, payload, size_bytes, limit) {
                TrimOutcome::High
            } else {
                TrimOutcome::Dropped
            }
        }
        TrimArrival::Control => {
            let limit = port.config.control_capacity_bytes;
            if join_high(port, payload, size_bytes, limit) {
                TrimOutcome::High
            } else {
                TrimOutcome::Dropped
            }
        }
        TrimArrival::Data {
            decision,
            trimmable,
        } => match decision {
            EcnRampAction::Enqueue => TrimOutcome::Queued,
            EcnRampAction::Mark => TrimOutcome::Marked,
            EcnRampAction::Drop => {
                if !trimmable {
                    return TrimOutcome::Dropped;
                }
                // A packet that is already smaller keeps its length.
                let size_bytes = if size_bytes < port.config.size_bytes {
                    size_bytes
                } else {
                    port.config.size_bytes
                };
                let limit = port.config.trimmed_capacity_bytes;
                if !join_high(port, payload, size_bytes, limit) {
                    return TrimOutcome::Dropped;
                }
                // The caller counts every arrival with a check, and a trim is one of them.
                port.trimmed_packets = port.trimmed_packets.wrapping_add(1);
                TrimOutcome::Trimmed { size_bytes }
            }
        },
    }
}

/// The next packet of an idle port, if one waits in `high`. Only without one does the discipline of
/// the port choose a data packet, and only then does its state change.
#[inline]
pub fn next_high(port: &TrimQueueState) -> Option<PayloadId> {
    port.high.front().copied()
}

/// Takes the packet of [`next_high`], of `size_bytes`, out of `high`. `None` and no change if none
/// waits or fewer bytes do, which no run reaches.
pub fn take_high(port: &mut TrimQueueState, size_bytes: u64) -> Option<PayloadId> {
    if size_bytes > port.high_bytes {
        return None;
    }
    let payload = port.high.pop_front();
    if payload.is_some() {
        port.high_bytes -= size_bytes;
    }
    payload
}

/* =========================================================================
 * Packets
 * ========================================================================= */

/// What stays of a data packet. `last_hop`: the link of the port that trims it ends at a host.
pub const fn trimmed_header(data: RoceDataHeader, last_hop: bool) -> RoceTrimmedHeader {
    RoceTrimmedHeader {
        psn: data.psn,
        sent_time_ns: data.sent_time_ns,
        retransmission: data.retransmission,
        last_hop,
    }
}

/* =========================================================================
 * The receiver and the sender
 * ========================================================================= */

/// The receiver's answer to a trimmed packet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TrimmedAnswer {
    /// No packet of the flow begins at this PSN.
    Invalid,
    /// The packet lies outside the reorder window: no NACK (Table 3-66).
    Silent,
    /// One NACK, at once. It takes the path choice of the packet with it, as an ACK does.
    Nack(RoceSelectiveNackHeader),
}

/// The window of [`crate::roce_selective::receive_selective`].
const fn outside_window(expected_ord: u64, window: u64, ord: u64) -> bool {
    if ord >= expected_ord {
        ord - expected_ord >= window
    } else {
        expected_ord - ord > window
    }
}

/// A trimmed packet at its receiver, with its mark `ce`. It is not delivered, it changes no state
/// and gives a collective no bytes. A copy of a packet that is there gets a NACK too, and the sender
/// ignores it.
#[allow(clippy::manual_is_multiple_of)] // The proofs have no model of `is_multiple_of`.
pub fn answer_trimmed(
    receiver: &RoceSelectiveReceiverState,
    packet: RoceTrimmedHeader,
    ce: bool,
) -> TrimmedAnswer {
    let mtu = receiver.mtu_bytes;
    let total = receiver.total_bytes;
    if mtu == 0 || packet.psn >= total || packet.psn % mtu != 0 {
        return TrimmedAnswer::Invalid;
    }
    let ord = packet.psn / mtu;
    if outside_window(receiver.expected_ord, receiver.reorder_packets as u64, ord) {
        return TrimmedAnswer::Silent;
    }
    TrimmedAnswer::Nack(RoceSelectiveNackHeader {
        acknowledgment: packet.psn,
        echoed_sent_time_ns: packet.sent_time_ns,
        // The size before the trim. Lowering bounds the MTU by `u32::MAX`.
        acknowledged_bytes: size_of_ord(mtu, total, ord) as u32,
        ce_echo: ce,
        reason: if packet.last_hop {
            RoceNackReason::TrimmedLastHop
        } else {
            RoceNackReason::Trimmed
        },
        retransmission: packet.retransmission,
    })
}

/// Whether a NACK reports the path choice that it carries as congested (`OnNACK`, §3.6.12.3): with
/// a trim before the last hop always, else with a mark. Never for a packet that is not on its way.
///
/// The sender asks this first, then its controller reads the NACK, then
/// [`crate::roce_selective::apply_selective_nack`] queues the repair, which chooses its path when it
/// leaves.
pub fn blames_path(
    mtu_bytes: u64,
    sender: &RoceSelectiveSenderState,
    nack: &RoceSelectiveNackHeader,
) -> bool {
    if mtu_bytes == 0 {
        return false;
    }
    let ord = nack.acknowledgment / mtu_bytes;
    if ord < sender.una_ord || ord >= sender.high_ord || ring_test(&sender.acked, ord) {
        return false;
    }
    match nack.reason {
        RoceNackReason::Trimmed => true,
        RoceNackReason::TrimmedLastHop | RoceNackReason::Missing => nack.ce_echo,
    }
}
