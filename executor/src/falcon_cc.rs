//! The congestion control of Falcon (R45): Swift, with the events of a transport that repairs
//! single packets.
//!
//! The windows, their time markers and the delay target are those of `crate::swift`, and this file
//! calls them there. Its own rules follow `Control` in `proofs/Proof/Falcon/Spec.lean`:
//!
//! * `ncwnd` never falls below one packet, whatever the least `fcwnd` is.
//! * The gap between two packets follows from `fcwnd` alone.
//! * Each packet that is found lost is one event, with the number of its own repetitions.
//!
//! The state is a [`SwiftGenerator`]. Its sequence numbers and the deadline of its timer stay 0:
//! a Falcon sender has a timer for each packet (`crate::falcon_window`).

use crate::SwiftGenerator;
use crate::swift::{
    SWIFT_Q16, SWIFT_RETRANSMIT_LIMIT, SWIFT_RETRANSMIT_TIMEOUT_SCALAR, SwiftScaleTable,
    clamp_u128_to_u64, compute_fabric_window, compute_ipg, compute_nic_resource_nack,
    compute_nic_window, ema_update_u64, fabric_delay_target, has_rtt_elapsed,
};

/// What an ACK or NACK tells the congestion control (Falcon Table 24).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FalconReplyEvent {
    /// The NACK for a full receive buffer.
    pub nack: bool,
    pub rtt_ns: u64,
    pub delay_ns: u64,
    pub rx_level: u8,
    /// Packets that are acknowledged for the first time.
    pub packets_acked: u64,
    pub now_ns: u64,
}

/// What Protective Load Balancing reads at one acknowledgment. These are the four numbers of
/// `plb::AckEvent`, under the same names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FalconPlbEvent {
    pub packets_acked: u64,
    /// With the sample of this acknowledgment.
    pub smoothed_delay_ns: u64,
    /// For the window before this acknowledgment.
    pub delay_target_ns: u64,
    /// The lesser of the two windows before this acknowledgment, Q16.16.
    pub old_window_q16: u64,
}

/// The gap below a window of one packet. One that does not fit is longer than any run.
// Aeneas has no model of `unwrap_or` on a `Result`.
#[allow(clippy::manual_unwrap_or)]
pub fn pace_ns(fcwnd_q16: u64, rtt_ns: u64) -> u64 {
    match compute_ipg(fcwnd_q16, rtt_ns) {
        Ok(gap) => gap,
        Err(_) => u64::MAX,
    }
}

/// What PLB will read once this ACK is handled. Call it before [`on_reply_event`].
pub fn plb_event(
    control: &SwiftGenerator,
    table: &SwiftScaleTable,
    event: FalconReplyEvent,
) -> FalconPlbEvent {
    FalconPlbEvent {
        packets_acked: event.packets_acked,
        smoothed_delay_ns: smoothed(control, control.smoothed_delay_ns, event.delay_ns),
        delay_target_ns: fabric_delay_target(control, table),
        old_window_q16: if control.fcwnd_q16 <= control.ncwnd_q16 {
            control.fcwnd_q16
        } else {
            control.ncwnd_q16
        },
    }
}

/// The first sample counts alone.
#[inline(always)]
fn smoothed(control: &SwiftGenerator, old: u64, sample: u64) -> u64 {
    if control.has_sample {
        ema_update_u64(old, sample, control.ema_q16)
    } else {
        sample
    }
}

/// An ACK or NACK: `ProcessAckNackCommon`, and for a NACK `ProcessNackResourceExhaustion`
/// (Falcon §10.3.1, §10.3.3).
pub fn on_reply_event(
    control: &mut SwiftGenerator,
    table: &SwiftScaleTable,
    event: FalconReplyEvent,
) {
    let smoothed_rtt_ns = smoothed(control, control.smoothed_rtt_ns, event.rtt_ns);
    let smoothed_delay_ns = smoothed(control, control.smoothed_delay_ns, event.delay_ns);
    let fabric = compute_fabric_window(
        control,
        table,
        smoothed_delay_ns,
        event.rtt_ns,
        event.now_ns,
        event.packets_acked,
    );
    // The rules for `ncwnd` are those of Swift with one packet as the least window.
    let least_q16 = control.min_cwnd_q16;
    control.min_cwnd_q16 = SWIFT_Q16;
    let nic = if event.nack {
        compute_nic_resource_nack(control, event.rtt_ns, event.now_ns)
    } else {
        compute_nic_window(control, event.rx_level, event.rtt_ns, event.now_ns)
    };
    control.min_cwnd_q16 = least_q16;
    control.fcwnd_q16 = fabric.fcwnd_q16;
    control.fabric_marker_ns = fabric.fabric_marker_ns;
    control.ncwnd_q16 = nic.ncwnd_q16;
    control.ncwnd_direction = nic.ncwnd_direction;
    control.nic_marker_ns = nic.nic_marker_ns;
    control.inter_packet_gap_ns = pace_ns(fabric.fcwnd_q16, event.rtt_ns);
    control.has_sample = true;
    control.smoothed_rtt_ns = smoothed_rtt_ns;
    control.smoothed_delay_ns = smoothed_delay_ns;
}

/// One packet is found lost for the `count`-th time: `ProcessRetransmit` (Falcon §10.3.2).
///
/// The first time cuts `fcwnd`, at most once per smoothed RTT. From the limit on, `fcwnd` is at its
/// least value.
pub fn on_repeat(control: &mut SwiftGenerator, count: u64, now_ns: u64) {
    let guard_ns = if control.has_sample {
        control.smoothed_rtt_ns
    } else {
        control.rto_ns
    };
    if count == 1 && has_rtt_elapsed(control.fabric_marker_ns, now_ns, guard_ns) {
        let kept = SWIFT_Q16 as u128 - control.max_cut_q16 as u128;
        control.fcwnd_q16 = clamp_u128_to_u64(
            control.fcwnd_q16 as u128 * kept / SWIFT_Q16 as u128,
            control.min_cwnd_q16,
            control.max_cwnd_packets * SWIFT_Q16,
        );
        control.fabric_marker_ns = now_ns;
    } else if count >= SWIFT_RETRANSMIT_LIMIT as u64 {
        control.fcwnd_q16 = control.min_cwnd_q16;
        control.fabric_marker_ns = now_ns;
    }
    control.inter_packet_gap_ns = pace_ns(control.fcwnd_q16, control.smoothed_rtt_ns);
    let rto_ns = SWIFT_RETRANSMIT_TIMEOUT_SCALAR * control.smoothed_rtt_ns;
    control.rto_ns = if rto_ns >= control.min_rto_ns {
        rto_ns
    } else {
        control.min_rto_ns
    };
}
