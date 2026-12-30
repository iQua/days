//! Where a switch sets the ECN mark: when a packet joins an egress queue, or when it leaves.
//!
//! The mark at departure follows Ultra Ethernet Specification 1.1 §§3.6.4.1 and 3.6.13.
//! `proofs/Proof/Queue/MarkAtDeparture.lean` states the rule. The ramp and the draw are those of
//! [`crate::ecn_ramp`], and a packet draws at most once in each queue.

use crate::EcnRampPolicy;
use crate::ecn_ramp::{EcnRampAction, ecn_ramp_decision};

/// The key `ecn_mark` of `[switch]`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum MarkPoint {
    #[default]
    Arrival,
    Departure,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MarkRefusal {
    /// Without a ramp there are no marks.
    NoRamp,
    /// Link credits stay with the mark at arrival.
    LinkCredits,
}

/// The checks of `ecn_mark`. `ramp`: the switches have a ramp of marks.
pub const fn refusal(point: MarkPoint, ramp: bool, credits: bool) -> Option<MarkRefusal> {
    match point {
        MarkPoint::Arrival => None,
        MarkPoint::Departure if !ramp => Some(MarkRefusal::NoRamp),
        MarkPoint::Departure if credits => Some(MarkRefusal::LinkCredits),
        MarkPoint::Departure => None,
    }
}

/// The arrival at a queue that marks at departure: only the capacity counts. A kept packet joins as
/// it came, and nothing is drawn.
#[inline]
pub fn arriving(policy: &EcnRampPolicy, queued_bytes: u64, size_bytes: u64) -> EcnRampAction {
    ecn_ramp_decision(policy, queued_bytes, size_bytes, false, || 0)
}

/// The departure of a packet that the discipline has chosen and taken out, from the bytes that still
/// wait `behind` it. The packet itself does not count. Never a drop, because a queue holds no more
/// than its capacity.
#[inline]
pub fn leaving(
    policy: &EcnRampPolicy,
    behind_bytes: u64,
    ecn_capable: bool,
    draw: impl FnOnce() -> u64,
) -> EcnRampAction {
    ecn_ramp_decision(policy, behind_bytes, 0, ecn_capable, draw)
}
