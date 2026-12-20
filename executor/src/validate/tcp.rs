//! The TCP admission checks the proofs rely on (`proofs/Proof/Tcp`): a receiver's held ranges,
//! a sender's segment ledger and the finite-run timer and attempt bounds. The callers in
//! `validate.rs` look the inputs up in the image and format the refusals.

use crate::tcp_ledger::Segments;
use crate::{GeneratorStatus, TcpReceiveRange};

/// A receiver state outside the canonical form the receive merge keeps.
pub(super) enum ReceiveRefusal {
    /// The in-order frontier lies beyond the flow's bytes.
    Frontier,
    /// The held range `start..end` is empty, does not lie beyond `after` with a missing byte
    /// between, or ends beyond the flow's bytes.
    Range { start: u64, end: u64, after: u64 },
}

/// RFC 9293 §3.10.7.4 holds the segments beyond RCV.NXT. Days keeps them as ranges: nonempty,
/// ascending, each beginning beyond its predecessor's end (so at least one byte is missing
/// between them and after the frontier), and within the flow's `total_bytes`.
pub(super) fn receive_ranges(
    frontier: u64,
    ranges: &[TcpReceiveRange],
    total_bytes: u64,
) -> Result<(), ReceiveRefusal> {
    if frontier > total_bytes {
        return Err(ReceiveRefusal::Frontier);
    }
    let mut previous_end = frontier;
    let mut index = 0;
    while index < ranges.len() {
        let range = ranges[index];
        if range.start <= previous_end || range.start >= range.end || range.end > total_bytes {
            return Err(ReceiveRefusal::Range {
                start: range.start,
                end: range.end,
                after: previous_end,
            });
        }
        previous_end = range.end;
        index += 1;
    }
    Ok(())
}

/// A segment ledger that does not tile the sent and unacknowledged bytes.
pub(super) enum LedgerGap {
    /// No recorded segment starts at the given sequence, or the segment there runs past the
    /// next sequence to send.
    Missing(u64),
    /// The segment at the given sequence ends beyond the 64-bit sequence space.
    Overflow(u64),
}

/// RFC 9293 §3.3.1: the bytes from SND.UNA to SND.NXT are sent and unacknowledged, so the
/// retransmission queue must hold them. From `highest_ack`, consecutive recorded segments must
/// tile every byte up to `next_sequence`; a segment at or after `next_sequence` (a scheduled
/// send) is not part of the check.
pub(super) fn ledger_cover<S: Segments>(
    segments: Option<&S>,
    highest_ack: u64,
    next_sequence: u64,
) -> Result<(), LedgerGap> {
    let mut expected = highest_ack;
    if let Some(segments) = segments {
        expected = tile(segments, highest_ack, highest_ack, next_sequence)?;
    }
    if expected != next_sequence {
        return Err(LedgerGap::Missing(expected));
    }
    Ok(())
}

/// The end of the run of consecutive segments that starts at `expected`, reading the recorded
/// segments from `from` below `next_sequence` in order.
fn tile<S: Segments>(
    segments: &S,
    mut from: u64,
    mut expected: u64,
    next_sequence: u64,
) -> Result<u64, LedgerGap> {
    while let Some((sequence, packet)) = segments.first_from(from) {
        if sequence >= next_sequence {
            return Ok(expected);
        }
        if sequence != expected {
            return Err(LedgerGap::Missing(expected));
        }
        expected = sequence
            .checked_add(packet.size_bytes)
            .ok_or(LedgerGap::Overflow(sequence))?;
        if expected > next_sequence {
            return Err(LedgerGap::Missing(sequence));
        }
        from = sequence + 1;
    }
    Ok(expected)
}

/// From the earliest pending event through the inclusive stop, the serialized return link
/// allows one runtime ACK per instant, and each `extra` imported trigger one more. Without a
/// pending event within the stop there is none.
pub(super) fn trigger_bound(stop_time_ns: u64, first_ns: Option<u64>, extra: u64) -> Option<u64> {
    let Some(first_ns) = first_ns else {
        return Some(0);
    };
    (stop_time_ns - first_ns)
        .checked_add(1)
        .and_then(|instants| instants.checked_add(extra))
}

/// The retransmission timers a sender can still install: none once it is finished, stopped or
/// fully acknowledged, or while its scheduled send lies beyond the stop; otherwise at most one
/// per trigger.
pub(super) fn install_bound(
    status: GeneratorStatus,
    departure_time_ns: u64,
    stop_time_ns: u64,
    highest_ack: u64,
    total_bytes: u64,
    triggers: Option<u64>,
) -> Option<u64> {
    if matches!(status, GeneratorStatus::Finished | GeneratorStatus::Stopped)
        || highest_ack >= total_bytes
        || status == GeneratorStatus::Scheduled && departure_time_ns > stop_time_ns
    {
        return Some(0);
    }
    triggers
}

/// Each trigger can add one window-limited fragment and one retransmission to the `remaining`
/// nominal segments.
pub(super) fn attempt_bound(remaining: u64, triggers: Option<u64>) -> Option<u64> {
    triggers
        .and_then(|count| count.checked_mul(2))
        .and_then(|extra| remaining.checked_add(extra))
}
