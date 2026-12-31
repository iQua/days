//! The TCP admission checks the proofs rely on (`proofs/Proof/Tcp`): a receiver's held ranges,
//! a sender's segment ledger and the finite-run timer and attempt bounds. The callers in
//! `validate.rs` look the inputs up in the image and format the refusals.

use crate::tcp::{CUBIC_MAX_WINDOW_SCALED as MAX, CUBIC_WINDOW_SCALE as SCALE};
use crate::tcp_ledger::Segments;
use crate::{GeneratorStatus, TcpCongestionControl, TcpReceiveRange};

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

/// Include only instants the executor may pop, returning the same decision
/// for charging a preloaded ACK to this run.
#[inline]
pub(super) fn include_instant(first: &mut Option<u64>, time: u64, stop: u64) -> bool {
    if time > stop {
        return false;
    }
    *first = Some(match *first {
        Some(old) => old.min(time),
        None => time,
    });
    true
}

/// An ACK occupies a serialized slot if the transmission predates the first
/// pending instant or the image contains its exact completion sibling.
pub(super) fn serialized(
    arrival: crate::Event,
    propagation: u64,
    first: u64,
    lookup: impl FnOnce(crate::EventKey) -> Option<crate::Event>,
) -> bool {
    let completion = arrival.key.time_ns.saturating_sub(propagation);
    if completion <= first {
        return true;
    }
    let Some(origin_seq) = arrival.key.origin_seq.checked_sub(1) else {
        return false;
    };
    let key = crate::EventKey {
        time_ns: completion,
        phase: crate::event_phase(crate::EventKind::TxComplete),
        origin_node: arrival.key.origin_node,
        origin_seq,
    };
    match lookup(key) {
        Some(sibling) => {
            sibling.kind == crate::EventKind::TxComplete && sibling.payload == arrival.payload
        }
        None => false,
    }
}

pub(super) fn triggers(
    stop: u64,
    first: Option<u64>,
    generator: &crate::FlowGeneratorState,
    lookup: impl FnOnce(crate::FlowId) -> super::PreloadedTcpAcks,
) -> Option<u64> {
    let counts = lookup(generator.flow);
    trigger_bound(
        stop,
        first,
        counts.extra_triggers(generator.next_emission.status),
    )
}

pub(super) enum TimerRefusal {
    Installations,
    Generation(u64),
}

pub(super) fn capacity(
    tcp: &crate::TcpGenerator,
    emission: crate::ScheduledEmission,
    stop: u64,
    triggers: Option<u64>,
) -> Result<(), TimerRefusal> {
    let count = install_bound(
        emission.status,
        emission.departure_time_ns,
        stop,
        tcp.highest_ack,
        tcp.total_bytes,
        triggers,
    )
    .ok_or(TimerRefusal::Installations)?;
    if tcp.timer_generation.checked_add(count).is_none() {
        return Err(TimerRefusal::Generation(count));
    }
    Ok(())
}

pub(super) fn remaining(total: u64, next: u64, mss: u64) -> u64 {
    let bytes = total - next;
    if bytes == 0 { 0 } else { 1 + (bytes - 1) / mss }
}

pub(super) fn consistent(
    tcp: &crate::TcpGenerator,
    feedback: &crate::GeneratorFeedbackState,
) -> bool {
    tcp.highest_ack <= tcp.next_sequence
        && tcp.bytes_in_flight == tcp.next_sequence - tcp.highest_ack
        && feedback.outstanding_bytes == tcp.bytes_in_flight
        && feedback.unacknowledged_bytes == tcp.bytes_in_flight
}

/// The flow has bytes to send, and its segments and ACKs have a size.
pub(super) const fn positive_sizes(tcp: &crate::TcpGenerator) -> bool {
    tcp.total_bytes != 0 && tcp.mss_bytes != 0 && tcp.ack_size_bytes != 0
}

/// The receiver sends ACKs of the size that the sender's flow declares.
pub(super) const fn acked_by(tcp: &crate::TcpGenerator, bytes: u64) -> bool {
    tcp.ack_size_bytes == bytes
}

/// The sender cuts segments of the size that its congestion controller counts in.
pub(super) const fn one_mss(tcp: &crate::TcpGenerator) -> bool {
    tcp.mss_bytes == control_mss(tcp.control)
}

/// Both the timeout of the sender and that of its timer are positive.
pub(super) fn positive_timeouts(tcp: &crate::TcpGenerator) -> bool {
    if tcp.rto_ns == 0 {
        return false;
    }
    match tcp.active_timer {
        Some(timer) => timer.rto_ns != 0,
        None => true,
    }
}

pub(super) enum EmittedRefusal {
    BeyondTotal,
    Sequence,
}

/// Check how much the sender has sent, and return the packets that it has left to send.
pub(super) fn emitted(bytes: u64, tcp: &crate::TcpGenerator) -> Result<u64, EmittedRefusal> {
    if bytes > tcp.total_bytes || tcp.next_sequence > tcp.total_bytes {
        return Err(EmittedRefusal::BeyondTotal);
    }
    if bytes != tcp.next_sequence {
        return Err(EmittedRefusal::Sequence);
    }
    Ok(remaining(tcp.total_bytes, tcp.next_sequence, tcp.mss_bytes))
}

/// Check the status of a sender against its counters. A blocked sender needs `armed` too,
/// unless its stage is unreleased.
pub(super) fn status(
    status: GeneratorStatus,
    tcp: &crate::TcpGenerator,
    remaining: u64,
) -> Result<(), &'static str> {
    match status {
        GeneratorStatus::Scheduled => {
            if remaining == 0 {
                return Err("has a scheduled emission after its TCP generator finished");
            }
            if tcp.active_timer.is_some() {
                return Err("TCP generator is Scheduled with an active retransmission timer");
            }
        }
        GeneratorStatus::Finished => {
            if remaining != 0 || tcp.highest_ack != tcp.total_bytes || tcp.bytes_in_flight != 0 {
                return Err("TCP generator is Finished before all bytes are acknowledged");
            }
            if tcp.active_timer.is_some() {
                return Err("TCP generator is Finished with an active retransmission timer");
            }
        }
        GeneratorStatus::Stopped => {
            return Err("TCP generator cannot use the open-loop Stopped state");
        }
        GeneratorStatus::Blocked => {}
    }
    Ok(())
}

/// The segment size that a congestion controller counts in.
pub(super) const fn control_mss(control: TcpCongestionControl) -> u64 {
    match control {
        TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
            state.mss_bytes
        }
        TcpCongestionControl::Cubic(state) => state.mss_bytes,
    }
}

/// A congestion controller outside its domain.
pub(super) enum ControllerRefusal {
    /// A recovery point lies beyond the sent bytes.
    Recovery,
    /// A CUBIC window lies outside the fixed-point profile.
    Window,
}

/// The state of a sender's congestion controller, without its segment size.
pub(super) fn controller(sender: &crate::TcpGenerator) -> Result<(), ControllerRefusal> {
    // Below the recovery point an ACK requests a retransmission at the new cumulative
    // ACK, in every phase. Keeping both recovery bounds inside the sent prefix guarantees
    // that the normalized ledger contains that sequence whenever it is referenced.
    if sender.recovery_high_sequence > sender.next_sequence
        || sender.control.recovery_high_sequence() > sender.next_sequence
    {
        return Err(ControllerRefusal::Recovery);
    }
    // The fixed-point profile bounds both device intermediates and
    // the W_est + 1 controller tag in the existing generator row.
    if let TcpCongestionControl::Cubic(c) = sender.control {
        if c.cwnd_scaled < SCALE
            || c.cwnd_scaled > MAX
            || c.ssthresh_scaled > MAX
            || c.w_est_scaled > MAX
            || c.w_max_scaled > MAX
            || c.w_last_max_scaled > MAX
        {
            return Err(ControllerRefusal::Window);
        }
    }
    Ok(())
}

/// The timer of a blocked sender, which waits for data in flight.
pub(super) fn armed(tcp: &crate::TcpGenerator) -> Result<crate::TcpTimerState, &'static str> {
    let Some(timer) = tcp.active_timer else {
        return Err("TCP generator is Blocked without an active retransmission timer");
    };
    if tcp.bytes_in_flight == 0 {
        return Err("TCP generator is Blocked without unacknowledged data");
    }
    if timer.sequence != tcp.highest_ack || timer.generation != tcp.timer_generation {
        return Err("TCP active retransmission timer is inconsistent with sender state");
    }
    Ok(timer)
}

/// A retransmission timer whose attempts `owner` did not issue.
pub(super) enum AttemptRefusal {
    State(&'static str),
    Active(crate::PayloadId),
    Last,
}

/// The timer of a blocked sender. `owner`, one of `nodes` LPs, issued its attempt and the last one below the `next` sequence.
pub(super) fn attempts(
    tcp: &crate::TcpGenerator,
    owner: crate::NodeId,
    nodes: u64,
    next: u64,
) -> Result<crate::TcpTimerState, AttemptRefusal> {
    let timer = match armed(tcp) {
        Ok(timer) => timer,
        Err(what) => return Err(AttemptRefusal::State(what)),
    };
    if !super::senders::allocated(timer.attempt, owner, nodes, next) {
        return Err(AttemptRefusal::Active(timer.attempt));
    }
    if !super::senders::allocated(tcp.last_attempt, owner, nodes, next) {
        return Err(AttemptRefusal::Last);
    }
    Ok(timer)
}

/// A blocked sender reserves each attempt once. Return the first owner on a collision.
pub(super) fn claim_attempt(
    owners: &mut std::collections::BTreeMap<crate::PayloadId, (crate::FlowId, Option<u64>)>,
    attempt: crate::PayloadId,
    flow: crate::FlowId,
    deadline: Option<u64>,
) -> Result<(), (crate::FlowId, Option<u64>)> {
    match owners.insert(attempt, (flow, deadline)) {
        Some(first) => Err(first),
        None => Ok(()),
    }
}

pub(super) fn attempt_of(packet: &crate::PacketDescriptor, flow: crate::FlowId) -> bool {
    packet.flow == flow
}

pub(super) enum SequenceRefusal {
    BeyondTotal(crate::PayloadId),
    Unsent(u64),
}

/// Check every wire copy, including duplicates that normalization will discard.
pub(super) fn sequences<'a>(
    tcp: &crate::TcpGenerator,
    emission: crate::ScheduledEmission,
    mut packets: impl FnMut() -> Option<&'a crate::PacketDescriptor>,
) -> Result<(), SequenceRefusal> {
    while let Some(packet) = packets() {
        if let crate::PacketKind::TcpData(header) = packet.kind {
            if header
                .sequence
                .checked_add(packet.size_bytes)
                .is_none_or(|end| end > tcp.total_bytes)
            {
                return Err(SequenceRefusal::BeyondTotal(packet.id));
            }
            if header.sequence >= tcp.next_sequence
                && !(emission.status == GeneratorStatus::Scheduled
                    && packet.id == emission.payload
                    && header.sequence == tcp.next_sequence)
            {
                return Err(SequenceRefusal::Unsent(header.sequence));
            }
        }
    }
    Ok(())
}

pub(super) fn cover(
    ledger: &impl crate::tcp_ledger::Flows,
    flow: crate::FlowId,
    tcp: &crate::TcpGenerator,
) -> Result<(), LedgerGap> {
    ledger_cover(ledger.queue(flow), tcp.highest_ack, tcp.next_sequence)
}

pub(super) enum StageRefusal {
    SendingState,
    PendingAck,
}

/// The first timer can be installed by release itself. A preloaded ACK at
/// that instant would spend the same slot again. An unreleased stage has
/// never sent data, so its receiver cannot have generated an ACK.
pub(super) fn unreleased(
    generator: &crate::FlowGeneratorState,
    tcp: &crate::TcpGenerator,
    acks: super::PreloadedTcpAcks,
) -> Result<(), StageRefusal> {
    if generator.next_emission.status != GeneratorStatus::Blocked
        || generator.packets_emitted != 0
        || generator.bytes_emitted != 0
        || tcp.next_sequence != 0
        || tcp.highest_ack != 0
        || tcp.bytes_in_flight != 0
        || tcp.duplicate_acks != 0
        || tcp.recovery_high_sequence != 0
        || tcp.last_attempt != crate::PayloadId(0)
        || tcp.timer_generation != 0
        || tcp.active_timer.is_some()
        || generator.next_emission.departure_time_ns != 0
        || generator.next_emission.payload != crate::PayloadId(0)
    {
        return Err(StageRefusal::SendingState);
    }
    if acks.total != 0 {
        return Err(StageRefusal::PendingAck);
    }
    Ok(())
}

/// Both endpoints must agree on RFC 8257 echoing, including on restart.
pub(super) fn dctcp(sender: &crate::TcpGenerator, echo: bool) -> bool {
    match sender.control {
        crate::TcpCongestionControl::Dctcp(_, window) => {
            echo && window.valid(sender.highest_ack, sender.next_sequence)
        }
        _ => !echo,
    }
}
