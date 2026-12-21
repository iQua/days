//! Admission of a reliable queue pair, including imported state. The caller binds the
//! two endpoints and supplies the packet, event-count and host-link lookups.

use crate::{
    DcqcnController, FlowGeneratorKind, FlowGeneratorState, GeneratorStatus, PacketDescriptor,
    PacketKind, RoceCongestionControl, RoceGenerator, RoceReceiverState,
};

use super::{roce_boundary, roce_grid_ticks, ticks_from};

/// The fixed-rate profile has no active reaction point. Check this before the general
/// DCQCN diagnostics so a malformed fixed-rate controller gets the specific refusal.
pub(super) fn mode(sender: &RoceGenerator) -> Result<(), &'static str> {
    if sender.congestion_control == RoceCongestionControl::None {
        let rate = sender.controller.config.initial_rate_bps;
        if sender.controller != DcqcnController::fixed_rate(rate) {
            return Err(
                "without congestion control holds a controller that is not the inert fixed-rate controller",
            );
        }
        if sender.variable_window {
            return Err("without congestion control has a variable window");
        }
    }
    Ok(())
}

/// Keep diagnostics out of the numeric and protocol decisions.
pub(super) enum SenderRefusal {
    Invalid(&'static str),
    Emitted,
    Bookkeeping(u128),
    Sequence,
    Completion,
    Ticks,
}

impl SenderRefusal {
    pub(super) fn message(self, generator: &FlowGeneratorState, sender: &RoceGenerator) -> String {
        let flow = generator.flow;
        let total = sender.pacer.total_bytes;
        match self {
            Self::Invalid(what) => format!("flow {flow:?} RoCE queue pair {what}"),
            Self::Emitted => {
                format!("flow {flow:?} RoCE emitted byte state exceeds total bytes {total}")
            }
            Self::Bookkeeping(expected) => format!(
                "flow {flow:?} RoCE records {} emitted bytes, expected {expected}",
                generator.bytes_emitted
            ),
            Self::Sequence => format!(
                "flow {flow:?} RoCE queue pair sequence state is inconsistent: snd_una {}, next_psn {}, bytes_emitted {}, total {total}",
                sender.snd_una, sender.next_psn, generator.bytes_emitted
            ),
            Self::Completion => format!(
                "flow {flow:?} RoCE queue pair status {:?} disagrees with completion (snd_una {} of {total})",
                generator.next_emission.status, sender.snd_una
            ),
            Self::Ticks => "RoCE pacing tick count exceeds u64".to_owned(),
        }
    }
}

use SenderRefusal::Invalid;

/// First transmissions only. The product of two u64s fits in u128.
pub(super) fn remaining(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
) -> Result<u64, SenderRefusal> {
    let pacer = &sender.pacer;
    if generator.bytes_emitted > pacer.total_bytes {
        return Err(SenderRefusal::Emitted);
    }
    let bytes = u128::from(generator.packets_emitted) * u128::from(pacer.mtu_bytes);
    let expected = bytes.min(u128::from(pacer.total_bytes));
    if u128::from(generator.bytes_emitted) != expected {
        return Err(SenderRefusal::Bookkeeping(expected));
    }
    Ok((pacer.total_bytes - generator.bytes_emitted).div_ceil(pacer.mtu_bytes))
}

/// Every PSN names a whole packet boundary, even during replay. The outstanding
/// count is measured from the high-water mark, not the retransmission cursor.
fn state(generator: &FlowGeneratorState, sender: &RoceGenerator) -> Result<(), SenderRefusal> {
    let pacer = &sender.pacer;
    if pacer.pacing_interval_ns == 0 || pacer.mtu_bytes == 0 || pacer.total_bytes == 0 {
        return Err(Invalid("needs a positive pacing interval, MTU and total"));
    }
    if pacer.mtu_bytes > u64::from(u32::MAX) {
        return Err(Invalid("needs an MTU of at most 4294967295 bytes"));
    }
    remaining(generator, sender)?;
    let high = generator.bytes_emitted;
    if sender.snd_una > sender.next_psn
        || sender.next_psn > high
        || !roce_boundary(sender.snd_una, pacer.mtu_bytes, pacer.total_bytes)
        || !roce_boundary(sender.next_psn, pacer.mtu_bytes, pacer.total_bytes)
        || !roce_boundary(high, pacer.mtu_bytes, pacer.total_bytes)
    {
        return Err(SenderRefusal::Sequence);
    }
    let outstanding = high - sender.snd_una;
    if generator.feedback.outstanding_bytes != outstanding
        || generator.feedback.unacknowledged_bytes != outstanding
    {
        return Err(Invalid(
            "feedback mirrors disagree with its outstanding bytes",
        ));
    }
    let status = generator.next_emission.status;
    if (status == GeneratorStatus::Finished) != (sender.snd_una == pacer.total_bytes) {
        return Err(SenderRefusal::Completion);
    }
    if sender.variable_window && sender.window_bytes == 0 {
        return Err(Invalid("has a variable window without a window"));
    }
    if sender.window_parked
        && (sender.window_bytes == 0
            || sender.pacer_armed
            || status != GeneratorStatus::Blocked
            || sender.next_psn >= pacer.total_bytes
            || sender.next_psn <= sender.snd_una)
    {
        return Err(Invalid(
            "is window-parked without a window, a parked Blocked pacer, or bytes in flight",
        ));
    }
    Ok(())
}

fn token(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    resident: Option<&PacketDescriptor>,
) -> Result<(), SenderRefusal> {
    let Some(packet) = resident else {
        return Err(Invalid("names a missing timer token"));
    };
    if packet.flow != generator.flow
        || !matches!(packet.kind, PacketKind::RocePacingTimer)
        || packet.size_bytes != 0
        || packet.ecn_marked
    {
        return Err(Invalid("timer token is inconsistent"));
    }
    if generator.next_emission.payload != sender.pacing_timer_payload {
        return Err(Invalid("pacing token is not its scheduled payload"));
    }
    Ok(())
}

/// An armed tick can outlive the last advancing ACK. Predict its effect only
/// while data remains. A window park stores its grid floor in the departure.
#[allow(clippy::manual_is_multiple_of)]
fn schedule(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    gated: bool,
    ticks: usize,
    blocked: impl FnOnce() -> bool,
) -> Result<(), SenderRefusal> {
    let departure = generator.next_emission.departure_time_ns;
    let status = generator.next_emission.status;
    let pacer = &sender.pacer;
    let on_grid = departure >= pacer.first_pacing_time_ns
        && (departure - pacer.first_pacing_time_ns) % pacer.pacing_interval_ns == 0;
    if sender.pacer_armed {
        if ticks != 1 || !on_grid {
            return Err(Invalid("armed pacer has no pending on-grid tick"));
        }
        if status == GeneratorStatus::Stopped {
            return Err(Invalid("armed pacer has a stopped status"));
        }
        if sender.next_psn < pacer.total_bytes && sender.snd_una < pacer.total_bytes {
            let tick = u128::from(sender.controller.current_rate_bps)
                * u128::from(pacer.pacing_interval_ns);
            if pacer.credit_quanta.checked_add(tick).is_none() {
                return Err(Invalid("pacing credit exceeds u128"));
            }
            if status != crate::roce::armed_status(sender) {
                return Err(Invalid("pacer status disagrees with its next-tick credit"));
            }
        }
    } else {
        if ticks != 0 {
            return Err(Invalid("parked pacer owns a pending tick"));
        }
        if status == GeneratorStatus::Scheduled {
            return Err(Invalid("parked pacer is Scheduled"));
        }
        if sender.window_parked && !on_grid {
            return Err(Invalid(
                "window-parked pacer floor is not on its pacing grid",
            ));
        }
        if status == GeneratorStatus::Blocked
            && sender.next_psn < pacer.total_bytes
            && !gated
            && !sender.window_parked
            && !blocked()
        {
            return Err(Invalid("parked pacer has packets left to send"));
        }
    }
    Ok(())
}

/// A NACK or timeout can rewind even a stopped sender. Early feedback
/// can turn a window floor into a stopped departure.
fn stopped(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    stop: u64,
    first: Option<u64>,
) -> Result<(), SenderRefusal> {
    let departure = generator.next_emission.departure_time_ns;
    let stopped = generator.next_emission.status == GeneratorStatus::Stopped;
    if stopped && departure <= stop {
        return Err(Invalid("is Stopped at or before the stop time"));
    }
    if (stopped || sender.window_parked) && departure > stop {
        if let Some(first) = first {
            let next = crate::roce::restart_time_ns(sender, first)
                .ok_or(Invalid("cannot represent its next pacing tick"))?;
            if next <= stop {
                return Err(Invalid("can be Stopped with a pacing tick still reachable"));
            }
        }
    }
    Ok(())
}

/// Crediting ticks are separated by at least one interval. After a cut a
/// release or feedback at or beyond a window floor may tick immediately.
pub(super) fn opportunities(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    gated: bool,
    stop: u64,
    first: Option<u64>,
) -> Result<u64, SenderRefusal> {
    let slots = if sender.pacer_armed || generator.next_emission.status != GeneratorStatus::Blocked
    {
        roce_grid_ticks(stop, generator, sender)
    } else {
        let Some(first) = first else {
            return Ok(0);
        };
        let start = if gated
            || sender.window_parked && first >= generator.next_emission.departure_time_ns
        {
            first
        } else {
            let Some(next) = crate::roce::restart_time_ns(sender, first) else {
                return Ok(0);
            };
            next
        };
        ticks_from(start, stop, sender.pacer.pacing_interval_ns)
    };
    match u64::try_from(slots) {
        Ok(count) => Ok(count),
        Err(_) => Err(SenderRefusal::Ticks),
    }
}

/// Reserve enough space for every tick at the maximum rate with no debits.
fn credit_room(sender: &RoceGenerator, ticks: u64) -> bool {
    let tick = u128::from(sender.controller.config.maximum_rate_bps)
        * u128::from(sender.pacer.pacing_interval_ns);
    match tick.checked_mul(u128::from(ticks)) {
        Some(total) => total.checked_add(sender.pacer.credit_quanta).is_some(),
        None => false,
    }
}

fn timeout(
    sender: &RoceGenerator,
    high: u64,
    count: u64,
    at_deadline: impl FnOnce() -> u64,
) -> Result<(), SenderRefusal> {
    if sender.rto_ns == 0 || sender.snd_una == high {
        if count != 0 || sender.rto_deadline_ns != 0 {
            return Err(Invalid("owns a retransmission timer while none is armed"));
        }
    } else if count != 1 || at_deadline() != 1 {
        return Err(Invalid(
            "armed retransmission timer has no single pending event",
        ));
    }
    Ok(())
}

/// A stage waiting for its prerequisites has neither sent nor earned credit.
fn unreleased(generator: &FlowGeneratorState, sender: &RoceGenerator) -> Result<(), SenderRefusal> {
    if generator.packets_emitted != 0
        || generator.bytes_emitted != 0
        || generator.feedback.arrivals != 0
        || sender.next_psn != 0
        || sender.snd_una != 0
        || sender.rto_deadline_ns != 0
        || sender.pacer.credit_quanta != 0
        || sender.pacer_armed
        || sender.window_parked
        || generator.next_emission.status != GeneratorStatus::Blocked
        || generator.next_emission.departure_time_ns != 0
        || sender.pacer.first_pacing_time_ns != 0
        || sender.controller != DcqcnController::pristine(sender.controller.config)
    {
        return Err(Invalid(
            "collective stage is dependency-blocked after its sending state changed",
        ));
    }
    Ok(())
}

fn receiver(
    sender: &RoceGenerator,
    high: u64,
    peer: &RoceReceiverState,
) -> Result<(), SenderRefusal> {
    let pacer = &sender.pacer;
    if peer.total_bytes != pacer.total_bytes
        || peer.ack_size_bytes == 0
        || peer.ack_every_packets == 0
        || peer.packets_since_ack >= peer.ack_every_packets
        || !peer.duplicate_ack && sender.rto_ns != 0
        || !roce_boundary(peer.expected_psn, pacer.mtu_bytes, pacer.total_bytes)
        || peer.expected_psn < sender.snd_una
        || peer.expected_psn > high
        || peer
            .last_nack
            .is_some_and(|mark| mark.expected_psn > peer.expected_psn)
    {
        return Err(Invalid("receiver state disagrees with its sender"));
    }
    if !crate::roce::can_reach_acks(sender, peer.ack_every_packets) {
        return Err(Invalid(
            "cannot guarantee ACK progress with retransmit_timeout_ns = 0: increase window_bytes or reduce ack_every_packets",
        ));
    }
    Ok(())
}

/// The generator's mode and controller have already been checked. A time
/// selects events at that instant. None counts every event for the token.
#[allow(clippy::too_many_arguments)]
pub(super) fn validate_sender(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    gated: bool,
    stop: u64,
    first: Option<u64>,
    resident: Option<&PacketDescriptor>,
    ticks: impl FnOnce(Option<u64>) -> usize,
    blocked: impl FnOnce() -> bool,
    timers: impl Fn(Option<u64>) -> u64,
    reverse: bool,
    peer: impl FnOnce() -> Option<RoceReceiverState>,
) -> Result<(), SenderRefusal> {
    state(generator, sender)?;
    token(generator, sender, resident)?;
    let departure = sender
        .pacer_armed
        .then_some(generator.next_emission.departure_time_ns);
    schedule(generator, sender, gated, ticks(departure), blocked)?;
    stopped(generator, sender, stop, first)?;
    let count = opportunities(generator, sender, gated, stop, first)?;
    if !credit_room(sender, count) {
        return Err(Invalid("pacing credit can exceed u128 before stop"));
    }
    timeout(sender, generator.bytes_emitted, timers(None), || {
        timers(Some(sender.rto_deadline_ns))
    })?;
    if gated {
        unreleased(generator, sender)?;
    }
    if !reverse {
        return Err(Invalid("requires a reverse feedback route"));
    }
    let other = peer().ok_or(Invalid("has no receiver at its target"))?;
    receiver(sender, generator.bytes_emitted, &other)
}

pub(super) enum PacketRefusal {
    Inconsistent,
    ReplySize(u64),
}

/// Every resident data packet is in the emitted prefix. ACKs and NACKs
/// may name any boundary the receiver has reached, including stale ones.
pub(super) fn packet(
    packet: &PacketDescriptor,
    generator: &FlowGeneratorState,
    peer: impl FnOnce() -> Option<(u64, u64)>,
) -> Result<(), PacketRefusal> {
    let FlowGeneratorKind::Roce(sender) = &generator.kind else {
        return Err(PacketRefusal::Inconsistent);
    };
    let pacer = &sender.pacer;
    match packet.kind {
        PacketKind::RoceData(header) => {
            if !roce_boundary(header.psn, pacer.mtu_bytes, pacer.total_bytes)
                || header.psn >= generator.bytes_emitted
                || packet.size_bytes != crate::roce::packet_size(sender, header.psn)
            {
                return Err(PacketRefusal::Inconsistent);
            }
        }
        PacketKind::RoceAck(header) | PacketKind::RoceNack(header) => {
            let (expected, size) = peer().ok_or(PacketRefusal::Inconsistent)?;
            if packet.size_bytes != size {
                return Err(PacketRefusal::ReplySize(size));
            }
            if !roce_boundary(header.acknowledgment, pacer.mtu_bytes, pacer.total_bytes)
                || header.acknowledgment > expected
            {
                return Err(PacketRefusal::Inconsistent);
            }
        }
        _ => {}
    }
    Ok(())
}
