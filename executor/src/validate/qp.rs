//! Admission of a reliable queue pair, including imported state. The caller binds the
//! two endpoints and supplies the packet, event-count and host-link lookups.

use crate::{
    DcqcnController, FlowGeneratorKind, FlowGeneratorState, GeneratorStatus, PacketDescriptor,
    PacketKind, RoceCongestionControl, RoceGenerator, RoceReceiverState,
};

use super::{card, roce_boundary};

/// The fixed-rate profile has no active reaction point. Check this before the general
/// DCQCN diagnostics so a malformed fixed-rate controller gets the specific refusal.
pub(super) fn mode(sender: &RoceGenerator) -> Result<(), &'static str> {
    if sender.congestion_control == RoceCongestionControl::Nscc
        && (sender.controller
            != DcqcnController::fixed_rate(sender.controller.config.initial_rate_bps)
            || sender.variable_window
            || sender.window_bytes != 0)
    {
        return Err("NSCC requires inert fixed-rate pacing and no other window");
    }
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

/// The packet sizes, and the time of a full packet at the highest rate, which no two packets are
/// closer than.
pub(super) fn pacing(sender: &RoceGenerator) -> Result<(), SenderRefusal> {
    let pacer = &sender.pacer;
    if pacer.mtu_bytes == 0 || pacer.total_bytes == 0 {
        return Err(Invalid("needs a positive MTU and total"));
    }
    if pacer.mtu_bytes > u64::from(u32::MAX) {
        return Err(Invalid("needs an MTU of at most 4294967295 bytes"));
    }
    let fastest = sender.controller.config.maximum_rate_bps;
    match crate::hpcc::pacing_interval_ns(pacer.mtu_bytes, fastest) {
        Some(interval_ns) if interval_ns == pacer.pacing_interval_ns => {}
        _ => {
            return Err(Invalid(
                "pacing interval is not the time of a full packet at the maximum rate",
            ));
        }
    }
    Ok(())
}

/// Every PSN names a whole packet boundary, even during replay. The outstanding
/// count is measured from the high-water mark, not the retransmission cursor.
fn state(generator: &FlowGeneratorState, sender: &RoceGenerator) -> Result<(), SenderRefusal> {
    let pacer = &sender.pacer;
    pacing(sender)?;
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

/// The one pending tick of a sender, or none, and its status (`card::status`).
pub(super) fn schedule(
    generator: &FlowGeneratorState,
    armed: bool,
    need: crate::scalar::card::Need,
    gated: bool,
    ticks: usize,
    stop: u64,
) -> Result<(), SenderRefusal> {
    if ticks != usize::from(armed) {
        return Err(Invalid(
            "does not own one pending tick exactly if its pacer is armed",
        ));
    }
    if gated {
        return Ok(());
    }
    match card::status(&generator.next_emission, armed, need, stop) {
        Ok(()) => Ok(()),
        Err(message) => Err(Invalid(message)),
    }
}

/// How many frames a sender can still send.
pub(super) fn opportunities(
    generator: &FlowGeneratorState,
    sender: &RoceGenerator,
    stop: u64,
    first: Option<u64>,
) -> Result<u64, SenderRefusal> {
    let frames = card::frames(
        &generator.next_emission,
        sender.pacer_armed,
        first,
        sender.pacer.pacing_interval_ns,
        stop,
    );
    match u64::try_from(frames) {
        Ok(count) => Ok(count),
        Err(_) => Err(SenderRefusal::Ticks),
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

/// A stage waiting for its prerequisites has sent nothing.
fn unreleased(generator: &FlowGeneratorState, sender: &RoceGenerator) -> Result<(), SenderRefusal> {
    if generator.packets_emitted != 0
        || generator.bytes_emitted != 0
        || generator.feedback.arrivals != 0
        || sender.next_psn != 0
        || sender.snd_una != 0
        || sender.rto_deadline_ns != 0
        || sender.pacer_armed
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

/// The ticks at the time that an armed sender names, or all of them if there are others or the sender
/// is not armed.
pub(super) fn pending(
    generator: &FlowGeneratorState,
    armed: bool,
    ticks: impl Fn(Option<u64>) -> usize,
) -> usize {
    let all = ticks(None);
    if armed && all == 1 {
        ticks(Some(generator.next_emission.departure_time_ns))
    } else if armed {
        usize::MAX
    } else {
        all
    }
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
    ticks: impl Fn(Option<u64>) -> usize,
    timers: impl Fn(Option<u64>) -> u64,
    reverse: bool,
    peer: impl FnOnce() -> Option<RoceReceiverState>,
) -> Result<(), SenderRefusal> {
    state(generator, sender)?;
    token(generator, sender, resident)?;
    let pending = pending(generator, sender.pacer_armed, ticks);
    let need = crate::roce::need(sender);
    schedule(generator, sender.pacer_armed, need, gated, pending, stop)?;
    opportunities(generator, sender, stop, first)?;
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
