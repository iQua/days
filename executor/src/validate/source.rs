//! Admission of the open-loop sources of a host: the constant source and the exact rational rate
//! source. Each check reads the generator, its image packet and its initial events through the
//! caller's lookups; the caller turns a refusal into its message.

use crate::scalar::{paced_packet_cost, pacing_credit_scale, pacing_tick_credit};
use crate::{
    ConstantGenerator, FlowGeneratorState, FlowId, GeneratorStatus, GeneratorTermination,
    PacketDescriptor, PacketKind, PayloadId, RateGenerator,
};

/// Why an admitted image cannot hold a source generator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SourceRefusal {
    ZeroInterval,
    ZeroPacketSize,
    DurationEnd,
    ScheduledAfterEnd,
    FinishedEarly(u64),
    BlockedAfterEnd,
    StoppedAfterEnd,
    UnknownPacket(PayloadId),
    ForeignPacket(PayloadId, FlowId),
    NotData(PayloadId, PacketKind),
    WrongSize(PayloadId, u64, u64),
    DepartureOverflow,
    OffRecurrence(u64, u64),
    Arrivals(usize),
    StoppedOffRecurrence(u64, u64),
    StoppedEarly(u64, u64),
    ByteTotal,
    ByteBookkeeping,
    Bookkeeping(u64, u64),
    EmittedTooMany(u64, u64),
    RateShape,
    RateNotCanonical(u64, u64),
    RateBytesExceed(u64, u64),
    RateScale,
    RateTick,
    RateCost,
    RateTickExceedsCost(u128, u128),
    RateCreditRoom,
    RateStatus(GeneratorStatus, u64),
    RateFinishedEarly(u64),
    RateUnknownToken(PayloadId),
    RateMarkedToken,
    RateToken(PayloadId),
    RateNextCost,
    RateNextCredit,
    RateTickStatus(GeneratorStatus, GeneratorStatus),
    RateOffGrid(u64),
    RateTicks(usize),
    RateStoppedEarly(u64, u64),
    RateBytesState(u64),
    RateBookkeepingWidth,
    RateBookkeeping(u64, u128),
}

impl SourceRefusal {
    pub(super) fn message(self, flow: FlowId) -> String {
        match self {
            Self::ZeroInterval => {
                format!("flow {flow:?} constant generator interval must be positive")
            }
            Self::ZeroPacketSize => {
                format!("flow {flow:?} constant generator packet size must be positive")
            }
            Self::DurationEnd => format!("flow {flow:?} generator duration end time exceeds u64"),
            Self::ScheduledAfterEnd => format!(
                "flow {flow:?} has a scheduled emission after its constant generator finished"
            ),
            Self::FinishedEarly(remaining) => {
                format!("flow {flow:?} generator is Finished with {remaining} packets remaining")
            }
            Self::BlockedAfterEnd => {
                format!("flow {flow:?} generator is Blocked after its constant generator finished")
            }
            Self::StoppedAfterEnd => {
                format!("flow {flow:?} generator is Stopped after its constant generator finished")
            }
            Self::UnknownPacket(payload) => {
                format!("flow {flow:?} scheduled emission references unknown packet {payload:?}")
            }
            Self::ForeignPacket(payload, owner) => format!(
                "flow {flow:?} scheduled emission packet {payload:?} belongs to flow {owner:?}"
            ),
            Self::NotData(payload, kind) => {
                format!("flow {flow:?} scheduled packet {payload:?} is {kind:?}, expected Data")
            }
            Self::WrongSize(payload, size, expected) => format!(
                "flow {flow:?} scheduled packet {payload:?} has size {size}, expected {expected}"
            ),
            Self::DepartureOverflow => {
                format!("flow {flow:?} generator next departure time exceeds u64")
            }
            Self::OffRecurrence(departure, expected) => format!(
                "flow {flow:?} scheduled departure time {departure} does not match recurrence value {expected}"
            ),
            Self::Arrivals(matching) => format!(
                "flow {flow:?} scheduled emission has {matching} matching PacketArrival events; expected 1"
            ),
            Self::StoppedOffRecurrence(departure, expected) => format!(
                "flow {flow:?} stopped departure time {departure} does not match recurrence value {expected}"
            ),
            Self::StoppedEarly(departure, stop_time_ns) => format!(
                "flow {flow:?} generator is Stopped at {departure}, which is not beyond stop time {stop_time_ns}"
            ),
            Self::ByteTotal => format!("flow {flow:?} generator byte total exceeds u64"),
            Self::ByteBookkeeping => {
                format!("flow {flow:?} generator byte bookkeeping exceeds u64")
            }
            Self::Bookkeeping(bytes, expected) => format!(
                "flow {flow:?} generator records {bytes} emitted bytes, expected {expected}"
            ),
            Self::EmittedTooMany(packets, total) => format!(
                "flow {flow:?} generator emitted {packets} packets, exceeding constant total {total}"
            ),
            Self::RateShape => format!(
                "flow {flow:?} rate source requires positive pacing interval, packet size, total bytes, and rational rate"
            ),
            Self::RateNotCanonical(numerator, denominator) => format!(
                "flow {flow:?} rate source rational {numerator}/{denominator} is not canonical"
            ),
            Self::RateBytesExceed(bytes, total) => format!(
                "flow {flow:?} rate source emitted bytes {bytes} exceed total bytes {total}"
            ),
            Self::RateScale => format!("flow {flow:?} rate source credit scale exceeds u128"),
            Self::RateTick => format!("flow {flow:?} rate source tick credit exceeds u128"),
            Self::RateCost => {
                format!("flow {flow:?} rate source packet credit cost exceeds u128")
            }
            Self::RateTickExceedsCost(tick, cost) => format!(
                "flow {flow:?} rate source adds {tick} credit quanta per tick, exceeding one full-packet cost {cost}"
            ),
            Self::RateCreditRoom => {
                format!("flow {flow:?} rate source credit plus one tick can exceed u128")
            }
            Self::RateStatus(status, remaining) => format!(
                "flow {flow:?} rate source status {status:?} is inconsistent with {remaining} remaining bytes"
            ),
            Self::RateFinishedEarly(remaining) => {
                format!("flow {flow:?} rate source is Finished with {remaining} bytes remaining")
            }
            Self::RateUnknownToken(payload) => format!(
                "flow {flow:?} rate source pacing timer references unknown packet {payload:?}"
            ),
            Self::RateMarkedToken => format!("flow {flow:?} unissued pacing token is ECN-marked"),
            Self::RateToken(payload) => format!(
                "flow {flow:?} rate source pacing token {payload:?} does not match its next data packet"
            ),
            Self::RateNextCost => {
                format!("flow {flow:?} rate source next-packet credit cost exceeds u128")
            }
            Self::RateNextCredit => {
                format!("flow {flow:?} rate source next pacing credit exceeds u128")
            }
            Self::RateTickStatus(status, expected) => format!(
                "flow {flow:?} rate source timer status {status:?} disagrees with next-tick credit (expected {expected:?})"
            ),
            Self::RateOffGrid(deadline) => format!(
                "flow {flow:?} rate source pacing deadline {deadline} is off its interval grid"
            ),
            Self::RateTicks(matches) => format!(
                "flow {flow:?} rate source has {matches} matching PacingTimer events; expected 1"
            ),
            Self::RateStoppedEarly(departure, stop_time_ns) => format!(
                "flow {flow:?} rate source is Stopped at {departure}, which is not beyond stop time {stop_time_ns}"
            ),
            Self::RateBytesState(total) => {
                format!("flow {flow:?} rate source emitted byte state exceeds total bytes {total}")
            }
            Self::RateBookkeepingWidth => {
                format!("flow {flow:?} rate source byte bookkeeping exceeds u128")
            }
            Self::RateBookkeeping(bytes, expected) => format!(
                "flow {flow:?} rate source records {bytes} emitted bytes, expected {expected}"
            ),
        }
    }
}

/// A constant source's shape: a positive interval and packet size, and a duration whose end
/// fits in `u64`.
pub(super) fn constant_shape(constant: ConstantGenerator) -> Result<(), SourceRefusal> {
    if constant.interval_ns == 0 {
        return Err(SourceRefusal::ZeroInterval);
    }
    if constant.packet_size_bytes == 0 {
        return Err(SourceRefusal::ZeroPacketSize);
    }
    if let GeneratorTermination::DurationNs(duration_ns) = constant.termination {
        constant
            .first_departure_ns
            .checked_add(duration_ns)
            .ok_or(SourceRefusal::DurationEnd)?;
    }
    Ok(())
}

/// The packets a constant source sends in all, under its byte bound or before its duration's
/// exclusive end, at a positive packet size and interval.
pub(super) fn constant_total(constant: ConstantGenerator) -> u64 {
    match constant.termination {
        GeneratorTermination::Bytes(bytes) => {
            if bytes == 0 {
                0
            } else {
                1 + (bytes - 1) / constant.packet_size_bytes
            }
        }
        GeneratorTermination::DurationNs(duration_ns) => {
            if duration_ns == 0 {
                0
            } else {
                1 + (duration_ns - 1) / constant.interval_ns
            }
        }
    }
}

/// The packets a constant source has left after the generator's emissions, which must each have
/// been one full packet.
pub(super) fn constant_remaining(
    generator: &FlowGeneratorState,
    constant: ConstantGenerator,
) -> Result<u64, SourceRefusal> {
    let total = constant_total(constant);
    total
        .checked_mul(constant.packet_size_bytes)
        .ok_or(SourceRefusal::ByteTotal)?;
    let expected_bytes = generator
        .packets_emitted
        .checked_mul(constant.packet_size_bytes)
        .ok_or(SourceRefusal::ByteBookkeeping)?;
    if generator.bytes_emitted != expected_bytes {
        return Err(SourceRefusal::Bookkeeping(
            generator.bytes_emitted,
            expected_bytes,
        ));
    }
    total
        .checked_sub(generator.packets_emitted)
        .ok_or(SourceRefusal::EmittedTooMany(
            generator.packets_emitted,
            total,
        ))
}

/// A constant source's next emission: due at its recurrence time with its own data packet and
/// one matching `PacketArrival`, or stopped there beyond the stop time, as long as packets
/// remain. Returns whether the emission is scheduled.
pub(super) fn constant_emission(
    generator: &FlowGeneratorState,
    constant: ConstantGenerator,
    remaining: u64,
    stop_time_ns: u64,
    packet: impl Fn(PayloadId) -> Option<PacketDescriptor>,
    arrivals: impl Fn(PayloadId, u64) -> usize,
) -> Result<bool, SourceRefusal> {
    let status = generator.next_emission.status;
    if remaining == 0 {
        if status == GeneratorStatus::Scheduled {
            return Err(SourceRefusal::ScheduledAfterEnd);
        }
        if status == GeneratorStatus::Blocked {
            return Err(SourceRefusal::BlockedAfterEnd);
        }
        if status == GeneratorStatus::Stopped {
            return Err(SourceRefusal::StoppedAfterEnd);
        }
    } else if status == GeneratorStatus::Finished {
        return Err(SourceRefusal::FinishedEarly(remaining));
    }
    if status == GeneratorStatus::Scheduled {
        let payload = generator.next_emission.payload;
        let Some(packet) = packet(payload) else {
            return Err(SourceRefusal::UnknownPacket(payload));
        };
        if packet.flow != generator.flow {
            return Err(SourceRefusal::ForeignPacket(packet.id, packet.flow));
        }
        if !plain_data(packet.kind) {
            return Err(SourceRefusal::NotData(packet.id, packet.kind));
        }
        if packet.size_bytes != constant.packet_size_bytes {
            return Err(SourceRefusal::WrongSize(
                packet.id,
                packet.size_bytes,
                constant.packet_size_bytes,
            ));
        }
        let departure = generator.next_emission.departure_time_ns;
        let expected = recurrence(generator, constant)?;
        if departure != expected {
            return Err(SourceRefusal::OffRecurrence(departure, expected));
        }
        let matching = arrivals(packet.id, departure);
        if matching != 1 {
            return Err(SourceRefusal::Arrivals(matching));
        }
        return Ok(true);
    }
    if status == GeneratorStatus::Stopped {
        let departure = generator.next_emission.departure_time_ns;
        let expected = recurrence(generator, constant)?;
        if departure != expected {
            return Err(SourceRefusal::StoppedOffRecurrence(departure, expected));
        }
        if expected <= stop_time_ns {
            return Err(SourceRefusal::StoppedEarly(expected, stop_time_ns));
        }
    }
    Ok(false)
}

/// A packet of the generator's own data kind, which only it creates.
pub(super) fn plain_data(kind: PacketKind) -> bool {
    matches!(kind, PacketKind::Data)
}

/// The departure of the generator's next packet: `first + packets_emitted · interval`.
fn recurrence(
    generator: &FlowGeneratorState,
    constant: ConstantGenerator,
) -> Result<u64, SourceRefusal> {
    constant
        .interval_ns
        .checked_mul(generator.packets_emitted)
        .and_then(|offset| constant.first_departure_ns.checked_add(offset))
        .ok_or(SourceRefusal::DepartureOverflow)
}

/// The greatest common divisor by Euclid's algorithm.
pub(super) fn gcd(mut left: u64, mut right: u64) -> u64 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

/// A rate source's credit arithmetic: `scale` quanta per bit and `tick` quanta per tick.
#[derive(Clone, Copy)]
pub(super) struct Credit {
    pub(super) scale: u128,
    pub(super) tick: u128,
}

/// A rate source's shape: a positive canonical rate, interval, packet size and total, at most the
/// total emitted, and its credit arithmetic.
pub(super) fn rate_shape(rate: RateGenerator, bytes_emitted: u64) -> Result<Credit, SourceRefusal> {
    if rate.pacing_interval_ns == 0
        || rate.packet_size_bytes == 0
        || rate.total_bytes == 0
        || rate.rate_numerator_bits_per_second == 0
        || rate.rate_denominator == 0
    {
        return Err(SourceRefusal::RateShape);
    }
    if gcd(rate.rate_numerator_bits_per_second, rate.rate_denominator) != 1 {
        return Err(SourceRefusal::RateNotCanonical(
            rate.rate_numerator_bits_per_second,
            rate.rate_denominator,
        ));
    }
    if bytes_emitted > rate.total_bytes {
        return Err(SourceRefusal::RateBytesExceed(
            bytes_emitted,
            rate.total_bytes,
        ));
    }
    rate_credit(rate)
}

/// A rate source's credit arithmetic: at most one full packet's credit per tick, with room for
/// one more tick below a full packet.
fn rate_credit(rate: RateGenerator) -> Result<Credit, SourceRefusal> {
    let scale = pacing_credit_scale(rate.rate_denominator).ok_or(SourceRefusal::RateScale)?;
    let tick = pacing_tick_credit(rate.rate_numerator_bits_per_second, rate.pacing_interval_ns)
        .ok_or(SourceRefusal::RateTick)?;
    let full_packet_cost =
        paced_packet_cost(rate.packet_size_bytes, scale).ok_or(SourceRefusal::RateCost)?;
    if tick > full_packet_cost {
        return Err(SourceRefusal::RateTickExceedsCost(tick, full_packet_cost));
    }
    if full_packet_cost
        .saturating_sub(1)
        .checked_add(tick)
        .is_none()
    {
        return Err(SourceRefusal::RateCreditRoom);
    }
    Ok(Credit { scale, tick })
}

/// A rate source is pending (`Scheduled` or `Blocked`) exactly while bytes remain, unless it
/// stopped, and finished only once none remain. Returns whether it is pending.
pub(super) fn rate_status(
    status: GeneratorStatus,
    remaining_bytes: u64,
) -> Result<bool, SourceRefusal> {
    let active = status == GeneratorStatus::Scheduled || status == GeneratorStatus::Blocked;
    if active != (remaining_bytes != 0) && status != GeneratorStatus::Stopped {
        return Err(SourceRefusal::RateStatus(status, remaining_bytes));
    }
    if status == GeneratorStatus::Finished && remaining_bytes != 0 {
        return Err(SourceRefusal::RateFinishedEarly(remaining_bytes));
    }
    Ok(active)
}

/// A pending rate source's token: its next data packet, unmarked, of the next packet's size; a
/// status that is the next tick's credit decision; a deadline on the source's grid; and one
/// matching `PacingTimer`.
// The remainder test is the one the extraction models.
#[allow(clippy::manual_is_multiple_of)]
pub(super) fn rate_token(
    generator: &FlowGeneratorState,
    rate: RateGenerator,
    credit: Credit,
    remaining_bytes: u64,
    packet: impl Fn(PayloadId) -> Option<PacketDescriptor>,
    ticks: impl Fn(PayloadId, u64) -> usize,
) -> Result<(), SourceRefusal> {
    let payload = generator.next_emission.payload;
    let Some(packet) = packet(payload) else {
        return Err(SourceRefusal::RateUnknownToken(payload));
    };
    if packet.ecn_marked {
        return Err(SourceRefusal::RateMarkedToken);
    }
    let expected_size = rate.packet_size_bytes.min(remaining_bytes);
    if packet.flow != generator.flow
        || !plain_data(packet.kind)
        || packet.size_bytes != expected_size
    {
        return Err(SourceRefusal::RateToken(packet.id));
    }
    let packet_cost =
        paced_packet_cost(expected_size, credit.scale).ok_or(SourceRefusal::RateNextCost)?;
    let next_credit = rate
        .credit_quanta
        .checked_add(credit.tick)
        .ok_or(SourceRefusal::RateNextCredit)?;
    let expected_status = if next_credit >= packet_cost {
        GeneratorStatus::Scheduled
    } else {
        GeneratorStatus::Blocked
    };
    let status = generator.next_emission.status;
    if status != expected_status {
        return Err(SourceRefusal::RateTickStatus(status, expected_status));
    }
    let deadline = generator.next_emission.departure_time_ns;
    if deadline < rate.first_pacing_time_ns
        || (deadline - rate.first_pacing_time_ns) % rate.pacing_interval_ns != 0
    {
        return Err(SourceRefusal::RateOffGrid(deadline));
    }
    let matches = ticks(packet.id, deadline);
    if matches != 1 {
        return Err(SourceRefusal::RateTicks(matches));
    }
    Ok(())
}

/// An exact rational rate source: its shape, its status, and a pending tick's token, or a stop
/// beyond the stop time. Returns whether the source is pending, and so claims its tick.
pub(super) fn rate(
    generator: &FlowGeneratorState,
    rate: RateGenerator,
    stop_time_ns: u64,
    packet: impl Fn(PayloadId) -> Option<PacketDescriptor>,
    ticks: impl Fn(PayloadId, u64) -> usize,
) -> Result<bool, SourceRefusal> {
    let credit = rate_shape(rate, generator.bytes_emitted)?;
    let remaining_bytes = rate.total_bytes - generator.bytes_emitted;
    let active = rate_status(generator.next_emission.status, remaining_bytes)?;
    if active {
        rate_token(generator, rate, credit, remaining_bytes, packet, ticks)?;
    } else if generator.next_emission.status == GeneratorStatus::Stopped
        && generator.next_emission.departure_time_ns <= stop_time_ns
    {
        return Err(SourceRefusal::RateStoppedEarly(
            generator.next_emission.departure_time_ns,
            stop_time_ns,
        ));
    }
    Ok(active)
}

/// The packets a rate source has left, after emissions that were each one full packet but the
/// one that completed the flow.
pub(super) fn rate_remaining(
    generator: &FlowGeneratorState,
    rate: RateGenerator,
) -> Result<u64, SourceRefusal> {
    if generator.bytes_emitted > rate.total_bytes {
        return Err(SourceRefusal::RateBytesState(rate.total_bytes));
    }
    let expected_bytes = u128::from(generator.packets_emitted)
        .checked_mul(u128::from(rate.packet_size_bytes))
        .map(|bytes| bytes.min(u128::from(rate.total_bytes)))
        .ok_or(SourceRefusal::RateBookkeepingWidth)?;
    if u128::from(generator.bytes_emitted) != expected_bytes {
        return Err(SourceRefusal::RateBookkeeping(
            generator.bytes_emitted,
            expected_bytes,
        ));
    }
    Ok((rate.total_bytes - generator.bytes_emitted).div_ceil(rate.packet_size_bytes))
}
