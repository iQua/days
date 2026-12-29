//! Admission of a host's constant sources. Each check reads the generator, its image
//! packet and its initial events through the caller's lookups.

use crate::{
    ConstantGenerator, FlowGeneratorState, FlowId, GeneratorStatus, GeneratorTermination,
    PacketDescriptor, PacketKind, PayloadId,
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

/// Whether a packet of a constant source's flow has the size of the source, if it is data.
pub(super) fn full_packet(packet: &PacketDescriptor, packet_size_bytes: u64) -> bool {
    !packet.kind.is_data() || packet.size_bytes == packet_size_bytes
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
