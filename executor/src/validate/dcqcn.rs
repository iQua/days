//! Admission of an unreliable DCQCN flow's sender: its controller, its pacer and the pending
//! tick's token. The check reads the generator, its image packet and its initial events through
//! the caller's lookups; the caller turns a refusal into its message.

use crate::scalar::{paced_packet_cost, pacing_credit_scale, pacing_tick_credit};
use crate::{
    DcqcnArithmeticError, DcqcnController, DcqcnGenerator, FlowGeneratorState, FlowId,
    GeneratorStatus, PacketDescriptor, PayloadId,
};

use super::source::{SourceRefusal, plain_data, rate_remaining};

/// Why an admitted image cannot hold an unreliable DCQCN sender.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DcqcnRefusal {
    Config(DcqcnArithmeticError),
    Inconsistent,
    Controller(&'static str),
    BytesExceed(u64, u64),
    Scale,
    Tick,
    CreditRoom,
    Status(GeneratorStatus, u64),
    Counts(SourceRefusal),
    UnknownToken(PayloadId),
    MarkedToken,
    Token(PayloadId),
    NextCost,
    TickStatus,
    OffGrid,
    StoppedEarly,
}

impl DcqcnRefusal {
    pub(super) fn message(self, flow: FlowId) -> String {
        match self {
            Self::Config(error) => {
                format!("flow {flow:?} has invalid DCQCN configuration: {error}")
            }
            Self::Inconsistent => format!(
                "flow {flow:?} DCQCN rate, packet, CNP, or controller state is inconsistent"
            ),
            Self::Controller(what) => format!("flow {flow:?} DCQCN {what}"),
            Self::BytesExceed(bytes, total) => {
                format!("flow {flow:?} DCQCN emitted bytes {bytes} exceed total bytes {total}")
            }
            Self::Scale => format!("flow {flow:?} DCQCN credit scale exceeds u128"),
            Self::Tick => format!("flow {flow:?} DCQCN tick credit exceeds u128"),
            Self::CreditRoom => {
                format!("flow {flow:?} DCQCN pacing credit can exceed u128 before stop")
            }
            Self::Status(status, remaining) => format!(
                "flow {flow:?} DCQCN status {status:?} is inconsistent with {remaining} remaining bytes"
            ),
            Self::Counts(SourceRefusal::RateBytesState(total)) => {
                format!("flow {flow:?} DCQCN emitted byte state exceeds total bytes {total}")
            }
            Self::Counts(SourceRefusal::RateBookkeepingWidth) => {
                format!("flow {flow:?} DCQCN byte bookkeeping exceeds u128")
            }
            Self::Counts(SourceRefusal::RateBookkeeping(actual, expected)) => {
                format!("flow {flow:?} DCQCN records {actual} emitted bytes, expected {expected}")
            }
            Self::Counts(refusal) => refusal.message(flow),
            Self::UnknownToken(payload) => {
                format!("flow {flow:?} DCQCN pacing timer references unknown packet {payload:?}")
            }
            Self::MarkedToken => format!("flow {flow:?} unissued pacing token is ECN-marked"),
            Self::Token(payload) => format!(
                "flow {flow:?} DCQCN pacing token {payload:?} does not match its next data packet"
            ),
            Self::NextCost => {
                format!("flow {flow:?} DCQCN next-packet credit cost exceeds u128")
            }
            Self::TickStatus => {
                format!("flow {flow:?} DCQCN timer status disagrees with next-tick credit")
            }
            Self::OffGrid => {
                format!("flow {flow:?} DCQCN data pacing event is missing or off-grid")
            }
            Self::StoppedEarly => {
                format!("flow {flow:?} DCQCN is Stopped at or before stop time")
            }
        }
    }
}

/// A CNP has 64 bytes.
pub(super) const fn cnp(bytes: u64) -> bool {
    bytes == 64
}

/// Range checks of a Mellanox-form controller held in an image: `DcqcnController::
/// validate_state`, and both rates within `[dcqcn_rate_floor_bps(minimum), maximum]`, the range
/// the controller's transitions keep.
pub(super) fn controller_state(controller: DcqcnController) -> Result<(), &'static str> {
    controller.validate_state()?;
    let floor = crate::dcqcn::dcqcn_rate_floor_bps(controller.config.minimum_rate_bps);
    let maximum = controller.config.maximum_rate_bps;
    if controller.current_rate_bps < floor
        || controller.current_rate_bps > maximum
        || controller.target_rate_bps < floor
        || controller.target_rate_bps > maximum
    {
        return Err("has a DCQCN rate outside the controller's reachable range");
    }
    Ok(())
}

/// The pacing ticks of a pending sender: the pending tick, also when it is after the stop time,
/// and every later grid tick up to the inclusive stop time.
fn remaining_ticks(generator: &FlowGeneratorState, interval_ns: u64, stop_time_ns: u64) -> u128 {
    let status = generator.next_emission.status;
    if status == GeneratorStatus::Scheduled || status == GeneratorStatus::Blocked {
        let departure = generator.next_emission.departure_time_ns;
        u128::from(stop_time_ns.saturating_sub(departure) / interval_ns) + 1
    } else {
        0
    }
}

/// Whether `credit + maximum · interval · ticks`, the credit after `ticks` more ticks at the
/// maximum rate, fits in `u128`.
fn credit_room(credit: u128, maximum_rate_bps: u64, interval_ns: u64, ticks: u128) -> bool {
    match pacing_tick_credit(maximum_rate_bps, interval_ns) {
        Some(per_tick) => match per_tick.checked_mul(ticks) {
            Some(future) => future.checked_add(credit).is_some(),
            None => false,
        },
        None => false,
    }
}

/// An unreliable DCQCN sender: a valid controller whose current rate the pacer mirrors, a pacer
/// of denominator one, credit that stays in `u128` up to the stop time at the maximum rate, a
/// status and counts that fit the remaining bytes, and a pending tick's token: its next data packet,
/// unmarked, of the next packet's size, with a status that is the next tick's credit decision, a
/// deadline on the pacer's grid and one matching `PacingTimer`. Returns whether the sender is
/// pending, and so claims its tick.
// The remainder test is the one the extraction models.
#[allow(clippy::manual_is_multiple_of)]
pub(super) fn sender(
    generator: &FlowGeneratorState,
    state: DcqcnGenerator,
    stop_time_ns: u64,
    packet: impl Fn(PayloadId) -> Option<PacketDescriptor>,
    ticks: impl Fn(PayloadId, u64) -> usize,
) -> Result<bool, DcqcnRefusal> {
    let controller = state.controller;
    if let Err(error) = controller.config.validate() {
        return Err(DcqcnRefusal::Config(error));
    }
    let rate = state.rate;
    if rate.pacing_interval_ns == 0
        || rate.packet_size_bytes == 0
        || rate.total_bytes == 0
        || rate.rate_denominator != 1
        || rate.rate_numerator_bits_per_second != controller.current_rate_bps
    {
        return Err(DcqcnRefusal::Inconsistent);
    }
    if let Err(what) = controller_state(controller) {
        return Err(DcqcnRefusal::Controller(what));
    }
    if generator.bytes_emitted > rate.total_bytes {
        return Err(DcqcnRefusal::BytesExceed(
            generator.bytes_emitted,
            rate.total_bytes,
        ));
    }
    let scale = pacing_credit_scale(rate.rate_denominator).ok_or(DcqcnRefusal::Scale)?;
    let tick = pacing_tick_credit(controller.current_rate_bps, rate.pacing_interval_ns)
        .ok_or(DcqcnRefusal::Tick)?;
    let future = remaining_ticks(generator, rate.pacing_interval_ns, stop_time_ns);
    if !credit_room(
        rate.credit_quanta,
        controller.config.maximum_rate_bps,
        rate.pacing_interval_ns,
        future,
    ) {
        return Err(DcqcnRefusal::CreditRoom);
    }
    let remaining_bytes = rate.total_bytes - generator.bytes_emitted;
    let status = generator.next_emission.status;
    let active = status == GeneratorStatus::Scheduled || status == GeneratorStatus::Blocked;
    if (status == GeneratorStatus::Finished) != (remaining_bytes == 0) {
        return Err(DcqcnRefusal::Status(status, remaining_bytes));
    }
    if let Err(refusal) = rate_remaining(generator, rate) {
        return Err(DcqcnRefusal::Counts(refusal));
    }
    if active {
        let payload = generator.next_emission.payload;
        let Some(data) = packet(payload) else {
            return Err(DcqcnRefusal::UnknownToken(payload));
        };
        if data.ecn_marked {
            return Err(DcqcnRefusal::MarkedToken);
        }
        let expected_size = rate.packet_size_bytes.min(remaining_bytes);
        if data.flow != generator.flow || !plain_data(data.kind) || data.size_bytes != expected_size
        {
            return Err(DcqcnRefusal::Token(data.id));
        }
        let packet_cost = paced_packet_cost(expected_size, scale).ok_or(DcqcnRefusal::NextCost)?;
        let can_emit = match rate.credit_quanta.checked_add(tick) {
            Some(credit) => credit >= packet_cost,
            None => false,
        };
        let expected_status = if can_emit {
            GeneratorStatus::Scheduled
        } else {
            GeneratorStatus::Blocked
        };
        if status != expected_status {
            return Err(DcqcnRefusal::TickStatus);
        }
        let deadline = generator.next_emission.departure_time_ns;
        if deadline < rate.first_pacing_time_ns
            || (deadline - rate.first_pacing_time_ns) % rate.pacing_interval_ns != 0
            || ticks(data.id, deadline) != 1
        {
            return Err(DcqcnRefusal::OffGrid);
        }
    } else if status == GeneratorStatus::Stopped
        && generator.next_emission.departure_time_ns <= stop_time_ns
    {
        return Err(DcqcnRefusal::StoppedEarly);
    }
    Ok(active)
}
