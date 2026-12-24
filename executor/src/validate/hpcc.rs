//! Pure, Aeneas-friendly validation rules for HPCC configuration, generator state,
//! sender history, switch INT state, and live-INT conservation.

use crate::hpcc::{
    self, HpccConfig, HpccGenerator, HpccHistoryEntry, HpccPacketInt, HpccSenderHistory,
};
use crate::{
    FlowGeneratorState, FlowId, GeneratorStatus, PacketDescriptor, PacketKind, PayloadId,
    RoceReceiverState, SimulationImage, scalar,
};

/// Whether `image` has HPCC. A run has one set of handlers, so such an image has no selective RoCE
/// and no Swift.
pub(super) fn alone(image: &SimulationImage) -> Result<bool, &'static str> {
    if !scalar::image_has_hpcc(image) {
        return Ok(false);
    }
    if scalar::owns_selective_roce(&image.host_states) {
        return Err("an image cannot combine HPCC with selective RoCE recovery");
    }
    if scalar::image_has_swift(image) {
        return Err("an image cannot combine HPCC with Swift");
    }
    Ok(true)
}

/// Validate immutable HPCC configuration and route-derived wire overhead / pacing interval.
#[allow(clippy::too_many_arguments)]
pub(crate) fn validate_config(
    config: HpccConfig,
    hops: u64,
    mtu_bytes: u64,
    total_bytes: u64,
    rto_ns: u64,
    ack_every_packets: u64,
    pacing_interval_ns: u64,
    int_wire_bytes: u64,
) -> Option<&'static str> {
    if hops == 0 {
        return Some("HPCC forward route must traverse at least one switch egress");
    }
    if !hpcc::valid_config(config) {
        return Some("invalid HPCC controller configuration");
    }
    let Some(expected_overhead) = hpcc::int_wire_bytes(config, hops) else {
        return Some("HPCC INT wire overhead overflows u64");
    };
    if int_wire_bytes != expected_overhead {
        return Some("HPCC generator int_wire_bytes does not match hops * int_bytes_per_hop");
    }
    if mtu_bytes == 0 || mtu_bytes > u64::from(u32::MAX) {
        return Some("HPCC MTU must be in 1..=u32::MAX");
    }
    if total_bytes == 0 {
        return Some("HPCC total_bytes must be positive");
    }
    let Some(wire_mtu) = hpcc::data_wire_bytes(config, hops, mtu_bytes) else {
        return Some("HPCC wire MTU overflows u64");
    };
    let Some(expected_interval) = hpcc::pacing_interval_ns(wire_mtu, config.max_rate_bps) else {
        return Some("HPCC pacing interval overflows u64");
    };
    if pacing_interval_ns != expected_interval {
        return Some("HPCC pacing_interval_ns does not match ceil(wire_mtu * 8e9 / max_rate_bps)");
    }
    if !hpcc::can_reach_acks(config, mtu_bytes, total_bytes, rto_ns, ack_every_packets) {
        return Some("HPCC with rto_ns == 0 cannot reach ack_every_packets at W_min");
    }
    None
}

#[allow(clippy::manual_is_multiple_of)]
fn is_mtu_aligned(value: u64, total: u64, mtu: u64) -> bool {
    if value < total {
        value % mtu == 0
    } else {
        true
    }
}

fn validate_generator_counters(
    generator: &FlowGeneratorState,
    sender: &HpccGenerator,
) -> Option<&'static str> {
    let total = sender.pacer.total_bytes;
    let mtu = sender.pacer.mtu_bytes;
    if sender.pacer.credit_quanta != 0 {
        return Some("HPCC pacer cannot hold credit");
    }
    if generator.bytes_emitted > total {
        return Some("HPCC bytes_emitted exceeds total_bytes");
    }
    if sender.snd_una > generator.bytes_emitted {
        return Some("HPCC snd_una or next_psn out of range");
    }
    if sender.next_psn > total || sender.snd_una > sender.next_psn {
        return Some("HPCC snd_una or next_psn out of range");
    }
    if !is_mtu_aligned(sender.snd_una, total, mtu) {
        return Some("HPCC snd_una is not aligned to MTU");
    }
    if !is_mtu_aligned(sender.next_psn, total, mtu) {
        return Some("HPCC next_psn is not aligned to MTU");
    }
    if !is_mtu_aligned(generator.bytes_emitted, total, mtu) {
        return Some("HPCC bytes_emitted is not aligned to MTU");
    }
    let expected_packets = generator.bytes_emitted.div_ceil(mtu);
    if generator.packets_emitted != expected_packets {
        return Some("HPCC packets_emitted does not match bytes_emitted");
    }
    let outstanding = generator.bytes_emitted - sender.snd_una;
    if generator.feedback.outstanding_bytes != outstanding {
        return Some("HPCC feedback counters do not match bytes_emitted - snd_una");
    }
    if generator.feedback.unacknowledged_bytes != outstanding {
        return Some("HPCC feedback counters do not match bytes_emitted - snd_una");
    }
    None
}

fn validate_generator_flags(
    generator: &FlowGeneratorState,
    sender: &HpccGenerator,
) -> Option<&'static str> {
    let total = sender.pacer.total_bytes;
    if sender.pacer_armed && sender.window_parked {
        return Some("HPCC pacer cannot be both armed and window_parked");
    }
    if sender.window_parked {
        if generator.next_emission.status != GeneratorStatus::Blocked {
            return Some("HPCC window_parked is set but the generator is not Blocked");
        }
        if sender.next_psn >= total {
            return Some("HPCC window_parked is set with no remaining unsent data");
        }
        if sender.snd_una >= total {
            return Some("HPCC window_parked is set with no remaining unsent data");
        }
    }
    if sender.rto_ns == 0 && sender.rto_deadline_ns != 0 {
        return Some("HPCC rto_deadline_ns must be zero when rto_ns is zero");
    }
    if sender.rto_ns != 0
        && sender.snd_una >= generator.bytes_emitted
        && sender.rto_deadline_ns != 0
    {
        return Some("HPCC rto_deadline_ns must be zero when no bytes are outstanding");
    }
    None
}

fn validate_generator_status(
    generator: &FlowGeneratorState,
    sender: &HpccGenerator,
) -> Option<&'static str> {
    if let Some(err) = validate_generator_flags(generator, sender) {
        return Some(err);
    }
    if generator.next_emission.payload != sender.pacing_timer_payload {
        return Some("HPCC next_emission.payload does not match pacing_timer_payload");
    }
    let total = sender.pacer.total_bytes;
    let expected_status = if sender.snd_una >= total {
        GeneratorStatus::Finished
    } else if sender.pacer_armed {
        crate::scalar::hpcc::armed_status(generator, sender)
    } else {
        match generator.next_emission.status {
            GeneratorStatus::Blocked | GeneratorStatus::Stopped => generator.next_emission.status,
            _ => return Some("HPCC parked generator must have Blocked or Stopped status"),
        }
    };
    if generator.next_emission.status != expected_status {
        return Some("HPCC generator status does not match armed/settled status");
    }
    None
}

/// A pair whose stage has not started has sent nothing, and its pacer is off.
pub(crate) fn unreleased(generator: &FlowGeneratorState, sender: &HpccGenerator) -> bool {
    generator.bytes_emitted == 0
        && !sender.pacer_armed
        && !sender.window_parked
        && matches!(generator.next_emission.status, GeneratorStatus::Blocked)
}

/// Validate mutable HPCC sender state, status, and feedback counters (also checked on checkpoints).
pub(crate) fn validate_generator_state(
    generator: &FlowGeneratorState,
    sender: &HpccGenerator,
    hops: usize,
    history: &[HpccHistoryEntry],
) -> Option<&'static str> {
    if let Some(err) = validate_generator_counters(generator, sender) {
        return Some(err);
    }
    if !hpcc::valid_control_state(sender.config, hops, sender.control_state(), history) {
        return Some("HPCC controller state violates bounds or rate_from_window invariant");
    }
    validate_generator_status(generator, sender)
}

/// Validate that `receiver` is compatible with an HPCC sender's `total_bytes` and `int_wire_bytes`.
#[allow(clippy::manual_is_multiple_of)]
pub(crate) fn validate_receiver(
    receiver: &RoceReceiverState,
    sender: &HpccGenerator,
) -> Option<&'static str> {
    if receiver.total_bytes != sender.pacer.total_bytes {
        return Some("HPCC receiver total_bytes does not match sender");
    }
    if receiver.ack_size_bytes == 0 || receiver.ack_size_bytes <= sender.int_wire_bytes {
        return Some("HPCC receiver ack_size_bytes must strictly exceed int_wire_bytes");
    }
    if receiver.ack_every_packets == 0 {
        return Some("HPCC receiver ack_every_packets must be positive");
    }
    if receiver.expected_psn > receiver.total_bytes {
        return Some("HPCC receiver expected_psn exceeds total_bytes");
    }
    if receiver.expected_psn < receiver.total_bytes
        && receiver.expected_psn % sender.pacer.mtu_bytes != 0
    {
        return Some("HPCC receiver expected_psn is not aligned to MTU");
    }
    None
}

/// The first Go-back-N receiver of a host whose state its specification does not have.
pub(super) fn wrong_receiver(rows: &[RoceReceiverState]) -> Option<FlowId> {
    let mut i = 0;
    while i < rows.len() {
        let row = &rows[i];
        let nacked = match row.last_nack {
            Some(mark) => mark.expected_psn,
            None => 0,
        };
        if row.expected_psn > row.total_bytes
            || row.packets_since_ack >= row.ack_every_packets
            || nacked > row.expected_psn
        {
            return Some(row.flow);
        }
        i += 1;
    }
    None
}

/// Check that a `live_int` table is sorted strictly ascending by `PayloadId`.
pub(crate) fn live_int_is_sorted(table: &[HpccPacketInt]) -> bool {
    let mut i = 1;
    while i < table.len() {
        if table[i - 1].payload.0 >= table[i].payload.0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Check that a `histories` table is sorted strictly ascending by `FlowId`.
pub(crate) fn histories_are_sorted(histories: &[HpccSenderHistory]) -> bool {
    let mut i = 1;
    while i < histories.len() {
        if histories[i - 1].flow.0 >= histories[i].flow.0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Check that a live INT record exists for `payload` with exactly `expected_hops` hops.
pub(crate) fn live_int_matches(
    table: &[HpccPacketInt],
    payload: PayloadId,
    expected_hops: usize,
) -> bool {
    let mut i = 0;
    while i < table.len() {
        let key = table[i].payload.0;
        if key == payload.0 {
            return table[i].hops.len() == expected_hops;
        }
        if key > payload.0 {
            return false;
        }
        i += 1;
    }
    false
}

/// The table has one record for each of the `expected` packets, with its number of hops, and no other.
pub(crate) fn live_int_is(table: &[HpccPacketInt], expected: &[(PayloadId, usize)]) -> bool {
    if table.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    while i < expected.len() {
        let (payload, hops) = expected[i];
        if !live_int_matches(table, payload, hops) {
            return false;
        }
        i += 1;
    }
    true
}

/// What is wrong with a resident HPCC packet.
pub(super) enum PacketRefusal {
    Data,
    Reply,
    NoReceiver,
}

/// A resident data packet carries one packet of its flow's bytes. A reply names a packet boundary
/// that the receiver has reached. `peer` gives the receiver's frontier and reply size.
pub(super) fn packet(
    packet: &PacketDescriptor,
    sender: &HpccGenerator,
    peer: impl FnOnce() -> Option<(u64, u64)>,
) -> Result<(), PacketRefusal> {
    let (mtu, total) = (sender.pacer.mtu_bytes, sender.pacer.total_bytes);
    match packet.kind {
        PacketKind::HpccData(header) => {
            let payload = u64::from(header.payload_bytes);
            if payload == 0
                || header.psn >= total
                || !header.psn.is_multiple_of(mtu)
                || payload != hpcc::packet_payload_bytes(mtu, total, header.psn)
            {
                return Err(PacketRefusal::Data);
            }
            match payload.checked_add(sender.int_wire_bytes) {
                Some(wire) if wire == packet.size_bytes => {}
                _ => return Err(PacketRefusal::Data),
            }
        }
        PacketKind::HpccAck(header) | PacketKind::HpccNack(header) => {
            let (expected, size) = peer().ok_or(PacketRefusal::NoReceiver)?;
            if !super::roce_boundary(header.acknowledgment, mtu, total)
                || header.acknowledgment > expected
                || packet.size_bytes != size
                || u64::from(header.acknowledged_bytes) > mtu
            {
                return Err(PacketRefusal::Reply);
            }
        }
        _ => {}
    }
    Ok(())
}
