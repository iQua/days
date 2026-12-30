//! The packets resident at one queue owner, each with the transmissions of it in progress and
//! whether it is terminal (dropped or delivered).
//!
//! A transmission start counts one more transmitter and reads the descriptor; its completion
//! counts one fewer. A packet is released, removed from the store, once no transmission of it is
//! in progress and it is terminal or the owner is partitioned (a CPU LP, whose next hop holds its
//! own copy). A CPU LP also releases a packet that it hands over without a transmission: a pause,
//! a resume, a credit return or a stage notify, which no completion follows.

use super::*;

/// The resident packets as the residency steps see them: one packet per payload identity.
pub(in crate::scalar) trait Store {
    fn contains(&self, payload: PayloadId) -> bool;
    fn get_mut(&mut self, payload: PayloadId) -> Option<&mut ResidentPacket>;
    fn insert(&mut self, packet: ResidentPacket) -> Option<ResidentPacket>;
    fn remove(&mut self, payload: PayloadId) -> Option<ResidentPacket>;
}

/// A new resident packet, with no transmission in progress. A payload already resident is an
/// error.
#[inline(always)]
pub(in crate::scalar) fn enter(
    packets: &mut impl Store,
    packet: PacketDescriptor,
    source_time_ns: Option<u64>,
) -> Result<(), ExecutionError> {
    if packets.contains(packet.id) {
        return Err(ExecutionError::DuplicatePayload(packet.id));
    }
    packets.insert(ResidentPacket {
        descriptor: packet,
        source_time_ns,
        transmitters: 0,
        before_trim: 0,
        terminal: false,
    });
    Ok(())
}

/// A transmission of `payload` starts: one more transmitter, and the descriptor it sends.
#[inline(always)]
pub(in crate::scalar) fn start(
    packets: &mut impl Store,
    node: NodeId,
    payload: PayloadId,
) -> Result<PacketDescriptor, ExecutionError> {
    let Some(packet) = packets.get_mut(payload) else {
        return Err(ExecutionError::UnknownPacket(payload));
    };
    packet.transmitters = packet
        .transmitters
        .checked_add(1)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(packet.descriptor)
}

/// A transmission of `payload` completes: one fewer transmitter, and the descriptor it sent. A
/// completion without a transmission in progress is an error. The packet is released when no transmission remains and it is terminal or the owner is
/// `partitioned`.
#[inline(always)]
pub(in crate::scalar) fn finish(
    packets: &mut impl Store,
    node: NodeId,
    payload: PayloadId,
    partitioned: bool,
) -> Result<PacketDescriptor, ExecutionError> {
    let Some(packet) = packets.get_mut(payload) else {
        return Err(ExecutionError::UnknownPacket(payload));
    };
    packet.transmitters =
        packet
            .transmitters
            .checked_sub(1)
            .ok_or(ExecutionError::UnexpectedTxComplete {
                node,
                expected: None,
                actual: payload,
            })?;
    let descriptor = if packet.before_trim != 0 {
        full_descriptor(packet)
    } else {
        packet.descriptor
    };
    if packet.transmitters == 0 && (packet.terminal || partitioned) {
        packets.remove(payload);
    }
    Ok(descriptor)
}

#[cold]
#[inline(never)]
fn full_descriptor(packet: &mut ResidentPacket) -> PacketDescriptor {
    let mut descriptor = packet.descriptor;
    if let PacketKind::RoceTrimmed(header) = descriptor.kind {
        descriptor.kind = PacketKind::RoceData(crate::RoceDataHeader {
            psn: header.psn,
            sent_time_ns: header.sent_time_ns,
            retransmission: header.retransmission,
        });
        descriptor.size_bytes = packet.before_trim as u64;
        packet.before_trim = 0;
    }
    descriptor
}

/// An event for another CPU LP takes `payload` along: the descriptor for the copy of that LP. The
/// packet is released when no transmission of it is in progress, since no completion follows,
/// unless it is `pinned`.
#[inline(always)]
pub(in crate::scalar) fn hand_over(
    packets: &mut impl Store,
    payload: PayloadId,
    pinned: bool,
) -> Result<PacketDescriptor, ExecutionError> {
    let Some(packet) = packets.get_mut(payload) else {
        return Err(ExecutionError::UnknownPacket(payload));
    };
    let descriptor = packet.descriptor;
    if packet.transmitters == 0 && !pinned {
        packets.remove(payload);
    }
    Ok(descriptor)
}

/// `payload` becomes terminal (dropped or delivered). It is released at once when no
/// transmission of it is in progress.
#[inline(always)]
pub(in crate::scalar) fn terminal(
    packets: &mut impl Store,
    payload: PayloadId,
) -> Result<(), ExecutionError> {
    let Some(packet) = packets.get_mut(payload) else {
        return Err(ExecutionError::UnknownPacket(payload));
    };
    packet.terminal = true;
    if packet.transmitters == 0 {
        packets.remove(payload);
    }
    Ok(())
}

impl Store for PacketStore<ResidentPacket> {
    #[inline(always)]
    fn contains(&self, payload: PayloadId) -> bool {
        self.contains_key(&payload)
    }

    #[inline(always)]
    fn get_mut(&mut self, payload: PayloadId) -> Option<&mut ResidentPacket> {
        PacketStore::get_mut(self, &payload)
    }

    #[inline(always)]
    fn insert(&mut self, packet: ResidentPacket) -> Option<ResidentPacket> {
        PacketStore::insert(self, packet)
    }

    #[inline(always)]
    fn remove(&mut self, payload: PayloadId) -> Option<ResidentPacket> {
        PacketStore::remove(self, &payload)
    }
}
