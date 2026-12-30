//! Packet obligations remaining at an image cut. The image supplies indexed
//! reads and set membership. Keep the scans in descriptor order.

use super::{CountError, add_packet_count};
use crate::{FlowId, PacketDescriptor, PacketKind, PayloadId};

pub(super) fn executable_resident_packets(
    initial: &[PacketDescriptor],
    scheduled: impl Fn(PayloadId) -> bool,
    live: impl Fn(PayloadId) -> bool,
    visit: &mut impl FnMut(usize),
) {
    let mut i = 0;
    while i < initial.len() {
        let packet = &initial[i];
        if !packet.kind.is_control_frame()
            && !packet.kind.is_timer_token()
            && !scheduled(packet.id)
            && (!matches!(packet.kind, PacketKind::TcpData(_)) || live(packet.id))
        {
            visit(i);
        }
        i += 1;
    }
}

pub(super) fn resident_counts<'a>(
    count: usize,
    get: impl Fn(usize) -> &'a PacketDescriptor,
    data: &mut [u64],
    feedback: &mut [u64],
) -> Result<(), CountError> {
    let mut i = 0;
    while i < count {
        let packet = get(i);
        let slot = packet.flow.0 as usize;
        if packet.kind.travels_forward() {
            add_packet_count(&mut data[slot], 1)?;
        } else {
            add_packet_count(&mut feedback[slot], 1)?;
        }
        i += 1;
    }
    Ok(())
}

/// One possible reply per data packet, including those already in flight.
pub(super) fn replies(
    flow: FlowId,
    generated: u64,
    data: &mut [u64],
    feedback: &mut [u64],
) -> Result<(), CountError> {
    let slot = flow.0 as usize;
    add_packet_count(&mut data[slot], generated)?;
    add_packet_count(&mut feedback[slot], data[slot])
}
