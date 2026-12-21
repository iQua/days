//! Packet obligations remaining at an image cut. The image supplies indexed
//! reads and set membership. Keep the scans in descriptor order.

use super::{CountError, add_packet_count};
use crate::{
    DcqcnReceiverState, DropMarkPolicy, FlowDescriptor, FlowGeneratorKind, FlowGeneratorState,
    FlowId, LinkId, NodeId, PacketDescriptor, PacketKind, PayloadId,
};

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

pub(super) trait Image {
    type Queue;
    fn flow(&self, id: FlowId) -> Option<&FlowDescriptor>;
    fn generator(&self, source: NodeId, id: FlowId) -> Option<&FlowGeneratorState>;
    fn queues(&self, link: LinkId) -> Option<&[Self::Queue]>;
    fn policy(queue: &Self::Queue) -> (Option<LinkId>, DropMarkPolicy);
    fn first_selection(&self, id: PayloadId) -> usize;
}

fn can_mark<I: Image>(view: &I, link: LinkId) -> bool {
    let Some(queues) = view.queues(link) else {
        return false;
    };
    let mut i = 0;
    while i < queues.len() {
        let (egress, policy) = I::policy(&queues[i]);
        if matches!(egress, Some(id) if id == link) && !matches!(policy, DropMarkPolicy::TailDrop) {
            return true;
        }
        i += 1;
    }
    false
}

fn dcqcn_data_can_still_emit_cnp(view: &impl Image, packet: &PacketDescriptor) -> bool {
    if !matches!(packet.kind, PacketKind::Data) {
        return false;
    }
    let Some(flow) = view.flow(packet.flow) else {
        return false;
    };
    let Some(sender) = view.generator(flow.source, flow.id) else {
        return false;
    };
    if !matches!(sender.kind, FlowGeneratorKind::Dcqcn(_)) {
        return false;
    }
    if packet.ecn_marked {
        return true;
    }
    // validate_route has ruled out revisits. The index of this occurrence
    // is the first selection of the link on the route.
    let mut i = 0;
    while i < flow.route.len() {
        if can_mark(view, flow.route[i]) && view.first_selection(packet.id) <= i {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) fn live_dcqcn_cnp_flows<'a>(
    view: &impl Image,
    count: usize,
    get: impl Fn(usize) -> &'a PacketDescriptor,
    insert: &mut impl FnMut(FlowId),
) {
    let mut i = 0;
    while i < count {
        let packet = get(i);
        if dcqcn_data_can_still_emit_cnp(view, packet) {
            insert(packet.flow);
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
        if packet.kind.is_data() {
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

// The extraction handles an explicit Option match.
#[allow(clippy::question_mark)]
pub(super) fn cnp_allocations(
    mut allocations: u64,
    receivers: &[DcqcnReceiverState],
    data: &[u64],
) -> Option<u64> {
    let mut i = 0;
    while i < receivers.len() {
        let Some(sum) = allocations.checked_add(data[receivers[i].flow.0 as usize]) else {
            return None;
        };
        allocations = sum;
        i += 1;
    }
    Some(allocations)
}
