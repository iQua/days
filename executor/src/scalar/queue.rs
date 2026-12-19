//! The queue policy and the waiting queue of one switch egress.
//!
//! An arrival the PFC monitor does not veto gets one decision, tail drop or the ECN ramp, on the
//! waiting count and bytes before it. An admitted packet then joins the waiting queue where its
//! discipline places it. A queue without a PFC monitor serves its head.

use super::pfc::{egress, host, order, reception};
use super::*;

/// Where an admitted packet joins the waiting queue. FIFO, DRR and WRR append, static priority
/// inserts at its rank and WFQ ranks the packet by finish tag itself.
#[derive(Clone, Copy)]
pub(in crate::scalar) enum Place {
    Tail,
    At(usize),
    Ranked,
}

/// The waiting queue as an arrival sees it, in queue order. `count` is its length.
pub(in crate::scalar) trait Waiting {
    fn count(&self) -> u64;
    fn append(&mut self, id: PayloadId);
    fn put(&mut self, position: usize, id: PayloadId);
}

impl Waiting for std::collections::VecDeque<PayloadId> {
    #[inline]
    fn count(&self) -> u64 {
        u64::try_from(self.len()).unwrap_or(u64::MAX)
    }

    #[inline]
    fn append(&mut self, id: PayloadId) {
        self.push_back(id);
    }

    #[inline]
    fn put(&mut self, position: usize, id: PayloadId) {
        self.insert(position, id);
    }
}

/// Tail drop or the ECN ramp on the waiting count and bytes before the arrival. The ramp's draw
/// is keyed by the image seed, the event's switch, the queue slot and the event's payload.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn decide(
    policy: &crate::DropMarkPolicy,
    capacity: u64,
    waiting: u64,
    bytes: u64,
    packet: PacketDescriptor,
    seed: u64,
    parent: Event,
    queue_id: u64,
) -> Result<QueueAdmissionAction, ExecutionError> {
    match policy {
        crate::DropMarkPolicy::TailDrop => {
            taildrop_action(capacity, waiting, bytes, packet.size_bytes, parent.target)
        }
        crate::DropMarkPolicy::EcnRamp(ramp) => Ok(ecn_ramp_action(
            ramp,
            bytes,
            packet,
            seed,
            parent.target,
            queue_id,
            parent.payload,
        )),
    }
}

/// One arrival at a switch egress. The policy decides on the waiting count and the bytes the
/// buffer is about to charge, only after the monitor's veto. An admitted packet then joins the
/// waiting queue. Placement follows the charge, so a failed charge places nothing.
#[allow(clippy::too_many_arguments)]
#[inline(always)]
pub(in crate::scalar) fn arrive<K: order::Lane, C: reception::Controllers>(
    parent: Event,
    queue_id: u64,
    packet: PacketDescriptor,
    flow: &crate::FlowDescriptor,
    incoming: Option<LinkId>,
    policy: &crate::DropMarkPolicy,
    capacity: u64,
    seed: u64,
    buffer: egress::Buffer<'_, K>,
    port: egress::PortState<'_, C>,
    pending: &mut bool,
    dropped: &mut u64,
    waiting: &mut impl Waiting,
    place: Place,
) -> Result<egress::Admission, ExecutionError> {
    let count = waiting.count();
    let bytes = *buffer.bytes;
    let admission = egress::arrive(
        parent,
        queue_id,
        packet,
        flow,
        incoming,
        buffer,
        port,
        pending,
        dropped,
        #[inline(always)]
        move || {
            decide(
                policy, capacity, count, bytes, packet, seed, parent, queue_id,
            )
        },
    );
    // Pass the result through unchanged: rebuilding it copies the threshold record.
    if let Ok(egress::Admission { kept: true, .. }) = &admission {
        match place {
            Place::Tail => waiting.append(parent.payload),
            Place::At(position) => waiting.put(position, parent.payload),
            Place::Ranked => {}
        }
    }
    admission
}

/// A queue whose every waiting packet is eligible serves its head: remove it, let the discipline
/// check it, commit it to service and debit its bytes, in that order.
#[inline(always)]
pub(in crate::scalar) fn head(
    node: NodeId,
    waiting: &mut impl host::Queue,
    busy: &mut Option<PayloadId>,
    bytes: &mut u64,
    size: u64,
    discipline: impl FnOnce(PayloadId) -> Result<(), ExecutionError>,
) -> Result<PayloadId, ExecutionError> {
    let payload = waiting
        .pop()
        .ok_or(ExecutionError::InvalidSchedulerState(node))?;
    discipline(payload)?;
    *busy = Some(payload);
    *bytes = bytes
        .checked_sub(size)
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(payload)
}

/// The full-mode observation of a ramp decision. The CE bit after is set by a mark.
#[inline]
pub(in crate::scalar) fn aqm_record(
    parent: Event,
    queue_id: u64,
    bytes: u64,
    packet: PacketDescriptor,
    policy: crate::EcnRampPolicy,
    action: QueueAdmissionAction,
) -> AqmTransitionRecord {
    let (ecn_after, action) = match action {
        QueueAdmissionAction::Enqueue => (packet.ecn_marked, AqmTransitionAction::Enqueue),
        QueueAdmissionAction::Mark => (true, AqmTransitionAction::Mark),
        QueueAdmissionAction::Drop => (packet.ecn_marked, AqmTransitionAction::Drop),
    };
    AqmTransitionRecord {
        key: parent.key,
        node: parent.target,
        queue_id,
        payload: parent.payload,
        queued_bytes_before: bytes,
        packet_size_bytes: packet.size_bytes,
        ecn_before: packet.ecn_marked,
        ecn_after,
        policy,
        action,
    }
}
