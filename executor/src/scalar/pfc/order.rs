//! FIFO ordering under PFC.

use super::*;

#[cfg(test)]
mod tests;

/// The packets of one FIFO PFC queue by PFC class, in queue order, keyed by arrival order.
///
/// A FIFO queue appends every admitted packet (`switch_remote_arrival`) and removes only the
/// packet it serves, so queue order is arrival order. Numbering the packets in arrival order
/// (`next_seq`) therefore gives every queued packet a key that increases along the queue, and each
/// class's keys, kept in queue order, form a sorted sequence. Then:
/// - the first queued packet whose class is not paused is the smallest front key among the
///   classes that are not paused: one comparison per class, with no queued packet read;
/// - its queue position is the number of keys below its own, summed over the classes by binary
///   search, so the queue itself is not scanned either.
///
/// It is built from the queue when a class of the queue is first paused (a PFC PAUSE frame, or a
/// paused class in the state the run starts from), so a queue that is never paused pays nothing;
/// from then on every admission appends to it and every service removes the served packet. The
/// served packet is always the front of its class: it is either the queue head, whose key is the
/// smallest of all, or the packet the order itself selected.
pub(in crate::scalar) struct PfcClassOrder<K = std::collections::VecDeque<u64>> {
    pub(in crate::scalar) next_seq: u64,
    pub(in crate::scalar) classes: [K; 8],
}

/// Storage primitives of a class's arrival keys, in logical order.
pub(in crate::scalar) trait Lane {
    fn append(&mut self, key: u64);
    fn take_front(&mut self) -> Option<u64>;
    fn slices(&self) -> (&[u64], &[u64]);
}

impl Lane for std::collections::VecDeque<u64> {
    #[inline]
    fn append(&mut self, key: u64) {
        self.push_back(key);
    }

    #[inline]
    fn take_front(&mut self) -> Option<u64> {
        self.pop_front()
    }

    #[inline]
    fn slices(&self) -> (&[u64], &[u64]) {
        self.as_slices()
    }
}

#[inline]
pub(in crate::scalar) fn needed(controlled: bool, fifo: bool, present: bool) -> bool {
    controlled && fifo && !present
}

impl<K: Lane> PfcClassOrder<K> {
    pub(in crate::scalar) fn build(
        classes: [K; 8],
        left: &[PayloadId],
        right: &[PayloadId],
        class: impl Fn(PayloadId) -> Result<usize, ExecutionError>,
    ) -> Result<Self, ExecutionError> {
        let mut order = Self {
            next_seq: 0,
            classes,
        };
        let mut i = 0;
        while i < left.len() + right.len() {
            order.push(class(at(left, right, i))?);
            i += 1;
        }
        Ok(order)
    }

    #[inline]
    pub(in crate::scalar) fn push(&mut self, class: usize) {
        self.classes[class].append(self.next_seq);
        self.next_seq += 1;
    }

    #[inline]
    fn lane(&self, p: usize) -> Keys<'_> {
        let (left, right) = self.classes[p].slices();
        Keys(left, right)
    }

    #[inline]
    pub(in crate::scalar) fn pop(&mut self, class: usize) -> Option<u64> {
        self.classes[class].take_front()
    }
}

impl<'a> Waiting<'a> {
    #[inline]
    pub(super) fn from_slices<K: Lane>(
        payloads: (&'a [PayloadId], &'a [PayloadId]),
        order: Option<&'a PfcClassOrder<K>>,
    ) -> Self {
        let Some(index) = order else {
            return Self {
                payloads,
                order: None,
            };
        };
        let lanes = [
            index.lane(0),
            index.lane(1),
            index.lane(2),
            index.lane(3),
            index.lane(4),
            index.lane(5),
            index.lane(6),
            index.lane(7),
        ];
        Self {
            payloads,
            order: Some(lanes),
        }
    }
}

/// Reconstruct the waiting byte count and decide whether to build the
/// class rings now. An idle, unpaused FIFO can defer that work.
pub(in crate::scalar) fn restore(
    node: NodeId,
    fifo: bool,
    sets: Option<&[impl reception::Controllers; 8]>,
    payloads: (&[PayloadId], &[PayloadId]),
    size: impl Fn(PayloadId) -> Option<u64>,
) -> Result<(u64, bool), ExecutionError> {
    let build = match sets {
        Some(sets) if fifo => any_paused(sets),
        _ => false,
    };
    let (left, right) = payloads;
    let mut bytes = 0_u64;
    let mut i = 0;
    while i < left.len() + right.len() {
        let payload = at(left, right, i);
        let amount = size(payload).ok_or(ExecutionError::UnknownPacket(payload))?;
        bytes = bytes
            .checked_add(amount)
            .ok_or(ExecutionError::CounterOverflow(node))?;
        i += 1;
    }
    Ok((bytes, build))
}

#[inline]
pub(in crate::scalar) fn any_paused(sets: &[impl reception::Controllers; 8]) -> bool {
    let mut p = 0;
    while p < 8 {
        if sets[p].len() != 0 {
            return true;
        }
        p += 1;
    }
    false
}

/// A wake reserves a new choice. Consult the current queue and controller sets.
#[inline]
pub(in crate::scalar) fn first<'a, K: Lane + 'a>(
    node: NodeId,
    queue: &impl host::Queue,
    sets: &[impl reception::Controllers; 8],
    order: impl FnOnce() -> Option<&'a PfcClassOrder<K>>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: impl Fn(FlowId) -> Result<&'a crate::FlowDescriptor, ExecutionError>,
) -> Result<(Option<(usize, PayloadId)>, usize), ExecutionError> {
    let Some(head) = queue.head() else {
        return Ok((None, 0));
    };
    if !any_paused(sets) {
        return Ok((Some((0, head)), 0));
    }
    paused(node, queue, sets, order(), packet, flow)
}

// Keep the eight split class views out of the common, unpaused service path.
#[inline(never)]
fn paused<'a, K: Lane>(
    node: NodeId,
    queue: &impl host::Queue,
    sets: &[impl reception::Controllers; 8],
    order: Option<&PfcClassOrder<K>>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: impl Fn(FlowId) -> Result<&'a crate::FlowDescriptor, ExecutionError>,
) -> Result<(Option<(usize, PayloadId)>, usize), ExecutionError> {
    let waiting = Waiting::from_slices(queue.slices(), order);
    waiting.first(node, &reception::mask(sets), |id| {
        reception::class(id, &packet, &flow)
    })
}

/// First in eligible order, with the route of the winner even when the
/// wake token has already left the packet store.
#[inline]
pub(in crate::scalar) fn selected<'a>(
    first: Option<(usize, PayloadId)>,
    packet: impl FnOnce(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    route: impl FnOnce(
        PacketDescriptor,
    ) -> Result<(&'a crate::FlowDescriptor, Option<LinkId>), ExecutionError>,
) -> Result<Option<PfcSelection>, ExecutionError> {
    let Some((position, payload)) = first else {
        return Ok(None);
    };
    let packet = packet(payload)?;
    let (flow, incoming_link) = route(packet)?;
    Ok(Some(PfcSelection {
        position,
        packet,
        priority: usize::from(flow.packet_priority(packet.kind)),
        incoming_link,
    }))
}

/// The round-robin discipline selects by eligible rank. Keep each
/// original position and incoming link aligned with the scheduler input.
pub(in crate::scalar) struct Eligible {
    slots: Vec<(usize, usize, Option<LinkId>)>,
    pub(in crate::scalar) packets: Vec<PacketDescriptor>,
}

impl Eligible {
    #[inline]
    pub(in crate::scalar) fn winner(&self, rank: usize) -> PfcSelection {
        let (position, priority, incoming_link) = self.slots[rank];
        PfcSelection {
            position,
            priority,
            incoming_link,
            packet: self.packets[rank],
        }
    }
}

#[inline]
pub(in crate::scalar) fn open(sets: Option<&[impl reception::Controllers; 8]>, p: usize) -> bool {
    match sets {
        Some(sets) => sets[p].len() == 0,
        None => true,
    }
}

pub(in crate::scalar) fn candidates<'a>(
    queue: &impl host::Queue,
    sets: Option<&[impl reception::Controllers; 8]>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: impl Fn(FlowId) -> Result<&'a crate::FlowDescriptor, ExecutionError>,
    incoming: impl Fn(&'a crate::FlowDescriptor, PacketKind) -> Result<Option<LinkId>, ExecutionError>,
) -> Result<Eligible, ExecutionError> {
    let (left, right) = queue.slices();
    let mut slots = Vec::new();
    let mut packets = Vec::new();
    let mut position = 0;
    while position < left.len() + right.len() {
        let d = packet(at(left, right, position))?;
        let f = flow(d.flow)?;
        let priority = usize::from(f.packet_priority(d.kind));
        if open(sets, priority) {
            slots.push((position, priority, incoming(f, d.kind)?));
            packets.push(d);
        }
        position += 1;
    }
    Ok(Eligible { slots, packets })
}

/// Variant of [`candidates`] used only by per-packet spraying (`SPRAY = true`), where a packet's
/// incoming link depends on its committed per-packet path choice (`PacketDescriptor`), not only
/// `(flow, kind)`. Never called on static images.
#[cold]
pub(in crate::scalar) fn candidates_by_packet<'a>(
    queue: &impl host::Queue,
    sets: Option<&[impl reception::Controllers; 8]>,
    packet: impl Fn(PayloadId) -> Result<PacketDescriptor, ExecutionError>,
    flow: impl Fn(FlowId) -> Result<&'a crate::FlowDescriptor, ExecutionError>,
    incoming: impl Fn(PacketDescriptor) -> Result<Option<LinkId>, ExecutionError>,
) -> Result<Eligible, ExecutionError> {
    let (left, right) = queue.slices();
    let mut slots = Vec::new();
    let mut packets = Vec::new();
    let mut position = 0;
    while position < left.len() + right.len() {
        let d = packet(at(left, right, position))?;
        let f = flow(d.flow)?;
        let priority = usize::from(f.packet_priority(d.kind));
        if open(sets, priority) {
            slots.push((position, priority, incoming(d)?));
            packets.push(d);
        }
        position += 1;
    }
    Ok(Eligible { slots, packets })
}
