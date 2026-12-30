//! The run's records of one packet event.
//!
//! Every observation mode keeps the totals. Full observation also retains the descriptor, writes
//! the arrival or departure row and, at a switch queue, the scheduler row. A switch arrival that
//! the queue policy marks writes the congestion bit of the resident packet before it is recorded.

use super::*;

/// What the records of an event read and write. `TransitionState` keeps all of them.
pub(in crate::scalar) trait Sink {
    fn full(&self) -> bool;
    fn totals(&mut self) -> &mut RunSummary;
    /// The resident packet with this payload.
    fn resident(&mut self, payload: PayloadId) -> Option<&mut ResidentPacket>;
    /// The retained descriptor of this payload.
    fn retained(&mut self, payload: PayloadId) -> Option<&mut PacketDescriptor>;
    /// Retains a descriptor whose payload has none yet.
    fn retain(&mut self, packet: PacketDescriptor);
    fn arrived(&mut self, key: EventKey, row: PacketArrivalObservation);
    fn departed(&mut self, key: EventKey, row: PacketDeparture);
    /// The scheduler row of an admitted arrival at a switch queue, after its enqueue.
    fn enqueued(
        &mut self,
        node: NodeId,
        key: EventKey,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError>;
    /// The scheduler row of a completed transmission at a switch queue.
    fn completed(
        &mut self,
        node: NodeId,
        key: EventKey,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError>;
}

pub(in crate::scalar) fn add(
    total: &mut u128,
    value: u64,
    node: NodeId,
) -> Result<(), ExecutionError> {
    *total = total
        .checked_add(u128::from(value))
        .ok_or(ExecutionError::CounterOverflow(node))?;
    Ok(())
}

/// One more packet of `size` bytes: the packet count first, then the bytes.
#[inline(always)]
fn count(
    packets: &mut u128,
    bytes: &mut u128,
    size: u64,
    node: NodeId,
) -> Result<(), ExecutionError> {
    add(packets, 1, node)?;
    add(bytes, size, node)
}

/// Full observation retains the first copy of each payload's descriptor. A later copy only adds
/// its congestion mark.
#[cold]
#[inline(never)]
pub(in crate::scalar) fn observe(
    sink: &mut impl Sink,
    packet: PacketDescriptor,
) -> Result<(), ExecutionError> {
    if let Some(observed) = sink.retained(packet.id) {
        return crate::result::merge_observed(observed, packet);
    }
    sink.retain(packet);
    Ok(())
}

/// A packet a host injects. Full observation retains it before the fallible totals.
#[inline(always)]
pub(in crate::scalar) fn sourced(
    sink: &mut impl Sink,
    node: NodeId,
    packet: PacketDescriptor,
) -> Result<(), ExecutionError> {
    if sink.full() {
        observe(sink, packet)?;
    }
    let totals = sink.totals();
    count(
        &mut totals.sourced_packets,
        &mut totals.sourced_bytes,
        packet.size_bytes,
        node,
    )
}

/// A completed transmission.
#[inline(always)]
pub(in crate::scalar) fn departure(
    sink: &mut impl Sink,
    node: NodeId,
    packet: PacketDescriptor,
    key: EventKey,
) -> Result<(), ExecutionError> {
    let full = sink.full();
    if full {
        observe(sink, packet)?;
    }
    let totals = sink.totals();
    count(
        &mut totals.departed_packets,
        &mut totals.departed_bytes,
        packet.size_bytes,
        node,
    )?;
    if full {
        departed(sink, node, packet, key)?;
    }
    Ok(())
}

/// Full observation only: the departure row, then the switch queue's completion row.
#[cold]
#[inline(never)]
fn departed(
    sink: &mut impl Sink,
    node: NodeId,
    packet: PacketDescriptor,
    key: EventKey,
) -> Result<(), ExecutionError> {
    sink.departed(
        key,
        PacketDeparture {
            payload: packet.id,
            time_ns: key.time_ns,
        },
    );
    sink.completed(node, key, packet)
}

/// A processed arrival, counted once under its disposition.
#[inline(always)]
pub(in crate::scalar) fn arrival(
    sink: &mut impl Sink,
    node: NodeId,
    packet: PacketDescriptor,
    key: EventKey,
    disposition: ArrivalDisposition,
) -> Result<(), ExecutionError> {
    let full = sink.full();
    if full {
        observe(sink, packet)?;
    }
    let totals = sink.totals();
    let size = packet.size_bytes;
    match disposition {
        ArrivalDisposition::Trimmed => {}
        ArrivalDisposition::Admitted => count(
            &mut totals.admitted_packets,
            &mut totals.admitted_bytes,
            size,
            node,
        )?,
        ArrivalDisposition::Dropped => count(
            &mut totals.dropped_packets,
            &mut totals.dropped_bytes,
            size,
            node,
        )?,
        ArrivalDisposition::Delivered => count(
            &mut totals.received_packets,
            &mut totals.received_bytes,
            size,
            node,
        )?,
        ArrivalDisposition::Feedback => count(
            &mut totals.feedback_packets,
            &mut totals.feedback_bytes,
            size,
            node,
        )?,
    }
    if full {
        arrived(sink, node, packet, key, disposition)?;
    }
    Ok(())
}

/// A successful trim counts as an admission at the switch, never at the receiver.
#[inline(never)]
pub(super) fn trimmed(
    sink: &mut impl Sink,
    node: NodeId,
    packet: PacketDescriptor,
    key: EventKey,
    size: u64,
) -> Result<(), ExecutionError> {
    let totals = sink.totals();
    count(
        &mut totals.admitted_packets,
        &mut totals.admitted_bytes,
        size,
        node,
    )?;
    arrival(sink, node, packet, key, ArrivalDisposition::Trimmed)?;
    if sink.full() {
        sink.enqueued(node, key, packet)?;
    }
    Ok(())
}

/// Full observation only: the arrival row, then an admitted packet's scheduler row.
#[cold]
#[inline(never)]
fn arrived(
    sink: &mut impl Sink,
    node: NodeId,
    packet: PacketDescriptor,
    key: EventKey,
    disposition: ArrivalDisposition,
) -> Result<(), ExecutionError> {
    sink.arrived(
        key,
        PacketArrivalObservation {
            payload: packet.id,
            time_ns: key.time_ns,
            disposition,
        },
    );
    if let ArrivalDisposition::Admitted = disposition {
        sink.enqueued(node, key, packet)?;
    }
    Ok(())
}

/// A switch arrival after its queue decision. A mark first sets the congestion bit of the
/// resident packet, then the arrival is recorded, admitted or dropped, with the descriptor it now
/// has.
#[inline(always)]
pub(in crate::scalar) fn decided(
    sink: &mut impl Sink,
    node: NodeId,
    parent: Event,
    packet: PacketDescriptor,
    kept: bool,
    mark: bool,
) -> Result<(), ExecutionError> {
    let packet = if mark {
        marked(sink, parent.payload, packet)?
    } else {
        packet
    };
    let disposition = if kept {
        ArrivalDisposition::Admitted
    } else {
        ArrivalDisposition::Dropped
    };
    arrival(sink, node, packet, parent.key, disposition)
}

/// The congestion mark: set the bit of the resident packet and return the descriptor with it.
#[inline(always)]
pub(super) fn marked(
    sink: &mut impl Sink,
    payload: PayloadId,
    packet: PacketDescriptor,
) -> Result<PacketDescriptor, ExecutionError> {
    match sink.resident(payload) {
        Some(resident) => {
            resident.descriptor.ecn_marked = true;
            Ok(PacketDescriptor {
                ecn_marked: true,
                ..packet
            })
        }
        None => Err(ExecutionError::UnknownPacket(payload)),
    }
}

/// The row of a FIFO event at queue slot `queue_slot`. A PFC monitor supplies the packet's
/// priority and which priorities are paused; the row lists those in ascending order. An
/// unmonitored queue uses priority zero and pauses none.
pub(in crate::scalar) fn fifo(
    kind: crate::FifoTransitionKind,
    key: EventKey,
    node: NodeId,
    queue_slot: usize,
    monitor: Option<(u8, [bool; 8])>,
    packet: PacketDescriptor,
) -> crate::MechanismTransitionRecord {
    let (pfc_priority, paused_priorities) = match monitor {
        Some((priority, paused)) => {
            let mut listed = Vec::new();
            let mut p = 0;
            while p < 8 {
                if paused[p] {
                    listed.push(p as u8);
                }
                p += 1;
            }
            (priority, listed)
        }
        None => (0, Vec::new()),
    };
    crate::MechanismTransitionRecord::Fifo(crate::FifoTransitionRecord {
        key,
        node,
        queue_id: queue_slot as u64,
        kind,
        packet: scheduler_packet(packet),
        pfc_priority,
        paused_priorities,
    })
}

impl Sink for TransitionState<'_> {
    #[inline(always)]
    fn full(&self) -> bool {
        self.observation_mode == ObservationMode::Full
    }

    #[inline(always)]
    fn totals(&mut self) -> &mut RunSummary {
        &mut self.summary
    }

    #[inline(always)]
    fn resident(&mut self, payload: PayloadId) -> Option<&mut ResidentPacket> {
        self.packets.get_mut(&payload)
    }

    #[inline(always)]
    fn retained(&mut self, payload: PayloadId) -> Option<&mut PacketDescriptor> {
        self.observed_packets.get_mut(&payload)
    }

    #[inline(always)]
    fn retain(&mut self, packet: PacketDescriptor) {
        self.observed_packets.insert(packet.id, packet);
    }

    #[inline(always)]
    fn arrived(&mut self, key: EventKey, row: PacketArrivalObservation) {
        self.arrivals.push((key, row));
    }

    #[inline(always)]
    fn departed(&mut self, key: EventKey, row: PacketDeparture) {
        self.departures.push((key, row));
    }

    #[inline(always)]
    fn enqueued(
        &mut self,
        node: NodeId,
        key: EventKey,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        self.observe_scheduler_enqueue(node, key, packet)
    }

    #[inline(always)]
    fn completed(
        &mut self,
        node: NodeId,
        key: EventKey,
        packet: PacketDescriptor,
    ) -> Result<(), ExecutionError> {
        self.observe_scheduler_completion(node, key, packet)
    }
}
