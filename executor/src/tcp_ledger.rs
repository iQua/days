use std::collections::{BTreeMap, BTreeSet};

use crate::{
    EventKind, FlowGeneratorKind, FlowId, PacketDescriptor, PacketKind, PayloadId, SimulationImage,
};

pub(crate) type TcpSegmentLedger = BTreeMap<FlowId, BTreeMap<u64, PacketDescriptor>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TcpSegmentConflict {
    pub flow: FlowId,
    pub sequence: u64,
    pub original_size_bytes: u64,
    pub replacement_size_bytes: u64,
}

pub(crate) fn initial_live_payloads(image: &SimulationImage) -> BTreeSet<PayloadId> {
    image
        .initial_events
        .iter()
        .filter(|event| event.kind != EventKind::RetransmissionTimeout)
        .map(|event| event.payload)
        .chain(
            image
                .host_states
                .iter()
                .flat_map(|state| state.queue.iter().copied().chain(state.in_service)),
        )
        .chain(image.switch_states.iter().flat_map(|state| {
            state
                .queues
                .iter()
                .flat_map(|queue| queue.waiting().chain(queue.in_service))
        }))
        .collect()
}

/// Non-TCP descriptors whose initial placement is only a control token or whose in-service copy
/// will disappear when its completion fires. Device readback cannot recover these descriptors
/// from the TCP ledger, so retain exactly the same orphan set that the CPU state pins.
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
pub(crate) fn initial_non_tcp_orphan_packets(image: &SimulationImage) -> Vec<PacketDescriptor> {
    let meaningful_event_payloads = image
        .initial_events
        .iter()
        .filter(|event| {
            matches!(
                event.kind,
                EventKind::PacketArrival | EventKind::RemoteArrival | EventKind::PacingTimer
            )
        })
        .map(|event| event.payload)
        .collect::<BTreeSet<_>>();
    let completion_payloads = image
        .initial_events
        .iter()
        .filter(|event| event.kind == EventKind::TxComplete)
        .map(|event| event.payload)
        .collect::<BTreeSet<_>>();
    let queued_payloads = image
        .host_states
        .iter()
        .flat_map(|state| state.queue.iter().copied())
        .chain(
            image
                .switch_states
                .iter()
                .flat_map(|state| state.queues.iter().flat_map(|queue| queue.waiting())),
        )
        .collect::<BTreeSet<_>>();
    let in_service_payloads = image
        .host_states
        .iter()
        .filter_map(|state| state.in_service)
        .chain(
            image
                .switch_states
                .iter()
                .flat_map(|state| state.queues.iter().filter_map(|queue| queue.in_service)),
        )
        .collect::<BTreeSet<_>>();

    image
        .initial_packets
        .iter()
        .copied()
        .filter(|packet| !matches!(packet.kind, PacketKind::TcpData(_)))
        .filter(|packet| !meaningful_event_payloads.contains(&packet.id))
        .filter(|packet| !queued_payloads.contains(&packet.id))
        .filter(|packet| {
            !in_service_payloads.contains(&packet.id) || completion_payloads.contains(&packet.id)
        })
        .collect()
}

pub(crate) fn seed_image(
    network: &SimulationImage,
) -> Result<TcpSegmentLedger, TcpSegmentConflict> {
    if !network.has_sack() {
        return seed_packets(&network.host_states, &network.initial_packets);
    }
    let mut segments = TcpSegmentLedger::new();
    let mut i = 0;
    while i < network.initial_packets.len() {
        let p = network.initial_packets[i];
        if matches!(p.kind, PacketKind::TcpData(_)) && network.sack_sender(p.flow).is_none() {
            seed_segment(&mut segments, p)?;
        }
        i += 1;
    }
    normalize_image(&mut segments, &network.host_states)?;
    Ok(segments)
}

/// The ledger of `packets`. `hosts` must hold their flows' generators, which validation puts on
/// each flow's source, so one LP passes only its own host.
pub(crate) fn seed_packets(
    hosts: &[crate::HostState],
    packets: &[PacketDescriptor],
) -> Result<TcpSegmentLedger, TcpSegmentConflict> {
    seed(packets, hosts)
}

/// The outer map owns one ordered segment queue per flow.
pub(crate) trait Flows {
    type Queue: Segments;
    fn new() -> Self;
    fn is_empty(&self) -> bool;
    fn queue(&self, flow: FlowId) -> Option<&Self::Queue>;
    fn queue_mut(&mut self, flow: FlowId) -> Option<&mut Self::Queue>;
    fn queue_or_default(&mut self, flow: FlowId) -> &mut Self::Queue;
    fn remove_flow(&mut self, flow: FlowId);
}

impl Flows for TcpSegmentLedger {
    type Queue = BTreeMap<u64, PacketDescriptor>;
    fn new() -> Self {
        BTreeMap::new()
    }
    fn is_empty(&self) -> bool {
        BTreeMap::is_empty(self)
    }
    fn queue(&self, flow: FlowId) -> Option<&Self::Queue> {
        self.get(&flow)
    }
    fn queue_mut(&mut self, flow: FlowId) -> Option<&mut Self::Queue> {
        self.get_mut(&flow)
    }
    fn queue_or_default(&mut self, flow: FlowId) -> &mut Self::Queue {
        self.entry(flow).or_default()
    }
    fn remove_flow(&mut self, flow: FlowId) {
        self.remove(&flow);
    }
}

/// Both whole-image and owner-local import use the same ordered passes.
fn seed<L: Flows>(
    packets: &[PacketDescriptor],
    hosts: &[crate::HostState],
) -> Result<L, TcpSegmentConflict> {
    let mut segments = L::new();
    let mut i = 0;
    while i < packets.len() {
        seed_segment(&mut segments, packets[i])?;
        i += 1;
    }
    normalize_image(&mut segments, hosts)?;
    Ok(segments)
}

fn normalize_image(
    segments: &mut impl Flows,
    hosts: &[crate::HostState],
) -> Result<(), TcpSegmentConflict> {
    // Do not scan all generators per LP on TCP-free images.
    if segments.is_empty() {
        return Ok(());
    }
    let mut slot = 0;
    while slot < hosts.len() {
        acknowledge_host(segments, &hosts[slot].generators)?;
        slot += 1;
    }
    Ok(())
}

fn acknowledge_host(
    segments: &mut impl Flows,
    generators: &[crate::FlowGeneratorState],
) -> Result<(), TcpSegmentConflict> {
    let mut i = 0;
    while i < generators.len() {
        if let FlowGeneratorKind::Tcp(tcp) = &generators[i].kind {
            acknowledge_segments(segments, generators[i].flow, tcp.highest_ack)?;
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn seed_segment(
    segments: &mut impl Flows,
    packet: PacketDescriptor,
) -> Result<(), TcpSegmentConflict> {
    let PacketKind::TcpData(header) = packet.kind else {
        return Ok(());
    };
    record(
        segments.queue_or_default(packet.flow),
        packet,
        header.sequence,
    )
}

pub(crate) fn acknowledge_segments(
    segments: &mut impl Flows,
    flow: FlowId,
    acknowledgment: u64,
) -> Result<(), TcpSegmentConflict> {
    let Some(flow_segments) = segments.queue_mut(flow) else {
        return Ok(());
    };
    acknowledge(flow_segments, flow, acknowledgment)?;
    if flow_segments.is_empty() {
        segments.remove_flow(flow);
    }
    Ok(())
}

/// The ordered-map operations one flow's segment ledger needs, keyed by sequence number.
/// `BTreeMap` supplies them; the proofs assume this contract (`Proof/Tcp/ASSUMPTIONS.md`).
pub(crate) trait Segments {
    fn is_empty(&self) -> bool;
    /// Remove and return the entries at or after `sequence`.
    fn split_off(&mut self, sequence: u64) -> Self;
    /// Remove and return the entry with the greatest sequence.
    fn pop_last(&mut self) -> Option<(u64, PacketDescriptor)>;
    /// The entry at `sequence`.
    fn get(&self, sequence: u64) -> Option<&PacketDescriptor>;
    /// Store `packet` at `sequence`, returning the entry it replaces.
    fn insert(&mut self, sequence: u64, packet: PacketDescriptor) -> Option<PacketDescriptor>;
    /// The entry with the least sequence at or after `sequence`.
    fn first_from(&self, sequence: u64) -> Option<(u64, &PacketDescriptor)>;
}

impl Segments for BTreeMap<u64, PacketDescriptor> {
    fn is_empty(&self) -> bool {
        BTreeMap::is_empty(self)
    }
    #[inline]
    fn split_off(&mut self, sequence: u64) -> Self {
        BTreeMap::split_off(self, &sequence)
    }
    #[inline]
    fn pop_last(&mut self) -> Option<(u64, PacketDescriptor)> {
        BTreeMap::pop_last(self)
    }
    #[inline]
    fn get(&self, sequence: u64) -> Option<&PacketDescriptor> {
        BTreeMap::get(self, &sequence)
    }
    #[inline]
    fn insert(&mut self, sequence: u64, packet: PacketDescriptor) -> Option<PacketDescriptor> {
        BTreeMap::insert(self, sequence, packet)
    }
    #[inline]
    fn first_from(&self, sequence: u64) -> Option<(u64, &PacketDescriptor)> {
        match self.range(sequence..).next() {
            Some((&sequence, packet)) => Some((sequence, packet)),
            None => None,
        }
    }
}

/// Record a sent TCP segment, fresh or retransmitted, at its sequence number. CE belongs to the
/// live wire copy alone, so the recorded copy is unmarked. A retransmission repeats the size.
pub(crate) fn record<S: Segments>(
    flow_segments: &mut S,
    mut packet: PacketDescriptor,
    sequence: u64,
) -> Result<(), TcpSegmentConflict> {
    // A checkpoint prefers the live wire descriptor. CE belongs to that copy alone,
    // including when an imported initial send records the same segment again.
    packet.ecn_marked = false;
    if let Some(original) = flow_segments.insert(sequence, packet) {
        if original.size_bytes != packet.size_bytes {
            return Err(TcpSegmentConflict {
                flow: packet.flow,
                sequence,
                original_size_bytes: original.size_bytes,
                replacement_size_bytes: packet.size_bytes,
            });
        }
    }
    Ok(())
}

/// RFC 9293 §3.10.7.4: a cumulative ACK removes every segment it covers entirely. A segment it
/// covers in part is trimmed to start at the ACK, as RFC 1122 §4.2.2.15 repacketizes.
pub(crate) fn acknowledge<S: Segments>(
    flow_segments: &mut S,
    flow: FlowId,
    acknowledgment: u64,
) -> Result<(), TcpSegmentConflict> {
    let mut unacknowledged = flow_segments.split_off(acknowledgment);
    if let Some((sequence, mut packet)) = flow_segments.pop_last() {
        let acknowledged_bytes = acknowledgment - sequence;
        if acknowledged_bytes < packet.size_bytes {
            packet.size_bytes -= acknowledged_bytes;
            let PacketKind::TcpData(ref mut header) = packet.kind else {
                unreachable!("TCP segment ledgers contain only TCP data")
            };
            header.sequence = acknowledgment;
            if let Some(original) = unacknowledged.get(acknowledgment) {
                if original.size_bytes != packet.size_bytes {
                    return Err(TcpSegmentConflict {
                        flow,
                        sequence: acknowledgment,
                        original_size_bytes: original.size_bytes,
                        replacement_size_bytes: packet.size_bytes,
                    });
                }
            } else {
                unacknowledged.insert(acknowledgment, packet);
            }
        }
    }
    *flow_segments = unacknowledged;
    Ok(())
}
