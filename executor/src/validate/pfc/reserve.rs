//! Admission reserves time, event origins and payload identities for
//! possible traffic and the control frames it can still trigger.

use super::super::{ControlWork, control};
use crate::{
    Event, FlowDescriptor, HostState, NodeDescriptor, NodeId, NodeKind, PacketDescriptor,
    PayloadId, RemoteChannel,
};

pub(in crate::validate) enum TimeError {
    Lane(usize, u64),
    Total(usize),
    Horizon(u64, u64),
}

pub(in crate::validate) fn time(
    channels: &[RemoteChannel],
    work: &[ControlWork],
    events: &[Event],
    stop: u64,
    mut service: u64,
    timers: u64,
) -> Result<(), TimeError> {
    let mut lane = 0;
    while lane < work.len() {
        let frames = work[lane].frames;
        if frames != 0 {
            let delay = channels[lane]
                .min_delay_ns
                .checked_mul(frames)
                .ok_or(TimeError::Lane(lane, frames))?;
            service = service.checked_add(delay).ok_or(TimeError::Total(lane))?;
        }
        lane += 1;
    }
    // A save can include future events beyond the stop. Event validation
    // established key order, so the last one supplies the maximum time.
    let last = if events.is_empty() {
        0
    } else {
        events[events.len() - 1].key.time_ns
    };
    let latest = stop.max(last);
    let error = TimeError::Horizon(latest, service);
    let Some(end) = latest.checked_add(service) else {
        return Err(error);
    };
    if end.checked_add(timers).is_none() {
        return Err(error);
    }
    Ok(())
}

/// Per target host, how many PFC control frames can still arrive: those that the switches send and
/// those of the image.
pub(in crate::validate) fn controls<'a>(
    nodes: &[NodeDescriptor],
    channels: &[RemoteChannel],
    work: &[ControlWork],
    history: Option<impl Fn(u32, u8) -> &'a [bool]>,
    bounds: &mut [u128],
) {
    let mut i = 0;
    while i < channels.len() {
        let target = channels[i].target.0 as usize;
        if matches!(nodes[target].kind, NodeKind::Host) {
            bounds[target] += u128::from(work[i].frames);
            if let Some(pending) = &history {
                let mut priority = 0;
                while priority < 8 {
                    bounds[target] += pending(i as u32, priority).len() as u128;
                    priority += 1;
                }
            }
        }
        i += 1;
    }
}

/// The frames that the RoCE senders of a host have sent and that have not arrived.
#[derive(Default)]
pub(in crate::validate) struct Roce {
    pub(in crate::validate) resident: u128,
}

impl Roce {
    pub(in crate::validate) fn sender(&mut self, data: u64, frames: u64) {
        self.resident += u128::from(data - frames);
    }
}

pub(in crate::validate) fn host(
    roce: Roce,
    mut receiver: impl FnMut() -> Option<(u64, u64)>,
    queued: u128,
    transmissions: &mut u128,
    emissions: &mut u128,
    controls: impl FnOnce() -> u128,
) {
    let mut replies = 0;
    while let Some((data, feedback)) = receiver() {
        // One potential reply per remaining data arrival, plus replies
        // already issued. The latter are the resident replies.
        replies += u128::from(feedback - data);
    }
    // Each packet asks for service when it joins the queue, and each control frame may ask. A PAUSE
    // at the same instant can make any of these events come to nothing.
    let asks = *transmissions + controls();
    // A started transmission has spent its three events at this host.
    *transmissions -= (roce.resident + replies).saturating_sub(queued);
    if *transmissions != 0 {
        *emissions += asks;
    }
}

/// The largest sequence among the events of each origin node.
pub(in crate::validate) fn latest(events: &[Event], nodes: usize) -> Vec<Option<u64>> {
    let mut latest = vec![None; nodes];
    let mut i = 0;
    while i < events.len() {
        let origin = events[i].key.origin_node.0 as usize;
        let sequence = events[i].key.origin_seq;
        if origin < latest.len() {
            let seen = latest[origin];
            if seen.is_none_or(|seen| seen < sequence) {
                latest[origin] = Some(sequence);
            }
        }
        i += 1;
    }
    latest
}

/// The sequences of the packets that each node owns, in packet order. Packet `id` belongs to node
/// `id % nodes` and has sequence `id / nodes`.
pub(in crate::validate) fn owned(packets: &[PacketDescriptor], nodes: usize) -> Vec<Vec<u64>> {
    let mut owned = vec![Vec::new(); nodes];
    if nodes == 0 {
        return owned;
    }
    let mut i = 0;
    while i < packets.len() {
        let id = packets[i].id.0;
        owned[(id % nodes as u64) as usize].push(id / nodes as u64);
        i += 1;
    }
    owned
}

pub(in crate::validate) enum OriginError {
    Existing(u64),
    Occupied(u64),
    Events,
    Sequence,
    Identity(u64),
    Cursor(u64),
}

fn prior(next: u64, owned: &[u64]) -> Result<(), OriginError> {
    let mut i = 0;
    while i < owned.len() {
        let sequence = owned[i];
        if sequence >= next {
            return Err(OriginError::Occupied(sequence));
        }
        i += 1;
    }
    Ok(())
}

fn generated(transmissions: u128, emissions: u128) -> Result<u64, OriginError> {
    let Ok(count) = u64::try_from(transmissions) else {
        return Err(OriginError::Events);
    };
    let service = count.checked_mul(3).ok_or(OriginError::Events)?;
    let Ok(other) = u64::try_from(emissions) else {
        return Err(OriginError::Events);
    };
    service.checked_add(other).ok_or(OriginError::Events)
}

pub(in crate::validate) fn origin(
    node: &NodeDescriptor,
    nodes: u64,
    next: u64,
    maximum: Option<u64>,
    owned: &[u64],
    ordinary: (u128, u128),
    controls: u64,
) -> Result<(), OriginError> {
    if let Some(existing) = maximum {
        if next <= existing {
            return Err(OriginError::Existing(existing));
        }
    }
    if matches!(node.kind, NodeKind::Switch) {
        prior(next, owned)?;
    }
    reserve_events(node.id, nodes, next, ordinary, controls)
}

/// Each transmission can generate three events. A switch control can
/// use any origin in that interval for its node-strided payload.
fn reserve_events(
    node: NodeId,
    nodes: u64,
    next: u64,
    ordinary: (u128, u128),
    controls: u64,
) -> Result<(), OriginError> {
    let count = generated(ordinary.0, ordinary.1 + u128::from(controls))?;
    if controls != 0 && count != 0 {
        let last = next.checked_add(count - 1).ok_or(OriginError::Sequence)?;
        if PayloadId::from_node_sequence(node, nodes, last).is_none() {
            return Err(OriginError::Identity(last));
        }
    }
    if next.checked_add(count).is_none() {
        return Err(OriginError::Cursor(count));
    }
    Ok(())
}

pub(in crate::validate) enum OwnerError {
    Control(Option<NodeId>),
    Data,
    Feedback,
}

pub(in crate::validate) fn owner(
    packet: &PacketDescriptor,
    flow: &FlowDescriptor,
    nodes: u64,
    arrival: impl Fn(PayloadId) -> control::Origin,
) -> Result<(u64, u64), OwnerError> {
    let owner = packet.id.0 % nodes;
    let sequence = packet.id.0 / nodes;
    if packet.kind.is_control_frame() {
        let origin = arrival(packet.id).unique();
        if !matches!(origin, Some(id) if id.0 == owner) {
            return Err(OwnerError::Control(origin));
        }
    } else if packet.kind.is_data() && owner != flow.source.0 {
        return Err(OwnerError::Data);
    } else if packet.kind.is_feedback() && owner != flow.target.0 {
        return Err(OwnerError::Feedback);
    }
    Ok((owner, sequence))
}

/// A host has issued the payload of `sequence`: it is below its counter, which is the error.
pub(in crate::validate) fn issued(
    node: &NodeDescriptor,
    hosts: &[HostState],
    sequence: u64,
) -> Result<(), u64> {
    if matches!(node.kind, NodeKind::Host) {
        let next = hosts[node.state_slot as usize].next_payload_seq;
        if sequence >= next {
            return Err(next);
        }
    }
    Ok(())
}

pub(in crate::validate) enum PayloadError {
    Consumed,
    Reservation,
    Collision(PayloadId),
}

pub(in crate::validate) fn payload(
    owner: NodeId,
    nodes: u64,
    next: u64,
    consumed: u64,
    allocations: u64,
    owned: &[(u64, PayloadId)],
) -> Result<(), PayloadError> {
    if next < consumed {
        return Err(PayloadError::Consumed);
    }
    if allocations == 0 {
        return Ok(());
    }
    let end = next
        .checked_add(allocations)
        .ok_or(PayloadError::Reservation)?;
    if PayloadId::from_node_sequence(owner, nodes, end - 1).is_none() {
        return Err(PayloadError::Reservation);
    }
    let mut i = 0;
    while i < owned.len() {
        let (sequence, payload) = owned[i];
        if sequence >= next && sequence < end {
            return Err(PayloadError::Collision(payload));
        }
        i += 1;
    }
    Ok(())
}
