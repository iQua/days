//! Validate one ingress against its waiting queue and the frame envelope of its link.

use super::{PhysicalLocation, ValidationError, pfc_line_rate_bytes, pfc_required_headroom_bytes};
use crate::{
    EventKind, FlowDescriptor, LinkDescriptor, LinkId, NodeId, PacketDescriptor, PayloadId,
    PfcIngressState, RemoteChannel, TimeError,
};

pub(super) mod forecast;
pub(super) mod ready;
pub(super) mod reserve;
pub(super) mod scope;

#[cfg(test)]
mod tests;

/// Borrow the queue's two slices without flattening it. The lookup returns the flow
/// and packet on this link, or `None` for a packet from another link.
pub(super) fn validate_ingress<'a>(
    ingress: &PfcIngressState,
    controlled: &LinkDescriptor,
    reverse_delay_ns: u64,
    reachable: &[u64; 8],
    waiting: (&[PayloadId], &[PayloadId]),
    packet: impl Fn(PayloadId) -> Option<(&'a FlowDescriptor, &'a PacketDescriptor)>,
) -> Result<(), IngressError> {
    let line = match pfc_line_rate_bytes(
        controlled.rate_bps,
        controlled.propagation_ns,
        reverse_delay_ns,
    ) {
        Ok(bytes) => bytes,
        Err(message) => return Err(IngressError::Arithmetic(message)),
    };

    let mut bytes = [0; 8];
    count_waiting(ingress, waiting.0, &packet, &mut bytes)?;
    count_waiting(ingress, waiting.1, &packet, &mut bytes)?;
    if ingress.occupancy_bytes != bytes {
        return Err(IngressError::Occupancy(bytes));
    }

    validate_limits(ingress, reachable, line)
}

fn validate_limits(
    ingress: &PfcIngressState,
    reachable: &[u64; 8],
    line: u128,
) -> Result<(), IngressError> {
    let mut priority = 0;
    while priority < 8 {
        validate_priority(ingress, priority, reachable[priority], line)?;
        priority += 1;
    }
    Ok(())
}

fn count_waiting<'a>(
    ingress: &PfcIngressState,
    waiting: &[PayloadId],
    packet: &impl Fn(PayloadId) -> Option<(&'a FlowDescriptor, &'a PacketDescriptor)>,
    bytes: &mut [u64; 8],
) -> Result<(), IngressError> {
    let mut i = 0;
    while i < waiting.len() {
        if let Some((flow, descriptor)) = packet(waiting[i]) {
            let priority = usize::from(flow.packet_priority(descriptor.kind));
            if ingress.xoff_threshold_bytes[priority] != 0 {
                bytes[priority] = bytes[priority]
                    .checked_add(descriptor.size_bytes)
                    .ok_or(IngressError::OccupancyOverflow)?;
            }
        }
        i += 1;
    }
    Ok(())
}

fn validate_priority(
    ingress: &PfcIngressState,
    priority: usize,
    reachable: u64,
    line: u128,
) -> Result<(), IngressError> {
    let xoff = ingress.xoff_threshold_bytes[priority];
    let xon = ingress.xon_threshold_bytes[priority];
    let occupancy = ingress.occupancy_bytes[priority];
    let capacity = ingress.buffer_capacity_bytes[priority];
    let frame = ingress.max_frame_bytes[priority];
    let asserted = ingress.pause_asserted[priority];
    if xoff == 0 {
        return if xon == 0 && capacity == 0 && occupancy == 0 && !asserted && frame == 0 {
            Ok(())
        } else {
            Err(IngressError::Disabled(priority))
        };
    }
    if frame < reachable {
        return Err(IngressError::Frame(priority, reachable));
    }
    if xon >= xoff || xoff > capacity {
        return Err(IngressError::Thresholds(priority));
    }
    if occupancy > capacity {
        return Err(IngressError::Capacity(priority));
    }
    if asserted && occupancy <= xon {
        return Err(IngressError::Asserted(priority));
    }
    if !asserted && occupancy >= xoff {
        return Err(IngressError::Unasserted(priority));
    }
    let needed = match pfc_required_headroom_bytes(frame, line) {
        Ok(bytes) => bytes,
        Err(message) => return Err(IngressError::Arithmetic(message)),
    };
    if u128::from(capacity - xoff) < needed {
        return Err(IngressError::Headroom(priority, needed));
    }
    Ok(())
}

#[derive(Debug, Eq, PartialEq)]
pub(super) enum IngressError {
    Arithmetic(&'static str),
    OccupancyOverflow,
    Occupancy([u64; 8]),
    Disabled(usize),
    Frame(usize, u64),
    Thresholds(usize),
    Capacity(usize),
    Asserted(usize),
    Unasserted(usize),
    Headroom(usize, u128),
}

impl IngressError {
    pub(super) fn report(
        self,
        node: NodeId,
        queue: usize,
        ingress: &PfcIngressState,
    ) -> ValidationError {
        let detail = match self {
            Self::Arithmetic(message) => return ValidationError::new(message),
            Self::OccupancyOverflow => String::from("derived occupancy overflows"),
            Self::Occupancy(expected) => format!(
                "occupancy {:?} does not equal derived waiting bytes {expected:?}",
                ingress.occupancy_bytes
            ),
            Self::Disabled(p) => {
                return ValidationError::new(format!(
                    "switch node {node:?} queue {queue} disabled PFC priority {p} must have zero XON, capacity, occupancy, maximum frame, and pause state"
                ));
            }
            Self::Frame(p, reachable) => format!(
                "priority {p} maximum frame bound {} is below reachable frame size {reachable} on controlled link {:?}",
                ingress.max_frame_bytes[p], ingress.controlled_link
            ),
            Self::Thresholds(p) => format!(
                "priority {p} requires XON < XOFF <= capacity, got {} < {} <= {}",
                ingress.xon_threshold_bytes[p],
                ingress.xoff_threshold_bytes[p],
                ingress.buffer_capacity_bytes[p]
            ),
            Self::Capacity(p) => format!(
                "priority {p} occupancy {} exceeds capacity {}",
                ingress.occupancy_bytes[p], ingress.buffer_capacity_bytes[p]
            ),
            Self::Asserted(p) => format!(
                "priority {p} is asserted at occupancy {}, which is at or below XON {}",
                ingress.occupancy_bytes[p], ingress.xon_threshold_bytes[p]
            ),
            Self::Unasserted(p) => format!(
                "priority {p} is unasserted at occupancy {}, at or above XOFF {}",
                ingress.occupancy_bytes[p], ingress.xoff_threshold_bytes[p]
            ),
            Self::Headroom(p, needed) => format!(
                "priority {p} has {} bytes of headroom, below derived requirement {needed}",
                ingress.buffer_capacity_bytes[p] - ingress.xoff_threshold_bytes[p]
            ),
        };
        ValidationError::new(format!("switch node {node:?} queue {queue} PFC {detail}"))
    }
}

/// The only egress an upstream LP can own. At this stage the ordinary
/// owned-state check has rejected switches with multiple queues.
pub(super) enum Upstream {
    Host(LinkId, bool),
    Switch(Option<LinkId>, bool),
}

impl Upstream {
    fn check(self, controlled: &LinkDescriptor) -> Result<(), LaneError> {
        match self {
            Self::Host(id, true) if id == controlled.id => Ok(()),
            Self::Host(..) => Err(LaneError::Host(controlled.source)),
            Self::Switch(Some(id), true) if id == controlled.id => Ok(()),
            Self::Switch(..) => Err(LaneError::Queue(controlled.source)),
        }
    }
}

pub(super) enum LaneError {
    Unknown,
    Own,
    Target,
    Duplicate,
    Queue(NodeId),
    Host(NodeId),
    Channel,
    Shared,
    Reverse(LinkId),
    Endpoints(NodeId),
    Physical(LinkId),
    Delay(TimeError),
    Minimum(u64, u64),
}

/// Check the physical endpoints, register both unique keys and recover
/// the exact reverse delay used by the headroom check.
pub(super) fn lane<'a>(
    (controller, ingress): (NodeId, &PfcIngressState),
    channels: &[RemoteChannel],
    link: impl Fn(LinkId) -> Option<&'a LinkDescriptor>,
    site: impl Fn(NodeId) -> PhysicalLocation,
    upstream: impl Fn(NodeId) -> Upstream,
    remember: &mut impl FnMut(LinkId, NodeId) -> bool,
    claim: &mut impl FnMut(usize) -> bool,
) -> Result<(&'a LinkDescriptor, u64), LaneError> {
    let Some(controlled) = link(ingress.controlled_link) else {
        return Err(LaneError::Unknown);
    };
    if controlled.source == controller {
        return Err(LaneError::Own);
    }
    if site(controlled.target) != site(controller) {
        return Err(LaneError::Target);
    }
    if !remember(controlled.id, controller) {
        return Err(LaneError::Duplicate);
    }
    let owner = controlled.source;
    upstream(owner).check(controlled)?;
    let index = ingress.control_channel_index as usize;
    if index >= channels.len() {
        return Err(LaneError::Channel);
    }
    let channel = &channels[index];
    if !claim(index) {
        return Err(LaneError::Shared);
    }
    let Some(reverse) = link(channel.link) else {
        return Err(LaneError::Reverse(channel.link));
    };
    if channel.event_kind != EventKind::RemoteArrival
        || channel.source != controller
        || channel.target != owner
    {
        return Err(LaneError::Endpoints(owner));
    }
    if site(reverse.source) != site(controller) || site(reverse.target) != site(owner) {
        return Err(LaneError::Physical(reverse.id));
    }
    let delay = match reverse.delay_ns(64) {
        Ok(delay) => delay,
        Err(error) => return Err(LaneError::Delay(error)),
    };
    if channel.min_delay_ns != delay {
        return Err(LaneError::Minimum(channel.min_delay_ns, delay));
    }
    Ok((controlled, delay))
}

impl LaneError {
    pub(super) fn report(
        self,
        node: NodeId,
        queue: usize,
        ingress: &PfcIngressState,
    ) -> ValidationError {
        let link = ingress.controlled_link;
        let lane = ingress.control_channel_index;
        ValidationError::new(match self {
            Self::Unknown => format!(
                "switch node {node:?} queue {queue} PFC ingress references unknown controlled link {link:?}"
            ),
            Self::Own => format!(
                "switch node {node:?} queue {queue} PFC ingress controls its own link {link:?}"
            ),
            Self::Target => format!(
                "switch node {node:?} queue {queue} PFC ingress controls link {link:?}, which terminates at a different physical switch"
            ),
            Self::Duplicate => format!(
                "duplicate PFC controller {node:?} for controlled link {link:?}. Each port may monitor a link once and all ports of this controller must use the same lane"
            ),
            Self::Queue(owner) => format!(
                "PFC controlled upstream queue at switch {owner:?} for link {link:?} must own controller-scoped PFC state"
            ),
            Self::Host(owner) => format!(
                "PFC controlled upstream host {owner:?} for link {link:?} must own host egress PFC state for that egress link"
            ),
            Self::Channel => format!(
                "switch node {node:?} queue {queue} PFC ingress references unknown control channel {lane}"
            ),
            Self::Shared => {
                format!("PFC control channel {lane} is referenced by more than one ingress monitor")
            }
            Self::Reverse(reverse) => {
                format!("PFC control channel {lane} references unknown reverse link {reverse:?}")
            }
            Self::Endpoints(owner) => format!(
                "PFC control channel {lane} must be RemoteArrival from downstream LP {node:?} to controlled-link owner {owner:?}"
            ),
            Self::Physical(reverse) => format!(
                "PFC control channel {lane} reverse link {reverse:?} does not connect the downstream and upstream physical switches"
            ),
            Self::Delay(error) => {
                format!("PFC control channel {lane} 64-byte delay overflows: {error}")
            }
            Self::Minimum(actual, delay) => format!(
                "PFC control channel {lane} min_delay_ns {actual} must equal exact 64-byte reverse-link delay {delay}"
            ),
        })
    }
}

/// Filter the physical queue by incoming link before counting waiting
/// bytes. Only successfully validated nonzero classes declare a controller.
pub(super) fn monitor<'a>(
    (controller, ingress): (NodeId, &PfcIngressState),
    controlled: &LinkDescriptor,
    delay: u64,
    reachable: &[u64; 8],
    waiting: (&[PayloadId], &[PayloadId]),
    read: impl Fn(PayloadId) -> (&'a FlowDescriptor, &'a PacketDescriptor, Option<LinkId>),
    declare: &mut impl FnMut(LinkId, u8, NodeId),
) -> Result<(), IngressError> {
    validate_ingress(ingress, controlled, delay, reachable, waiting, |id| {
        let (flow, packet, incoming) = read(id);
        match incoming {
            Some(link) if link == ingress.controlled_link => Some((flow, packet)),
            _ => None,
        }
    })?;
    let mut priority = 0;
    while priority < 8 {
        if ingress.xoff_threshold_bytes[priority] != 0 {
            declare(controlled.id, priority as u8, controller);
        }
        priority += 1;
    }
    Ok(())
}

/// A host or switch may carry only declared controller bits.
pub(super) fn undeclared(
    mut held: impl FnMut() -> Option<(usize, NodeId)>,
    declared: impl Fn(usize, NodeId) -> bool,
) -> Option<(usize, NodeId)> {
    while let Some((priority, controller)) = held() {
        if !declared(priority, controller) {
            return Some((priority, controller));
        }
    }
    None
}
