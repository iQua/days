//! Validate one ingress against its waiting queue and the frame envelope of its link.

use super::{ValidationError, pfc_line_rate_bytes, pfc_required_headroom_bytes};
use crate::{FlowDescriptor, LinkDescriptor, NodeId, PacketDescriptor, PayloadId, PfcIngressState};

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
