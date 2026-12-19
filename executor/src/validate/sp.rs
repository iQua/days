//! Static-priority checkpoint order and the physical class of a monitored SP row.

use crate::{FlowDescriptor, FlowId, LinkId, PacketDescriptor, PayloadId};

pub(super) enum OrderError {
    Empty,
    Inversion(PayloadId),
}

/// Read the imported waiters in their stored order. An equal priority is a FIFO tie.
pub(super) fn ordered(
    priorities: &[u64],
    mut next: impl FnMut() -> Option<(PayloadId, FlowId)>,
) -> Result<(), OrderError> {
    if priorities.is_empty() {
        return Err(OrderError::Empty);
    }
    let mut previous = u64::MAX;
    let mut result = Ok(());
    while let Some((id, flow)) = next() {
        let Some(class) = crate::scalar::scheduler_class(flow, priorities.len()) else {
            result = Err(OrderError::Empty);
            break;
        };
        let priority = priorities[class];
        if previous < priority {
            result = Err(OrderError::Inversion(id));
            break;
        }
        previous = priority;
    }
    result
}

/// The scratch table is reused across flows. Only the directed links of this route change.
pub(super) fn mark(forward: &mut [bool], route: &[LinkId], value: bool) {
    let mut i = 0;
    while i < route.len() {
        forward[route[i].0 as usize] = value;
        i += 1;
    }
}

/// Reverse hop zero leaves a host. At each switch the lookup returns the monitored
/// SP egress's current service slot, or outer None for any other egress.
pub(super) fn ambiguous<'a>(
    flow: &FlowDescriptor,
    forward: &[bool],
    generic_from: usize,
    monitored: impl Fn(LinkId) -> Option<Option<&'a PacketDescriptor>>,
) -> Option<LinkId> {
    let mut hop = 1;
    while hop < flow.reverse_route.len() {
        let link = flow.reverse_route[hop];
        if let Some(busy) = monitored(link) {
            if forward[link.0 as usize] || hop >= generic_from {
                return Some(link);
            }
            if let Some(packet) = busy {
                if packet.flow.0 == flow.id.0 && flow.packet_priority(packet.kind) == flow.priority
                {
                    return Some(link);
                }
            }
        }
        hop += 1;
    }
    None
}
