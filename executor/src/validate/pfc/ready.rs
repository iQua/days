//! A checkpoint cannot strand an eligible packet on an idle egress.

use crate::{FlowDescriptor, PacketDescriptor, PayloadId};

#[cfg(test)]
mod tests;

#[inline]
pub(in crate::validate) fn missing(
    eligible: bool,
    in_service: Option<PayloadId>,
    pending: bool,
) -> bool {
    eligible && in_service.is_none() && !pending
}

pub(in crate::validate) fn eligible<'a, T>(
    waiting: (&[PayloadId], &[PayloadId]),
    controllers: Option<&[T; 8]>,
    empty: impl Fn(&T) -> bool,
    read: impl Fn(PayloadId) -> Option<(&'a FlowDescriptor, &'a PacketDescriptor)>,
) -> bool {
    any(waiting.0, controllers, &empty, &read) || any(waiting.1, controllers, &empty, &read)
}

fn any<'a, T>(
    waiting: &[PayloadId],
    controllers: Option<&[T; 8]>,
    empty: &impl Fn(&T) -> bool,
    read: &impl Fn(PayloadId) -> Option<(&'a FlowDescriptor, &'a PacketDescriptor)>,
) -> bool {
    let mut i = 0;
    while i < waiting.len() {
        let Some((flow, packet)) = read(waiting[i]) else {
            // The host treats an unresolved waiter as eligible.
            return true;
        };
        let priority = usize::from(flow.packet_priority(packet.kind));
        let Some(sets) = controllers else {
            return true;
        };
        if empty(&sets[priority]) {
            return true;
        }
        i += 1;
    }
    false
}
