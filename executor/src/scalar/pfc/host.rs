//! Shared steps of a host's RoCE senders, and the queue of a port.

use super::*;

/// The port borrows the physical queue in ring order, removing by position.
pub(in crate::scalar) trait Queue {
    fn slices(&self) -> (&[PayloadId], &[PayloadId]);
    fn head(&self) -> Option<PayloadId>;
    fn pop(&mut self) -> Option<PayloadId>;
    fn remove(&mut self, position: usize) -> Option<PayloadId>;
}

impl Queue for std::collections::VecDeque<PayloadId> {
    #[inline]
    fn slices(&self) -> (&[PayloadId], &[PayloadId]) {
        self.as_slices()
    }

    #[inline]
    fn head(&self) -> Option<PayloadId> {
        self.front().copied()
    }

    #[inline]
    fn pop(&mut self) -> Option<PayloadId> {
        self.pop_front()
    }

    #[inline]
    fn remove(&mut self, position: usize) -> Option<PayloadId> {
        self.remove(position)
    }
}

/// Capture the pre-transition projection only for a full trace.
#[inline(always)]
pub(in crate::scalar) fn snapshot(
    full: bool,
    generator: &crate::FlowGeneratorState,
    sender: &crate::RoceGenerator,
) -> Option<crate::RoceSenderView> {
    if full {
        Some(crate::RoceSenderView::of(generator, sender))
    } else {
        None
    }
}

/// A phase-one timer applies controller instants through the event time.
#[inline(always)]
pub(in crate::scalar) fn phase_one(
    parent: Event,
    id: FlowId,
    full: bool,
    frozen: bool,
    controller: &mut crate::DcqcnController,
) -> Option<crate::DcqcnTransitionRecord> {
    let bound = parent.key.time_ns.saturating_add(1);
    if let Some((before, advance)) = dcqcn_materialize(controller, frozen, bound) {
        if full && advance.applied_rate_change() {
            return Some(dcqcn_record(
                parent.key,
                parent.target,
                id,
                crate::DcqcnTransitionKind::Advance,
                bound,
                advance,
                false,
                before,
                *controller,
            ));
        }
    }
    None
}

/// The controller row, when present, precedes the corresponding sender row.
#[inline(always)]
pub(in crate::scalar) fn publish(
    full: bool,
    advance: Option<crate::DcqcnTransitionRecord>,
    row: Option<crate::MechanismTransitionRecord>,
    records: &mut Vec<crate::MechanismTransitionRecord>,
) {
    if full {
        if let Some(a) = advance {
            records.push(crate::MechanismTransitionRecord::Dcqcn(a));
        }
        if let Some(r) = row {
            records.push(r);
        }
    }
}
