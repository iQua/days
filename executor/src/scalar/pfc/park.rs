//! Host link gate at a materialized RoCE pacing tick.

use super::*;

#[cfg(test)]
mod tests;

/// The controller count is for the sender's data class. A credit link
/// instead uses its remaining units and the next packet's exact size.
pub(in crate::scalar) enum Gate {
    Controllers(usize),
    Credit(crate::CreditEgressState),
}

pub(in crate::scalar) struct Blocked {
    pub class: u8,
    pub parked: Option<usize>,
}

/// Consume a blocked tick before the window or pacing credit is evaluated.
/// The caller has disarmed the sender and advanced its controller. An open
/// gate leaves the generator untouched for normal tick processing.
#[inline(always)]
pub(in crate::scalar) fn tick(
    gate: Gate,
    class: u8,
    position: usize,
    generator: &mut crate::FlowGeneratorState,
    sender: &crate::RoceGenerator,
) -> Option<Blocked> {
    let total = sender.pacer.total_bytes;
    match gate {
        Gate::Controllers(0) => return None,
        Gate::Controllers(_) => {}
        Gate::Credit(credit) => {
            let needed = if sender.next_psn < total {
                credit.packet_units(crate::roce::packet_size(sender, sender.next_psn))
            } else {
                0
            };
            if credit.available_credits >= needed {
                return None;
            }
        }
    }
    let parked = if sender.next_psn < total && sender.snd_una < total {
        Some(position)
    } else {
        None
    };
    settle_roce_sender(generator, sender, GeneratorStatus::Blocked);
    generator.kind = FlowGeneratorKind::Roce(*sender);
    Some(Blocked { class, parked })
}

impl Blocked {
    /// Index only a sender that can still restart on a release.
    #[inline(always)]
    pub(super) fn insert(&self, sets: &mut [impl reception::Parked; 8]) {
        if let Some(index) = self.parked {
            sets[usize::from(self.class)].insert(index);
        }
    }

    /// Keep the sender views and the full trace row off the open path.
    /// Read the after-view from the generator installed by the blocked tick.
    #[inline]
    pub(in crate::scalar) fn record(
        self,
        event: Event,
        generator: &crate::FlowGeneratorState,
        sender: &crate::RoceGenerator,
        before: Option<crate::RoceSenderView>,
    ) -> Option<crate::MechanismTransitionRecord> {
        before.map(|before| {
            roce_sender_record(
                event.key,
                event.target,
                generator.flow,
                crate::RoceSenderKind::Tick,
                Some(crate::roce::TickPark::ClassPaused),
                self.class,
                sender,
                None,
                None,
                None,
                before,
                crate::RoceSenderView::of(generator, sender),
            )
        })
    }
}
