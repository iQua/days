//! Reconstruct the parked queue pairs in canonical generator order.

use crate::{
    CollectiveStage, CreditEgressState, FlowGeneratorKind, FlowGeneratorState, FlowId,
    GeneratorStatus,
};

#[cfg(test)]
mod tests;

/// Visit each parked pair once. The caller reads priorities and controller sets
/// in place and inserts positions directly into the expected per-class sets.
pub(super) fn inventory(
    generators: &[FlowGeneratorState],
    stages: &[Option<CollectiveStage>],
    credit: Option<CreditEgressState>,
    priority: impl Fn(FlowId) -> Option<u8>,
    paused: impl Fn(usize) -> bool,
    visit: &mut impl FnMut(usize, usize),
) {
    let mut position = 0;
    while position < generators.len() {
        visit_parked(
            &generators[position],
            stages,
            position,
            credit,
            &priority,
            &paused,
            visit,
        );
        position += 1;
    }
}

fn visit_parked(
    generator: &FlowGeneratorState,
    stages: &[Option<CollectiveStage>],
    position: usize,
    credit: Option<CreditEgressState>,
    priority: &impl Fn(FlowId) -> Option<u8>,
    paused: &impl Fn(usize) -> bool,
    visit: &mut impl FnMut(usize, usize),
) {
    let (next_psn, total_bytes, pacer_armed, window_parked, snd_una, next_wire_bytes) =
        match generator.kind {
            FlowGeneratorKind::Roce(sender) => (
                sender.next_psn,
                sender.pacer.total_bytes,
                sender.pacer_armed,
                sender.window_parked,
                sender.snd_una,
                if sender.next_psn < sender.pacer.total_bytes {
                    crate::roce::packet_size(&sender, sender.next_psn)
                } else {
                    0
                },
            ),
            FlowGeneratorKind::Hpcc(sender) => (
                sender.next_psn,
                sender.pacer.total_bytes,
                sender.pacer_armed,
                sender.window_parked,
                sender.snd_una,
                if sender.next_psn < sender.pacer.total_bytes {
                    crate::scalar::hpcc::packet_wire_bytes(&sender, sender.next_psn)
                        .unwrap_or(u64::MAX)
                } else {
                    0
                },
            ),
            _ => return,
        };
    // A host without stages has an empty table. An unreleased stage has never ticked.
    if position < stages.len() && stages[position].is_some_and(|stage| !stage.activated) {
        return;
    }
    let Some(class) = priority(generator.flow) else {
        return;
    };
    let class = usize::from(class);
    let blocked = if let Some(credit) = credit {
        next_psn < total_bytes && credit.available_credits < credit.packet_units(next_wire_bytes)
    } else {
        paused(class)
    };
    if blocked
        && !pacer_armed
        && !window_parked
        && generator.next_emission.status != GeneratorStatus::Stopped
        && next_psn < total_bytes
        && snd_una < total_bytes
    {
        visit(class, position);
    }
}
