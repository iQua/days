//! Reconstruct the parked queue pairs in canonical generator order.

use std::collections::BTreeSet;

use crate::roce_selective::{
    HostSelectiveRoceState, RoceSelectiveSenderState, has_send_work, next_ordinal, size_of_ord,
};
use crate::{
    CollectiveStage, CreditEgressState, FlowGeneratorKind, FlowGeneratorState, FlowId,
    GeneratorStatus, HostPfcState,
};

#[cfg(test)]
mod tests;

/// What the scan does with each parked pair that it finds.
trait Visit {
    fn visit(&mut self, class: usize, position: usize);
}

impl Visit for [BTreeSet<usize>; 8] {
    fn visit(&mut self, class: usize, position: usize) {
        self[class].insert(position);
    }
}

/// The parked pairs that the lists of a link must hold, by class and position.
pub(super) fn expected(
    link: &HostPfcState,
    generators: &[FlowGeneratorState],
    stages: &[Option<CollectiveStage>],
    records: &Option<Box<HostSelectiveRoceState>>,
    priority: impl Fn(FlowId) -> Option<u8>,
) -> [BTreeSet<usize>; 8] {
    let mut sets = [
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
    ];
    inventory(
        generators,
        stages,
        records,
        link.credit_state().copied(),
        priority,
        |class| link.is_pfc() && link.is_paused(class),
        &mut sets,
    );
    sets
}

/// The lists of a link hold the pairs that the scan found, by class.
pub(super) fn agrees(lists: &[BTreeSet<usize>; 8], found: &[BTreeSet<usize>; 8]) -> bool {
    let mut class = 0;
    while class < 8 {
        if !same(&lists[class], &found[class]) {
            return false;
        }
        class += 1;
    }
    true
}

fn same(list: &BTreeSet<usize>, found: &BTreeSet<usize>) -> bool {
    let mut list = list.iter();
    let mut found = found.iter();
    loop {
        match (list.next(), found.next()) {
            (None, None) => return true,
            (Some(a), Some(b)) if *a == *b => {}
            _ => return false,
        }
    }
}

/// Visit each parked pair once. The caller reads priorities and controller sets
/// in place and inserts positions directly into the expected per-class sets.
fn inventory(
    generators: &[FlowGeneratorState],
    stages: &[Option<CollectiveStage>],
    records: &Option<Box<HostSelectiveRoceState>>,
    credit: Option<CreditEgressState>,
    priority: impl Fn(FlowId) -> Option<u8>,
    paused: impl Fn(usize) -> bool,
    visit: &mut impl Visit,
) {
    let mut position = 0;
    while position < generators.len() {
        let generator = &generators[position];
        // A host without stages has an empty table. An unreleased stage has never ticked.
        let dormant =
            position < stages.len() && stages[position].is_some_and(|stage| !stage.activated);
        if !dormant {
            let record = crate::scalar::selective::find_sender(records, generator.flow);
            visit_parked(
                generator, position, record, credit, &priority, &paused, visit,
            );
        }
        position += 1;
    }
}

fn visit_parked(
    generator: &FlowGeneratorState,
    position: usize,
    record: Option<&RoceSelectiveSenderState>,
    credit: Option<CreditEgressState>,
    priority: &impl Fn(FlowId) -> Option<u8>,
    paused: &impl Fn(usize) -> bool,
    visit: &mut impl Visit,
) {
    if !waits(generator, record) {
        return;
    }
    let Some(class) = priority(generator.flow) else {
        return;
    };
    let class = usize::from(class);
    let stopped = match credit {
        Some(credit) => short(credit, generator, record),
        None => paused(class),
    };
    if stopped {
        visit.visit(class, position);
    }
}

/// Whether a queue pair has data to send and no tick to come, and does not wait for its window.
pub(super) fn waits(
    generator: &FlowGeneratorState,
    record: Option<&RoceSelectiveSenderState>,
) -> bool {
    let (pending, armed, windowed) = match &generator.kind {
        FlowGeneratorKind::Roce(sender) => {
            let pending = match record {
                Some(record) => has_send_work(sender, record),
                None => {
                    sender.next_psn < sender.pacer.total_bytes
                        && sender.snd_una < sender.pacer.total_bytes
                }
            };
            (pending, sender.pacer_armed, sender.window_parked)
        }
        FlowGeneratorKind::Hpcc(sender) => (
            sender.next_psn < sender.pacer.total_bytes && sender.snd_una < sender.pacer.total_bytes,
            sender.pacer_armed,
            sender.window_parked,
        ),
        _ => return false,
    };
    pending && !armed && !windowed && generator.next_emission.status != GeneratorStatus::Stopped
}

/// Whether the link has too few credits for the next packet of the pair.
fn short(
    credit: CreditEgressState,
    generator: &FlowGeneratorState,
    record: Option<&RoceSelectiveSenderState>,
) -> bool {
    let bytes = match &generator.kind {
        FlowGeneratorKind::Roce(sender) => match record {
            Some(record) => match next_ordinal(sender, record) {
                Some(ordinal) => {
                    size_of_ord(sender.pacer.mtu_bytes, sender.pacer.total_bytes, ordinal)
                }
                None => return false,
            },
            None => {
                return sender.next_psn < sender.pacer.total_bytes
                    && super::credit::blocked(credit, sender);
            }
        },
        FlowGeneratorKind::Hpcc(sender) if sender.next_psn < sender.pacer.total_bytes => {
            crate::scalar::hpcc::packet_wire_bytes(sender, sender.next_psn).unwrap_or(u64::MAX)
        }
        _ => return false,
    };
    credit.available_credits < credit.packet_units(bytes)
}

/// Whether the link stops the next packet of a pair of the class: it has too few credits, or a
/// controller has paused the class.
pub(super) fn stops(
    link: &HostPfcState,
    class: usize,
    generator: &FlowGeneratorState,
    record: Option<&RoceSelectiveSenderState>,
) -> bool {
    match link.credit_state() {
        Some(credit) => short(*credit, generator, record),
        None => link.is_pfc() && link.is_paused(class),
    }
}

/// A pair waits, but the link does not stop it, so nothing will start it again.
pub(super) fn stuck(
    link: &HostPfcState,
    class: usize,
    generator: &FlowGeneratorState,
    record: Option<&RoceSelectiveSenderState>,
) -> bool {
    waits(generator, record) && !stops(link, class, generator, record)
}

/// A link without PFC and credits stops no pair, so its parked lists are empty.
#[allow(clippy::len_zero)] // The proofs model the length of a set.
pub(super) fn vacant(link: &HostPfcState) -> bool {
    if link.is_pfc() || link.credit_state().is_some() {
        return true;
    }
    let mut class = 0;
    while class < link.pause_parked.len() {
        if link.pause_parked[class].len() != 0 {
            return false;
        }
        class += 1;
    }
    true
}
