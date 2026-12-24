//! The RoCE senders of a host and the card that they wait for (`scalar::card`).

use std::collections::BTreeSet;

use crate::roce_selective::HostSelectiveRoceState;
use crate::scalar::card::Need;
use crate::{
    CollectiveStage, FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorStatus, HostPfcState,
    ScheduledEmission,
};

#[cfg(test)]
mod tests;

/// The status of a sender that has started. A sender with a frame to send has a tick, waits at the
/// card, or is stopped because its turn comes after the stop time. A sender without one rests.
pub(super) fn status(
    next: &ScheduledEmission,
    armed: bool,
    need: Need,
    stop_ns: u64,
) -> Result<(), &'static str> {
    let stopped = matches!(next.status, GeneratorStatus::Stopped);
    let wanted = match need {
        Need::Finished => GeneratorStatus::Finished,
        Need::Exhausted => GeneratorStatus::Stopped,
        Need::Rest | Need::Send if stopped => {
            if armed {
                return Err("armed pacer has a stopped status");
            }
            if next.departure_time_ns <= stop_ns {
                return Err("is Stopped at or before the stop time");
            }
            GeneratorStatus::Stopped
        }
        Need::Rest if !armed => GeneratorStatus::Blocked,
        Need::Rest | Need::Send => GeneratorStatus::Scheduled,
    };
    if next.status == wanted {
        Ok(())
    } else {
        Err("status disagrees with what the sender can do next")
    }
}

/// Upper bound on the frames that a sender can still send through the stop time. Two frames are at
/// least `interval_ns` apart, the time of a full frame at the highest rate, and none leaves before
/// `first`, the time of the first event.
pub(crate) fn frames(
    next: &ScheduledEmission,
    armed: bool,
    first: Option<u64>,
    interval_ns: u64,
    stop_ns: u64,
) -> u128 {
    let start = match (armed, next.status, first) {
        (true, _, _) => next.departure_time_ns,
        (false, GeneratorStatus::Blocked | GeneratorStatus::Scheduled, Some(first)) => first,
        _ => return 0,
    };
    super::ticks_from(start, stop_ns, interval_ns)
}

/// Whether the generator is a RoCE sender, which waits for the card.
pub(crate) fn takes_part(kind: &FlowGeneratorKind) -> bool {
    matches!(
        kind,
        FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_) | FlowGeneratorKind::Swift(_)
    )
}

/// Whether a host has a RoCE sender.
pub(crate) fn has_sender(generators: &[FlowGeneratorState]) -> bool {
    let mut place = 0;
    while place < generators.len() {
        if takes_part(&generators[place].kind) {
            return true;
        }
        place += 1;
    }
    false
}

/// What a sender could do if it were its turn, or `None` for another generator.
fn need(
    generator: &FlowGeneratorState,
    records: &Option<Box<HostSelectiveRoceState>>,
) -> Option<(Need, bool)> {
    match &generator.kind {
        FlowGeneratorKind::Roce(sender) => {
            let need = match crate::scalar::selective::find_sender(records, generator.flow) {
                Some(record) => crate::roce_selective::need(sender, record),
                None => crate::roce::need(sender),
            };
            Some((need, sender.pacer_armed))
        }
        FlowGeneratorKind::Hpcc(sender) => {
            Some((crate::scalar::hpcc::need(sender), sender.pacer_armed))
        }
        FlowGeneratorKind::Swift(sender) => Some((crate::swift::need(sender), sender.pacer_armed)),
        _ => None,
    }
}

/// The senders that wait for the card of a host, by class and place: they have started, could send,
/// have no tick and are not stopped.
pub(super) fn waiting(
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
    let mut place = 0;
    while place < generators.len() {
        let generator = &generators[place];
        // A host without stages has an empty table. A stage that is not released has not started.
        let dormant = place < stages.len() && stages[place].is_some_and(|stage| !stage.activated);
        if !dormant {
            if let Some((Need::Send, false)) = need(generator, records) {
                if generator.next_emission.status != GeneratorStatus::Stopped {
                    if let Some(class) = priority(generator.flow) {
                        sets[usize::from(class)].insert(place);
                    }
                }
            }
        }
        place += 1;
    }
    sets
}

/// The sets of a card hold the senders that the scan found, by class.
pub(super) fn agrees(sets: &[BTreeSet<usize>; 8], found: &[BTreeSet<usize>; 8]) -> bool {
    let mut class = 0;
    while class < 8 {
        if !same(&sets[class], &found[class]) {
            return false;
        }
        class += 1;
    }
    true
}

fn same(set: &BTreeSet<usize>, found: &BTreeSet<usize>) -> bool {
    let mut set = set.iter();
    let mut found = found.iter();
    loop {
        match (set.next(), found.next()) {
            (None, None) => return true,
            (Some(a), Some(b)) if *a == *b => {}
            _ => return false,
        }
    }
}

/// The place where the round of a card goes on is that of one of its senders, or that of the queue.
/// A card without RoCE senders has no round.
pub(super) fn round(link: &HostPfcState, generators: &[FlowGeneratorState]) -> bool {
    link.next == 0 || link.next <= generators.len() && has_sender(generators)
}
