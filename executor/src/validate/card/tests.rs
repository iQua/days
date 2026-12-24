use super::*;
use crate::PayloadId;

fn next(status: GeneratorStatus, departure_time_ns: u64) -> ScheduledEmission {
    ScheduledEmission {
        status,
        departure_time_ns,
        payload: PayloadId(1),
    }
}

/// The run stops at 100.
fn valid(state: GeneratorStatus, at: u64, armed: bool, need: Need) -> bool {
    status(&next(state, at), armed, need, 100).is_ok()
}

#[test]
fn a_sender_with_a_frame_has_a_tick_or_waits_or_is_stopped() {
    use GeneratorStatus::{Blocked, Finished, Scheduled, Stopped};
    for armed in [true, false] {
        assert!(valid(Scheduled, 50, armed, Need::Send));
        assert!(!valid(Blocked, 50, armed, Need::Send));
        assert!(!valid(Finished, 50, armed, Need::Send));
        assert!(!valid(Stopped, 100, armed, Need::Send));
        assert!(valid(Finished, 50, armed, Need::Finished));
        assert!(!valid(Scheduled, 50, armed, Need::Finished));
        assert!(valid(Stopped, 50, armed, Need::Exhausted));
        assert!(!valid(Blocked, 50, armed, Need::Exhausted));
    }
    assert!(valid(Stopped, 101, false, Need::Send));
    assert!(!valid(Stopped, 101, true, Need::Send));
}

#[test]
fn a_sender_without_a_frame_rests_and_keeps_its_tick() {
    use GeneratorStatus::{Blocked, Scheduled, Stopped};
    assert!(valid(Blocked, 50, false, Need::Rest));
    assert!(!valid(Scheduled, 50, false, Need::Rest));
    assert!(valid(Scheduled, 50, true, Need::Rest));
    assert!(!valid(Blocked, 50, true, Need::Rest));
    assert!(valid(Stopped, 101, false, Need::Rest));
}

#[test]
fn the_frames_of_a_sender_are_one_interval_apart() {
    use GeneratorStatus::{Blocked, Finished, Scheduled, Stopped};
    let count = |state, at, armed, first| frames(&next(state, at), armed, first, 10, 100);
    // The tick is at 70: 70, 80, 90 and 100.
    assert_eq!(count(Scheduled, 70, true, Some(5)), 4);
    // Without a tick, the first event can bring its turn.
    assert_eq!(count(Scheduled, 70, false, Some(80)), 3);
    assert_eq!(count(Blocked, 70, false, Some(100)), 1);
    assert_eq!(count(Blocked, 70, false, Some(101)), 0);
    assert_eq!(count(Blocked, 70, false, None), 0);
    assert_eq!(count(Stopped, 170, false, Some(5)), 0);
    assert_eq!(count(Finished, 70, false, Some(5)), 0);
}

#[test]
fn the_sets_of_a_card_agree_only_if_they_are_equal() {
    let sets = |places: &[(usize, usize)]| {
        let mut sets: [BTreeSet<usize>; 8] = Default::default();
        for &(place, class) in places {
            sets[class].insert(place);
        }
        sets
    };
    let found = sets(&[(1, 3), (4, 0), (6, 3)]);
    assert!(agrees(&sets(&[(4, 0), (6, 3), (1, 3)]), &found));
    assert!(!agrees(&sets(&[(1, 3), (4, 0)]), &found));
    assert!(!agrees(&sets(&[(1, 3), (4, 0), (6, 3), (7, 3)]), &found));
    assert!(!agrees(&sets(&[(1, 3), (4, 1), (6, 3)]), &found));
    assert!(!agrees(&sets(&[(1, 3), (4, 0), (5, 3)]), &found));
}
