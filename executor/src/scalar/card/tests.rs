use super::*;
use crate::ScheduledEmission;

/// The packets of the queue: class and whether it is a control packet of a queue pair.
fn packet(id: PayloadId, control: bool) -> PacketDescriptor {
    PacketDescriptor {
        id,
        flow: FlowId(id.0 % 10),
        size_bytes: 100,
        ecn_marked: false,
        kind: if control {
            PacketKind::RoceAck(crate::RoceAckHeader {
                acknowledgment: 0,
                echoed_sent_time_ns: 0,
                acknowledged_bytes: 0,
                ce_echo: true,
            })
        } else {
            PacketKind::Data
        },
    }
}

/// Payload `10 * n + class`; payloads from 1000 on are control packets.
fn chosen(queue: &[u64], link: HostPfcState) -> Option<Choice> {
    let queue: Vec<PayloadId> = queue.iter().copied().map(PayloadId).collect();
    // The queue is a ring, so its first packets can lie in the second slice.
    let mut answers = (0..=queue.len()).map(|cut| {
        choose(
            queue.split_at(cut),
            &Some(Box::new(link.clone())),
            &|id| Ok(packet(id, id.0 >= 1000)),
            &|flow, _| Ok(flow.0 as usize),
        )
        .unwrap()
    });
    let first = answers.next().unwrap();
    assert!(answers.all(|answer| answer == first));
    first
}

fn link(waiting: &[(usize, usize)], paused: &[usize], next: usize) -> HostPfcState {
    let mut link = HostPfcState {
        next,
        ..HostPfcState::default()
    };
    for &(place, class) in waiting {
        link.waiting[class].insert(place);
    }
    for &class in paused {
        link.paused_by_controller[class].insert(NodeId(9));
    }
    link
}

fn sender(place: usize, class: usize) -> Option<Choice> {
    Some(Choice::Sender { place, class })
}

fn queued(position: usize, payload: u64) -> Option<Choice> {
    Some(Choice::Queue {
        position,
        payload: PayloadId(payload),
    })
}

#[test]
fn the_round_goes_on_after_the_place_served_last_and_starts_again() {
    let waiting = [(1, 3), (4, 0), (6, 3)];
    for (next, place, class) in [(0, 1, 3), (1, 1, 3), (2, 4, 0), (5, 6, 3), (7, 1, 3)] {
        assert_eq!(chosen(&[], link(&waiting, &[], next)), sender(place, class));
    }
    assert_eq!(chosen(&[], link(&[], &[], 3)), None);
}

#[test]
fn the_queue_has_the_place_after_all_senders() {
    let waiting = [(1, 3), (4, 0)];
    assert_eq!(chosen(&[12, 13], link(&waiting, &[], 2)), sender(4, 0));
    assert_eq!(chosen(&[12, 13], link(&waiting, &[], 5)), queued(0, 12));
    assert_eq!(chosen(&[12, 13], link(&[], &[], 0)), queued(0, 12));
}

#[test]
fn a_paused_class_is_skipped() {
    let waiting = [(1, 3), (4, 0)];
    assert_eq!(chosen(&[], link(&waiting, &[3], 0)), sender(4, 0));
    assert_eq!(chosen(&[], link(&waiting, &[0], 2)), sender(1, 3));
    assert_eq!(chosen(&[], link(&waiting, &[0, 3], 0)), None);
    // The class of the queue is that of its first packet that may leave.
    assert_eq!(chosen(&[10, 12], link(&waiting, &[0], 2)), queued(1, 12));
}

#[test]
fn a_control_packet_goes_first_if_it_is_the_first_that_may_leave() {
    let waiting = [(1, 3), (4, 0)];
    assert_eq!(chosen(&[1002], link(&waiting, &[], 0)), queued(0, 1002));
    assert_eq!(chosen(&[1002], link(&waiting, &[2], 0)), sender(1, 3));
    assert_eq!(chosen(&[12, 1003], link(&waiting, &[], 0)), sender(1, 3));
    assert_eq!(
        chosen(&[12, 1003], link(&waiting, &[2], 0)),
        queued(1, 1003)
    );
}

const BLOCKED: GeneratorStatus = GeneratorStatus::Blocked;
const SCHEDULED: GeneratorStatus = GeneratorStatus::Scheduled;
const STOPPED: GeneratorStatus = GeneratorStatus::Stopped;

/// Decides for a sender in `status` with `armed` whose turn is `turn`. The present is 100, a look is
/// due at 150 and the run stops at 200. Returns the tick, the status, and the time and tick of the
/// sender.
fn decided(
    status: GeneratorStatus,
    armed: bool,
    need: Need,
    turn: u64,
    by: u64,
    latest: u64,
) -> (Option<u64>, GeneratorStatus, u64, bool) {
    let mut next = ScheduledEmission {
        status,
        departure_time_ns: 7,
        payload: PayloadId(1),
    };
    let mut set = armed;
    let turn_ns = || Some(turn);
    let tick = decide(
        FlowId(1),
        &mut next,
        &mut set,
        need,
        turn_ns,
        latest,
        by,
        200,
    )
    .unwrap();
    (tick, next.status, next.departure_time_ns, set)
}

#[test]
fn a_sender_waits_if_its_turn_has_come_and_else_gets_one_tick() {
    let decide = |turn, by, latest| decided(BLOCKED, false, Need::Send, turn, by, latest);
    assert_eq!(decide(100, 100, 150), (None, SCHEDULED, 7, false));
    // The turn comes before the end of the transmission.
    assert_eq!(decide(120, 120, 150), (None, SCHEDULED, 7, false));
    assert_eq!(decide(130, 100, 150), (Some(130), SCHEDULED, 130, true));
    assert_eq!(decide(170, 100, 150), (Some(150), SCHEDULED, 150, true));
    assert_eq!(decide(200, 100, 999), (Some(200), SCHEDULED, 200, true));
    assert_eq!(decide(201, 100, 999), (None, STOPPED, 201, false));
}

#[test]
fn a_tick_or_a_place_at_the_card_is_kept() {
    for armed in [false, true] {
        let kept = decided(SCHEDULED, armed, Need::Send, 170, 100, 150);
        assert_eq!(kept, (None, SCHEDULED, 7, armed));
    }
    let stopped = decided(STOPPED, false, Need::Send, 100, 100, 150);
    assert_eq!(stopped, (None, STOPPED, 7, false));
}

#[test]
fn a_sender_without_a_frame_leaves_the_card_but_keeps_its_tick() {
    let rest = |status, armed| decided(status, armed, Need::Rest, 100, 100, 150);
    assert_eq!(rest(SCHEDULED, false), (None, BLOCKED, 7, false));
    assert_eq!(rest(SCHEDULED, true), (None, SCHEDULED, 7, true));
    assert_eq!(rest(STOPPED, false), (None, STOPPED, 7, false));
    for (need, status) in [
        (Need::Finished, GeneratorStatus::Finished),
        (Need::Exhausted, STOPPED),
    ] {
        for armed in [false, true] {
            let last = decided(SCHEDULED, armed, need, 100, 100, 150);
            assert_eq!(last, (None, status, 7, armed));
        }
    }
}

#[test]
fn a_turn_beyond_the_clock_is_an_error() {
    let mut next = ScheduledEmission {
        status: BLOCKED,
        departure_time_ns: 7,
        payload: PayloadId(1),
    };
    let flow = FlowId(4);
    let result = decide(
        flow,
        &mut next,
        &mut false,
        Need::Send,
        || None,
        150,
        100,
        200,
    );
    assert_eq!(result, Err(ExecutionError::GeneratorTimeOverflow(flow)));
}
