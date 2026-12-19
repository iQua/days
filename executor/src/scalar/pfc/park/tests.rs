use super::super::tests::parked;
use super::*;
use crate::{CreditEgressState, MechanismTransitionRecord, RocePacerState, RoceTransitionRecord};

fn armed() -> (Event, crate::FlowGeneratorState, crate::RoceGenerator) {
    let mut g = parked(5, 2, 4);
    let FlowGeneratorKind::Roce(mut r) = g.kind else {
        unreachable!()
    };
    r.next_psn = 1000;
    r.pacer.total_bytes = 1700;
    r.pacer.credit_quanta = 17;
    r.pacer_armed = true;
    g.next_emission.departure_time_ns = 10;
    g.next_emission.status = GeneratorStatus::Scheduled;
    g.bytes_emitted = 1000;
    g.packets_emitted = 1;
    g.kind = FlowGeneratorKind::Roce(r);
    let event = Event {
        key: EventKey {
            time_ns: 10,
            phase: 1,
            origin_node: NodeId(3),
            origin_seq: 7,
        },
        target: NodeId(3),
        kind: EventKind::PacingTimer,
        payload: r.pacing_timer_payload,
    };
    r.pacer_armed = false;
    (event, g, r)
}

fn credit(available: u64) -> Gate {
    Gate::Credit(CreditEgressState {
        available_credits: available,
        initial_credits: 8,
        unit_bytes: 400,
    })
}

#[test]
fn one_or_many_controllers_park_a_tick_before_earning_credit() {
    for count in [1, 4] {
        let (event, mut g, r) = armed();
        let before = crate::RoceSenderView::of(
            &g,
            &crate::RoceGenerator {
                pacer_armed: true,
                ..r
            },
        );
        let step = tick(Gate::Controllers(count), 6, 2, &mut g, &r).unwrap();
        assert_eq!(step.class, 6);
        assert_eq!(step.parked, Some(2));
        assert_eq!(g.kind, FlowGeneratorKind::Roce(r));
        assert_eq!(g.next_emission.status, GeneratorStatus::Blocked);
        assert_eq!(g.feedback.outstanding_bytes, 1000);
        assert_eq!(g.feedback.unacknowledged_bytes, 1000);
        let Some(MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(row))) =
            step.record(event, &g, &r, Some(before))
        else {
            panic!("missing full sender row")
        };
        assert_eq!(
            (row.key, row.node, row.flow),
            (event.key, event.target, g.flow)
        );
        assert_eq!(row.kind, crate::RoceSenderKind::Tick);
        assert_eq!(row.data_class, 6);
        assert!(row.class_paused && !row.window_blocked);
        assert_eq!(row.before, before);
        assert_eq!(row.after, crate::RoceSenderView::of(&g, &r));
        assert_eq!(row.after.pacer, RocePacerState::Parked);
        assert_eq!(row.after.credit_quanta, before.credit_quanta);
        assert_eq!(row.after.next_tick_ns, None);
        assert_eq!(row.rate_bps, None);
        assert_eq!(row.emitted, None);
    }
}

#[test]
fn gate_counts_a_short_final_packet_and_allows_exact_credit() {
    let (event, mut g, r) = armed();
    let initial = g;
    for gate in [Gate::Controllers(0), credit(2)] {
        assert!(tick(gate, 6, 2, &mut g, &r).is_none());
        assert_eq!(g, initial);
    }
    let step = tick(credit(1), 6, 2, &mut g, &r).unwrap();
    assert_eq!(step.parked, Some(2));
    assert!(step.record(event, &g, &r, None).is_none());
    assert_eq!(g.kind, FlowGeneratorKind::Roce(r));
}

#[test]
fn no_unsent_bytes_means_no_parked_position() {
    for complete in [false, true] {
        let (_, mut g, mut r) = armed();
        g.bytes_emitted = r.pacer.total_bytes;
        r.next_psn = g.bytes_emitted;
        if complete {
            r.snd_una = g.bytes_emitted;
        }
        assert!(tick(credit(0), 6, 2, &mut g, &r).is_none());
        let step = tick(Gate::Controllers(1), 6, 2, &mut g, &r).unwrap();
        assert_eq!(step.parked, None);
        assert_eq!(
            g.next_emission.status,
            if complete {
                GeneratorStatus::Finished
            } else {
                GeneratorStatus::Blocked
            }
        );
    }
}

#[test]
fn pacing_gate_keeps_the_trace_off_the_open_path() {
    // Even without a pause, the caller reserves space for the return value.
    // Carry only a class and a possible index, never a sender trace.
    let bytes = size_of::<Option<Blocked>>();
    assert!(
        bytes <= 3 * size_of::<usize>(),
        "pacing gate returns {bytes} bytes"
    );
}

#[test]
fn pacing_gate_and_response_stay_inline() {
    assert!(
        include_str!("../park.rs").contains("#[inline(always)]\npub(in crate::scalar) fn tick(")
    );
    assert!(include_str!("../../pfc.rs").contains("#[inline(always)]\n    pub(super) fn finish("));
    assert!(
        include_str!("../../../roce.rs")
            .contains("#[inline(always)]\npub(crate) fn settled_status(")
    );
}
