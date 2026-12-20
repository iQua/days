//! Import two live PFC checkpoints. Change only the discipline and
//! check both the complete scheduler record and the physical switch cut.

#[path = "support/pfc_role.rs"]
mod pfc_role;
#[path = "support/pfc_switch.rs"]
mod pfc_switch;

use days::scenario::compile_config;
use days_executor::{
    Backend, DrrSchedulerState, MechanismTransitionRecord, NodeKind, SchedulerKind,
    SchedulerPacket, SimulationImage, WrrSchedulerState, run_scalar, run_scalar_with_witnesses,
    validate,
};
use pfc_role::{check, descriptor, dispatches};
use pfc_switch::{OWNER, capture};
use serde_json::{Value, json};

fn packets(ps: &[SchedulerPacket]) -> Vec<[u64; 3]> {
    ps.iter()
        .map(|x| [x.payload.0, x.flow.0, x.size_bytes])
        .collect()
}

fn state(s: &SchedulerKind) -> Value {
    match s {
        SchedulerKind::DeficitRoundRobin(d) => json!({
            "drr": true, "shares": d.quanta_bytes, "cursor": d.current_class,
            "counters": d.deficits_bytes,
        }),
        SchedulerKind::WeightedRoundRobin(w) => json!({
            "drr": false, "shares": w.weights, "cursor": w.current_class,
            "counters": w.packets_sent_in_round,
        }),
        _ => panic!("expected round robin"),
    }
}

fn sample(image: &SimulationImage, time: u64, scheduler: SchedulerKind) -> Value {
    let node = image.nodes[OWNER as usize];
    assert_eq!(node.kind, NodeKind::Switch);
    let slot = node.state_slot as usize;
    let mut before = run_scalar(image, Some(time)).unwrap();
    before.switch_states[slot].queues[0].scheduler = scheduler;
    let cut = SimulationImage {
        host_states: before.host_states.clone(),
        switch_states: before.switch_states.clone(),
        initial_events: before.pending_events.clone(),
        initial_packets: before.resident_packets.clone(),
        ..image.clone()
    };
    validate(&cut, Backend::Scalar).unwrap();
    let (after, trace) = run_scalar_with_witnesses(&cut, Some(time + 1)).unwrap();
    let parents = dispatches(&trace.events, OWNER, time);
    let rows: Vec<_> = after.diagnostics.as_ref().unwrap().mechanism_transitions.iter()
        .filter_map(|row| match row {
            MechanismTransitionRecord::Drr(r) if r.node == node.id => Some(json!({
                "drr": true, "parent": parents.iter().position(|p| p.key() == r.key).unwrap(),
                "node": r.node.0, "queue": r.queue_id, "classes": r.class_count,
                "shares": r.quanta_bytes, "before": r.before_deficits_bytes, "cursor": r.before_current_class,
                "eligible": packets(&r.eligible_packets), "payload": r.selected_payload.0,
                "after": r.after_deficits_bytes, "next": r.after_current_class, "skips": r.scan_steps,
            })),
            MechanismTransitionRecord::Wrr(r) if r.node == node.id => Some(json!({
                "drr": false, "parent": parents.iter().position(|p| p.key() == r.key).unwrap(),
                "node": r.node.0, "queue": r.queue_id, "classes": r.class_count,
                "shares": r.weights, "before": r.before_packets_sent, "cursor": r.before_current_class,
                "eligible": packets(&r.eligible_packets), "payload": r.selected_payload.0,
                "after": r.after_packets_sent, "next": r.after_current_class, "skips": null,
            })),
            _ => None,
        }).collect();
    assert_eq!(rows.len(), 1);
    json!({
        "cut": capture(time, slot, &before, &after, &parents),
        "initial": state(&before.switch_states[slot].queues[0].scheduler),
        "finalState": state(&after.switch_states[slot].queues[0].scheduler),
        "row": rows[0],
    })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn round_robin_service() {
    let image = compile_config("configs/leanguard/fifo_pfc.toml").unwrap();
    let drr = SchedulerKind::DeficitRoundRobin(DrrSchedulerState {
        quanta_bytes: vec![500, 600],
        deficits_bytes: vec![300, 0],
        current_class: 1,
    });
    let wrr = SchedulerKind::WeightedRoundRobin(WrrSchedulerState {
        weights: vec![2, 3],
        packets_sent_in_round: vec![0, 3],
        current_class: 1,
    });
    let data = json!({
        "flows": image.flows[..2].iter().map(descriptor).collect::<Vec<_>>(),
        "bypass": sample(&image, 12_000, drr),
        "resume": sample(&image, 10_000, wrr),
    });
    check(
        "../tests/CheckRoundRobin.lean",
        "PASS 2 round-robin switch services",
        &data,
    );
}
