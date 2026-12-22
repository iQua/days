//! Bind the host service and queue-pair proof to two real scalar traces.

#[path = "support/pfc_role.rs"]
mod pfc_role;
#[path = "support/roce.rs"]
mod roce;

use roce::descriptor_row;

use days::scenario::compile_config;
use days_executor::{
    HostState, MechanismTransitionRecord, RoceTransitionRecord, run_scalar,
    run_scalar_with_witnesses,
};
use pfc_role::{check, descriptor, dispatches, packet};
use serde_json::{Value, json};

fn holders(h: &HostState) -> Value {
    let port = h.pfc_state().unwrap();
    assert!(port.credit_state().is_none());
    json!(
        port.paused_by_controller
            .each_ref()
            .map(|s| s.iter().map(|n| n.0).collect::<Vec<_>>())
    )
}

fn sender(h: &HostState) -> Value {
    roce::sender(h, holders(h), json!(h.pfc_state().unwrap().pause_parked))
}

fn sender_steps() -> Value {
    let image = compile_config("configs/host_pfc/host_pfc_incast_lossless.toml").unwrap();
    let slot = image.nodes[1].state_slot as usize;
    // Exactly these two dispatches reach this host between the exclusive cuts.
    let before = run_scalar(&image, Some(328_000)).unwrap();
    let parked = run_scalar(&image, Some(328_536)).unwrap();
    let (after, trace) = run_scalar_with_witnesses(&image, Some(328_537)).unwrap();
    let events = dispatches(&trace.events, 1, 328_000);
    let [tick, ack] = events.as_slice() else {
        panic!("expected tick and feedback")
    };
    let timer = packet(&before, tick.payload);
    let reply = packet(&parked, ack.payload);
    assert_eq!(timer.flow, reply.flow);
    assert!(tick.children.is_empty());
    let [restart] = ack.children.as_slice() else {
        panic!("expected a single restarted tick");
    };
    assert_eq!(restart.kind, "pacing_timer");
    assert_eq!(
        (restart.target, restart.payload),
        (tick.target, tick.payload)
    );
    assert_eq!(
        restart.time_ns,
        after.host_states[slot].generators[0]
            .next_emission
            .departure_time_ns
    );
    assert!(restart.time_ns <= image.stop_time_ns);
    let rows: Vec<_> = after.diagnostics.as_ref().unwrap().mechanism_transitions.iter()
        .filter(|record| events.iter().any(|e| e.key() == record.key()))
        .map(|record| {
            let MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(s)) = record else {
                panic!("unexpected additional transition at a sender event");
            };
            assert_eq!(s.node.0, 1);
            json!({
                "kind": s.kind.label(), "time": s.key.time_ns, "flow": s.flow.0, "class": s.data_class,
                "paused": s.class_paused, "window": s.window_blocked, "emitted": s.emitted.is_some(),
                "ack": s.input_acknowledgment, "echo": s.input_ce_echo,
            })
        }).collect();
    json!({
        "events": events, "timer": descriptor_row(timer), "feedback": descriptor_row(reply),
        "flow": descriptor(&image.flows[timer.flow.0 as usize]),
        "before": sender(&before.host_states[slot]), "parked": sender(&parked.host_states[slot]),
        "after": sender(&after.host_states[slot]), "rows": rows,
    })
}

fn service_port(host: &HostState) -> Value {
    json!({
        "link": host.egress_link.0, "holders": holders(host), "busy": host.in_service.map(|p| p.0),
        "pending": host.tx_ready_pending, "cursor": host.next_origin_seq, "departed": host.departed_packets,
        "queue": host.queue.iter().map(|p| p.0).collect::<Vec<_>>(),
    })
}

fn service_steps() -> Value {
    let image = compile_config("configs/host_pfc/host_pfc_bidir_drr.toml").unwrap();
    let slot = image.nodes[3].state_slot as usize;
    // Completion issues a ready event at this same instant. No enqueue
    // intervenes between the stored FIFO and the actual selection.
    let before = run_scalar(&image, Some(55_512)).unwrap();
    let (after, trace) = run_scalar_with_witnesses(&image, Some(55_513)).unwrap();
    let host = &before.host_states[slot];
    let waiting: Vec<_> = host.queue.iter().map(|id| packet(&before, id.0)).collect();
    let events = dispatches(&trace.events, 3, 55_512);
    let [complete, ready] = events.as_slice() else {
        panic!("expected a completion and a ready event");
    };
    let [issued] = complete.children.as_slice() else {
        panic!("expected a single reservation");
    };
    assert_eq!(issued.key(), ready.key());
    assert_eq!(issued.kind, ready.kind);
    assert_eq!(
        (issued.target, issued.payload),
        (ready.target, ready.payload)
    );
    json!({
        "events": events,
        "before": service_port(host), "after": service_port(&after.host_states[slot]),
        "packets": waiting.iter().map(|p| descriptor_row(p)).collect::<Vec<_>>(),
        "flows": waiting.iter().map(|p| descriptor(&image.flows[p.flow.0 as usize])).collect::<Vec<_>>(),
    })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn host_role() {
    let capture = json!({ "sender": sender_steps(), "service": service_steps() });
    check("CheckHostRole.lean", "PASS PFC host role", &capture);
}
