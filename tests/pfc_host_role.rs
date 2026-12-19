//! Bind the host service and queue-pair proof to two real scalar traces.

#[path = "support/pfc_role.rs"]
mod pfc_role;

use days::scenario::compile_config;
use days_executor::{
    FlowGeneratorKind, HostState, MechanismTransitionRecord, PacketDescriptor, PacketKind,
    RoceCongestionControl, RoceTransitionRecord, run_scalar, run_scalar_with_witnesses,
};
use pfc_role::{check, descriptor, dispatches, packet};
use serde_json::{Value, json};

fn descriptor_row(p: &PacketDescriptor) -> Value {
    let header = match p.kind {
        PacketKind::RoceAck(a) => json!({
            "kind": "ack", "offset": a.acknowledgment, "sent": a.echoed_sent_time_ns,
            "bytes": a.acknowledged_bytes, "echo": a.ce_echo, "retry": false,
        }),
        PacketKind::RoceData(d) => json!({
            "kind": "data", "offset": d.psn, "sent": d.sent_time_ns,
            "bytes": 0, "echo": false, "retry": d.retransmission,
        }),
        PacketKind::RocePacingTimer => Value::Null,
        kind => panic!("unexpected packet {kind:?}"),
    };
    json!({
        "id": p.id.0, "flow": p.flow.0, "size": p.size_bytes, "ce": p.ecn_marked,
        "header": header,
    })
}

fn holders(h: &HostState) -> Value {
    let port = h.pfc_state().unwrap();
    assert!(port.credit.is_none());
    json!(
        port.paused_by_controller
            .each_ref()
            .map(|s| s.iter().map(|n| n.0).collect::<Vec<_>>())
    )
}

fn sender(h: &HostState) -> Value {
    assert!(h.stages.is_empty());
    let [generator] = h.generators.as_slice() else {
        panic!("expected one queue pair");
    };
    let FlowGeneratorKind::Roce(r) = generator.kind else {
        panic!("expected a RoCE sender");
    };
    assert_eq!(r.congestion_control, RoceCongestionControl::Dcqcn);
    let c = r.controller;
    let k = c.config;
    let config = json!({
        "initial": k.initial_rate_bps, "minimum": k.minimum_rate_bps, "maximum": k.maximum_rate_bps,
        "additive": k.additive_rate_bps, "hyper": k.hyper_rate_bps, "gain": k.g_q63,
        "alphaEvery": k.alpha_interval_ns, "decreaseEvery": k.decrease_interval_ns,
        "increaseEvery": k.increase_interval_ns, "steps": k.fast_recovery_steps,
        "clamp": k.clamp_target_rate,
    });
    let controller = json!({
        "config": config, "alpha": c.alpha_q63, "rate": c.current_rate_bps, "target": c.target_rate_bps,
        "nextAlpha": c.next_alpha_ns, "nextDecrease": c.next_decrease_ns, "nextIncrease": c.next_increase_ns,
        "stage": c.stage, "armed": c.armed, "alphaPending": c.alpha_pending,
        "decreasePending": c.decrease_pending, "increaseArmed": c.increase_armed,
    });
    let pair = json!({
        "controller": controller, "anchor": r.pacer.first_pacing_time_ns,
        "interval": r.pacer.pacing_interval_ns, "mtu": r.pacer.mtu_bytes, "total": r.pacer.total_bytes,
        "credit": r.pacer.credit_quanta, "token": r.pacing_timer_payload.0, "next": r.next_psn,
        "ack": r.snd_una, "deadline": r.rto_deadline_ns, "rto": r.rto_ns, "window": r.window_bytes,
        "armed": r.pacer_armed, "variable": r.variable_window, "windowPark": r.window_parked,
    });
    json!({
        "holders": holders(h), "parked": h.pfc_state().unwrap().pause_parked,
        "flow": generator.flow.0, "packets": generator.packets_emitted, "bytes": generator.bytes_emitted,
        "status": format!("{:?}", generator.next_emission.status),
        "departure": generator.next_emission.departure_time_ns, "payload": generator.next_emission.payload.0,
        "rng": generator.rng_state, "arrivals": generator.feedback.arrivals,
        "outstanding": generator.feedback.outstanding_bytes,
        "unacknowledged": generator.feedback.unacknowledged_bytes, "pair": pair,
    })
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
