//! Unmodified queue-pair fields shared by the host PFC and RoCE proof captures.

use days_executor::{
    FlowGeneratorKind, HostState, PacketDescriptor, PacketKind, RoceCongestionControl,
};
use serde_json::{Value, json};

pub(super) fn descriptor_row(p: &PacketDescriptor) -> Value {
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

pub(super) fn sender(h: &HostState, holders: Value, parked: Value) -> Value {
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
        "holders": holders, "parked": parked,
        "flow": generator.flow.0, "packets": generator.packets_emitted, "bytes": generator.bytes_emitted,
        "status": format!("{:?}", generator.next_emission.status),
        "departure": generator.next_emission.departure_time_ns, "payload": generator.next_emission.payload.0,
        "rng": generator.rng_state, "arrivals": generator.feedback.arrivals,
        "outstanding": generator.feedback.outstanding_bytes,
        "unacknowledged": generator.feedback.unacknowledged_bytes, "pair": pair,
    })
}
