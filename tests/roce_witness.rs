//! Seven owner-local transitions, including a live timeout, a marked ACK
//! overtaking the rewind, a short tail, and completion with a frozen controller.

#[path = "support/pfc_role.rs"]
mod pfc_role;
#[path = "support/roce.rs"]
mod roce;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, FlowGeneratorKind, MechanismTransitionRecord, RoceTransitionRecord,
    RunResult, SimulationImage, run_scalar, run_scalar_with_witnesses, validate,
};
use pfc_role::{check, descriptor, dispatches, packet};
use serde_json::{Value, json};

fn cut(image: &SimulationImage, time: u64) -> RunResult {
    let run = run_scalar(image, Some(time)).unwrap();
    let mut resumed = image.clone();
    resumed.host_states.clone_from(&run.host_states);
    resumed.switch_states.clone_from(&run.switch_states);
    resumed.initial_packets.clone_from(&run.resident_packets);
    resumed.initial_events.clone_from(&run.pending_events);
    validate(&resumed, Backend::Scalar).unwrap();
    run
}

fn pair(image: &SimulationImage, run: &RunResult) -> Value {
    let flow = &image.flows[0];
    let src = &run.host_states[image.nodes[flow.source.0 as usize].state_slot as usize];
    let dst = &run.host_states[image.nodes[flow.target.0 as usize].state_slot as usize];
    assert!(src.pfc.is_none() && dst.pfc.is_none());
    let [r] = dst.roce_receivers.as_deref().unwrap() else {
        panic!("expected a single receiver")
    };
    assert!(r.last_nack.is_none());
    json!({
        "sender": roce::sender(src, json!([]), json!([])),
        "receiver": [r.flow.0, r.total_bytes, r.expected_psn, r.ack_every_packets,
            r.packets_since_ack, r.ack_size_bytes, r.nack_interval_ns, u64::from(r.duplicate_ack)],
        "source": [src.next_payload_seq, src.sourced_packets, src.received_packets],
        "target": [dst.next_payload_seq, dst.sourced_packets, dst.received_packets],
    })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn queue_pair() {
    let image = compile_config("tests/roce_witness.toml").unwrap();
    let [flow] = image.flows.as_slice() else {
        panic!("expected one flow")
    };
    let [initial] = image.initial_events.as_slice() else {
        panic!("expected only the opening tick")
    };
    assert_eq!(initial.kind, EventKind::PacingTimer);
    assert_eq!(initial.target, flow.source);
    assert_eq!(initial.key.time_ns, 0);
    assert_eq!(initial.payload.0, 0);
    let (completed, trace) = run_scalar_with_witnesses(&image, None).unwrap();
    let events: Vec<_> = [flow.source, flow.target]
        .into_iter()
        .flat_map(|n| dispatches(&trace.events, n.0, 0))
        .collect();
    let records = &completed
        .diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions;
    let mut steps = Vec::new();
    for record in records {
        let MechanismTransitionRecord::Roce(row) = record else {
            continue;
        };
        let event = events.iter().find(|e| e.key() == record.key()).unwrap();
        let before = cut(&image, event.time_ns);
        let after = cut(&image, event.time_ns + 1);
        let input = packet(&before, event.payload);
        let (kind, output, rate, echo, ack) = match row {
            RoceTransitionRecord::Sender(s) => {
                assert_eq!(s.node.0, event.target);
                assert_eq!(s.flow, flow.id);
                assert!(!s.class_paused && !s.window_blocked);
                (
                    s.kind.label(),
                    s.emitted.map(|p| p.payload),
                    s.rate_bps,
                    s.input_ce_echo,
                    s.input_acknowledgment,
                )
            }
            RoceTransitionRecord::Receiver(r) => {
                let host = &before.host_states[image.nodes[r.node.0 as usize].state_slot as usize];
                assert!(host.in_service.is_none() && !host.tx_ready_pending);
                assert_eq!(r.node.0, event.target);
                assert_eq!(r.flow, flow.id);
                (
                    r.action.label(),
                    r.feedback_payload,
                    None,
                    r.feedback_ce_echo,
                    r.feedback_acknowledgment,
                )
            }
        };
        let control: Vec<_> = records
            .iter()
            .filter(|r| r.key() == event.key())
            .filter_map(|r| {
                let MechanismTransitionRecord::Dcqcn(c) = r else {
                    return None;
                };
                let controller = |run: &RunResult| {
                    let slot = image.nodes[flow.source.0 as usize].state_slot as usize;
                    let FlowGeneratorKind::Roce(sender) = run.host_states[slot].generators[0].kind
                    else {
                        panic!("expected RoCE")
                    };
                    sender.controller
                };
                assert_eq!(c.flow, flow.id);
                assert_eq!(c.node, flow.source);
                assert_eq!(c.before, controller(&before));
                assert_eq!(c.after, controller(&after));
                Some(json!({
                    "kind": c.kind.label(), "bound": c.bound_ns, "frozen": c.frozen,
                    "counts": [c.advance.alpha_ticks, c.advance.increase_fires, c.advance.decrease_cuts],
                }))
            })
            .collect();
        steps.push(json!({
            "event": event, "children": event.children, "kind": kind,
            "before": pair(&image, &before), "after": pair(&image, &after),
            "input": roce::descriptor_row(input),
            "output": output.map(|id| roce::descriptor_row(packet(&after, id.0))),
            "echo": echo, "ack": ack, "rate": rate, "control": control,
        }));
    }
    let capture = json!({
        "steps": steps, "flow": descriptor(flow), "stop": image.stop_time_ns,
        "nodes": image.nodes.len(),
    });
    check("CheckRoce.lean", "PASS 7 RoCE steps", &capture);
}
