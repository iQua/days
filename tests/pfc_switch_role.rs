//! Bind the switch role proof to the first PAUSE, its RESUME and a bypass.

#[path = "support/pfc_role.rs"]
mod pfc_role;

use days::scenario::compile_config;
use days_executor::{
    Backend, DropMarkPolicy, EventKind, MechanismTransitionRecord, NodeKind, PacketKind,
    PfcControlAction, PfcOccupancyAction, RunResult, SchedulerKind, SimulationImage, run_scalar,
    run_scalar_with_witnesses, validate,
};
use pfc_role::{check, descriptor, dispatches, packet};
use serde_json::{Value, json};

const OWNER: u64 = 14;

fn data(run: &RunResult, id: u64) -> [u64; 3] {
    let p = packet(run, id);
    assert_eq!(p.kind, PacketKind::Data);
    assert!(!p.ecn_marked);
    [id, p.flow.0, p.size_bytes]
}

fn state(run: &RunResult, slot: usize) -> Value {
    let s = &run.switch_states[slot];
    let [q] = s.queues.as_slice() else {
        panic!("expected one switch queue")
    };
    assert!(matches!(q.scheduler, SchedulerKind::Fifo));
    assert!(matches!(q.drop_mark, DropMarkPolicy::TailDrop));
    let port = q.pfc_state().unwrap();
    let sets = port
        .paused_by_controller
        .each_ref()
        .map(|ids| ids.iter().map(|id| id.0).collect::<Vec<_>>());
    let meters: Vec<_> = port
        .ingresses
        .iter()
        .map(|i| {
            json!({
                "link": i.controlled_link.0, "channel": i.control_channel_index,
                "capacity": i.buffer_capacity_bytes, "frame": i.max_frame_bytes,
                "xoff": i.xoff_threshold_bytes, "xon": i.xon_threshold_bytes,
                "amount": i.occupancy_bytes, "asserted": i.pause_asserted,
            })
        })
        .collect();
    json!({
        "link": q.egress_link.unwrap().0, "limit": q.queue_capacity_packets,
        "queue": q.queue.iter().map(|p| data(run, p.0)).collect::<Vec<_>>(),
        "busy": q.in_service.map(|p| p.0), "ready": q.tx_ready_pending,
        "departed": s.departed_packets, "dropped": s.dropped_packets,
        "cursor": s.next_origin_seq, "holders": sets, "meters": meters,
    })
}

fn sample(image: &SimulationImage, time: u64) -> Value {
    let node = image.nodes[OWNER as usize];
    assert_eq!(node.kind, NodeKind::Switch);
    let slot = node.state_slot as usize;
    let before = run_scalar(image, Some(time)).unwrap();
    let (after, trace) = run_scalar_with_witnesses(image, Some(time + 1)).unwrap();

    // Re-enter from the unedited cut too. This rebuilds the private FIFO
    // index when a controller is already present.
    let cut = SimulationImage {
        host_states: before.host_states.clone(),
        switch_states: before.switch_states.clone(),
        initial_events: before.pending_events.clone(),
        initial_packets: before.resident_packets.clone(),
        ..image.clone()
    };
    validate(&cut, Backend::Scalar).unwrap();
    let replay = run_scalar(&cut, Some(time + 1)).unwrap();
    assert_eq!(replay.switch_states, after.switch_states);
    assert_eq!(replay.pending_events, after.pending_events);
    assert_eq!(replay.resident_packets, after.resident_packets);

    let parents = dispatches(&trace.events, OWNER, time);
    let arrivals: Vec<_> = parents
        .iter()
        .filter(|e| e.kind == "remote_arrival")
        .map(|e| data(&before, e.payload))
        .collect();
    let mut frames = Vec::new();
    let mut events = Vec::new();
    for parent in &parents {
        events.push(parent);
        for child in &parent.children {
            events.push(child);
            if child.kind == "remote_arrival" {
                let p = packet(&after, child.payload);
                if let PacketKind::Pfc(h) = p.kind {
                    assert!(before.resident_packets.iter().all(|old| old.id != p.id));
                    assert!(!p.ecn_marked);
                    frames.push(json!({
                        "id": p.id.0, "flow": p.flow.0, "size": p.size_bytes,
                        "link": h.controlled_link.0, "class": h.priority, "pause": h.pause,
                    }));
                }
            }
        }
    }
    let rows: Vec<_> = after.diagnostics.as_ref().unwrap().mechanism_transitions.iter()
        .filter_map(|row| {
            let MechanismTransitionRecord::PfcThreshold(r) = row else { return None };
            if r.node != node.id || r.key.time_ns != time { return None; }
            let parent = parents.iter().position(|e| e.key() == r.key).unwrap();
            Some(json!({
                "parent": parent, "queue": r.queue_id, "link": r.controlled_link.0,
                "class": r.priority, "drain": r.action == PfcOccupancyAction::Drain,
                "bytes": r.amount_bytes, "before": r.before_occupancy_bytes, "after": r.after_occupancy_bytes,
                "held": r.before_asserted, "asserted": r.after_asserted,
                "pause": r.emitted.map(|action| action == PfcControlAction::Pause),
            }))
        }).collect();
    json!({
        "time": time, "before": state(&before, slot), "after": state(&after, slot),
        "arrivals": arrivals, "events": events, "frames": frames, "rows": rows,
    })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn switch_role() {
    let image = compile_config("configs/leanguard/fifo_pfc.toml").unwrap();
    let channels: Vec<_> = image
        .channels
        .iter()
        .map(|c| {
            assert_eq!(c.event_kind, EventKind::RemoteArrival);
            [c.source.0, c.target.0, c.link.0, c.min_delay_ns]
        })
        .collect();
    let links: Vec<_> = image
        .links
        .iter()
        .map(|l| [l.id.0, l.source.0, l.target.0, l.rate_bps, l.propagation_ns])
        .collect();
    let cuts = [6_000, 10_000, 12_000].map(|t| sample(&image, t));
    let capture = json!({
        "nodes": image.nodes.len(), "slot": image.nodes[OWNER as usize].state_slot,
        "flows": image.flows[..2].iter().map(descriptor).collect::<Vec<_>>(),
        "channels": channels, "links": links,
        "cuts": cuts,
    });
    check("CheckSwitchRole.lean", "PASS PFC switch role", &capture);
}
