//! Common physical and PFC projection for FIFO and round-robin service.

use super::pfc_role::{EventRow, packet};
use days_executor::{
    DropMarkPolicy, MechanismTransitionRecord, PacketKind, PfcControlAction, PfcOccupancyAction,
    RunResult,
};
use serde_json::{Value, json};

pub(super) const OWNER: u64 = 14;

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

pub(super) fn capture(
    time: u64,
    slot: usize,
    before: &RunResult,
    after: &RunResult,
    parents: &[EventRow],
) -> Value {
    let arrivals: Vec<_> = parents
        .iter()
        .filter(|e| e.kind == "remote_arrival")
        .map(|e| data(before, e.payload))
        .collect();
    let mut frames = Vec::new();
    let mut events = Vec::new();
    for parent in parents {
        events.push(parent);
        for child in &parent.children {
            events.push(child);
            if child.kind == "remote_arrival" {
                let p = packet(after, child.payload);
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
            if r.node.0 != OWNER || r.key.time_ns != time { return None; }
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
        "time": time, "before": state(before, slot), "after": state(after, slot),
        "arrivals": arrivals, "events": events, "frames": frames, "rows": rows,
    })
}
