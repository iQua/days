//! Real checkpoint, placement, bypass and feedback inputs for the SP proof.
#[path = "support/pfc_role.rs"]
mod pfc_role;

use std::fs;

use days::scenario::compile_config;
use days_executor::{
    Backend, DropMarkPolicy, ObservationMode, PacketKind, RunResult, SchedulerKind,
    SimulationImage, run_scalar, run_scalar_with_observations, run_scalar_with_witnesses,
    sp_transitions_csv, validate,
};
use pfc_role::{check, descriptor, dispatches, packet};
use serde_json::{Value, json};

fn checkpoint(image: &SimulationImage, prefix: &RunResult) -> SimulationImage {
    let cut = SimulationImage {
        host_states: prefix.host_states.clone(),
        switch_states: prefix.switch_states.clone(),
        initial_events: prefix.pending_events.clone(),
        initial_packets: prefix.resident_packets.clone(),
        ..image.clone()
    };
    validate(&cut, Backend::Scalar).unwrap();
    cut
}

fn data(run: &RunResult, id: u64) -> [u64; 3] {
    let p = packet(run, id);
    assert_eq!(p.kind, PacketKind::Data);
    assert!(!p.ecn_marked);
    [p.id.0, p.flow.0, p.size_bytes]
}

fn snapshot(run: &RunResult, slot: usize) -> Value {
    let state = &run.switch_states[slot];
    let [q] = state.queues.as_slice() else {
        panic!("expected one switch queue")
    };
    assert_eq!(q.scheduler, SchedulerKind::static_priority(vec![2, 1]));
    assert!(matches!(q.drop_mark, DropMarkPolicy::TailDrop));
    let port = q.pfc_state().unwrap();
    let holders = port
        .paused_by_controller
        .each_ref()
        .map(|ids| ids.iter().map(|id| id.0).collect::<Vec<_>>());
    let meters = port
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
        .collect::<Vec<_>>();
    json!({
        "link": q.egress_link.unwrap().0, "limit": q.queue_capacity_packets,
        "queue": q.queue.iter().map(|id| data(run, id.0)).collect::<Vec<_>>(),
        "busy": q.in_service.map(|id| id.0), "ready": q.tx_ready_pending,
        "departed": state.departed_packets, "dropped": state.dropped_packets,
        "cursor": state.next_origin_seq, "holders": holders, "meters": meters,
    })
}

fn rows(image: &SimulationImage, run: &RunResult, node: u64) -> Vec<Vec<String>> {
    let records = &run.diagnostics.as_ref().unwrap().mechanism_transitions;
    let text = sp_transitions_csv(records, image).unwrap();
    let mut csv = csv::Reader::from_reader(text.as_bytes());
    let col = csv
        .headers()
        .unwrap()
        .iter()
        .position(|h| h == "node_id")
        .unwrap();
    csv.records()
        .map(Result::unwrap)
        .filter(|r| r[col].parse::<u64>().unwrap() == node)
        .map(|r| r.iter().map(str::to_owned).collect())
        .collect()
}

fn bypass() -> Value {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("sp-pause.toml");
    let source = fs::read_to_string("configs/leanguard/fifo_pfc.toml")
        .unwrap()
        .replace(
            "discipline = \"FIFO\"",
            "discipline = \"SP\"\npriorities = [2, 1]",
        );
    fs::write(&path, source).unwrap();
    let image = compile_config(path).unwrap();
    let slot = image.nodes[14].state_slot as usize;
    let before = run_scalar(&image, Some(7000)).unwrap();
    let cut = checkpoint(&image, &before);
    let (after, trace) = run_scalar_with_witnesses(&cut, Some(7001)).unwrap();
    let continuous = run_scalar(&image, Some(7001)).unwrap();
    assert_eq!(after.switch_states, continuous.switch_states);
    assert_eq!(after.resident_packets, continuous.resident_packets);
    assert_eq!(after.pending_events, continuous.pending_events);
    let parents = dispatches(&trace.events, 14, 7000);
    assert!(parents.iter().all(|e| e.key().time_ns == 7000));
    let arrivals = parents
        .iter()
        .filter(|e| e.kind == "remote_arrival")
        .map(|e| data(&before, e.payload))
        .collect::<Vec<_>>();
    let SchedulerKind::StaticPriority { priorities } = &cut.switch_states[slot].queues[0].scheduler
    else {
        panic!("expected SP")
    };
    let link_id = cut.switch_states[slot].queues[0].egress_link.unwrap();
    let link = &cut.links[link_id.0 as usize];
    json!({
        "priorities": priorities, "slot": slot, "seed": image.seed,
        "egress": [link.id.0, link.source.0, link.target.0, link.rate_bps, link.propagation_ns],
        "flows": image.flows[..2].iter().map(descriptor).collect::<Vec<_>>(),
        "before": snapshot(&before, slot), "after": snapshot(&after, slot),
        "arrivals": arrivals, "events": parents, "rows": rows(&cut, &after, 14),
    })
}

fn feedback() -> Value {
    let image = compile_config("tests/sp_pfc.toml").unwrap();
    let before = run_scalar(&image, Some(753)).unwrap();
    let cut = checkpoint(&image, &before);
    let queue = &cut.switch_states[cut.nodes[2].state_slot as usize].queues[0];
    let d = packet(&before, queue.in_service.unwrap().0);
    let [serving, other] = cut.initial_packets.as_slice() else {
        panic!("expected the CNP and a data packet")
    };
    assert_eq!(serving, d);
    assert_eq!(other.kind, PacketKind::Data);
    assert!(!d.ecn_marked);
    let PacketKind::DcqcnCnp(cnp) = d.kind else {
        panic!("expected CNP")
    };
    let SchedulerKind::StaticPriority { priorities } = &queue.scheduler else {
        panic!("expected SP")
    };
    let pending = cut
        .initial_events
        .iter()
        .map(|e| {
            [
                e.target.0,
                e.payload.0,
                e.key.time_ns,
                e.key.phase.into(),
                e.key.origin_node.0,
                e.key.origin_seq,
                e.kind as u64,
            ]
        })
        .collect::<Vec<_>>();
    let mut slots = Vec::new();
    for id in image.flows[0].reverse_route.iter().skip(1) {
        let source = cut.nodes[cut.links[id.0 as usize].source.0 as usize];
        let q = &cut.switch_states[source.state_slot as usize].queues[0];
        assert_eq!(q.egress_link, Some(*id));
        assert!(q.pfc_state().is_some());
        assert_eq!(q.scheduler, queue.scheduler);
        slots.push([id.0, source.id.0, q.in_service.map_or(0, |id| id.0 + 1)]);
    }
    let after = run_scalar_with_observations(&cut, Some(759), ObservationMode::Full).unwrap();
    json!({
        "flow": descriptor(&cut.flows[d.flow.0 as usize]), "priorities": priorities,
        "links": cut.links.len(), "slots": slots, "pending": pending,
        "cnp": [d.id.0, d.flow.0, d.size_bytes, cnp.trigger_payload.0],
        "other": [other.id.0, other.flow.0, other.size_bytes, u64::from(other.ecn_marked)],
        "rows": rows(&cut, &after, 2),
    })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn sp_witness() {
    let capture = json!({"bypass": bypass(), "feedback": feedback()});
    check(
        "../tests/CheckSp.lean",
        "PASS 2 SP checkpoints with bypass and feedback",
        &capture,
    );
}
