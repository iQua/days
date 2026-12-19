//! Compare one received PFC frame at a time with the executable Lean role specification.

use std::collections::BTreeMap;
use std::io::Write;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    FlowGeneratorKind, GeneratorStatus, HostState, MechanismTransitionRecord, NodeKind,
    ObservationMode, PacketDescriptor, PacketKind, PfcControlAction, PfcControlTransitionRecord,
    RocePacerState, RoceSenderKind, RoceSenderView, RoceTransitionRecord, SchedulerKind,
    SimulationImage, packet_kind_name, run_scalar, run_scalar_with_observations,
    run_scalar_with_witnesses,
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
struct EventRow {
    at: String,
    action: String,
    time_ns: u64,
    event_phase: u16,
    event_origin_node: u64,
    event_origin_sequence: u64,
    kind: String,
    target: u64,
    payload: u64,
    hop: Option<u64>,
    disposition: Option<String>,
    ce: Option<u64>,
    enqueued: Option<String>,
}

fn waiting_packet(image: &SimulationImage, packet: &PacketDescriptor) -> Value {
    // Pass the witness tag and both declared priorities. Lean chooses the class.
    let flow = &image.flows[packet.flow.0 as usize];
    let kind = packet_kind_name(packet.kind);
    json!({
        "payload": packet.id.0, "kind": kind, "data": flow.priority, "feedback": flow.feedback_priority,
        "flow": packet.flow.0, "bytes": packet.size_bytes,
    })
}

fn parked_and_released(
    image: &SimulationImage,
    before: &HostState,
    after: &HostState,
) -> (Vec<Value>, Vec<Value>) {
    // Merge the per-class sets in generator (FlowId) order for Lean's flat inventory.
    let mut classes = BTreeMap::new();
    for (priority, positions) in before.pfc_state().unwrap().pause_parked.iter().enumerate() {
        for &pos in positions {
            assert!(classes.insert(pos, priority).is_none());
        }
    }
    let mut parked = Vec::new();
    let mut released = Vec::new();
    for (pos, priority) in classes {
        let generator = &before.generators[pos];
        let FlowGeneratorKind::Roce(qp) = &generator.kind else {
            panic!("parked non-RoCE generator")
        };
        let flow = &image.flows[generator.flow.0 as usize];
        parked.push(json!({
            "flow": generator.flow.0, "priority": priority, "token": qp.pacing_timer_payload.0,
            "anchor": qp.pacer.first_pacing_time_ns, "interval": qp.pacer.pacing_interval_ns,
            "position": pos, "data": flow.priority, "count": before.generators.len(),
            "stages": before.stages.len(), "blocked": generator.next_emission.status == GeneratorStatus::Blocked,
            "armed": qp.pacer_armed, "window": qp.window_parked, "variable": qp.variable_window,
            "next": qp.next_psn, "una": qp.snd_una, "sent": generator.bytes_emitted,
            "total": qp.pacer.total_bytes, "controllerArmed": qp.controller.armed,
            "increaseArmed": qp.controller.increase_armed,
            "decreasePending": qp.controller.decrease_pending,
        }));
        if !after.pfc_state().unwrap().pause_parked[priority].contains(&pos) {
            let current = &after.generators[pos];
            let FlowGeneratorKind::Roce(qp) = &current.kind else {
                panic!("released non-RoCE generator")
            };
            assert_eq!(generator.flow, current.flow);
            released.push(json!({
                "flow": current.flow.0, "tick": current.next_emission.departure_time_ns,
                "armed": qp.pacer_armed, "anchor": qp.pacer.first_pacing_time_ns,
            }));
        }
    }
    (parked, released)
}

fn sender_rows(
    records: &[MechanismTransitionRecord],
    control: &PfcControlTransitionRecord,
) -> Vec<Value> {
    let mut controls = Vec::new();
    let mut resumes = Vec::new();
    for row in records.iter().filter(|r| r.key() == control.key) {
        match row {
            MechanismTransitionRecord::PfcControl(c) => controls.push(c),
            MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(s)) => {
                assert_eq!(s.node, control.node);
                assert_eq!(s.kind, RoceSenderKind::Resume);
                assert_eq!(s.data_class, control.priority);
                assert!(!s.class_paused);
                assert_eq!(s.before.pacer, RocePacerState::Parked);
                assert_ne!(s.after.pacer, RocePacerState::Parked);
                assert_eq!(
                    s.after,
                    RoceSenderView {
                        pacer: s.after.pacer,
                        status: s.after.status,
                        next_tick_ns: s.after.next_tick_ns,
                        ..s.before
                    }
                );
                assert!(!s.window_blocked);
                assert!(s.emitted.is_none() && s.rate_bps.is_none());
                assert!(s.input_acknowledgment.is_none() && s.input_ce_echo.is_none());
                resumes.push(json!({
                    "flow": s.flow.0, "tick": s.after.next_tick_ns.unwrap(),
                    "armed": s.after.pacer == RocePacerState::Armed, "anchor": s.after.grid_anchor_ns,
                }));
            }
            _ => {}
        }
    }
    // The resumed run must reproduce the uninterrupted run's control row exactly once.
    assert_eq!(controls, [control]);
    resumes
}

fn capture(image: &SimulationImage, control: &PfcControlTransitionRecord) -> Value {
    let now = control.key.time_ns;
    let prefix = run_scalar(image, Some(now)).unwrap();
    let cut = SimulationImage {
        host_states: prefix.host_states,
        switch_states: prefix.switch_states,
        initial_events: prefix.pending_events,
        initial_packets: prefix.resident_packets,
        ..image.clone()
    };
    let (post, witness) = run_scalar_with_witnesses(&cut, Some(now + 1)).unwrap();
    let events: Vec<EventRow> = csv::Reader::from_reader(witness.events.as_bytes())
        .deserialize()
        .map(Result::unwrap)
        .collect();

    // The exclusive cut is this target's pre-state only for its first dispatch.
    let event = events
        .iter()
        .find(|e| e.action == "dispatch" && e.target == control.node.0)
        .unwrap();
    assert_eq!(event.kind, "remote_arrival");
    assert_eq!(event.time_ns, now);
    assert_eq!(event.event_phase, control.key.phase);
    assert_eq!(event.event_origin_node, control.key.origin_node.0);
    assert_eq!(event.event_origin_sequence, control.key.origin_seq);
    for e in events.iter().filter(|e| e.at == event.at) {
        assert!(e.action == "dispatch" || e.action == "child");
        assert!(e.hop.is_none() && e.disposition.is_none());
        assert!(e.ce.is_none() && e.enqueued.is_none());
    }
    let packets: BTreeMap<_, _> = cut.initial_packets.iter().map(|p| (p.id, p)).collect();
    let incoming = cut
        .initial_events
        .iter()
        .find(|e| e.key == control.key)
        .unwrap();
    assert_eq!(incoming.target, control.node);
    assert_eq!(incoming.payload.0, event.payload);
    let frame = incoming.payload;
    let PacketKind::Pfc(header) = packets[&frame].kind else {
        panic!("missing PFC frame")
    };
    assert_eq!(header.controlled_link, control.controlled_link);
    assert_eq!(header.priority, control.priority);
    assert_eq!(header.pause, control.action == PfcControlAction::Pause);
    assert_eq!(control.controller, control.key.origin_node);
    assert_eq!(control.queue_id, 0);
    assert!(post.resident_packets.iter().all(|p| p.id != frame));
    assert!(post.pending_events.iter().all(|e| e.payload != frame));

    let owner = cut.nodes[event.target as usize];
    assert_eq!(owner.id, control.node);
    let slot = owner.state_slot as usize;
    let (parked, released, final_cursor) = match owner.kind {
        NodeKind::Host => {
            let h = &post.host_states[slot];
            let (parked, released) = parked_and_released(&cut, &cut.host_states[slot], h);
            (parked, released, h.next_origin_seq)
        }
        NodeKind::Switch => (
            Vec::new(),
            Vec::new(),
            post.switch_states[slot].next_origin_seq,
        ),
    };
    let (link, cursor, queue, busy, ready, holders, after) = match owner.kind {
        NodeKind::Host => {
            let host = &cut.host_states[slot];
            let final_pfc = post.host_states[slot].pfc_state().unwrap();
            (
                host.egress_link,
                host.next_origin_seq,
                &host.queue,
                host.in_service,
                host.tx_ready_pending,
                &host.pfc_state().unwrap().paused_by_controller,
                &final_pfc.paused_by_controller,
            )
        }
        NodeKind::Switch => {
            let switch = &cut.switch_states[slot];
            let q = &switch.queues[0];
            let final_pfc = post.switch_states[slot].queues[0].pfc_state().unwrap();
            (
                q.egress_link.unwrap(),
                switch.next_origin_seq,
                &q.queue,
                q.in_service,
                q.tx_ready_pending,
                &q.pfc_state().unwrap().paused_by_controller,
                &final_pfc.paused_by_controller,
            )
        }
    };
    // The same cut may also execute a same-time wake. Account for all local emissions.
    let mut next = cursor;
    for e in events
        .iter()
        .filter(|e| e.action == "child" && e.event_origin_node == owner.id.0)
    {
        assert_eq!(e.event_origin_sequence, next);
        next += 1;
    }
    assert_eq!(next, final_cursor);
    let class = usize::from(header.priority);
    assert_eq!(link, header.controlled_link);
    assert!(holders[class].iter().eq(&control.before_controllers));
    assert!(after[class].iter().eq(&control.after_controllers));
    for (priority, held) in holders.iter().enumerate() {
        if priority != class {
            assert_eq!(held, &after[priority]);
        }
    }
    let holders = holders
        .each_ref()
        .map(|set| set.iter().map(|n| n.0).collect::<Vec<_>>());
    let after: Vec<_> = control.after_controllers.iter().map(|n| n.0).collect();
    let waiting: Vec<_> = queue
        .iter()
        .map(|id| waiting_packet(image, packets[id]))
        .collect();
    // Children have the dispatch ordinal, even if their own timestamp is later.
    let children: Vec<_> = events.iter().filter(|e| e.at == event.at && e.action == "child")
        .map(|e| json!({
            "time": e.time_ns, "phase": e.event_phase, "origin": e.event_origin_node,
            "seq": e.event_origin_sequence, "kind": e.kind, "target": e.target, "payload": e.payload,
        })).collect();
    let resumes = sender_rows(&post.diagnostics.unwrap().mechanism_transitions, control);
    assert_eq!(resumes, released);
    let fifo = owner.kind == NodeKind::Switch
        && matches!(
            cut.switch_states[slot].queues[0].scheduler,
            SchedulerKind::Fifo
        );
    json!({
        "slot": slot, "phase": event.event_phase, "fifo": fifo,
        "frameFlow": packets[&frame].flow.0, "frameBytes": packets[&frame].size_bytes,
        "host": owner.kind == NodeKind::Host, "node": owner.id.0, "link": link.0, "stop": cut.stop_time_ns,
        "now": now, "controller": event.event_origin_node, "seq": event.event_origin_sequence,
        "payload": event.payload, "priority": header.priority, "pause": header.pause,
        "cursor": cursor, "busy": busy.map(|id| id.0), "ready": ready, "holders": holders,
        "waiting": waiting, "parked": parked, "after": after, "children": children, "resumes": resumes,
    })
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn pfc_control_arrivals() {
    let mut cases = Vec::new();
    for (path, end) in [
        ("configs/leanguard/fifo_pfc.toml", 15_000),
        ("configs/host_pfc/host_pfc_incast_lossless.toml", 500_000),
        ("configs/host_pfc/host_pfc_multi_qp_tcp.toml", 500_000),
    ] {
        let image = compile_config(path).unwrap();
        let result =
            run_scalar_with_observations(&image, Some(end), ObservationMode::Full).unwrap();
        for record in result.diagnostics.unwrap().mechanism_transitions {
            if let MechanismTransitionRecord::PfcControl(c) = record {
                cases.push(capture(&image, &c));
            }
        }
    }
    let n = cases.len();
    assert_eq!(n, 20);
    for host in [false, true] {
        let mut role = cases.iter().filter(|c| c["host"] == host);
        assert!(role.clone().any(|c| c["pause"] == true));
        assert!(role.any(|c| c["pause"] == false && c["children"][0]["kind"] == "tx_ready"));
    }
    assert!(
        cases
            .iter()
            .any(|c| c["resumes"].as_array().unwrap().len() > 1)
    );

    let mut input = tempfile::NamedTempFile::new().unwrap();
    for case in cases {
        writeln!(input, "{case}").unwrap();
    }
    check_lean(
        "CheckControl.lean",
        input.path(),
        &format!("PASS {n} PFC control arrivals"),
    );
    check_lean(
        "CheckReception.lean",
        input.path(),
        "PASS PFC switch and host reception witnesses",
    );
}

fn check_lean(script: &str, input: impl AsRef<std::ffi::OsStr>, expected: &str) {
    let result = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", script])
        .arg(input)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success() && stdout.lines().any(|line| line == expected),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
}

// Replay a real FIFO checkpoint with a PAUSE on the wire. Unlike a
// producer cut, an external schedule may also exercise the busy interval.
#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn pfc_inflight() {
    use days_executor::{Backend, EventKind, validate};

    let image = compile_config("configs/leanguard/fifo_pfc.toml").unwrap();
    let (prefix, log) = run_scalar_with_witnesses(&image, Some(6_001)).unwrap();
    let cut = SimulationImage {
        host_states: prefix.host_states,
        switch_states: prefix.switch_states,
        initial_events: prefix.pending_events,
        initial_packets: prefix.resident_packets,
        ..image
    };
    validate(&cut, Backend::Scalar).unwrap();
    let pending = cut.initial_events[0];
    let packet = |id| cut.initial_packets.iter().find(|p| p.id == id).unwrap();
    let PacketKind::Pfc(header) = packet(pending.payload).kind else {
        panic!("expected the first PAUSE")
    };
    let controller = pending.key.origin_node;
    let state = &cut.switch_states[cut.nodes[controller.0 as usize].state_slot as usize];
    let ingress = state.queues[0]
        .pfc_state()
        .unwrap()
        .ingresses
        .iter()
        .find(|m| m.controlled_link == header.controlled_link)
        .unwrap();
    let p = usize::from(header.priority);
    assert!(header.pause && ingress.pause_asserted[p]);
    let link = cut.links[header.controlled_link.0 as usize];
    let lane = cut.channels[ingress.control_channel_index as usize];
    assert_eq!((lane.source, lane.target), (controller, link.source));
    let free = |port| {
        cut.initial_events
            .iter()
            .find(|e| e.target == port && e.kind == EventKind::TxComplete)
            .unwrap()
            .key
            .time_ns
    };
    let arrivals: Vec<_> = cut
        .initial_events
        .iter()
        .filter(|e| {
            e.target == controller
                && e.kind == EventKind::RemoteArrival
                && e.key.origin_node == link.source
        })
        .collect();
    let [arrival] = arrivals.as_slice() else {
        panic!("expected one frame in flight")
    };
    let data = packet(arrival.payload);
    assert_eq!(
        cut.flows[data.flow.0 as usize].packet_priority(data.kind),
        header.priority
    );
    // Pin the original service start independently of the arrival formula.
    let events: Vec<EventRow> = csv::Reader::from_reader(log.events.as_bytes())
        .deserialize()
        .map(Result::unwrap)
        .collect();
    let frame = events
        .iter()
        .find(|e| {
            e.action == "child"
                && e.target == controller.0
                && e.event_origin_node == link.source.0
                && e.event_origin_sequence == arrival.key.origin_seq
                && e.payload == data.id.0
                && e.time_ns == arrival.key.time_ns
        })
        .unwrap();
    let start = events
        .iter()
        .find(|e| e.action == "dispatch" && e.at == frame.at)
        .unwrap();
    assert_eq!(start.target, link.source.0);
    let time = pending.key.time_ns;
    let boundary = free(controller) + lane.min_delay_ns;
    let capture = json!({
        "link": [link.id.0, link.source.0, link.target.0, link.rate_bps, link.propagation_ns],
        "channel": ingress.control_channel_index, "delay": lane.min_delay_ns,
        "down": free(controller), "up": free(link.source), "priority": p,
        "xoff": ingress.xoff_threshold_bytes[p], "xon": ingress.xon_threshold_bytes[p],
        "capacity": ingress.buffer_capacity_bytes[p], "depth": ingress.occupancy_bytes[p],
        "maxFrame": ingress.max_frame_bytes[p], "asserted": ingress.pause_asserted[p],
        "wire": [[arrival.key.time_ns, data.size_bytes]], "start": start.time_ns,
        "pause": [time, pending.key.phase, controller.0, pending.key.origin_seq],
        "cursor": state.next_origin_seq,
    });
    for late in [false, true] {
        let mut schedule = cut.clone();
        schedule.initial_events[0].key.time_ns = boundary + u64::from(late);
        schedule
            .initial_events
            .sort_unstable_by_key(|event| event.key);
        assert_eq!(schedule.initial_events[0].key.time_ns, free(controller));
        let verdict = validate(&schedule, Backend::Scalar);
        if late {
            assert!(
                verdict
                    .unwrap_err()
                    .to_string()
                    .contains("PFC control can be overtaken")
            );
        } else {
            verdict.unwrap();
        }
    }
    check_lean(
        "CheckInFlight.lean",
        capture.to_string(),
        "PASS PFC checkpoint order",
    );
}
