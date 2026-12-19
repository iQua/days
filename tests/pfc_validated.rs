//! Pin a real PFC checkpoint and the constant sources which produced it.

use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, FlowGeneratorKind, GeneratorTermination, NodeKind, PacketKind, SimulationImage,
    run_scalar_with_witnesses, validate,
};
use serde_json::{Value, json};

fn generators(image: &SimulationImage) -> Vec<Value> {
    image
        .host_states
        .iter()
        .flat_map(|host| &host.generators)
        .map(|g| {
            let FlowGeneratorKind::Constant(c) = g.kind else {
                panic!("expected a constant source")
            };
            let GeneratorTermination::Bytes(limit) = c.termination else {
                panic!("expected a finite byte count")
            };
            json!([
                g.flow.0,
                g.packets_emitted,
                g.bytes_emitted,
                g.next_emission.status as u8,
                g.next_emission.departure_time_ns,
                g.next_emission.payload.0,
                g.rng_state,
                g.feedback.arrivals,
                g.feedback.outstanding_bytes,
                g.feedback.unacknowledged_bytes,
                c.first_departure_ns,
                c.interval_ns,
                c.packet_size_bytes,
                limit
            ])
        })
        .collect()
}

fn packets(image: &SimulationImage) -> Vec<Value> {
    image
        .initial_packets
        .iter()
        .map(|d| {
            assert!(!d.ecn_marked);
            match d.kind {
                PacketKind::Data => json!([d.id.0, d.flow.0, d.size_bytes]),
                PacketKind::Pfc(h) => json!([
                    d.id.0,
                    d.flow.0,
                    d.size_bytes,
                    h.controlled_link.0,
                    h.priority,
                    u8::from(h.pause)
                ]),
                kind => panic!("unexpected packet {kind:?}"),
            }
        })
        .collect()
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn pfc_validated() {
    let image = compile_config("configs/leanguard/fifo_pfc.toml").unwrap();
    let sources = generators(&image);
    let initial = packets(&image);
    let (prefix, _) = run_scalar_with_witnesses(&image, Some(6_001)).unwrap();
    let cut = SimulationImage {
        host_states: prefix.host_states,
        switch_states: prefix.switch_states,
        initial_events: prefix.pending_events,
        initial_packets: prefix.resident_packets,
        ..image
    };
    validate(&cut, Backend::Scalar).unwrap();
    let pending = cut.initial_events[0];
    let owner = cut.nodes[pending.key.origin_node.0 as usize];
    assert_eq!(owner.kind, NodeKind::Switch);
    let state = &cut.switch_states[owner.state_slot as usize];
    let peer = cut.nodes[pending.target.0 as usize];
    assert_eq!(peer.kind, NodeKind::Switch);
    let upstream = &cut.switch_states[peer.state_slot as usize].queues[0];
    let held = &upstream.pfc_state().unwrap().paused_by_controller;
    let mut ingresses = Vec::new();
    for node in &cut.nodes {
        if node.kind == NodeKind::Switch {
            for queue in &cut.switch_states[node.state_slot as usize].queues {
                let Some(pfc) = queue.pfc_state() else {
                    continue;
                };
                for m in &pfc.ingresses {
                    ingresses.push(json!({
                        "owner": node.id.0, "link": m.controlled_link.0, "channel": m.control_channel_index,
                        "capacity": m.buffer_capacity_bytes, "frame": m.max_frame_bytes,
                        "xoff": m.xoff_threshold_bytes, "xon": m.xon_threshold_bytes,
                        "depth": m.occupancy_bytes, "asserted": m.pause_asserted,
                    }));
                }
            }
        }
    }
    let channels: Vec<_> = cut
        .channels
        .iter()
        .map(|c| {
            json!([
                c.source.0,
                c.target.0,
                c.link.0,
                c.event_kind as u8,
                c.min_delay_ns
            ])
        })
        .collect();
    let flows: Vec<_> = cut
        .flows
        .iter()
        .map(|f| {
            json!({
                "meta": [f.id.0, f.source.0, f.target.0, f.priority, f.feedback_priority],
                "data": f.route.iter().map(|id| id.0).collect::<Vec<_>>(),
                "replies": f.reverse_route.iter().map(|id| id.0).collect::<Vec<_>>(),
            })
        })
        .collect();
    let events: Vec<_> = cut
        .initial_events
        .iter()
        .map(|e| {
            json!([
                e.key.time_ns,
                e.key.phase,
                e.key.origin_node.0,
                e.key.origin_seq,
                e.target.0,
                e.kind as u8,
                e.payload.0,
            ])
        })
        .collect();
    let queues: Vec<_> = cut
        .switch_states
        .iter()
        .flat_map(|s| &s.queues)
        .map(|q| {
            json!([
                q.egress_link.unwrap().0,
                q.queue.iter().map(|id| id.0).collect::<Vec<_>>()
            ])
        })
        .collect();
    let links: Vec<_> = cut
        .links
        .iter()
        .map(|link| {
            [
                link.id.0,
                link.source.0,
                link.target.0,
                link.rate_bps,
                link.propagation_ns,
            ]
        })
        .collect();
    let capture = json!({
        "controller": [cut.nodes.len(), owner.id.0, owner.state_slot, state.next_origin_seq],
        "held": held.iter().map(|set| set.iter().map(|id| id.0).collect::<Vec<_>>()).collect::<Vec<_>>(),
        "ingresses": ingresses, "flows": flows, "channels": channels,
        "links": links,
        "initial": initial, "sources": sources, "staged": generators(&cut), "packets": packets(&cut),
        "events": events, "queues": queues,
    });
    let result = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckValidated.lean"])
        .arg(capture.to_string())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success()
            && stdout
                .lines()
                .any(|line| line == "PASS PFC checkpoint admission"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
}
