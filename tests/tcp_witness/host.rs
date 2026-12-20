//! Real orders and words at two TCP host boundaries. Keep the cuts before
//! and after the first ACK separate from the source launch.

use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, Event, EventKind, FlowGeneratorKind, FlowGeneratorState, HostState, ObservationMode,
    PacketDescriptor, PacketKind, RunResult, TcpCongestionControl, TcpTransitionInput,
    run_scalar_with_observations,
};
use serde_json::{Value, json};

fn event(e: &Event) -> [u64; 6] {
    [
        e.key.time_ns,
        u64::from(e.key.phase),
        e.key.origin_node.0,
        e.key.origin_seq,
        e.target.0,
        e.payload.0,
    ]
}

fn packet(p: &PacketDescriptor) -> [u64; 7] {
    let PacketKind::TcpData(h) = p.kind else {
        panic!("expected TCP data")
    };
    [
        p.id.0,
        p.flow.0,
        p.size_bytes,
        u64::from(p.ecn_marked),
        h.sequence,
        h.sent_time_ns,
        u64::from(h.retransmission),
    ]
}

fn sender(g: FlowGeneratorState) -> Vec<u64> {
    let FlowGeneratorKind::Tcp(s) = g.kind else {
        panic!("expected TCP sender")
    };
    let e = g.next_emission;
    let f = g.feedback;
    let mut words = vec![
        g.flow.0,
        g.packets_emitted,
        g.bytes_emitted,
        e.status as u64,
        e.departure_time_ns,
        e.payload.0,
        g.rng_state,
        f.arrivals,
        f.outstanding_bytes,
        f.unacknowledged_bytes,
        s.total_bytes,
        s.mss_bytes,
        s.ack_size_bytes,
        s.next_sequence,
        s.highest_ack,
        s.bytes_in_flight,
        s.duplicate_acks,
        s.recovery_high_sequence,
        s.last_attempt.0,
        s.timer_generation,
        s.srtt_ns,
        s.rtt_var_ns,
        s.rto_ns,
        u64::from(matches!(s.control, TcpCongestionControl::Cubic(_))),
    ];
    words.extend(super::state(s.control));
    if let Some(t) = s.active_timer {
        words.extend([
            t.attempt.0,
            t.sequence,
            t.deadline_ns,
            t.generation,
            t.rto_ns,
        ]);
    }
    words
}

fn counters(h: &HostState) -> [u64; 3] {
    [h.next_payload_seq, h.sourced_packets, h.next_origin_seq]
}

fn output(run: &RunResult, slot: usize) -> Value {
    let h = &run.host_states[slot];
    let g = h.generators[0];
    let ordered = h
        .in_service
        .iter()
        .chain(&h.queue)
        .map(|id| run.resident_packets.iter().find(|p| p.id == *id).unwrap())
        .filter(|p| p.flow == g.flow)
        .map(packet)
        .collect::<Vec<_>>();
    let FlowGeneratorKind::Tcp(s) = g.kind else {
        panic!("expected TCP sender")
    };
    let timer = s.active_timer.unwrap();
    let alarms = run
        .pending_events
        .iter()
        .filter(|e| e.kind == EventKind::RetransmissionTimeout && e.payload == timer.attempt)
        .map(event)
        .collect::<Vec<_>>();
    assert_eq!(alarms.len(), 1);
    json!({ "generator": sender(g), "data": ordered, "timer": alarms[0],
        "cursor": h.next_payload_seq, "sourced": h.sourced_packets })
}

fn capture(path: &str) -> Value {
    let image = compile_config(path).unwrap();
    days_executor::validate(&image, Backend::Scalar).unwrap();
    let run =
        |horizon| run_scalar_with_observations(&image, horizon, ObservationMode::Full).unwrap();
    let mut records = run(None).diagnostics.unwrap().tcp_transitions;
    records.sort_by_key(|r| r.key);
    let first = &records[0];
    assert!(matches!(first.input, TcpTransitionInput::NewAck { .. }));
    let node = image.nodes.iter().find(|n| n.id == first.node).unwrap();
    let slot = node.state_slot as usize;
    let host = &image.host_states[slot];
    let [g] = host.generators.as_slice() else {
        panic!("expected one TCP source")
    };
    assert_eq!(g.flow, first.flow);
    let reserved = g.next_emission.payload;
    let start = image
        .initial_events
        .iter()
        .find(|e| e.kind == EventKind::PacketArrival && e.payload == reserved)
        .unwrap();
    // The bound witness projects this ordered table with no imported ACKs.
    assert_eq!(image.initial_events.first(), Some(start));
    assert!(image.initial_events.is_sorted_by_key(|e| e.key));
    assert!(
        image
            .initial_events
            .iter()
            .all(|e| e.kind == EventKind::PacketArrival)
    );
    let initial = image
        .initial_packets
        .iter()
        .find(|p| p.id == reserved)
        .unwrap();
    let launched = run(Some(start.key.time_ns + 1));
    let before = run(Some(first.key.time_ns));
    let after = run(Some(first.key.time_ns + 1));
    assert_eq!(
        launched.host_states[slot].generators,
        before.host_states[slot].generators
    );
    for h in [host, &before.host_states[slot]] {
        assert!(h.in_service.is_none() && h.queue.is_empty() && !h.tx_ready_pending);
    }
    let arrival = before
        .pending_events
        .iter()
        .find(|e| e.key == first.key)
        .unwrap();
    assert_eq!(arrival.kind, EventKind::RemoteArrival);
    let ack = before
        .resident_packets
        .iter()
        .find(|p| p.id == arrival.payload)
        .unwrap();
    assert_eq!(ack.flow, first.flow);
    let PacketKind::TcpAck(header) = ack.kind else {
        panic!("expected TCP ACK")
    };
    let old = launched.host_states[slot].generators[0];
    let FlowGeneratorKind::Tcp(s) = old.kind else {
        unreachable!()
    };
    let retired = s.active_timer.unwrap();
    assert!(
        !after
            .pending_events
            .iter()
            .any(|e| e.kind == EventKind::RetransmissionTimeout
                && e.payload == retired.attempt
                && e.key.time_ns == retired.deadline_ns)
    );
    json!({
        "nodes": image.nodes.len(), "stop": image.stop_time_ns,
        "generator": sender(*g), "counters": counters(host),
        "start": event(start), "reserved": packet(initial), "launch": output(&launched, slot),
        "preAck": counters(&before.host_states[slot]), "arrival": event(arrival),
        "header": [header.acknowledgment, header.acknowledged_bytes, header.echoed_sent_time_ns],
        "record": super::row(first), "progress": output(&after, slot),
    })
}

pub(super) fn check(reno: &str, cubic: &str) {
    let cases = [capture(reno), capture(cubic)];
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &cases).unwrap();
    if std::env::var_os("TCP_HOST_PRINT").is_some() {
        println!(
            "TCP_HOST={}",
            std::fs::read_to_string(input.path()).unwrap()
        );
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckHost.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(
        stdout.contains("PASS 2 TCP host launches and ACKs"),
        "{stdout}"
    );
    print!("{stdout}");
}
