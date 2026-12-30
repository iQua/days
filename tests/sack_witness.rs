//! Capture three actual events from the shipped SACK incast. Read the
//! receiver, the side table at both ends of the ACK, and both Reno senders.

use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    ArrivalDisposition, Backend, EventKind, FlowGeneratorKind, FlowId, ObservationMode,
    PacketDescriptor, PacketKind, PayloadId, RunResult, SimulationImage, SwitchLinkControl,
    TcpCongestionControl, run_scalar_with_observations, sack::RangeRing, validate,
};
use serde_json::{Value, json};

fn checkpoint(image: &SimulationImage, at: u64) -> RunResult {
    let run = run_scalar_with_observations(image, Some(at), ObservationMode::Full).unwrap();
    let mut resumed = image.clone();
    resumed.host_states.clone_from(&run.host_states);
    resumed.switch_states.clone_from(&run.switch_states);
    resumed.initial_events.clone_from(&run.pending_events);
    resumed.initial_packets.clone_from(&run.resident_packets);
    validate(&resumed, Backend::Scalar).unwrap();
    run
}

fn ranges(ring: &RangeRing) -> Vec<[u64; 2]> {
    assert_eq!(ring.capacity(), 4);
    (0..ring.len())
        .map(|i| {
            let r = ring.get(i);
            [r.start, r.end]
        })
        .collect()
}

fn receiver(run: &RunResult, flow: FlowId) -> Value {
    let table = run
        .host_states
        .iter()
        .filter_map(|h| h.tcp_receivers.sack())
        .find(|t| t.receivers.contains_key(&flow))
        .unwrap();
    let row = table.rows.iter().find(|r| r.flow == flow).unwrap();
    json!({
        "edge": row.next_expected_sequence, "base": row.ack_size_bytes,
        "held": ranges(table.receivers[&flow].held()),
    })
}

fn sender(run: &RunResult, flow: FlowId) -> Value {
    let (host, g) = run
        .host_states
        .iter()
        .find_map(|h| h.generators.iter().find(|g| g.flow == flow).map(|g| (h, g)))
        .unwrap();
    let FlowGeneratorKind::Tcp(t) = g.kind else {
        panic!("expected TCP")
    };
    let TcpCongestionControl::Reno(r) = t.control else {
        panic!("expected Reno")
    };
    let b = &host.tcp_receivers.sack().unwrap().senders[&flow];
    let tm = t.active_timer.unwrap();
    assert_eq!(t.mss_bytes, r.mss_bytes);
    assert_eq!(t.duplicate_acks, r.duplicate_acks);
    assert_eq!(t.recovery_high_sequence, r.recovery_high_sequence);
    assert_eq!(t.timer_generation, tm.generation);
    assert_eq!(t.rto_ns, tm.rto_ns);
    assert_eq!(t.highest_ack, tm.sequence);
    assert_eq!(t.bytes_in_flight, t.next_sequence - t.highest_ack);
    assert!(
        run.pending_events
            .iter()
            .any(|e| e.kind == EventKind::RetransmissionTimeout
                && e.payload == tm.attempt
                && e.key.time_ns == tm.deadline_ns)
    );
    json!({
        "total": t.total_bytes, "mss": t.mss_bytes, "base": t.ack_size_bytes,
        "nxt": t.next_sequence, "una": t.highest_ack, "duplicates": t.duplicate_acks,
        "recover": t.recovery_high_sequence, "last": t.last_attempt.0,
        "active": tm.attempt.0, "generation": tm.generation, "deadline": tm.deadline_ns,
        "srtt": t.srtt_ns, "variation": t.rtt_var_ns, "rto": t.rto_ns,
        "window": r.cwnd_bytes, "threshold": r.ssthresh_bytes, "phase": r.phase as u8,
        "credit": r.ca_credit, "reported": ranges(&b.ranges),
        "again": b.again, "high": b.high_rxt, "rescue": b.rescue, "limited": b.limited,
        "byTimer": b.by_timer, "marked": b.marked,
    })
}

fn data(p: &PacketDescriptor, flow: FlowId) -> Value {
    assert_eq!(p.flow, flow);
    let PacketKind::TcpData(h) = p.kind else {
        panic!("expected data")
    };
    json!({
        "id": p.id.0, "sequence": h.sequence, "size": p.size_bytes, "sent": h.sent_time_ns,
        "again": h.retransmission, "ce": p.ecn_marked,
    })
}

fn reply(run: &RunResult, flow: FlowId, id: PayloadId) -> Value {
    let p = run.resident_packets.iter().find(|p| p.id == id).unwrap();
    assert_eq!(p.flow, flow);
    let PacketKind::TcpSackAck(h) = p.kind else {
        panic!("expected SACK")
    };
    let mut rows = run
        .host_states
        .iter()
        .filter_map(|s| s.tcp_receivers.sack()?.live.get(&id))
        .chain(
            run.switch_states
                .iter()
                .flat_map(|s| &s.queues)
                .filter_map(|q| match &q.pfc {
                    Some(SwitchLinkControl::Sack(t)) => t.live.get(&id),
                    _ => None,
                }),
        );
    let row = rows.next().unwrap();
    assert!(rows.next().is_none());
    json!({
        "id": p.id.0, "size": p.size_bytes, "edge": h.acknowledgment,
        "echo": h.echoed_sent_time_ns, "ece": p.ecn_marked, "count": h.block_count,
        "acknowledged": row.acknowledged_bytes,
        "blocks": row.ranges.map(|r| [r.start, r.end]),
    })
}

fn repair(run: &RunResult, flow: FlowId, now: u64) -> Value {
    let mut packets = run.observed_packets.iter().filter(|p| {
        p.flow == flow && matches!(p.kind, PacketKind::TcpData(h) if h.sent_time_ns == now)
    });
    let packet = packets.next().unwrap();
    assert!(packets.next().is_none());
    data(packet, flow)
}

fn capture() -> Value {
    let image = compile_config("configs/tcp_sack.toml").unwrap();
    let flow = FlowId(1);
    let (arrival, feedback) = (130_320, 150_528);
    let r0 = checkpoint(&image, arrival - 1);
    let r1 = checkpoint(&image, arrival + 1);
    let s0 = checkpoint(&image, feedback - 1);
    let s1 = checkpoint(&image, feedback + 1);
    let event = |run: &RunResult, time, disposition| {
        run.arrivals
            .iter()
            .find(|a| {
                a.time_ns == time
                    && a.disposition == disposition
                    && run
                        .observed_packets
                        .iter()
                        .any(|p| p.id == a.payload && p.flow == flow)
            })
            .unwrap()
            .payload
    };
    let data_id = event(&r1, arrival, ArrivalDisposition::Delivered);
    let payload = r1
        .observed_packets
        .iter()
        .find(|p| p.id == data_id)
        .unwrap();
    let ack_id = event(&s1, feedback, ArrivalDisposition::Feedback);
    let ack = reply(&r1, flow, ack_id);
    assert_eq!(ack, reply(&s0, flow, ack_id));
    assert!(s1.host_states.iter().all(|h| {
        h.tcp_receivers
            .sack()
            .is_none_or(|t| !t.live.contains_key(&ack_id))
    }));

    let timed = FlowId(2);
    let expiry = 1_000_234_880;
    let t0 = checkpoint(&image, expiry - 1);
    let t1 = checkpoint(&image, expiry + 1);
    json!({
        "flow": flow.0, "arrival": arrival, "data": data(payload, flow),
        "receiverBefore": receiver(&r0, flow), "receiverAfter": receiver(&r1, flow),
        "reply": ack, "feedback": feedback,
        "before": sender(&s0, flow), "after": sender(&s1, flow), "repair": repair(&s1, flow, feedback),
        "timedFlow": timed.0, "expiry": expiry,
        "live": sender(&t0, timed), "expired": sender(&t1, timed), "retry": repair(&t1, timed, expiry),
    })
}

#[test]
fn sack_capture() {
    let row = capture();
    assert_eq!(row["live"]["deadline"], row["expiry"]);
    assert_eq!(row["expired"]["active"], row["retry"]["id"]);
    assert_eq!(row["reply"]["echo"], row["data"]["sent"]);
    assert_eq!(row["after"]["active"], row["repair"]["id"]);
    println!("capture={row}");
}

fn check(row: &Value) -> std::process::Output {
    let input = tempfile::NamedTempFile::new_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
    serde_json::to_writer(input.as_file(), row).unwrap();
    Command::new("lake")
        .env("CI", "true")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckSack.lean"])
        .arg(input.path())
        .output()
        .unwrap()
}

#[test]
#[ignore = "run with the Lean proof package"]
fn sack_witness() {
    let capture = capture();
    println!("capture={capture}");
    let result = check(&capture);
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success()
            && stdout
                .lines()
                .any(|s| s == "PASS SACK witness: receiver, recovery and live timeout"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
    let fields = [
        "/receiverAfter/held/0/1",
        "/reply/blocks/0/0",
        "/reply/size",
        "/before/limited",
        "/after/threshold",
        "/repair/sequence",
        "/live/deadline",
        "/expired/high",
        "/retry/id",
    ];
    for field in fields {
        let mut bad = capture.clone();
        let value = bad.pointer_mut(field).unwrap();
        *value = json!(value.as_u64().unwrap() + 1);
        let result = check(&bad);
        assert!(
            !result.status.success()
                && String::from_utf8_lossy(&result.stderr).contains("SACK capture mismatch"),
            "expected a SACK capture mismatch at {field}: {result:?}"
        );
    }
    println!("PASS SACK negative corruption checks: 9 of 9 rejected");
}
