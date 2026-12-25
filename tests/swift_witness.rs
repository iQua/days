//! Live Scalar witness for Swift delay-based congestion control (R28).
//!
//! Exercises and validates real Scalar runs across:
//! 1. Exact target tie (`smoothed_delay_ns == target` increases) vs 1 ns over (`target + 1` decreases);
//! 2. Two high-delay ACKs arriving within one RTT (fabric RTT guard blocks the second cut);
//! 3. Receiver pool exhaustion emitting `SwiftResourceNack`, sender NIC cut, and `on_drain` release;
//! 4. Fractional window (`effective_cwnd < 1.0`, `inter_packet_gap_ns > rtt`) and a frame at its turn;
//! 5. 130-entry config-time `build_scale_table` match;
//! 6. Negative corruption check: flipping one captured field must fail `CheckSwift.lean`.

use std::path::Path;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, FlowGeneratorKind, FlowGeneratorState, GeneratorStatus, MechanismTransitionRecord,
    ObservationMode, PacketKind, RunResult, SimulationImage, SwiftAckHeader, SwiftDataHeader,
    SwiftGenerator, SwiftReceiverState, SwiftTransitionKind, SwiftTransitionRecord,
    run_scalar_with_observations, swift, time::serialization_time_ns, validate,
};
use serde_json::{Value, json};

fn compile_str(name: &str, text: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("swift_witness_{name}_{}.toml", std::process::id()));
    std::fs::write(&path, text).expect("write temp Swift witness config");
    let img = compile_config(&path).expect("compile Swift witness config");
    let _ = std::fs::remove_file(&path);
    validate(&img, Backend::Scalar).expect("initial image must validate");
    img
}

fn cut(image: &SimulationImage, exclusive_horizon_ns: u64) -> RunResult {
    let run =
        run_scalar_with_observations(image, Some(exclusive_horizon_ns), ObservationMode::Summary)
            .expect("prefix cut succeeds");
    let resumed = SimulationImage {
        host_states: run.host_states.clone(),
        switch_states: run.switch_states.clone(),
        initial_packets: run.resident_packets.clone(),
        initial_events: run.pending_events.clone(),
        ..image.clone()
    };
    validate(&resumed, Backend::Scalar).expect("cut image must validate");
    run
}

fn swift_records(run: &RunResult) -> Vec<SwiftTransitionRecord> {
    run.diagnostics
        .as_ref()
        .expect("Full mode retains diagnostics")
        .mechanism_transitions
        .iter()
        .filter_map(|r| match r {
            MechanismTransitionRecord::Swift(rec) => Some(**rec),
            _ => None,
        })
        .collect()
}

fn status_code(status: GeneratorStatus) -> u64 {
    match status {
        GeneratorStatus::Scheduled => 0,
        GeneratorStatus::Blocked => 1,
        GeneratorStatus::Finished => 2,
        GeneratorStatus::Stopped => 3,
    }
}

fn sender_json(gen: &FlowGeneratorState) -> Value {
    let FlowGeneratorKind::Swift(s) = gen.kind else {
        panic!("expected Swift generator");
    };
    let s: &SwiftGenerator = &s;
    json!({
        "bytes_emitted": gen.bytes_emitted,
        "packets_emitted": gen.packets_emitted,
        "next_departure_ns": gen.next_emission.departure_time_ns,
        "next_status": status_code(gen.next_emission.status),
        "mtu_bytes": s.mtu_bytes,
        "total_bytes": s.total_bytes,
        "next_psn": s.next_psn,
        "snd_una": s.snd_una,
        "rto_ns": s.rto_ns,
        "min_rto_ns": s.min_rto_ns,
        "rto_deadline_ns": s.rto_deadline_ns,
        "base_target_ns": s.base_target_ns,
        "hop_ns": s.hop_ns,
        "flow_scale_ns": s.flow_scale_ns,
        "smoothed_rtt_ns": s.smoothed_rtt_ns,
        "smoothed_delay_ns": s.smoothed_delay_ns,
        "fcwnd_q16": s.fcwnd_q16,
        "ncwnd_q16": s.ncwnd_q16,
        "fabric_marker_ns": s.fabric_marker_ns,
        "nic_marker_ns": s.nic_marker_ns,
        "inter_packet_gap_ns": s.inter_packet_gap_ns,
        "last_send_ns": s.last_send_ns,
        "min_cwnd_q16": s.min_cwnd_q16,
        "max_cwnd_packets": s.max_cwnd_packets,
        "ai_q16": s.ai_q16,
        "beta_q16": s.beta_q16,
        "max_cut_q16": s.max_cut_q16,
        "ema_q16": s.ema_q16,
        "retransmit_count": s.retransmit_count,
        "forward_hops": s.forward_hops,
        "rx_target": s.rx_target,
        "ncwnd_direction": s.ncwnd_direction,
        "has_sample": s.has_sample,
        "has_sent": s.has_sent,
        "in_retransmit": s.in_retransmit,
        "pacer_armed": s.pacer_armed,
    })
}

fn receiver_json(r: &SwiftReceiverState) -> Value {
    let entries: Vec<Value> = (0..r.ring_len as usize)
        .map(|i| {
            let slot = (r.ring_head as usize + i) % r.ring.len();
            let e = r.ring[slot];
            json!({ "finish_ns": e.finish_ns, "bytes": e.bytes })
        })
        .collect();
    let last_nack = r.last_nack.map(|m| json!([m.expected_psn, m.time_ns]));
    json!({
        "total_bytes": r.total_bytes,
        "mtu_bytes": r.mtu_bytes,
        "expected_psn": r.expected_psn,
        "ack_every_packets": r.ack_every_packets,
        "packets_since_ack": r.packets_since_ack,
        "ack_size_bytes": r.ack_size_bytes,
        "nack_interval_ns": r.nack_interval_ns,
        "last_nack": last_nack,
        "duplicate_ack": r.duplicate_ack,
        "rx_packets": r.rx_packets,
        "rx_bytes": r.rx_bytes,
        "rx_service_bps": r.rx_service_bps,
        "ema_q16": r.ema_q16,
        "used_packets": r.used_packets,
        "used_bytes": r.used_bytes,
        "ema_packets_q16": r.ema_packets_q16,
        "ema_bytes_q16": u64::try_from(r.ema_bytes_q16).expect("witness ema_bytes_q16 fits u64"),
        "last_finish_ns": r.last_finish_ns,
        "drain_armed": r.drain_armed,
        "ring": entries,
    })
}

fn ack_header_json(h: SwiftAckHeader) -> Value {
    json!({
        "acknowledgment": h.acknowledgment,
        "t1_ns": h.t1_ns,
        "meta_word": h.meta,
    })
}

fn data_header_json(h: SwiftDataHeader) -> Value {
    json!({
        "psn": h.psn,
        "t1_ns": h.t1_ns,
        "retransmission": h.retransmission,
        "departed": h.departed,
    })
}

/// The end of a frame that the sender starts at `start_ns`. The card looks at its turn as of then.
fn frame_end_ns(image: &SimulationImage, start_ns: u64, bytes: u64) -> u64 {
    let source = image.flows[0].source;
    let link = image
        .links
        .iter()
        .find(|link| link.source == source)
        .expect("the source host has a link");
    start_ns + serialization_time_ns(bytes, link.rate_bps).unwrap()
}

fn capture_ack_step(
    image: &SimulationImage,
    recs: &[SwiftTransitionRecord],
    rec: &SwiftTransitionRecord,
    feedback_kind: u64,
) -> Value {
    let t = rec.key.time_ns;
    let same_time_sender: Vec<_> = recs
        .iter()
        .filter(|r| r.key.time_ns == t && r.node == rec.node)
        .collect();
    assert!(!same_time_sender.is_empty());
    assert_eq!(same_time_sender[0].key, rec.key);
    for extra in &same_time_sender[1..] {
        assert_eq!(
            extra.kind,
            SwiftTransitionKind::Frame,
            "unexpected extra sender event at t={t}: {same_time_sender:?}"
        );
        assert!(extra.key.phase > rec.key.phase);
    }
    let frame_count = (same_time_sender.len() - 1) as u64;
    let before = cut(image, t);
    let after = cut(image, t + 1);
    let pid = rec.payload.expect("feedback record carries payload");
    let pkt = before
        .resident_packets
        .iter()
        .find(|p| p.id == pid)
        .expect("feedback packet must be resident at pre-cut");
    let hdr = match pkt.kind {
        PacketKind::SwiftAck(h) => {
            assert_eq!(feedback_kind, 0);
            h
        }
        PacketKind::SwiftNack(h) => {
            assert_eq!(feedback_kind, 1);
            h
        }
        PacketKind::SwiftResourceNack(h) => {
            assert_eq!(feedback_kind, 2);
            h
        }
        other => panic!("unexpected feedback packet kind: {other:?}"),
    };
    let src_slot = image.nodes[image.flows[0].source.0 as usize].state_slot as usize;
    let sender = &before.host_states[src_slot].generators[0];
    let FlowGeneratorKind::Swift(queue_pair) = &sender.kind else {
        panic!("expected Swift generator");
    };
    json!({
        "now_ns": t,
        "end_ns": frame_end_ns(image, t, queue_pair.mtu_bytes),
        "stop_ns": image.stop_time_ns,
        "kind": feedback_kind,
        "frame_count": frame_count,
        "rec_fcwnd_after_q16": rec.fcwnd_after_q16,
        "rec_ncwnd_after_q16": rec.ncwnd_after_q16,
        "rec_smoothed_rtt_ns": rec.smoothed_rtt_ns,
        "rec_smoothed_delay_ns": rec.smoothed_delay_ns,
        "rec_inter_packet_gap_ns": rec.inter_packet_gap_ns,
        "header": ack_header_json(hdr),
        "before": sender_json(sender),
        "after": sender_json(&after.host_states[src_slot].generators[0]),
    })
}

fn capture_frame_step(
    image: &SimulationImage,
    recs: &[SwiftTransitionRecord],
    rec: &SwiftTransitionRecord,
) -> Value {
    let t = rec.key.time_ns;
    let same_time_sender: Vec<_> = recs
        .iter()
        .filter(|r| r.key.time_ns == t && r.node == rec.node)
        .collect();
    // Its turn comes with a tick, and then the card, which is free, takes it.
    let kinds: Vec<_> = same_time_sender.iter().map(|r| r.kind).collect();
    assert_eq!(
        kinds,
        [SwiftTransitionKind::Tick, SwiftTransitionKind::Frame]
    );
    let before = cut(image, t);
    let after = cut(image, t + 1);
    let pid = rec.payload.expect("a frame carries its payload");
    let pkt = after
        .resident_packets
        .iter()
        .find(|p| p.id == pid)
        .expect("emitted DATA packet must be resident at post-cut");
    let PacketKind::SwiftData(hdr) = pkt.kind else {
        panic!("expected SwiftData packet");
    };
    let src_slot = image.nodes[image.flows[0].source.0 as usize].state_slot as usize;
    json!({
        "now_ns": t,
        "end_ns": frame_end_ns(image, t, pkt.size_bytes),
        "stop_ns": image.stop_time_ns,
        "before": sender_json(&before.host_states[src_slot].generators[0]),
        "after": sender_json(&after.host_states[src_slot].generators[0]),
        "emitted_psn": hdr.psn,
        "emitted_size": pkt.size_bytes,
        "emitted_retx": hdr.retransmission,
    })
}

fn capture_rx_data_step(
    image: &SimulationImage,
    recs: &[SwiftTransitionRecord],
    rec: &SwiftTransitionRecord,
) -> Value {
    let t = rec.key.time_ns;
    let same_time_rx: Vec<_> = recs
        .iter()
        .filter(|r| r.key.time_ns == t && r.node == rec.node)
        .collect();
    assert_eq!(
        same_time_rx.len(),
        1,
        "witness receiver step at t={t} must be isolated on receiver: {same_time_rx:?}"
    );
    let before = cut(image, t);
    let after = cut(image, t + 1);
    let arriving_evt = before
        .pending_events
        .iter()
        .find(|e| e.key == rec.key)
        .expect("arriving DATA event must be pending at pre-cut");
    let pkt = before
        .resident_packets
        .iter()
        .find(|p| p.id == arriving_evt.payload)
        .expect("arriving DATA packet must be resident at pre-cut");
    let PacketKind::SwiftData(hdr) = pkt.kind else {
        panic!("expected SwiftData packet");
    };
    let dst_slot = image.nodes[image.flows[0].target.0 as usize].state_slot as usize;
    let rx_before = &before.host_states[dst_slot]
        .swift_receivers
        .as_ref()
        .unwrap()
        .receivers[0];
    let rx_after = &after.host_states[dst_slot]
        .swift_receivers
        .as_ref()
        .unwrap()
        .receivers[0];
    let reply_pid = rec
        .payload
        .expect("pool exhaustion record carries ResourceNack payload");
    let new_rnack = after
        .resident_packets
        .iter()
        .find(|p| p.id == reply_pid)
        .expect("pool exhaustion must emit SwiftResourceNack");
    let PacketKind::SwiftResourceNack(fb_hdr) = new_rnack.kind else {
        panic!("expected SwiftResourceNack, got {:?}", new_rnack.kind);
    };
    json!({
        "now_ns": t,
        "stop_ns": image.stop_time_ns,
        "size_bytes": pkt.size_bytes,
        "header": data_header_json(hdr),
        "before": receiver_json(rx_before),
        "after": receiver_json(rx_after),
        "feedback_header": ack_header_json(fb_hdr),
    })
}

fn capture_drain_step(
    image: &SimulationImage,
    recs: &[SwiftTransitionRecord],
    rec: &SwiftTransitionRecord,
) -> Value {
    let t = rec.key.time_ns;
    let same_time_rx: Vec<_> = recs
        .iter()
        .filter(|r| r.key.time_ns == t && r.node == rec.node)
        .collect();
    assert_eq!(
        same_time_rx.len(),
        1,
        "witness drain step at t={t} must be isolated on receiver: {same_time_rx:?}"
    );
    let before = cut(image, t);
    let after = cut(image, t + 1);
    let dst_slot = image.nodes[image.flows[0].target.0 as usize].state_slot as usize;
    let rx_before = &before.host_states[dst_slot]
        .swift_receivers
        .as_ref()
        .unwrap()
        .receivers[0];
    let rx_after = &after.host_states[dst_slot]
        .swift_receivers
        .as_ref()
        .unwrap()
        .receivers[0];
    json!({
        "now_ns": t,
        "stop_ns": image.stop_time_ns,
        "before": receiver_json(rx_before),
        "after": receiver_json(rx_after),
    })
}

fn run_check_script(capture: &Value) -> std::process::Output {
    let input = tempfile::NamedTempFile::new().expect("create temp witness JSON");
    serde_json::to_writer(input.as_file(), capture).expect("write witness JSON");
    Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckSwift.lean"])
        .arg(input.path())
        .output()
        .expect("invoke CheckSwift.lean")
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn swift_witness() {
    // 1 & 2. Exact target tie (base_target_ns = 3008 -> target == 3408) vs 1 ns over (3007).
    let make_tie_cfg = |base_target_ns: u64| {
        format!(
            r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = {base_target_ns}
hop_ns = 100
flow_scale_ns = 0
min_cwnd_packets = 0.1
max_cwnd_packets = 16
initial_cwnd_packets = 2
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 64
rx_bytes = 64000
rx_service_gbps = 100
rx_target = 31
"#
        )
    };
    let tie_img = compile_str("tie", &make_tie_cfg(3008));
    let tie_run = run_scalar_with_observations(&tie_img, None, ObservationMode::Full).unwrap();
    let tie_recs = swift_records(&tie_run);
    let tie_ack_rec = tie_recs
        .iter()
        .find(|r| r.kind == SwiftTransitionKind::Ack)
        .expect("tie ACK");
    let tie_ack = capture_ack_step(&tie_img, &tie_recs, tie_ack_rec, 0);

    let over_img = compile_str("over", &make_tie_cfg(3007));
    let over_run = run_scalar_with_observations(&over_img, None, ObservationMode::Full).unwrap();
    let over_recs = swift_records(&over_run);
    let over_ack_rec = over_recs
        .iter()
        .find(|r| r.kind == SwiftTransitionKind::Ack)
        .expect("over-target ACK");
    let over_ack = capture_ack_step(&over_img, &over_recs, over_ack_rec, 0);

    // 3 & 4. Two high-delay ACKs arriving within one RTT (fabric RTT guard blocks second cut).
    let rtt_guard_cfg = r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 8000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = 300
hop_ns = 100
flow_scale_ns = 0
min_cwnd_packets = 0.1
max_cwnd_packets = 16
initial_cwnd_packets = 4
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 64
rx_bytes = 64000
rx_service_gbps = 100
rx_target = 31
"#;
    let guard_img = compile_str("rtt_guard", rtt_guard_cfg);
    let guard_run = run_scalar_with_observations(&guard_img, None, ObservationMode::Full).unwrap();
    let guard_recs = swift_records(&guard_run);
    let guard_acks: Vec<_> = guard_recs
        .iter()
        .filter(|r| r.kind == SwiftTransitionKind::Ack)
        .collect();
    assert!(guard_acks.len() >= 2);
    let rtt_guard_ack1 = capture_ack_step(&guard_img, &guard_recs, guard_acks[0], 0);
    let rtt_guard_ack2 = capture_ack_step(&guard_img, &guard_recs, guard_acks[1], 0);

    // 5, 6 & 7. Receiver pool exhaustion (SwiftResourceNack), sender NIC cut, and on_drain release.
    let rx_cfg = r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.005
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 6000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = 50000
hop_ns = 1000
flow_scale_ns = 0
min_cwnd_packets = 0.5
max_cwnd_packets = 16
initial_cwnd_packets = 4
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 2
rx_bytes = 2000
rx_service_gbps = 1
rx_target = 8
"#;
    let rx_img = compile_str("rx_pressure", rx_cfg);
    let rx_run = run_scalar_with_observations(&rx_img, None, ObservationMode::Full).unwrap();
    let rx_recs = swift_records(&rx_run);
    let rx_rnack_sender_rec = rx_recs
        .iter()
        .find(|r| {
            r.kind == SwiftTransitionKind::ResourceNack && r.ncwnd_after_q16 < r.ncwnd_before_q16
        })
        .expect("sender must receive ResourceNack that cuts ncwnd");
    // Find the receiver Data arrival whose post-cut introduced `rx_rnack_sender_rec.payload`.
    let rnack_pid = rx_rnack_sender_rec.payload.expect("rnack payload");
    let rx_exhaust_data_rec = rx_recs
        .iter()
        .find(|r| r.kind == SwiftTransitionKind::Data && r.payload == Some(rnack_pid))
        .expect("receiver DATA arrival that emitted ResourceNack");
    let rx_drain_rec = rx_recs
        .iter()
        .find(|r| r.kind == SwiftTransitionKind::Drain)
        .expect("receiver Drain event");

    let rx_exhaust_data = capture_rx_data_step(&rx_img, &rx_recs, rx_exhaust_data_rec);
    let rx_exhaust_rnack = capture_ack_step(&rx_img, &rx_recs, rx_rnack_sender_rec, 2);
    let rx_drain = capture_drain_step(&rx_img, &rx_recs, rx_drain_rec);

    // 8 & 9. Fractional window (`cwnd < 1.0`, `inter_packet_gap_ns > rtt_ns`) and paced send.
    let frac_cfg = r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.005
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = 100
hop_ns = 0
flow_scale_ns = 0
min_cwnd_packets = 0.25
max_cwnd_packets = 4
initial_cwnd_packets = 0.5
ai = 0.05
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 16
rx_bytes = 16000
rx_service_gbps = 100
rx_target = 31
"#;
    let frac_img = compile_str("fractional", frac_cfg);
    let frac_run = run_scalar_with_observations(&frac_img, None, ObservationMode::Full).unwrap();
    let frac_recs = swift_records(&frac_run);
    let frac_ack_rec = frac_recs
        .iter()
        .find(|r| r.kind == SwiftTransitionKind::Ack)
        .expect("fractional ACK");
    let frac_frame_rec = frac_recs
        .iter()
        .filter(|r| r.kind == SwiftTransitionKind::Frame && r.payload.is_some())
        .nth(1)
        .expect("second fractional frame");
    let frac_ack = capture_ack_step(&frac_img, &frac_recs, frac_ack_rec, 0);
    let frac_frame = capture_frame_step(&frac_img, &frac_recs, frac_frame_rec);

    // 10. 130-entry config-time `build_scale_table` match.
    let table_w_min = 16_384_u64; // 0.25 pkt
    let table_w_max = 16 * swift::SWIFT_Q16; // 16.0 pkts
    let table_flow_scale_ns = 1_000_u64;
    let table = swift::build_scale_table(table_w_min, table_w_max, table_flow_scale_ns);
    assert_eq!(table.entries.len(), swift::SWIFT_SCALE_TABLE_LEN);
    let scale_table = json!({
        "w_min": table_w_min,
        "w_max": table_w_max,
        "flow_scale_ns": table_flow_scale_ns,
        "entries": table.entries.to_vec(),
    });

    let capture = json!({
        "tie_ack": tie_ack,
        "over_ack": over_ack,
        "rtt_guard_ack1": rtt_guard_ack1,
        "rtt_guard_ack2": rtt_guard_ack2,
        "rx_exhaust_data": rx_exhaust_data,
        "rx_exhaust_rnack": rx_exhaust_rnack,
        "rx_drain": rx_drain,
        "frac_ack": frac_ack,
        "frac_frame": frac_frame,
        "scale_table": scale_table,
    });

    // Positive live check: exact captured transitions pass Lean's kernel-checked `CheckSwift.lean`.
    let positive = run_check_script(&capture);
    let stdout = String::from_utf8_lossy(&positive.stdout);
    let stderr = String::from_utf8_lossy(&positive.stderr);
    assert!(
        positive.status.success()
            && stdout
                .lines()
                .any(|line| line == "PASS 10 Swift witness checks"),
        "CheckSwift.lean failed on live capture:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    print!("{stdout}");

    // Negative corruption check: flipping one captured field must fail `CheckSwift.lean`.
    let mut corrupted = capture.clone();
    let orig_fcwnd = corrupted["tie_ack"]["after"]["fcwnd_q16"]
        .as_u64()
        .expect("fcwnd_q16 is u64");
    corrupted["tie_ack"]["after"]["fcwnd_q16"] = json!(orig_fcwnd + 1);
    let negative = run_check_script(&corrupted);
    assert!(
        !negative.status.success(),
        "CheckSwift.lean must reject corrupted capture, but succeeded with stdout:\n{}",
        String::from_utf8_lossy(&negative.stdout)
    );
}
