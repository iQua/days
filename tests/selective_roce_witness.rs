//! Real-run CI witness for R25 selective recovery and out-of-order placement.
//!
//! Captures unedited Scalar runs for:
//! 1. Out-of-order placement `0, 2, 2, 1` plus short 500 B tail (`MTU=1000, total=3500`),
//! 2. Dropped last ACK recovered via generation-tagged RTO + receiver `DuplicateAck`,
//! 3. Circular bitmap wrap past slot 64 at an unedited mid-run cut (`reorder_packets=8`, 141 packets).
//!
//! Validates every cut through `days_executor::validate`, checks the capture against the
//! Lean kernel witness (`tests/CheckSelective.lean`), and verifies negative corruptions
//! are rejected.

use std::fs;
use std::path::Path;
use std::process::Command;

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::roce_selective::receive_selective;
use days_executor::{
    Backend, EventKind, FlowGeneratorKind, GeneratorStatus, MechanismTransitionRecord,
    ObservationMode, PacketKind, RoceSelectiveReceiverAction, RoceSelectiveSenderKind,
    RoceSelectiveTransitionRecord, SimulationImage, run_scalar_with_observations, validate,
};
use serde_json::{Value, json};

fn write_temp_toml(name: &str, body: &str) -> std::path::PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "selective_witness_{name}_{}.toml",
        std::process::id()
    ));
    fs::write(&path, body).expect("write temporary scenario TOML");
    path
}

fn two_host_selective_toml(size: u64, mtu: u64, roce_extra: &str, duration_s: &str) -> String {
    format!(
        r#"seed = 7
edges = [[0, 1]]
hosts = [0, 1]
duration = {duration_s}

[switch]
port_rate = 1000000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {mtu}, high = {mtu} }}

[flow.traffic.roce]
congestion_control = "none"
{roce_extra}
"#
    )
}

fn action_code(a: RoceSelectiveReceiverAction) -> u64 {
    match a {
        RoceSelectiveReceiverAction::Ack => 0,
        RoceSelectiveReceiverAction::OutOfOrderAck => 1,
        RoceSelectiveReceiverAction::DuplicateAck => 2,
        RoceSelectiveReceiverAction::OutOfWindowDrop => 3,
        RoceSelectiveReceiverAction::OldDuplicateDrop => 4,
    }
}

fn snapshot_cut(label: &str, time_ns: u64, cut: &SimulationImage) -> Value {
    validate(cut, Backend::Scalar)
        .unwrap_or_else(|e| panic!("cut `{label}` failed validation: {e}"));
    let flow = cut.flows[0].id;
    let generator = &cut.host_states[0].generators[0];
    let FlowGeneratorKind::Roce(sender) = generator.kind else {
        panic!("expected RoCE generator");
    };
    let sel = cut.host_states[0]
        .selective_sender(flow)
        .expect("selective sender state");
    let rx = cut.host_states[1]
        .selective_receiver(flow)
        .expect("selective receiver state");
    let mut in_flight_data_psns = Vec::new();
    let mut in_flight_ack_cacks = Vec::new();
    for event in &cut.initial_events {
        if event.kind != EventKind::RemoteArrival {
            continue;
        }
        if let Some(pkt) = cut.initial_packets.iter().find(|p| p.id == event.payload) {
            match pkt.kind {
                PacketKind::RoceData(h) => in_flight_data_psns.push(h.psn),
                PacketKind::RoceSelectiveAck(h) => in_flight_ack_cacks.push(h.acknowledgment),
                _ => {}
            }
        }
    }
    in_flight_data_psns.sort_unstable();
    in_flight_ack_cacks.sort_unstable();
    json!({
        "label": label,
        "timeNs": time_ns,
        "mtuBytes": sender.pacer.mtu_bytes,
        "totalBytes": sender.pacer.total_bytes,
        "reorderPackets": sel.reorder_packets,
        "retryLimit": sel.retry_limit,
        "ackSizeBytes": rx.ack_size_bytes,
        "unaOrd": sel.una_ord,
        "sndUna": sender.snd_una,
        "highOrd": sel.high_ord,
        "nextPsn": sender.next_psn,
        "ackedWords": sel.acked.as_ref(),
        "repairWords": sel.pending_repairs.as_ref(),
        "pendingRepairCount": sel.pending_repair_count,
        "repairCursor": sel.repair_cursor,
        "retryCount": sel.retry_count,
        "exhausted": sel.exhausted,
        "timerGeneration": sel.timer_generation,
        "activeTimerGeneration": sel.active_timer_generation,
        "rtoDeadlineNs": sender.rto_deadline_ns,
        "rxExpectedOrd": rx.expected_ord,
        "rxExpectedPsn": rx.expected_psn,
        "rxHighOrd": rx.high_ord,
        "rxWords": rx.received.as_ref(),
        "inFlightDataPsns": in_flight_data_psns,
        "inFlightAckCacks": in_flight_ack_cacks,
    })
}

fn run_checker(capture: &Value) -> std::process::Output {
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), capture).unwrap();
    Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckSelective.lean"])
        .arg(input.path())
        .output()
        .unwrap()
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn selective_roce_witness() {
    // 1) Reorder 0, 2, 2, 1, 3 (short 500 B tail on MTU=1000, total=3500).
    let toml_reorder = two_host_selective_toml(
        3_500,
        1_000,
        "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 3\nretransmit_timeout_ns = 100000",
        "0.01",
    );
    let path1 = write_temp_toml("reorder", &toml_reorder);
    let mut image1 = compile_config_with_route_workers(&path1, RouteWorkers::serial()).unwrap();
    let _ = fs::remove_file(&path1);

    let mut rx = image1.host_states[1]
        .selective_receiver(image1.flows[0].id)
        .unwrap()
        .clone();
    let inputs = [
        (0_u64, 1_000_u64, false),
        (2_000, 1_000, true),
        (2_000, 1_000, false),
        (1_000, 1_000, false),
        (3_000, 500, false),
    ];
    let mut reorder_steps = Vec::new();
    for (psn, bytes, ce) in inputs {
        let out = receive_selective(&mut rx, psn, bytes, ce).unwrap();
        let reply = out.reply.unwrap();
        let buffered: u32 = rx.received.iter().map(|w| w.count_ones()).sum();
        reorder_steps.push(json!({
            "psn": psn,
            "bytes": bytes,
            "ce": ce,
            "action": action_code(out.action),
            "frontierAdvance": out.frontier_advance,
            "expectedOrd": rx.expected_ord,
            "expectedPsn": rx.expected_psn,
            "highOrd": rx.high_ord,
            "buffered": buffered,
            "sackBitmap": reply.sack_bitmap,
            "triggerOffset": reply.trigger_offset,
            "sackOffset": reply.sack_offset,
        }));
    }

    // 2) Dropped last ACK recovered via RTO + DuplicateAck (with 500 ns link propagation).
    for link in &mut image1.links {
        link.propagation_ns = 500;
    }
    for channel in &mut image1.channels {
        channel.min_delay_ns += 500;
    }
    let full = run_scalar_with_observations(&image1, None, ObservationMode::Full).unwrap();
    let final_ack_time = full
        .diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions
        .iter()
        .filter_map(|r| match r {
            MechanismTransitionRecord::RoceSelective(inner) => match inner.as_ref() {
                RoceSelectiveTransitionRecord::Sender(s)
                    if s.kind == RoceSelectiveSenderKind::Ack && s.after.snd_una == 3_500 =>
                {
                    Some(s.key.time_ns)
                }
                _ => None,
            },
            _ => None,
        })
        .next()
        .expect("final completing selective ACK");
    let prefix_drop =
        run_scalar_with_observations(&image1, Some(final_ack_time), ObservationMode::Summary)
            .unwrap();
    let mut cut_drop = image1.clone();
    cut_drop.host_states = prefix_drop.host_states;
    cut_drop.switch_states = prefix_drop.switch_states;
    let ack_payload = prefix_drop
        .pending_events
        .iter()
        .find(|e| {
            e.kind == EventKind::RemoteArrival
                && e.target.0 == 0
                && prefix_drop.resident_packets.iter().any(|p| {
                    p.id == e.payload
                        && matches!(p.kind, PacketKind::RoceSelectiveAck(h) if h.acknowledgment == 3_500)
                })
        })
        .expect("final ACK in flight")
        .payload;
    cut_drop.initial_events = prefix_drop
        .pending_events
        .into_iter()
        .filter(|e| e.payload != ack_payload)
        .collect();
    cut_drop.initial_packets = prefix_drop
        .resident_packets
        .into_iter()
        .filter(|p| p.id != ack_payload)
        .collect();
    let drop_snap = snapshot_cut("dropped_last_ack", final_ack_time, &cut_drop);

    let resumed_drop =
        run_scalar_with_observations(&cut_drop, None, ObservationMode::Full).unwrap();
    assert_eq!(
        resumed_drop.host_states[0].generators[0]
            .next_emission
            .status,
        GeneratorStatus::Finished
    );
    let diag_drop = resumed_drop.diagnostics.as_ref().unwrap();
    let dropped_ack_timeout_events = diag_drop
        .mechanism_transitions
        .iter()
        .filter(|r| {
            matches!(
                r,
                MechanismTransitionRecord::RoceSelective(inner)
                    if matches!(inner.as_ref(), RoceSelectiveTransitionRecord::Sender(s) if s.kind == RoceSelectiveSenderKind::Timeout)
            )
        })
        .count() as u64;
    let dropped_ack_dup_ack_events = diag_drop
        .mechanism_transitions
        .iter()
        .filter(|r| {
            matches!(
                r,
                MechanismTransitionRecord::RoceSelective(inner)
                    if matches!(inner.as_ref(), RoceSelectiveTransitionRecord::Receiver(rx) if rx.action == RoceSelectiveReceiverAction::DuplicateAck)
            )
        })
        .count() as u64;
    let dropped_ack_final_una = resumed_drop.host_states[0]
        .selective_sender(image1.flows[0].id)
        .unwrap()
        .una_ord;

    // 3) Circular bitmap wrap past bit 64 at an unedited cut (reorder_packets=8, 141 packets).
    let toml_wrap = two_host_selective_toml(
        140_500,
        1_000,
        "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 4\nretransmit_timeout_ns = 50000",
        "0.05",
    );
    let path_wrap = write_temp_toml("wrap", &toml_wrap);
    let image_wrap = compile_config_with_route_workers(&path_wrap, RouteWorkers::serial()).unwrap();
    let _ = fs::remove_file(&path_wrap);
    let wrap_cut_time = 700_000_u64;
    let prefix_wrap =
        run_scalar_with_observations(&image_wrap, Some(wrap_cut_time), ObservationMode::Summary)
            .unwrap();
    let mut cut_wrap = image_wrap.clone();
    cut_wrap.host_states = prefix_wrap.host_states;
    cut_wrap.switch_states = prefix_wrap.switch_states;
    cut_wrap.initial_packets = prefix_wrap.resident_packets;
    cut_wrap.initial_events = prefix_wrap.pending_events;
    let wrap_snap = snapshot_cut("wrapped_cut", wrap_cut_time, &cut_wrap);
    assert!(
        wrap_snap["unaOrd"].as_u64().unwrap() >= 64,
        "wrapped cut must advance past slot 64: got {}",
        wrap_snap["unaOrd"]
    );

    let capture = json!({
        "reorderSteps": reorder_steps,
        "droppedAckTimeoutEvents": dropped_ack_timeout_events,
        "droppedAckDupAckEvents": dropped_ack_dup_ack_events,
        "droppedAckFinalUna": dropped_ack_final_una,
        "cuts": [drop_snap, wrap_snap],
    });
    println!("capture={capture}");

    let expected = "PASS selective recovery witness: reorder 0,2,2,1+tail, dropped-last-ACK RTO, and wrapped cut";
    let result = run_checker(&capture);
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success() && stdout.lines().any(|line| line == expected),
        "positive witness failed:\n{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");

    // 4) Negative corruption checks: every corrupted capture must be rejected by CheckSelective.lean!
    let mut bad_frontier = capture.clone();
    bad_frontier["reorderSteps"][3]["frontierAdvance"] = json!(1000);
    let r1 = run_checker(&bad_frontier);
    assert!(
        !r1.status.success(),
        "corrupted frontier advance (1000 instead of 2000) must be rejected"
    );

    let mut bad_rto = capture.clone();
    bad_rto["droppedAckDupAckEvents"] = json!(0);
    let r2 = run_checker(&bad_rto);
    assert!(
        !r2.status.success(),
        "corrupted dropped-last-ACK DuplicateAck count must be rejected"
    );

    let mut bad_cut = capture.clone();
    bad_cut["cuts"][1]["rxExpectedPsn"] =
        json!(bad_cut["cuts"][1]["rxExpectedPsn"].as_u64().unwrap() + 1);
    let r3 = run_checker(&bad_cut);
    assert!(
        !r3.status.success(),
        "corrupted wrapped cut rxExpectedPsn must be rejected"
    );
    println!("PASS selective recovery negative corruption checks: 3 of 3 rejected");
}
