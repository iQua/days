//! Capture the first move in the shipped Swift PLB example. The preceding
//! packet is still in flight, so its reply must carry the earlier label.

use std::collections::BTreeMap;
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, FifoTransitionKind, FlowGeneratorKind, MechanismTransitionRecord, ObservationMode,
    PacketKind, PayloadId, RunResult, SwiftTransitionKind, run_scalar_with_observations, validate,
};
use serde_json::{Value, json};

#[path = "witness/fabric.rs"]
mod fabric;
#[path = "witness/swift.rs"]
mod rows;

fn counters(run: &RunResult) -> Value {
    let s = run.spray.as_ref().unwrap().flows[0]
        .plb
        .as_ref()
        .unwrap()
        .state;
    json!({
        "acked": s.acked, "congested": s.congested,
        "congestedRounds": s.congested_rounds, "moves": s.moves,
    })
}

fn capture() -> Value {
    let image = compile_config("configs/roce/plb.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let plan = image.spray.as_ref().unwrap();
    let flow = &plan.flows[0];
    let row = flow.plb.as_ref().unwrap();
    let generator = &image.host_states[flow.src_slot as usize].generators[0];
    let labels = &run.spray.as_ref().unwrap().observed_choices;
    let label = |id| labels.iter().find(|p| p.payload == id).unwrap().value;

    // Read the actual queue visits. Do not reconstruct either route from a hash.
    let mut paths = BTreeMap::new();
    for event in &run.diagnostics.as_ref().unwrap().mechanism_transitions {
        let MechanismTransitionRecord::Fifo(r) = event else {
            continue;
        };
        if r.kind == FifoTransitionKind::Enqueue {
            let slot = image.nodes[r.node.0 as usize].state_slot;
            let switch = image.switch_states[slot as usize].physical_switch;
            paths
                .entry(r.packet.payload)
                .or_insert_with(Vec::new)
                .push(switch);
        }
    }
    let mut sends = Vec::new();
    let mut replies = BTreeMap::new();
    for p in &run.observed_packets {
        match p.kind {
            PacketKind::SwiftData(h) => sends.push((h.t1_ns, p.id)),
            PacketKind::SwiftAck(h) => assert!(replies.insert(h.t1_ns, p.id).is_none()),
            kind => panic!("unexpected packet {kind:?}"),
        }
    }
    sends.sort_unstable();
    let pair = sends
        .windows(2)
        .find(|w| label(w[0].1) != label(w[1].1))
        .unwrap();
    let records = rows::swift_records(&run);
    let ack = |r: &&days_executor::SwiftTransitionRecord| r.kind == SwiftTransitionKind::Ack;
    let rec = records
        .iter()
        .filter(ack)
        .find(|r| r.key.time_ns == pair[1].0)
        .unwrap();
    let before = rows::cut(&image, rec.key.time_ns);
    let after = rows::cut(&image, rec.key.time_ns + 1);
    // Complete the Swift witness's sender rows with the enclosing generator state.
    let source = |cut: &RunResult| {
        let g = &cut.host_states[flow.src_slot as usize].generators[0];
        let FlowGeneratorKind::Swift(q) = g.kind else {
            panic!("expected Swift")
        };
        json!({
            "flow": g.flow.0, "rng": g.rng_state, "token": q.pacing_timer_payload.0,
            "payload": g.next_emission.payload.0, "arrivals": g.feedback.arrivals,
            "outstanding": g.feedback.outstanding_bytes,
            "unacknowledged": g.feedback.unacknowledged_bytes,
        })
    };
    let trace = |(t1, id): (u64, PayloadId)| {
        let reply = replies[&t1];
        let received = records
            .iter()
            .filter(ack)
            .find(|r| r.payload == Some(reply))
            .unwrap();
        let live = after
            .spray
            .as_ref()
            .unwrap()
            .packet_choices
            .iter()
            .find(|p| p.payload == id)
            .unwrap();
        json!({
            "sentNs": t1, "replyNs": received.key.time_ns,
            "label": label(id), "checkpoint": live.value, "echo": label(reply),
            "dataPath": paths[&id], "replyPath": paths[&reply],
        })
    };
    json!({
        "fabric": fabric::fabric_capture(&image),
        "pair": {
            "seed": image.seed, "semanticSeed": generator.rng_state,
            "srcHost": row.src_host, "dstHost": row.dst_host,
            "srcSw": plan.fabric.host_switch[flow.src_slot as usize],
            "dstSw": plan.fabric.host_switch[flow.dst_slot as usize],
        },
        "srcSlot": flow.src_slot, "dstSlot": flow.dst_slot,
        "dataKey": flow.flow_key, "feedbackKey": row.feedback_key,
        "config": {
            "targetMultiplierQ16": row.config.target_multiplier_q16,
            "congestionThresholdQ16": row.config.congestion_threshold_q16,
            "attemptThreshold": row.config.attempt_threshold,
        },
        "before": counters(&before), "after": counters(&after),
        "sourceBefore": source(&before), "sourceAfter": source(&after),
        "feedback": rows::ack_step(&image, &records, rec, 0, &before, &after),
        "old": trace(pair[0]), "fresh": trace(pair[1]),
    })
}

fn check(capture: &Value) -> std::process::Output {
    let input = tempfile::NamedTempFile::new_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
    serde_json::to_writer(input.as_file(), capture).unwrap();
    Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckPlb.lean"])
        .arg(input.path())
        .output()
        .unwrap()
}

#[test]
#[ignore = "run with the Lean proof package"]
fn plb_witness() {
    let capture = capture();
    println!("capture={capture}");
    let result = check(&capture);
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success()
            && stdout
                .lines()
                .any(|s| s == "PASS PLB witness: Swift move and both reply paths"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
    for field in [
        "/before/acked",
        "/feedback/before/fcwnd_q16",
        "/feedback/rec_smoothed_delay_ns",
        "/old/echo",
        "/fresh/label",
        "/old/replyPath/2",
        "/fabric/linkA/0",
    ] {
        let mut bad = capture.clone();
        let value = bad.pointer_mut(field).unwrap();
        *value = json!(value.as_u64().unwrap() + 1);
        let result = check(&bad);
        assert!(
            !result.status.success()
                && String::from_utf8_lossy(&result.stderr).contains("PLB capture mismatch"),
            "expected a PLB capture mismatch at {field}: {result:?}"
        );
    }
    println!("PASS PLB negative corruption checks: 7 of 7 rejected");
}
