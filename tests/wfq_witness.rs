//! Replay one unedited cut through a WFQ arrival, two completions
//! and the selection that bypasses a paused, smaller finish.
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    ExactRational, MechanismTransitionRecord, ObservationMode, SchedulerKind, WfqReplayState,
    WfqTransitionKind, run_scalar_with_observations,
};
use serde_json::json;

fn words(x: &ExactRational) -> [u64; 2] {
    [x.numer().try_into().unwrap(), x.denom().try_into().unwrap()]
}

fn snapshot(s: &WfqReplayState) -> Vec<u64> {
    let mut row = words(&s.virtual_time).to_vec();
    row.push(s.last_updated_ns);
    row.extend(s.finish_times.iter().flat_map(words));
    row.extend(&s.active_packets);
    row
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn wfq_bypass() {
    let mut image = compile_config("configs/leanguard/wfq_pfc.toml").unwrap();
    let full = ObservationMode::Full;
    let cut = run_scalar_with_observations(&image, Some(17_000), full).unwrap();
    image.host_states = cut.host_states;
    image.switch_states = cut.switch_states;
    image.initial_packets = cut.resident_packets;
    image.initial_events = cut.pending_events;

    let run = run_scalar_with_observations(&image, Some(18_001), full).unwrap();
    let node = image.nodes.iter().find(|n| n.id.0 == 14).unwrap();
    let queue = &image.switch_states[node.state_slot as usize].queues[0];
    let SchedulerKind::WeightedFairQueue(state) = &queue.scheduler else {
        panic!("expected WFQ");
    };
    let busy = queue.in_service.unwrap();
    let mut initial = Vec::new();
    for id in std::iter::once(&busy).chain(&queue.queue) {
        let p = image.initial_packets.iter().find(|p| p.id == *id).unwrap();
        let flow = image.flows.iter().find(|f| f.id == p.flow).unwrap();
        assert_eq!(p.kind, days_executor::PacketKind::Data);
        assert!(!p.ecn_marked);
        assert_eq!(flow.priority, flow.feedback_priority);
        let [n, d] = words(&state.packet_finish_times[id]);
        initial.push([
            id.0,
            p.flow.0,
            p.size_bytes,
            u64::from(flow.packet_priority(p.kind)),
            n,
            d,
        ]);
    }
    assert_eq!(initial.len(), state.packet_finish_times.len());
    let mut rows = Vec::new();
    let mut listing = Vec::new();
    let mut paused = Vec::new();
    for event in run.diagnostics.unwrap().mechanism_transitions {
        let MechanismTransitionRecord::Wfq(r) = event else {
            continue;
        };
        if r.node != node.id || r.queue_id != 0 {
            continue;
        }
        assert_eq!(r.weights, state.weights);
        let kind = match r.kind {
            WfqTransitionKind::Enqueue => 0,
            WfqTransitionKind::Complete => 1,
            WfqTransitionKind::Select => 2,
        };
        if r.kind != WfqTransitionKind::Select {
            assert!(r.queued_packets.is_empty());
            assert!(r.paused_priorities.is_empty());
        }
        let mut row = vec![
            r.key.time_ns,
            u64::from(r.key.phase),
            r.key.origin_node.0,
            r.key.origin_seq,
            kind,
            r.rate_bps,
            r.packet.payload.0,
            r.packet.flow.0,
            r.packet.size_bytes,
            u64::from(r.pfc_priority),
        ];
        row.extend(r.virtual_start.as_ref().map_or([0, 0], words));
        row.extend(r.finish.as_ref().map_or([0, 0], words));
        row.extend(snapshot(&r.after));
        rows.push(row);
        if r.kind == WfqTransitionKind::Select && r.key.time_ns == 17_000 {
            paused = r.paused_priorities;
            for entry in r.queued_packets {
                let [n, d] = words(&entry.finish);
                listing.push([
                    entry.packet.payload.0,
                    entry.packet.flow.0,
                    entry.packet.size_bytes,
                    u64::from(entry.pfc_priority),
                    n,
                    d,
                ]);
            }
        }
        if r.kind == WfqTransitionKind::Complete && r.key.time_ns == 18_000 {
            break;
        }
    }
    let data = json!({
        "weights": state.weights, "before": snapshot(&WfqReplayState::of(state)),
        "initial": initial, "rows": rows, "listing": listing, "paused": paused
    });
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &data).unwrap();
    if std::env::var_os("WFQ_WITNESS_PRINT").is_some() {
        println!("{data}");
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckWfq.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success() && stdout.contains("PASS 4 WFQ transitions"),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    print!("{stdout}");
}
