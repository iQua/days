//! Real-run HPCC witness: captures actual Scalar ACK transitions and in-flight
//! switch `live_int` cuts from `configs/roce/hpcc_int.toml` and checks them
//! against the proved Lean theorems in `Proof.Hpcc.Witness` via `CheckHpcc.lean`.

#[allow(dead_code)]
#[path = "support/pfc_role.rs"]
mod pfc_role;

use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    Backend, FlowGeneratorKind, PacketKind, RunResult, SimulationImage, run_scalar,
    run_scalar_with_witnesses, validate,
};
use pfc_role::{check, dispatches};
use serde_json::{Value, json};

fn cut(image: &SimulationImage, time: u64) -> RunResult {
    let run = run_scalar(image, Some(time)).unwrap();
    let mut resumed = image.clone();
    resumed.host_states.clone_from(&run.host_states);
    resumed.switch_states.clone_from(&run.switch_states);
    resumed.initial_packets.clone_from(&run.resident_packets);
    resumed.initial_events.clone_from(&run.pending_events);
    validate(&resumed, Backend::Scalar).unwrap();
    run
}

fn sender_snapshot(image: &SimulationImage, run: &RunResult, flow_idx: usize) -> Value {
    let flow = &image.flows[flow_idx];
    let slot = image.nodes[flow.source.0 as usize].state_slot as usize;
    let host = &run.host_states[slot];
    let FlowGeneratorKind::Hpcc(sender) = host.generators[0].kind else {
        panic!("expected HPCC generator");
    };
    let history = host
        .hpcc_state()
        .and_then(|s| s.histories.iter().find(|h| h.flow == flow.id))
        .map(|h| {
            h.entries
                .iter()
                .map(|e| json!([e.link_id.0, e.hop.qlen_bytes, e.hop.ts_ns, e.hop.tx_bytes]))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    json!({
        "window_bytes": sender.window_bytes,
        "reference_window_bytes": sender.reference_window_bytes,
        "current_rate_bps": sender.current_rate_bps,
        "last_update_seq": sender.last_update_seq,
        "smoothed_u_q32": sender.smoothed_u_q32,
        "inc_stage": sender.inc_stage,
        "next_psn": sender.next_psn,
        "snd_una": sender.snd_una,
        "history": history,
    })
}

fn switch_live_int_payloads(run: &RunResult) -> Vec<Vec<u64>> {
    run.switch_states
        .iter()
        .flat_map(|sw| sw.queues.iter())
        .filter_map(|eg| eg.int_state())
        .map(|st| st.live_int.iter().map(|r| r.payload.0).collect::<Vec<_>>())
        .collect()
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn hpcc_controller_witness() {
    let image = compile_config("configs/roce/hpcc_int.toml").unwrap();
    let flow = &image.flows[0];
    let src_slot = image.nodes[flow.source.0 as usize].state_slot as usize;
    let FlowGeneratorKind::Hpcc(init_sender) = image.host_states[src_slot].generators[0].kind
    else {
        panic!("expected HPCC generator on flow 0");
    };
    let cfg = init_sender.config;

    // Collect forward switch egress links exactly as `executor/src/scalar/host.rs` does.
    let switch_links: Vec<[u64; 2]> = flow
        .route
        .iter()
        .skip(1)
        .map(|&lid| {
            let link = image
                .links
                .iter()
                .find(|l| l.id == lid)
                .expect("route link must exist");
            [link.id.0, link.rate_bps]
        })
        .collect();
    assert!(!switch_links.is_empty());

    let (_completed, trace) = run_scalar_with_witnesses(&image, None).unwrap();
    let host_events = dispatches(&trace.events, flow.source.0, 0);

    // Find timestamps where a single RemoteArrival at Host 0 carries an HpccAck.
    // `RemoteArrival` runs at phase 0 (first at `t_ack`), so any `pacing_timer`,
    // `tx_ready`, or `tx_complete` at the same timestamp runs strictly after the
    // HPCC controller update and does not alter control state or INT history.
    let mut ack_events = Vec::new();
    for ev in &host_events {
        if ev.kind != "remote_arrival" {
            continue;
        }
        let same_tick_ra = host_events
            .iter()
            .filter(|other| other.time_ns == ev.time_ns && other.kind == "remote_arrival")
            .count();
        if same_tick_ra == 1 {
            ack_events.push((ev.time_ns, ev.payload));
        }
    }
    assert!(
        ack_events.len() >= 10,
        "expected at least 10 isolated ACK arrivals, got {}",
        ack_events.len()
    );

    // Probe candidate ACKs to pick a compact, diverse witness set spanning:
    // 1) initial seeding, 2) first measurement, 3) fast-path ACK, 4) full-RTT update,
    // 5) multiplicative decrease under bottleneck 1, 6) additive increase stage advance,
    // 7) bottleneck-2 late regime update.
    let mut chosen = Vec::new();
    let mut seen_seed = false;
    let mut seen_fast = false;
    let mut seen_full_inc = false;
    let mut seen_cut = false;
    let mut seen_full_cut = false;
    let mut seen_stage_gt0 = false;
    let mut seen_late_b2 = false;

    for &(t_ack, payload_id) in &ack_events {
        if chosen.len() >= 7 {
            break;
        }
        let before = cut(&image, t_ack);
        let Some(pkt) = before
            .resident_packets
            .iter()
            .find(|p| p.id.0 == payload_id)
        else {
            continue;
        };
        let PacketKind::HpccAck(hdr) = pkt.kind else {
            continue;
        };
        let before_host = &before.host_states[src_slot];
        let Some(live_rec) = before_host
            .hpcc_state()
            .and_then(|s| s.live_int.iter().find(|r| r.payload.0 == payload_id))
        else {
            continue;
        };
        let FlowGeneratorKind::Hpcc(bgen) = before_host.generators[0].kind else {
            panic!("expected HPCC");
        };
        if bgen.snd_una >= bgen.pacer.total_bytes {
            continue;
        }
        let after = cut(&image, t_ack + 1);
        let after_host = &after.host_states[src_slot];
        let FlowGeneratorKind::Hpcc(agen) = after_host.generators[0].kind else {
            panic!("expected HPCC");
        };
        if agen.snd_una >= agen.pacer.total_bytes {
            continue;
        }
        let bhist_empty = before_host
            .hpcc_state()
            .and_then(|s| s.histories.iter().find(|h| h.flow == flow.id))
            .map(|h| h.entries.is_empty())
            .unwrap_or(true);

        let is_seed = bhist_empty;
        let is_fast = !bhist_empty
            && hdr.acknowledgment <= bgen.last_update_seq
            && agen.window_bytes != bgen.window_bytes;
        let is_full_inc = !bhist_empty
            && hdr.acknowledgment > bgen.last_update_seq
            && agen.window_bytes > bgen.window_bytes;
        let is_cut = !bhist_empty && agen.window_bytes < bgen.window_bytes && agen.inc_stage == 0;
        let is_full_cut = is_cut && hdr.acknowledgment > bgen.last_update_seq;
        let is_stage_gt0 = !bhist_empty && agen.inc_stage > bgen.inc_stage;
        let is_late_b2 = !bhist_empty && t_ack >= 220_000 && agen.window_bytes != bgen.window_bytes;

        let take = (!seen_seed && is_seed)
            || (!seen_fast && is_fast)
            || (!seen_full_inc && is_full_inc)
            || (!seen_cut && is_cut)
            || (!seen_full_cut && is_full_cut)
            || (!seen_stage_gt0 && is_stage_gt0)
            || (!seen_late_b2 && is_late_b2);
        if !take {
            continue;
        }
        if is_seed {
            seen_seed = true;
        }
        if is_fast {
            seen_fast = true;
        }
        if is_full_inc {
            seen_full_inc = true;
        }
        if is_cut {
            seen_cut = true;
        }
        if is_full_cut {
            seen_full_cut = true;
        }
        if is_stage_gt0 {
            seen_stage_gt0 = true;
        }
        if is_late_b2 {
            seen_late_b2 = true;
        }

        let hops: Vec<[u64; 3]> = live_rec
            .hops
            .iter()
            .map(|h| [h.qlen_bytes, h.ts_ns, h.tx_bytes])
            .collect();
        chosen.push(json!({
            "time_ns": t_ack,
            "ack_seq": hdr.acknowledgment,
            "snd_nxt": bgen.next_psn,
            "hops": hops,
            "before": sender_snapshot(&image, &before, 0),
            "after": sender_snapshot(&image, &after, 0),
            "switch_live_int": switch_live_int_payloads(&before),
        }));
    }

    assert!(seen_seed, "missing initial seeding step");
    assert!(seen_fast, "missing fast-path ACK step");
    assert!(seen_cut, "missing multiplicative window-cut step");
    assert!(seen_full_cut, "missing full-RTT window-cut step");
    assert!(seen_late_b2, "missing bottleneck-2 late regime step");

    let capture = json!({
        "config": {
            "base_rtt_ns": cfg.base_rtt_ns,
            "target_ppm": cfg.target_ppm,
            "ai_bytes": cfg.ai_bytes,
            "max_stage": cfg.max_stage,
            "min_rate_bps": cfg.min_rate_bps,
            "max_rate_bps": cfg.max_rate_bps,
            "int_bytes_per_hop": cfg.int_bytes_per_hop,
        },
        "switch_links": switch_links,
        "steps": chosen,
    });

    if std::env::var_os("HPCC_WITNESS_PRINT").is_some() {
        println!("{}", serde_json::to_string_pretty(&capture).unwrap());
        return;
    }

    let expected = format!("PASS {} HPCC steps", chosen.len());
    check("CheckHpcc.lean", &expected, &capture);

    // Anti-vacuity check: corrupting a single field of the captured output must
    // cause CheckHpcc.lean to fail with a nonzero exit code.
    let mut corrupted = capture.clone();
    let w = corrupted["steps"][1]["after"]["window_bytes"]
        .as_u64()
        .unwrap();
    corrupted["steps"][1]["after"]["window_bytes"] = json!(w + 1);
    let bad_file = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(bad_file.as_file(), &corrupted).unwrap();
    let bad = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckHpcc.lean"])
        .arg(bad_file.path())
        .output()
        .unwrap();
    assert!(
        !bad.status.success(),
        "CheckHpcc.lean accepted a corrupted capture!"
    );
}
