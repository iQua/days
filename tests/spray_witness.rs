//! Real-run CI witness for R26 per-packet spraying (`[routing] policy = "Spray"`).
//!
//! Captures unedited Scalar runs covering:
//! 1. Non-power-of-two fanout on k=6 FatTree (`width=3, m=9`, 2 full epochs = 18 packets)
//!    and SpectrumX Rail (`psws=3, m=3`, 2 full epochs = 6 packets) in `permute` mode,
//! 2. All paths penalized (`fifo_count == entropy_count == 3`) in `feedback` mode triggering
//!    saturation bypass (`is_saturated == true`) and continuing to emit packets through a cut,
//! 3. Lossy Selective RoCE (`R25`) retry across an unedited mid-run checkpoint cut, advancing
//!    `send_ordinal` past the segment count and matching the uninterrupted run byte-for-byte.
//!
//! Validates every cut through `days_executor::validate`, checks the capture against the Lean
//! kernel witness (`tests/CheckSpray.lean`), and verifies 5 negative corruptions are rejected.
//! LeanGuard CSV replay (`days_mechanisms_check spray`) is tested in `tests/leanguard_run_days.rs`.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::{
    Backend, FifoTransitionKind, FlowGeneratorKind, MechanismTransitionRecord, ObservationMode,
    PacketKind, RunResult, SimulationImage, SprayImage, run_scalar_with_observations, validate,
};
use serde_json::{Value, json};

fn lower_temp(name: &str, toml: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("spray_witness_{name}_{}.toml", std::process::id()));
    fs::write(&path, toml).expect("write temporary scenario TOML");
    let img = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .unwrap_or_else(|e| panic!("witness scenario `{name}` failed to lower: {e}"));
    let _ = fs::remove_file(&path);
    img
}

fn checkpoint_from(original: &SimulationImage, cut: &RunResult) -> SimulationImage {
    let spray = original.spray.as_deref().map(|orig| {
        let state = cut
            .spray
            .as_deref()
            .expect("spray run result must carry SprayRunState");
        Box::new(SprayImage {
            config: orig.config,
            fabric: orig.fabric.clone(),
            flows: state.flows.clone(),
            packet_choices: state.packet_choices.clone(),
        })
    });
    SimulationImage {
        stop_time_ns: original.stop_time_ns,
        nodes: original.nodes.clone(),
        host_states: cut.host_states.clone(),
        switch_states: cut.switch_states.clone(),
        flows: original.flows.clone(),
        initial_packets: cut.resident_packets.clone(),
        links: original.links.clone(),
        channels: original.channels.clone(),
        initial_events: cut.pending_events.clone(),
        seed: original.seed,
        stage_joins: original.stage_joins.clone(),
        seeded_all_to_alls: original.seeded_all_to_alls.clone(),
        stage_streams: original.stage_streams.clone(),
        spray,
    }
}

/// The lowered spray link table and the endpoints of every image link, by link ID. Switches are
/// named by physical switch ID and hosts by host slot, as in the proof.
fn fabric_capture(image: &SimulationImage) -> Value {
    let fabric = &image.spray.as_deref().unwrap().fabric;
    let endpoint = |id: days_executor::NodeId| -> [u64; 2] {
        let node = &image.nodes[id.0 as usize];
        assert_eq!(node.id, id);
        match node.kind {
            days_executor::NodeKind::Host => [0, u64::from(node.state_slot)],
            days_executor::NodeKind::Switch => [
                1,
                image.switch_states[node.state_slot as usize].physical_switch,
            ],
        }
    };
    let ids = |links: &[days_executor::LinkId]| links.iter().map(|l| l.0).collect::<Vec<u64>>();
    let endpoints: Vec<[u64; 4]> = image
        .links
        .iter()
        .enumerate()
        .map(|(index, link)| {
            assert_eq!(link.id.0, index as u64);
            let ([a, i], [b, j]) = (endpoint(link.source), endpoint(link.target));
            [a, i, b, j]
        })
        .collect();
    json!({
        "rail": fabric.kind == days_executor::SprayFabricKind::Rail,
        "paramA": fabric.param_a,
        "paramB": fabric.param_b,
        "hostSwitch": fabric.host_switch,
        "hostUplink": ids(&fabric.host_uplink),
        "hostDownlink": ids(&fabric.host_downlink),
        "linkA": ids(&fabric.link_a),
        "linkB": ids(&fabric.link_b),
        "linkC": ids(&fabric.link_c),
        "linkD": ids(&fabric.link_d),
        "endpoints": endpoints,
    })
}

fn run_checker(capture: &Value) -> std::process::Output {
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), capture).unwrap();
    Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckSpray.lean"])
        .arg(input.path())
        .output()
        .unwrap()
}

/// A single lossless pair sends each segment once. Read paths from the queues,
/// then match replies to sends by the trigger in the selective ACK header.
fn reply_capture() -> Value {
    let image = lower_temp("replies", include_str!("sprayed_pair.toml"));
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let spray = run.spray.as_ref().unwrap();
    let mut paths = BTreeMap::new();
    for record in &run.diagnostics.as_ref().unwrap().mechanism_transitions {
        let MechanismTransitionRecord::Fifo(row) = record else {
            continue;
        };
        if row.kind == FifoTransitionKind::Enqueue {
            let slot = image.nodes[row.node.0 as usize].state_slot;
            let switch = image.switch_states[slot as usize].physical_switch;
            paths
                .entry(row.packet.payload)
                .or_insert_with(Vec::new)
                .push(switch);
        }
    }
    let mut sends = BTreeMap::new();
    let mut replies = BTreeMap::new();
    for packet in &run.observed_packets {
        let choice = spray
            .observed_choices
            .iter()
            .find(|p| p.payload == packet.id)
            .unwrap();
        let path = &paths[&packet.id];
        let (rows, ordinal) = match packet.kind {
            PacketKind::RoceData(data) => (&mut sends, data.psn / 1000),
            PacketKind::RoceSelectiveAck(ack) => (
                &mut replies,
                (ack.acknowledgment / 1000)
                    .checked_add_signed(i64::from(ack.trigger_offset))
                    .unwrap(),
            ),
            other => panic!("unexpected packet {other:?}"),
        };
        assert!(rows.insert(ordinal, (choice.value, path)).is_none());
    }
    assert_eq!((sends.len(), replies.len()), (8, 8));
    for (ordinal, (choice, path)) in &sends {
        let (echo, back) = replies[ordinal];
        assert_eq!(*choice, echo);
        assert_eq!(path.len(), 5);
        assert!(path.iter().rev().eq(back.iter()));
    }
    json!({
        "seed": image.seed,
        "flowKey": spray.flows[0].flow_key,
        "choices": sends.values().map(|(v,_)| v).collect::<Vec<_>>(),
        "echoes": replies.values().map(|(v,_)| v).collect::<Vec<_>>(),
        "sendPaths": sends.values().map(|(_,p)| p).collect::<Vec<_>>(),
        "replyPaths": replies.values().map(|(_,p)| p).collect::<Vec<_>>()
    })
}

fn capture() -> Value {
    // 1) Non-power-of-two fanout: k=6 FatTree (width=3, m=9) over 2 full epochs (18 packets)
    //    and SpectrumX Rail (asws=4, psws=3, m=3) over 2 full epochs (6 packets).
    let k6_toml = r#"
seed = 42
duration = 0.001

[topology]
category = "FatTree"
[topology.fat_tree]
k = 6
hosts_per_edge = 1

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 100

[routing]
policy = "Spray"
spray = "permute"

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 3]]

[flow.traffic]
initial_delay = 0.0
size = 18000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let img_k6 = lower_temp("k6_permute", k6_toml);
    let run_k6 = run_scalar_with_observations(&img_k6, None, ObservationMode::Full).unwrap();
    assert_eq!(run_k6.summary.received_packets, 18);
    let spray_k6 = img_k6.spray.as_deref().unwrap();
    let sf_k6 = &spray_k6.flows[0];
    let src_sw_k6 = u64::from(spray_k6.fabric.host_switch[sf_k6.src_slot as usize]);
    let dst_sw_k6 = u64::from(spray_k6.fabric.host_switch[sf_k6.dst_slot as usize]);

    // Map every core switch (36..45) departure of each payload to its rank = core_id - 36.
    // On k=6 (leaves=18, width=3), core(g, c) has physical_switch = 36 + g*3 + c = 36 + rank.
    let mut node_to_phys_sw: BTreeMap<u64, u64> = BTreeMap::new();
    for node in &img_k6.nodes {
        if node.kind == days_executor::NodeKind::Switch {
            let phys = img_k6.switch_states[node.state_slot as usize].physical_switch;
            node_to_phys_sw.insert(node.id.0, phys);
        }
    }
    let diag_k6 = run_k6.diagnostics.as_ref().unwrap();
    // Order packets by source host departure time (`run_k6.departures`), and map every
    // core switch (physical_switch 36..45) arrival from `diag_k6.aqm_transitions` to its rank.
    let mut first_dep: BTreeMap<u64, u64> = BTreeMap::new();
    for dep in &run_k6.departures {
        first_dep
            .entry(dep.payload.0)
            .and_modify(|t| *t = (*t).min(dep.time_ns))
            .or_insert(dep.time_ns);
    }
    let mut sourced_order: Vec<(u64, u64)> =
        first_dep.into_iter().map(|(pid, t)| (t, pid)).collect();
    let mut payload_rank: BTreeMap<u64, u64> = BTreeMap::new();
    for rec in &diag_k6.mechanism_transitions {
        if let MechanismTransitionRecord::Fifo(fifo) = rec {
            if fifo.kind == FifoTransitionKind::Enqueue {
                if let Some(&phys) = node_to_phys_sw.get(&fifo.node.0) {
                    if (36..45).contains(&phys) {
                        payload_rank.insert(fifo.packet.payload.0, phys - 36);
                    }
                }
            }
        }
    }
    sourced_order.sort_unstable();
    let observed_ranks: Vec<u64> = sourced_order
        .iter()
        .map(|(_, pid)| *payload_rank.get(pid).expect("core arrival for payload"))
        .collect();
    assert_eq!(observed_ranks.len(), 18);
    let mut core_hits = vec![0_u64; 9];
    for &r in &observed_ranks {
        core_hits[r as usize] += 1;
    }
    assert_eq!(core_hits, vec![2_u64; 9]);

    let rail_toml = r#"
seed = 77
duration = 0.001

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 4
nics_per_asw = 1
psws = 3
gpu_type = "H100"
nic_rate_bps = 10000000000
uplink_rate_bps = 10000000000
nvlink_rate_bps = 400000000000
link_delay_ns = 100
nvlink_delay_ns = 25

[switch]
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[routing]
policy = "Spray"
spray = "permute"

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 4]]

[flow.traffic]
initial_delay = 0.0
size = 6000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let img_rail = lower_temp("rail_permute", rail_toml);
    let run_rail = run_scalar_with_observations(&img_rail, None, ObservationMode::Full).unwrap();
    assert_eq!(run_rail.summary.received_packets, 6);
    let spray_rail = img_rail.spray.as_deref().unwrap();
    let sf_rail = &spray_rail.flows[0];
    let asws = u64::from(spray_rail.fabric.param_a);
    let psws = u64::from(spray_rail.fabric.param_b);
    let mut rail_sw_map: BTreeMap<u64, u64> = BTreeMap::new();
    for node in &img_rail.nodes {
        if node.kind == days_executor::NodeKind::Switch {
            let phys = img_rail.switch_states[node.state_slot as usize].physical_switch;
            rail_sw_map.insert(node.id.0, phys);
        }
    }
    let diag_rail = run_rail.diagnostics.as_ref().unwrap();
    let mut rail_first_dep: BTreeMap<u64, u64> = BTreeMap::new();
    for dep in &run_rail.departures {
        rail_first_dep
            .entry(dep.payload.0)
            .and_modify(|t| *t = (*t).min(dep.time_ns))
            .or_insert(dep.time_ns);
    }
    let mut rail_order: Vec<(u64, u64)> = rail_first_dep
        .into_iter()
        .map(|(pid, t)| (t, pid))
        .collect();
    let mut rail_rank: BTreeMap<u64, u64> = BTreeMap::new();
    for rec in &diag_rail.mechanism_transitions {
        if let MechanismTransitionRecord::Fifo(fifo) = rec {
            if fifo.kind == FifoTransitionKind::Enqueue {
                if let Some(&phys) = rail_sw_map.get(&fifo.node.0) {
                    if phys >= asws && phys < asws + psws {
                        rail_rank.insert(fifo.packet.payload.0, phys - asws);
                    }
                }
            }
        }
    }
    rail_order.sort_unstable();
    let rail_observed_ranks: Vec<u64> = rail_order
        .iter()
        .map(|(_, pid)| *rail_rank.get(pid).expect("PSW arrival for payload"))
        .collect();
    assert_eq!(rail_observed_ranks.len(), 6);

    // 2) Feedback mode with all paths penalized (fifo_count == 3 of E=3) triggering saturation
    //    bypass and still completing all sends across an unedited cut.
    let fb_toml = include_str!("fixtures/spray_feedback.toml");
    let img_fb = lower_temp("feedback_sat", fb_toml);
    let full_fb = run_scalar_with_observations(&img_fb, None, ObservationMode::Summary).unwrap();
    assert_eq!(full_fb.summary.received_packets, 80);

    // All three choices are penalized with another ECN echo in flight.
    let fb_cut_time = 15_000_u64;
    let cut_fb =
        run_scalar_with_observations(&img_fb, Some(fb_cut_time), ObservationMode::Summary).unwrap();
    assert!(
        cut_fb.resident_packets.iter().any(|packet| {
            matches!(packet.kind, PacketKind::RoceSelectiveAck(ack) if ack.ce_echo)
        })
    );
    let cut_fb_img = checkpoint_from(&img_fb, &cut_fb);
    validate(&cut_fb_img, Backend::Scalar).expect("feedback cut validates");
    let resumed_fb =
        run_scalar_with_observations(&cut_fb_img, None, ObservationMode::Summary).unwrap();
    assert_eq!(resumed_fb.host_states, full_fb.host_states);
    assert_eq!(resumed_fb.switch_states, full_fb.switch_states);
    assert_eq!(resumed_fb.spray, full_fb.spray);

    let cut_fb_spray = cut_fb.spray.as_deref().unwrap();
    let (sat_flow_idx, sat_sf) = cut_fb_spray
        .flows
        .iter()
        .enumerate()
        .find(|(_, f)| f.feedback.as_ref().is_some_and(|fb| fb.fifo_count == 3))
        .expect("expected a flow with all 3 EVs penalized at feedback cut");
    let sat_fb = sat_sf.feedback.as_ref().unwrap();
    let full_fb_spray = full_fb.spray.as_deref().unwrap();
    let sat_final_ord = full_fb_spray.flows[sat_flow_idx].send_ordinal;
    assert!(
        sat_final_ord > sat_sf.send_ordinal,
        "flow must continue sending via saturation bypass after all 3 EVs are penalized"
    );

    // 3) Lossy Selective RoCE retry across an unedited checkpoint cut.
    let retry_toml = r#"
seed = 202
duration = 0.002

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 4
nics_per_asw = 1
psws = 3
gpu_type = "H100"
nic_rate_bps = 10000000000
uplink_rate_bps = 10000000000
nvlink_rate_bps = 400000000000
link_delay_ns = 100
nvlink_delay_ns = 25

[switch]
capacity = 2
discipline = "FIFO"
drop = "TailDrop"

[routing]
policy = "Spray"
spray = "feedback"
entropy_count = 3
hold_ns = 10000
saturated_pct = 67

[[flow]]
flow_type = "RoCE"
graph = [[0, 4]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 8000
ack_every_packets = 1
duplicate_ack = true
ack_size_bytes = 64

[[flow]]
flow_type = "RoCE"
graph = [[1, 4]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 8000
ack_every_packets = 1
duplicate_ack = true
ack_size_bytes = 64

[[flow]]
flow_type = "RoCE"
graph = [[2, 4]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 8000
ack_every_packets = 1
duplicate_ack = true
ack_size_bytes = 64
"#;
    let img_retry = lower_temp("roce_retry", retry_toml);
    let full_retry =
        run_scalar_with_observations(&img_retry, None, ObservationMode::Summary).unwrap();
    let retry_cut_time = 10_000_u64;
    let cut_retry =
        run_scalar_with_observations(&img_retry, Some(retry_cut_time), ObservationMode::Summary)
            .unwrap();
    let cut_retry_img = checkpoint_from(&img_retry, &cut_retry);
    validate(&cut_retry_img, Backend::Scalar).expect("retry cut validates");
    let resumed_retry =
        run_scalar_with_observations(&cut_retry_img, None, ObservationMode::Summary).unwrap();
    assert_eq!(resumed_retry.host_states, full_retry.host_states);
    assert_eq!(resumed_retry.switch_states, full_retry.switch_states);
    assert_eq!(resumed_retry.spray, full_retry.spray);

    let cut_retry_spray = cut_retry.spray.as_deref().unwrap();
    let full_retry_spray = full_retry.spray.as_deref().unwrap();
    let cut_ordinals: Vec<u64> = cut_retry_spray
        .flows
        .iter()
        .map(|f| f.send_ordinal)
        .collect();
    let final_ordinals: Vec<u64> = full_retry_spray
        .flows
        .iter()
        .map(|f| f.send_ordinal)
        .collect();

    let final_acked: Vec<u64> = full_retry
        .host_states
        .iter()
        .flat_map(|host| &host.generators)
        .map(|generator| match &generator.kind {
            FlowGeneratorKind::Roce(sender) => sender.snd_una,
            _ => unreachable!("RoCE flows only"),
        })
        .collect();

    json!({
        "replyRun": reply_capture(),
        "fatTree": fabric_capture(&img_k6),
        "rail": fabric_capture(&img_rail),
        "permuteRun": {
            "seed": img_k6.seed,
            "flowKey": sf_k6.flow_key,
            "k": 6,
            "srcSw": src_sw_k6,
            "dstSw": dst_sw_k6,
            "candidateCount": 9,
            "observedRanks": observed_ranks,
            "coreHits": core_hits,
            "railSeed": img_rail.seed,
            "railFlowKey": sf_rail.flow_key,
            "railAsws": asws,
            "railPsws": psws,
            "railSrcSw": u64::from(spray_rail.fabric.host_switch[sf_rail.src_slot as usize]),
            "railDstSw": u64::from(spray_rail.fabric.host_switch[sf_rail.dst_slot as usize]),
            "railObservedRanks": rail_observed_ranks,
        },
        "feedbackCut": {
            "cutTimeNs": fb_cut_time,
            "entropyCount": 3,
            "holdNs": 10000,
            "saturatedPct": 100,
            "flowId": sat_flow_idx as u64,
            "cutOrdinal": sat_sf.send_ordinal,
            "cutCursor": sat_fb.cursor,
            "cutFifoCount": u64::from(sat_fb.fifo_count),
            "cutBlockedUntil": sat_fb.blocked_until,
            "cutPrev": sat_fb.fifo_prev,
            "cutNext": sat_fb.fifo_next,
            "cutHead": sat_fb.fifo_head,
            "cutTail": sat_fb.fifo_tail,
            "finalOrdinal": sat_final_ord,
            "finalReceivedPackets": full_fb.summary.received_packets as u64,
        },
        "retryCut": {
            "cutTimeNs": retry_cut_time,
            "cutDroppedPackets": cut_retry.summary.dropped_packets as u64,
            "cutLiveChoices": cut_retry_spray.packet_choices.len() as u64,
            "cutOrdinals": cut_ordinals,
            "finalDroppedPackets": full_retry.summary.dropped_packets as u64,
            "finalReceivedPackets": full_retry.summary.received_packets as u64,
            "finalOrdinals": final_ordinals,
            "finalAckedBytes": final_acked,
        },
    })
}

#[test]
fn replies_and_retries_across_cuts() {
    let capture = capture();
    println!(
        "replies={} retry={}",
        capture["replyRun"], capture["retryCut"]
    );
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn spray_witness() {
    let capture = capture();
    println!("capture={capture}");

    let expected = "PASS spray witness: non-power-of-two fanout, all-paths-penalized saturation bypass, and retry across cut";
    let result = run_checker(&capture);
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success() && stdout.lines().any(|line| line == expected),
        "positive witness failed:\n{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");

    // 5) Negative corruption checks: every corrupted capture must be rejected by CheckSpray.lean!
    let mut bad_rank = capture.clone();
    bad_rank["permuteRun"]["observedRanks"][0] =
        json!((capture["permuteRun"]["observedRanks"][0].as_u64().unwrap() + 1) % 9);
    let r1 = run_checker(&bad_rank);
    assert!(
        !r1.status.success(),
        "corrupted non-power-of-two permute rank must be rejected"
    );

    let mut bad_sat = capture.clone();
    bad_sat["feedbackCut"]["cutFifoCount"] = json!(2);
    let r2 = run_checker(&bad_sat);
    assert!(
        !r2.status.success(),
        "corrupted all-paths-penalized fifo_count must be rejected"
    );

    let mut bad_retry = capture.clone();
    bad_retry["retryCut"]["finalOrdinals"][0] =
        json!(bad_retry["retryCut"]["finalOrdinals"][0].as_u64().unwrap() + 1);
    let r3 = run_checker(&bad_retry);
    assert!(
        !r3.status.success(),
        "corrupted post-cut retry ordinal must be rejected"
    );

    let mut bad_link = capture.clone();
    let link = &mut bad_link["rail"]["linkA"][4];
    *link = json!(link.as_u64().unwrap() + 1);
    let r4 = run_checker(&bad_link);
    assert!(
        !r4.status.success(),
        "a corrupted link table entry must be rejected"
    );
    let mut bad_reply = capture.clone();
    bad_reply["replyRun"]["replyPaths"][0][2] = json!(999);
    assert!(
        !run_checker(&bad_reply).status.success(),
        "a different core on the reply must be rejected"
    );
    println!("PASS spray negative corruption checks: 5 of 5 rejected");
}
