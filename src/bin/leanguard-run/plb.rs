//! PLB certificates use the route taken by each packet, including replies.
//! Fixed-route ECMP manifests cannot represent moves in the middle of a flow.

use std::collections::BTreeMap;

use days_executor::{
    ArrivalDisposition, FlowGeneratorKind, MechanismTransitionRecord, NodeKind, PacketKind,
    RunResult, SWIFT_Q16, ScalarCertificateCapture, SimulationImage, SprayFabricKind,
    SwiftTransitionKind, swift,
};
use serde::Serialize;

#[derive(Default, Serialize)]
struct Row {
    kind: &'static str,
    flow_id: u64,
    seed: u64,
    semantic_seed: u64,
    src_host: u64,
    dst_host: u64,
    src_sw: u32,
    dst_sw: u32,
    fabric: &'static str,
    param_a: u32,
    param_b: u32,
    mtu_bytes: u64,
    total_bytes: u64,
    multiplier_q16: u32,
    threshold_q16: u32,
    attempts: u32,
    time_ns: u64,
    payload: u64,
    t1_ns: u64,
    label: u32,
    switch_path: String,
    complete: bool,
    feedback: &'static str,
    acknowledgment: u64,
    fcwnd_q16: u64,
    ncwnd_q16: u64,
    delay_ns: u64,
    target_ns: u64,
    acked: u32,
    congested: u32,
    rounds: u32,
    moves: u64,
}

pub(super) fn certificate(
    image: &SimulationImage,
    result: &RunResult,
    capture: &ScalarCertificateCapture,
) -> Result<String, String> {
    let plan = image.spray.as_ref().ok_or("missing route table")?;
    let run = result.spray.as_ref().ok_or("missing final route table")?;
    let fabric = &plan.fabric;
    let mut senders = BTreeMap::new();
    let mut csv = csv::Writer::from_writer(Vec::new());
    let mut write = |row: Row| csv.serialize(row).map_err(|e| e.to_string());
    for g in image.host_states.iter().flat_map(|h| &h.generators) {
        let flow = &plan.flows[g.flow.0 as usize];
        let Some(plb) = &flow.plb else { continue };
        let FlowGeneratorKind::Swift(sender) = g.kind else {
            return Err("the PLB certificate does not support Falcon senders".into());
        };
        let table = swift::build_scale_table(
            sender.min_cwnd_q16,
            sender.max_cwnd_packets * SWIFT_Q16,
            sender.flow_scale_ns,
        );
        senders.insert(g.flow, (sender, table));
        write(Row {
            kind: "flow",
            flow_id: g.flow.0,
            seed: image.seed,
            semantic_seed: g.rng_state,
            src_host: plb.src_host,
            dst_host: plb.dst_host,
            src_sw: fabric.host_switch[flow.src_slot as usize],
            dst_sw: fabric.host_switch[flow.dst_slot as usize],
            fabric: match fabric.kind {
                SprayFabricKind::FatTree => "fat_tree",
                SprayFabricKind::Rail => "rail",
            },
            param_a: fabric.param_a,
            param_b: fabric.param_b,
            mtu_bytes: sender.mtu_bytes,
            total_bytes: sender.total_bytes,
            multiplier_q16: plb.config.target_multiplier_q16,
            threshold_q16: plb.config.congestion_threshold_q16,
            attempts: plb.config.attempt_threshold,
            ..Row::default()
        })?;
    }

    // Capture the actual path. A drop or an exclusive cut can end it at any hop.
    let mut paths = BTreeMap::new();
    for a in &capture.ecmp_remote_arrivals {
        if !senders.contains_key(&a.flow) {
            continue;
        }
        let (path, complete) = paths
            .entry(a.payload)
            .or_insert_with(|| (Vec::new(), false));
        let node = image.nodes[a.remote_target_lp.0 as usize];
        if node.kind == NodeKind::Switch {
            path.push(
                image.switch_states[node.state_slot as usize]
                    .physical_switch
                    .to_string(),
            );
        } else {
            *complete = matches!(
                a.disposition,
                ArrivalDisposition::Delivered | ArrivalDisposition::Feedback
            );
        }
    }
    let packets: BTreeMap<_, _> = result
        .resident_packets
        .iter()
        .chain(result.observed_packets.iter())
        .map(|p| (p.id, p.kind))
        .collect();
    let labels: BTreeMap<_, _> = run
        .packet_choices
        .iter()
        .chain(&run.observed_choices)
        .map(|c| (c.payload, c.value))
        .collect();
    let diagnostics = result
        .diagnostics
        .as_ref()
        .ok_or("missing Swift transitions")?;
    for record in &diagnostics.mechanism_transitions {
        let MechanismTransitionRecord::Swift(t) = record else {
            continue;
        };
        let Some((sender, table)) = senders.get_mut(&t.flow) else {
            continue;
        };
        let kind = match t.kind {
            SwiftTransitionKind::Frame => "send",
            SwiftTransitionKind::Data if t.payload.is_some() => "reply",
            SwiftTransitionKind::Ack
            | SwiftTransitionKind::Nack
            | SwiftTransitionKind::ResourceNack => "receive",
            _ => continue,
        };
        let id = t.payload.ok_or("missing Swift packet ID")?;
        let p = *packets.get(&id).ok_or("missing Swift packet")?;
        let mut row = Row {
            kind,
            flow_id: t.flow.0,
            time_ns: t.key.time_ns,
            payload: id.0,
            label: *labels.get(&id).ok_or("missing PLB label")?,
            ..Row::default()
        };
        match p {
            PacketKind::SwiftData(h) => row.t1_ns = h.t1_ns,
            PacketKind::SwiftAck(h)
            | PacketKind::SwiftNack(h)
            | PacketKind::SwiftResourceNack(h) => {
                row.t1_ns = h.t1_ns;
                row.acknowledgment = h.acknowledgment;
                row.feedback = match p {
                    PacketKind::SwiftAck(_) => "ack",
                    PacketKind::SwiftNack(_) => "nack",
                    _ => "resource",
                };
            }
            _ => return Err("unexpected PLB packet".into()),
        }
        if kind == "receive" {
            row.fcwnd_q16 = t.fcwnd_before_q16;
            row.ncwnd_q16 = t.ncwnd_before_q16;
            row.delay_ns = t.smoothed_delay_ns;
            sender.fcwnd_q16 = row.fcwnd_q16;
            row.target_ns = swift::fabric_delay_target(sender, table);
        } else if let Some((path, complete)) = paths.remove(&id) {
            row.switch_path = path.join(";");
            row.complete = complete;
        }
        write(row)?;
    }
    for flow in senders.keys() {
        let state = run.flows[flow.0 as usize]
            .plb
            .as_ref()
            .ok_or("missing PLB state")?
            .state;
        write(Row {
            kind: "end",
            flow_id: flow.0,
            acked: state.acked,
            congested: state.congested,
            rounds: state.congested_rounds,
            moves: state.moves,
            ..Row::default()
        })?;
    }
    String::from_utf8(csv.into_inner().map_err(|e| e.to_string())?).map_err(|e| e.to_string())
}
