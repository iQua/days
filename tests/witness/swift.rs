use days_executor::{
    Backend, FlowGeneratorKind, FlowGeneratorState, GeneratorStatus, MechanismTransitionRecord,
    ObservationMode, PacketKind, RunResult, SimulationImage, SwiftAckHeader, SwiftGenerator,
    SwiftTransitionKind, SwiftTransitionRecord, run_scalar_with_observations,
    time::serialization_time_ns, validate,
};
use serde_json::{Value, json};

pub fn cut(image: &SimulationImage, exclusive_horizon_ns: u64) -> RunResult {
    let run =
        run_scalar_with_observations(image, Some(exclusive_horizon_ns), ObservationMode::Summary)
            .expect("prefix cut succeeds");
    let mut resumed = SimulationImage {
        host_states: run.host_states.clone(),
        switch_states: run.switch_states.clone(),
        initial_packets: run.resident_packets.clone(),
        initial_events: run.pending_events.clone(),
        ..image.clone()
    };
    if let Some(plan) = &mut resumed.spray {
        let state = run.spray.as_ref().expect("checkpoint retains path choices");
        plan.flows.clone_from(&state.flows);
        plan.packet_choices.clone_from(&state.packet_choices);
    }
    validate(&resumed, Backend::Scalar).expect("cut image must validate");
    run
}

pub fn swift_records(run: &RunResult) -> Vec<SwiftTransitionRecord> {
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

pub fn sender_json(gen: &FlowGeneratorState) -> Value {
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

pub fn ack_header_json(h: SwiftAckHeader) -> Value {
    json!({
        "acknowledgment": h.acknowledgment,
        "t1_ns": h.t1_ns,
        "meta_word": h.meta,
    })
}

/// The end of a frame that the sender starts at `start_ns`. The card looks at its turn as of then.
pub fn frame_end_ns(image: &SimulationImage, start_ns: u64, bytes: u64) -> u64 {
    let source = image.flows[0].source;
    let link = image
        .links
        .iter()
        .find(|link| link.source == source)
        .expect("the source host has a link");
    start_ns + serialization_time_ns(bytes, link.rate_bps).unwrap()
}

pub fn ack_step(
    image: &SimulationImage,
    recs: &[SwiftTransitionRecord],
    rec: &SwiftTransitionRecord,
    feedback_kind: u64,
    before: &RunResult,
    after: &RunResult,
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
