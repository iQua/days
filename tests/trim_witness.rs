//! A real low-queue refusal, high service, mark at service and selective reply.
#[path = "support/pfc_role.rs"]
mod pfc_role;

use days::scenario::compile_config;
use days_executor::{
    AqmTransitionAction as Action, ArrivalDisposition, EventKind, ObservationMode, PacketKind,
    RoceNackReason, run_scalar_with_observations, run_scalar_with_witnesses,
};
use pfc_role::{descriptor, dispatches, packet};
use serde_json::json;

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn trim_and_mark_at_service() {
    let config = include_str!("../configs/roce/trim.toml")
        .replace("capacity = 1", "capacity = 0")
        .replace(
            "[switch.trim]",
            r#"ecn_capacity_bytes = 8192
ecn = { kmin_bytes = 4096, kmax_bytes = 4096, pmax = 1.0 }
ecn_mark = "departure"
[switch.trim]"#,
        );
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), config).unwrap();
    let image = compile_config(file.path()).unwrap();
    let trim = image.trim_config().unwrap();
    let facts = days_executor::validate::trim::facts(&image);
    assert_eq!(days_executor::trim::refusal(&facts, &trim), None);
    let run = |cut| run_scalar_with_observations(&image, cut, ObservationMode::Full).unwrap();
    let result = run(None);
    let mut rows = result.diagnostics.unwrap().aqm_transitions;
    rows.sort_by_key(|r| r.key);
    let first = |a| rows.iter().find(|r| r.action == a).unwrap();
    let cut = first(Action::Trim);
    let before = run(Some(cut.key.time_ns));
    let (busy, trace) = run_scalar_with_witnesses(&image, Some(cut.key.time_ns + 1)).unwrap();
    let events = dispatches(&trace.events, cut.node.0, cut.key.time_ns);
    let trigger = events.iter().find(|e| e.key() == cut.key).unwrap();
    assert_eq!(trigger.payload, cut.payload.0);
    let port = image.nodes[cut.node.0 as usize].state_slot as usize;
    let initial = &before.switch_states[port].queues[cut.queue_id as usize];
    let queue = &busy.switch_states[port].queues[cut.queue_id as usize];
    assert_eq!(queue.in_service, Some(cut.payload));
    assert!(initial.queue.is_empty());
    assert!(initial.in_service.is_none());
    let same_time: Vec<_> = result
        .arrivals
        .iter()
        .filter(|entry| {
            entry.time_ns == cut.key.time_ns
                && (entry.payload == cut.payload || queue.queue.contains(&entry.payload))
        })
        .map(|entry| (entry.payload, entry.disposition))
        .collect();
    let mut ordered: Vec<_> = queue
        .queue
        .iter()
        .map(|&id| (id, ArrivalDisposition::Admitted))
        .collect();
    ordered.push((cut.payload, ArrivalDisposition::Trimmed));
    assert_eq!(same_time, ordered);
    assert!(initial.trim_state().unwrap().high.is_empty());
    assert!(queue.trim_state().unwrap().high.is_empty());
    assert_eq!(initial.trim_state().unwrap().trimmed_packets, 0);
    let current = packet(&busy, cut.payload.0);
    let original = result
        .observed_packets
        .iter()
        .find(|p| p.id == cut.payload)
        .unwrap();
    let PacketKind::RoceData(data) = original.kind else {
        panic!("lost original")
    };
    let PacketKind::RoceTrimmed(header) = current.kind else {
        panic!("no header")
    };
    let arrival = busy
        .pending_events
        .iter()
        .find(|e| e.kind == EventKind::RemoteArrival && e.payload == cut.payload)
        .unwrap();
    let dst = image.nodes[arrival.target.0 as usize].state_slot as usize;
    assert_eq!(
        descriptor(&image.flows[current.flow.0 as usize])["target"],
        arrival.target.0
    );
    let prior = run(Some(arrival.key.time_ns));
    let then = run(Some(arrival.key.time_ns + 1));
    let peer = prior.host_states[dst]
        .selective_receiver(current.flow)
        .unwrap();
    assert_eq!(
        then.host_states[dst].selective_receiver(current.flow),
        Some(peer)
    );
    let seen: Vec<_> = result
        .arrivals
        .iter()
        .filter(|row| row.payload == cut.payload && row.disposition == ArrivalDisposition::Trimmed)
        .map(|row| row.time_ns)
        .collect();
    assert_eq!(seen, [cut.key.time_ns, arrival.key.time_ns]);
    let nack = then
        .observed_packets
        .iter()
        .find_map(|p| match p.kind {
            PacketKind::RoceSelectiveNack(h)
                if p.flow == current.flow && h.acknowledgment == header.psn =>
            {
                Some(h)
            }
            _ => None,
        })
        .unwrap();
    let marked = first(Action::Mark);
    let sent = run(Some(marked.key.time_ns + 1));
    let low = &sent.switch_states[port].queues[cut.queue_id as usize];
    assert_eq!(marked.node, cut.node);
    assert_eq!(marked.queue_id, cut.queue_id);
    assert_eq!(low.in_service, Some(marked.payload));
    assert_eq!(queue.queue.front().copied(), Some(marked.payload));
    assert!(packet(&sent, marked.payload.0).ecn_marked);
    assert!(
        low.queue
            .iter()
            .copied()
            .eq(queue.queue.iter().skip(1).copied())
    );
    let p = cut.policy;
    let decisions = [Action::Trim, Action::Mark, Action::Enqueue].map(|a| {
        let r = first(a);
        assert_eq!(p, r.policy);
        assert!(
            result
                .observed_packets
                .iter()
                .find(|x| x.id == r.payload)
                .unwrap()
                .kind
                .is_data()
        );
        [
            r.key.time_ns,
            r.key.phase as u64,
            r.node.0,
            r.queue_id,
            r.payload.0,
            r.queued_bytes_before,
            r.packet_size_bytes,
            u64::from(r.ecn_before),
            u64::from(r.ecn_after),
        ]
    });
    let waiting: Vec<_> = queue
        .queue
        .iter()
        .map(|id| {
            let p = packet(&busy, id.0);
            assert!(matches!(p.kind, PacketKind::RoceData(_)));
            [p.id.0, p.size_bytes, u64::from(p.ecn_marked)]
        })
        .collect();
    let capture = json!({
        "seed": image.seed,
        "origin": [cut.key.origin_node.0, cut.key.origin_seq],
        "policy": [p.capacity_bytes, p.kmin_bytes, p.kmax_bytes, p.pmax_numerator, p.pmax_denominator],
        "limits": [trim.size_bytes, trim.trimmed_capacity_bytes, trim.control_capacity_bytes],
        "facts": [facts.lossless as u8, facts.weighted_fair as u8, facts.dcqcn as u8,
            facts.unlimited_data as u8, facts.ramp_capacity_bytes.unwrap(),
            facts.smallest_trimmable_bytes.unwrap(), facts.largest_data_bytes, facts.largest_control_bytes],
        "rows": decisions,
        "waiting": waiting,
        "high": [initial.trim_state().unwrap().high_bytes, queue.trim_state().unwrap().trimmed_packets,
            queue.queue.len(), arrival.key.time_ns],
        "data": [original.flow.0, original.size_bytes, data.psn, data.sent_time_ns, data.retransmission as u8, original.ecn_marked as u8],
        "header": [current.flow.0, current.size_bytes, header.psn, header.sent_time_ns, header.retransmission as u8,
            current.ecn_marked as u8, header.last_hop as u8],
        "peer": [peer.total_bytes, peer.mtu_bytes, peer.reorder_packets, peer.ack_size_bytes,
            peer.expected_ord, peer.expected_psn, peer.high_ord],
        "bits": peer.received,
        "nack": [nack.acknowledgment, nack.echoed_sent_time_ns, nack.acknowledged_bytes,
            nack.retransmission as u8, nack.ce_echo as u8, (nack.reason == RoceNackReason::TrimmedLastHop) as u8],
    });
    pfc_role::check(
        "../tests/CheckTrim.lean",
        "PASS 3 trim and departure decisions",
        &capture,
    );
}
