//! Bind the first TCP completion and its same-time peers to the Lean hot-loop projection.
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    EventKind, NodeKind, ObservationMode, PacketKind, RunResult, run_scalar_with_observations,
};
use serde_json::json;

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn tcp_completion_cut() {
    let image = compile_config("configs/benchmarks/evaluation/tcp_loss_k4.toml").unwrap();
    let at = |cut| run_scalar_with_observations(&image, Some(cut), ObservationMode::Full).unwrap();
    let before = at(117);
    let after = at(118);
    let node = image
        .nodes
        .iter()
        .find(|n| n.id == before.pending_events[0].target)
        .unwrap();
    assert_eq!(node.kind, NodeKind::Host);
    let snapshot = |run: &RunResult| {
        let host = &run.host_states[node.state_slot as usize];
        assert!(host.pfc.is_none());
        json!({
            "busy": host.in_service.map(|p| p.0),
            "queue": host.queue.iter().map(|p| p.0).collect::<Vec<_>>(),
            "ready": host.tx_ready_pending,
            "cursor": host.next_origin_seq,
            "departed": host.departed_packets,
            "count": run.summary.departed_packets,
            "bytes": run.summary.departed_bytes,
            "trace": run.departures.iter().map(|r| [r.payload.0, r.time_ns]).collect::<Vec<_>>(),
            "pending": run.pending_events.iter().map(|e| [
                e.key.time_ns, u64::from(e.key.phase), e.key.origin_node.0, e.key.origin_seq,
                e.target.0, e.kind as u64, e.payload.0
            ]).collect::<Vec<_>>(),
        })
    };
    let host = &before.host_states[node.state_slot as usize];
    let link = image
        .links
        .iter()
        .find(|link| link.id == host.egress_link)
        .unwrap();
    let packet = before
        .resident_packets
        .iter()
        .find(|packet| packet.id == host.queue[0])
        .unwrap();
    let channel = image
        .channels
        .iter()
        .find(|c| c.link == link.id && c.target == after.pending_events[32].target)
        .unwrap();
    assert_eq!(channel.event_kind, EventKind::RemoteArrival);
    let peer = image.nodes.iter().find(|n| n.id == channel.target).unwrap();
    assert_eq!(peer.kind, NodeKind::Switch);
    let descriptor = |id| {
        let p = before.resident_packets.iter().find(|p| p.id == id).unwrap();
        assert!(matches!(p.kind, PacketKind::TcpData(_)));
        assert!(!p.ecn_marked);
        [p.id.0, p.flow.0, p.size_bytes]
    };
    let capture = json!({
        "link": [link.id.0, link.source.0, link.target.0, link.rate_bps, link.propagation_ns],
        "size": packet.size_bytes,
        "channel": [channel.source.0, channel.target.0, channel.link.0, channel.min_delay_ns],
        "descriptors": [descriptor(host.in_service.unwrap()), descriptor(packet.id)],
        "target": node.id.0, "slot": node.state_slot,
        "before": snapshot(&before), "after": snapshot(&after),
    });
    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(input.as_file(), &capture).unwrap();
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "../tests/CheckDispatch.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "capture = {capture}\n{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    print!("{stdout}");
}
