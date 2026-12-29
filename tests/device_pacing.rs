//! Device pacing timers must match Scalar's dispatch and packet lifetime.

#![cfg(all(feature = "metal", target_vendor = "apple"))]

#[path = "../executor/tests/support/checkpoint_admission.rs"]
mod admission;

use days::scenario::compile_config;
use days_executor::{EventKind, PacketKind, PayloadId};

#[test]
fn metal_notify_stage_ignores_an_unrelated_data_timer() {
    // A notify is a Constant generator, but it is not a compute stage. Only its
    // StageNotify packet can fire it. A second Data timer has no owner.
    let mut image = compile_config("configs/rail/rail_mini_tcp_allgather.toml").unwrap();
    let mut packet = *image
        .initial_packets
        .iter()
        .find(|packet| packet.kind == PacketKind::StageNotify)
        .unwrap();
    let mut timer = *image
        .initial_events
        .iter()
        .find(|event| event.kind == EventKind::PacingTimer && event.payload == packet.id)
        .unwrap();
    let host = &mut image.host_states[image.nodes[timer.target.0 as usize].state_slot as usize];
    packet.kind = PacketKind::Data;
    packet.id = PayloadId::from_node_sequence(
        timer.target,
        image.nodes.len() as u64,
        host.next_payload_seq,
    )
    .unwrap();
    host.next_payload_seq += 1;
    timer.payload = packet.id;
    timer.key.time_ns = 0;
    timer.key.origin_seq = host.next_origin_seq;
    host.next_origin_seq += 1;
    image.initial_packets.push(packet);
    image.initial_packets.sort_by_key(|packet| packet.id);
    image.initial_events.insert(0, timer);
    admission::reject(&image, "PacingTimer has no matching generator");

    let fresh = compile_config("configs/rail/rail_mini_tcp_allgather.toml").unwrap();
    let prefix = admission::checkpoint(fresh, 5001);
    let notify = prefix
        .initial_events
        .iter()
        .find(|e| {
            e.kind == EventKind::PacingTimer
                && prefix
                    .initial_packets
                    .iter()
                    .any(|p| p.id == e.payload && p.kind == PacketKind::StageNotify)
        })
        .unwrap();
    let sent = admission::resume(&prefix, Some(notify.key.time_ns + 1));
    assert!(
        sent.pending_events
            .iter()
            .any(|e| e.kind == EventKind::RemoteArrival && e.payload == notify.payload)
    );
}
