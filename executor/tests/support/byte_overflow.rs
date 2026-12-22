//! A full byte queue facing a one-byte arrival at time zero.
#[allow(dead_code)]
#[path = "checkpoint_admission.rs"]
mod admission;

use days_executor::{
    Event, EventKey, EventKind, NodeId, PayloadId, RemoteChannel, SimulationImage, event_phase,
};

pub fn full_queue(mut image: SimulationImage) -> SimulationImage {
    for (link, channel) in image.links.iter_mut().zip(&mut image.channels) {
        link.rate_bps = u64::MAX;
        *channel = RemoteChannel::for_packet_link(*link, 1).unwrap();
    }
    let queue = &mut image.switch_states[0].queues[0];
    queue.queue.push_back(PayloadId(0));
    queue.tx_ready_pending = true;
    image.initial_events = vec![
        Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: NodeId(0),
                origin_seq: 1,
            },
            target: NodeId(1),
            kind: EventKind::RemoteArrival,
            payload: PayloadId(3),
        },
        Event {
            key: EventKey {
                time_ns: 1,
                phase: event_phase(EventKind::TxReady),
                origin_node: NodeId(1),
                origin_seq: 0,
            },
            target: NodeId(1),
            kind: EventKind::TxReady,
            payload: PayloadId(0),
        },
    ];
    image.switch_states[0].next_origin_seq = 1;
    admission::reject_ready(&image);

    // Keep the same arrival and waiting bytes. An earlier packet occupies
    // the egress until 1 ns, so the full queue can legally stay waiting.
    let mut earlier = image.initial_packets[1];
    earlier.id = PayloadId(6);
    image.initial_packets.push(earlier);
    image.host_states[0].next_payload_seq = 3;
    let switch = &mut image.switch_states[0];
    switch.queues[0].tx_ready_pending = false;
    switch.queues[0].in_service = Some(earlier.id);
    switch.next_origin_seq = 2;
    let complete = &mut image.initial_events[1];
    complete.kind = EventKind::TxComplete;
    complete.key.phase = event_phase(complete.kind);
    complete.payload = earlier.id;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: NodeId(1),
            origin_seq: 1,
        },
        target: NodeId(2),
        kind: EventKind::RemoteArrival,
        payload: earlier.id,
    });
    image.initial_events.sort_unstable_by_key(|event| event.key);
    image
}
