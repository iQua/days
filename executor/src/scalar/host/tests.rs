use super::super::run_scalar_events;
use crate::{Event, EventKey, EventKind, NodeId, NodeKind, ObservationMode, PayloadId};

/// `proofs/Proof/Dispatch/HostCompleteWitness.lean` replays the first and the last completion
/// through the model of the arm. A host's wake carries the completed payload: the port chooses its
/// next packet when it wakes.
#[test]
fn a_host_completion_wakes_with_the_completed_payload() {
    let mut image = crate::cpu::target_interleaved_outbox_image();
    image.stop_time_ns = 100;
    let mut seen = Vec::new();
    run_scalar_events(
        &image,
        None,
        ObservationMode::Full,
        |state, event, children| {
            let node = state.node_descriptor(event.target).unwrap();
            if (node.kind, event.kind) == (NodeKind::Host, EventKind::TxComplete) {
                let host = state.host_state(node).unwrap();
                assert_eq!(host.in_service, None);
                seen.push((
                    event,
                    children.to_vec(),
                    host.queue.iter().map(|id| id.0).collect::<Vec<_>>(),
                    (
                        host.tx_ready_pending,
                        host.next_origin_seq,
                        host.departed_packets,
                    ),
                ));
            }
        },
    )
    .unwrap();
    let event = |time_ns, phase, origin_seq, kind, payload| Event {
        key: EventKey {
            time_ns,
            phase,
            origin_node: NodeId(0),
            origin_seq,
        },
        target: NodeId(0),
        kind,
        payload: PayloadId(payload),
    };
    assert_eq!(seen.len(), 3);
    // Packet 0 completes while packets 5 and 10 wait.
    assert_eq!(
        seen[0],
        (
            event(1, 1, 4, EventKind::TxComplete, 0),
            vec![event(1, 2, 6, EventKind::TxReady, 0)],
            vec![5, 10],
            (true, 7, 1),
        )
    );
    // Packet 10 completes and nothing waits.
    assert_eq!(
        seen[2],
        (
            event(3, 1, 10, EventKind::TxComplete, 10),
            vec![],
            vec![],
            (false, 12, 3),
        )
    );
}
