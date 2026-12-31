//! A run that is cut and resumed ends in the same state, and an inconsistent state is refused.
use super::*;

pub fn checkpoint(image: &SimulationImage, run: &RunResult) -> SimulationImage {
    let mut next = image.clone();
    next.host_states.clone_from(&run.host_states);
    next.switch_states.clone_from(&run.switch_states);
    next.initial_packets.clone_from(&run.resident_packets);
    next.initial_events.clone_from(&run.pending_events);
    if let Some(plan) = &mut next.spray {
        let cut = run.spray.as_ref().unwrap();
        plan.flows.clone_from(&cut.flows);
        plan.packet_choices.clone_from(&cut.packet_choices);
    }
    next
}

/// What was live at a cut.
#[derive(Default, Debug)]
struct Live {
    /// A bitmap at its host, at a switch port, and of a packet on a wire.
    host: bool,
    port: bool,
    wire: bool,
    /// The timers of a sender and of a receiver are posted.
    timers: bool,
}

#[test]
fn cut_and_resume() {
    let mut live = Live::default();
    // The last flow has no label.
    let mixed = &PLB[..PLB.rfind("[flow.traffic.falcon.plb]").unwrap()];
    for (text, step, end) in [
        (INCAST, 7_919, 400_000),
        (ALL_TO_ALL, 9_973, 400_000),
        (PLB, 23_911, 400_000),
        (mixed, 23_911, 400_000),
        (SLOW_RECEIVER, 10_007, 400_000),
    ] {
        let image = lower(text).unwrap();
        let whole = check(&image, None);
        for cut in (step..end).step_by(step as usize) {
            let prefix = check(&image, Some(cut));
            if let (Some(plan), Some(cut)) = (&image.spray, &prefix.spray) {
                for choice in &cut.packet_choices {
                    let mut packets = prefix.resident_packets.iter();
                    let packet = packets.find(|p| p.id == choice.payload).unwrap();
                    assert!(plan.flows[packet.flow.0 as usize].plb.is_some());
                }
            }
            for host in ends(&prefix.host_states) {
                live.host |= !host.live.is_empty();
                live.timers |= host.receivers.values().any(|r| r.ack_due_ns.is_some())
                    && handles(&prefix.host_states).any(|(_, handle)| handle.timer_ns.is_some());
            }
            for port in prefix.switch_states.iter().flat_map(|s| &s.queues) {
                if let Some(SwitchLinkControl::Sack(port)) = &port.pfc {
                    live.port |= !port.live.is_empty();
                }
            }
            live.wire |= prefix.pending_events.iter().any(|event| {
                event.kind == EventKind::RemoteArrival
                    && prefix.resident_packets.iter().any(|p| {
                        p.id == event.payload && matches!(p.kind, PacketKind::FalconExtendedAck(_))
                    })
            });
            let restart = checkpoint(&image, &prefix);
            let suffix = check(&restart, None);
            assert_eq!(whole.host_states, suffix.host_states, "cut at {cut}");
            assert_eq!(whole.switch_states, suffix.switch_states);
            assert_eq!(whole.pending_events, suffix.pending_events);
            assert_eq!(whole.resident_packets, suffix.resident_packets);
            let paths = |run: &RunResult| run.spray.as_ref().map(|spray| spray.flows.clone());
            assert_eq!(paths(&whole), paths(&suffix));
            assert_eq!(
                whole.summary.received_bytes,
                prefix.summary.received_bytes + suffix.summary.received_bytes
            );
        }
    }
    assert!(
        live.host && live.port && live.wire && live.timers,
        "{live:?}"
    );
}
