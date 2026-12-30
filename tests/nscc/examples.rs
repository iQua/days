//! The complete flow in Nscc/Examples.lean §11 with a real SACK, timeout and trimmed reply.
use super::*;

fn lose(image: &mut SimulationImage, psn: u64) {
    let index = image
        .initial_packets
        .iter()
        .position(|p| {
            p.flow == FlowId(0) && matches!(p.kind,PacketKind::RoceData(h) if h.psn == psn)
        })
        .unwrap();
    let packet = image.initial_packets.remove(index);
    let index = image
        .initial_events
        .iter()
        .position(|e| e.payload == packet.id)
        .unwrap();
    assert_eq!(
        image.initial_events.remove(index).kind,
        EventKind::RemoteArrival
    );
}

fn feedback(timeout: u64, ack: u64, nack: u64) -> SimulationImage {
    with_blocker(timeout, ack, nack, 16000)
}

fn with_blocker(timeout: u64, ack: u64, nack: u64, bytes: u64) -> SimulationImage {
    // An independent frame holds the card from 19990 until 21270 (longer for a larger frame).
    let text = format!(
        "{BASE}{TRIM}{}{}",
        PAIR.replace("20000", &timeout.to_string()),
        blocker(0, "0.000019990").replace("16000", &bytes.to_string())
    );
    let image = lower(&text).unwrap();
    let run = check(&image, Some(800));
    let mut first = checkpoint(&image, &run);
    for (ord, ns) in [(0, 0), (1, 320), (2, 640)] {
        assert!(first.initial_packets.iter().any(|p| matches!(p.kind,
            PacketKind::RoceData(h) if h.sent_time_ns == ns && h.psn == ord * 4000)));
    }
    lose(&mut first, 8000);
    let cut = check(&first, Some(4500));
    let mut last = checkpoint(&first, &cut);
    let bytes = last.trim_config().unwrap().size_bytes;
    let p = last
        .initial_packets
        .iter_mut()
        .find(|p| matches!(p.kind,PacketKind::RoceData(h) if h.psn == 0))
        .unwrap();
    let PacketKind::RoceData(h) = p.kind else {
        unreachable!()
    };
    p.size_bytes = bytes;
    p.kind = PacketKind::RoceTrimmed(trim::trimmed_header(h, true));
    // Only the middle packet reaches the receiver intact. Stretch the final reverse hop.
    let cut = check(&last, Some(9000));
    let mut replies = checkpoint(&last, &cut);
    let mut count = 0;
    for event in &mut replies.initial_events {
        if event.kind == EventKind::RemoteArrival {
            let p = replies
                .initial_packets
                .iter()
                .find(|p| p.id == event.payload)
                .unwrap();
            assert_eq!(event.target, image.flows[0].source);
            event.key.time_ns = match p.kind {
                PacketKind::RoceSelectiveNack(n) => {
                    assert_eq!(n.acknowledgment, 0);
                    assert_eq!(n.echoed_sent_time_ns, 0);
                    assert_eq!(n.reason, RoceNackReason::TrimmedLastHop);
                    nack
                }
                PacketKind::RoceNsccAck(h) => {
                    assert!(h.departed());
                    assert_eq!(
                        (
                            h.expected_ord,
                            h.trigger_ord(),
                            h.sack_bitmap,
                            h.rcvd_units,
                            h.time_ns()
                        ),
                        (0, 1, 2, 16, 320)
                    );
                    ack
                }
                other => panic!("{other:?}"),
            };
            count += 1;
        }
    }
    assert_eq!(count, 2);
    replies.initial_events.sort_unstable_by_key(|e| e.key);
    replies
}

fn waiting(run: &RunResult) -> u64 {
    let rows = run.host_states[0].selective_sender(FlowId(0)).unwrap();
    nscc::waiting_bytes(4000, 9000, rows)
}

#[test]
fn late_ack_unmarks_just_the_middle_repair_then_a_waiting_nack_is_idle() {
    let image = feedback(20000, 20500, 21000);
    let lost = check(&image, Some(20001));
    let c = sender(&lost.host_states, 0);
    assert_eq!(
        c.state,
        nscc::NsccState {
            cwnd: 216000,
            inflight: 0,
            bytes_ignored: 9000,
            ..nscc::NsccState::new(&c.config, 0)
        }
    );
    assert_eq!(waiting(&lost), 9000);
    let late = check(&checkpoint(&image, &lost), Some(20501));
    let c = sender(&late.host_states, 0);
    assert_eq!((c.state.inflight, c.state.cwnd), (-96, 216620));
    assert_eq!(waiting(&late), 5000);
    let nack = check(&checkpoint(&image, &late), Some(21001));
    assert_eq!(sender(&nack.host_states, 0), c);
    assert_eq!(waiting(&nack), 5000);
    let finish = check(&checkpoint(&image, &nack), None);
    let final_sender = sender(&finish.host_states, 0);
    assert_eq!(
        (
            final_sender.resends(0),
            final_sender.resends(1),
            final_sender.resends(2)
        ),
        (1, 0, 1)
    );
    assert_eq!(final_sender.state.inflight, -216);
    assert_eq!(finish.host_states, check(&image, None).host_states);
}

#[test]
fn ack_and_new_nack_without_a_timeout() {
    for (ack, nack, inflight, repairs) in [(20500, 21000, 4904, 0), (21100, 21000, 5000, 4000)] {
        let image = feedback(30000, ack, nack);
        let run = check(&image, Some(ack.min(nack) + 1));
        assert_eq!(sender(&run.host_states, 0).state.inflight, inflight);
        assert_eq!(waiting(&run), repairs);
        let done = check(&checkpoint(&image, &run), None);
        assert_eq!(sender(&done.host_states, 0).resends(0), 1);
        let mut bad = image.clone();
        let packet = bad
            .initial_packets
            .iter_mut()
            .find(|p| matches!(p.kind, PacketKind::RoceSelectiveNack(_)))
            .unwrap();
        let PacketKind::RoceSelectiveNack(mut h) = packet.kind else {
            unreachable!()
        };
        let id = packet.id;
        h.echoed_sent_time_ns = 22000;
        packet.kind = PacketKind::RoceSelectiveNack(h);
        rejected(&bad, "RoCE");
        h.echoed_sent_time_ns = 0;
        h.reason = RoceNackReason::Missing;
        bad.initial_packets
            .iter_mut()
            .find(|p| p.id == id)
            .unwrap()
            .kind = PacketKind::RoceSelectiveNack(h);
        rejected(&bad, "RoCE");
    }
}

#[test]
fn only_received_packets_can_have_been_acknowledged_at_a_cut() {
    let image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let run = check(&image, Some(800));
    let mut cut = checkpoint(&image, &run);
    lose(&mut cut, 4000);
    let recovered = check(&cut, None);
    assert_eq!(sender(&recovered.host_states, 0).resends(1), 1);
    cut.host_states[0].roce_selective.as_mut().unwrap().senders[0].acked[0] = 2;
    rejected(&cut, "NSCC");

    // The receiver later accepts the tail beyond the gap. A selective bit for
    // that tail still requires a report covering its bytes at the sender.
    cut.host_states[0].roce_selective.as_mut().unwrap().senders[0].acked[0] = 0;
    let run = check(&cut, Some(6100));
    let mut cut = checkpoint(&image, &run);
    cut.host_states[0].roce_selective.as_mut().unwrap().senders[0].acked[0] = 4;
    rejected(&cut, "NSCC");
}

#[test]
fn timeout_with_a_previously_queued_nack_only_charges_the_two_other_packets() {
    let image = with_blocker(30000, 60000, 21000, 500000);
    let queued = check(&image, Some(51000));
    assert_eq!(waiting(&queued), 4000);
    let prior = sender(&queued.host_states, 0);
    assert_eq!(prior.state.inflight, 5000);
    let expired = check(&checkpoint(&image, &queued), Some(51001));
    assert_eq!(waiting(&expired), 9000);
    let c = sender(&expired.host_states, 0);
    assert_eq!(c.state.inflight, 0);
    assert_eq!(c.state.cwnd, prior.state.cwnd - 5000);
    assert_eq!(c.state.bytes_ignored, prior.state.bytes_ignored + 5000);
}

#[test]
fn a_repair_needs_a_full_mtu_of_window_including_after_resume() {
    // The same one-byte boundary as §11, with 5000 bytes actually in flight.
    for headroom in [3999, 4000] {
        let mut image = feedback(30000, 22000, 21000);
        control_mut(&mut image).state.cwnd = 9000 + headroom;
        let queued = check(&image, Some(21001));
        assert_eq!(waiting(&queued), 4000);
        let c = sender(&queued.host_states, 0);
        assert_eq!(c.state.inflight, 5000);
        assert_eq!(c.state.cwnd, 5000 + headroom);
        let after = check(&checkpoint(&image, &queued), Some(21271));
        assert_eq!(
            sender(&after.host_states, 0).resends(0),
            u8::from(headroom == 4000)
        );
        let done = check(&checkpoint(&image, &after), None);
        assert_eq!(sender(&done.host_states, 0).state.inflight, -216);
    }
}

#[test]
fn a_shifted_sack_and_a_full_window_gap_clear_before_a_one_byte_tail_reuses_slot_zero() {
    let pair = PAIR.replace("9000", "512001").replace("20000", "100000");
    let image = lower(&format!("{BASE}{pair}")).unwrap();
    let sent = check(&image, Some(800));
    let mut cut = checkpoint(&image, &sent);
    lose(&mut cut, 0);
    let blocked = check(&cut, Some(100000));
    assert!(
        blocked
            .observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::RoceNsccAck(h)
        if h.expected_ord == 0 && h.trigger_ord() == 127 && h.sack_bitmap == u64::MAX))
    );
    let resumed = check(&checkpoint(&cut, &blocked), None);
    assert!(
        resumed
            .observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::RoceNsccAck(h)
        if h.expected_ord == 128 && h.trigger_offset() == -128 && h.retransmission()))
    );
    let c = sender(&resumed.host_states, 0);
    assert_eq!((c.resends(128), c.state.inflight), (0, -255));
    assert_eq!(resumed.host_states, check(&cut, None).host_states);
}

#[test]
fn proportional_increase_uses_the_high_word_before_rounding() {
    let pair = PAIR.replace("9000", "4000").replace("12000", "1200000");
    let image = lower(&format!("{BASE}{pair}target_qdelay_ns = 1000000000\n")).unwrap();
    let run = check(&image, None);
    let c = sender(&run.host_states, 0);
    assert_eq!(c.config.proportional_q16, 8_738_133);
    assert_eq!(c.state.inc_bytes, 546_133_312_500_000);
}

#[test]
fn an_older_report_after_completion_neither_recounts_bytes_nor_samples_delay() {
    let image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let sent = check(&image, Some(9000));
    let mut next = checkpoint(&image, &sent);
    let mut seen = 0;
    for event in &mut next.initial_events {
        if event.kind != EventKind::RemoteArrival {
            continue;
        }
        let packet = next
            .initial_packets
            .iter()
            .find(|p| p.id == event.payload)
            .unwrap();
        let PacketKind::RoceNsccAck(h) = packet.kind else {
            unreachable!()
        };
        assert_eq!(event.target, image.flows[0].source);
        event.key.time_ns = 15000 - 1000 * h.trigger_ord();
        seen += 1;
    }
    assert_eq!(seen, 3);
    next.initial_events.sort_unstable_by_key(|e| e.key);
    let last_first = check(&next, Some(13001));
    let c = sender(&last_first.host_states, 0);
    assert_eq!((c.state.prev_rcvd_units, c.state.inflight), (36, -216));
    let done = check(&checkpoint(&next, &last_first), None);
    assert_eq!(c, sender(&done.host_states, 0));
    assert_eq!(done.summary.feedback_packets, 2);
    assert_eq!(done.host_states, check(&next, None).host_states);
}
