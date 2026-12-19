use super::*;

const LATE: &str = "PFC control can be overtaken";

#[test]
fn pending_pause_precedes_the_first_new_release_even_at_a_tie() {
    // The controller is busy until 8. Its 6 ns reverse lane delivers
    // the first possible RESUME at 14, even when the run stops at 8.
    for stop in [8, 40] {
        let saved = checkpoint(live_pfc_checkpoint_image(stop), 2);
        for time_ns in [7, 14, 15, 20] {
            let mut image = saved.clone();
            let pause = image
                .initial_events
                .iter_mut()
                .find(|e| e.target == UPSTREAM)
                .unwrap();
            assert_eq!(pause.key.time_ns, 7);
            pause.key.time_ns = time_ns;
            image.initial_events.sort_unstable_by_key(|e| e.key);
            assert_admission(&image, (time_ns > 14).then_some(LATE));
            if time_ns == 14 {
                let cut = checkpoint(image, 9);
                assert_eq!(
                    cut.initial_events
                        .iter()
                        .filter(|e| e.target == UPSTREAM)
                        .count(),
                    2
                );
            }
        }
    }
}

#[test]
fn pending_resume_precedes_pause_from_an_imported_arrival() {
    for time_ns in [7, 8] {
        let mut image = live_pfc_checkpoint_image(40);
        // The 1000-byte arrival at 1 reaches XOFF. An imported
        // assignment at 7 runs before the new PAUSE by origin sequence.
        add_control(&mut image, time_ns, 2, false);
        assert_admission(&image, (time_ns > 7).then_some(LATE));
        if time_ns == 7 {
            let _ = checkpoint(image, 2);
        }
    }
}

#[test]
fn pending_resume_allows_for_serialization_and_propagation() {
    let mut image = path_image();
    image.stop_time_ns = 1200;
    image.initial_packets[0].size_bytes = 1000;
    image.links[CONTROLLED_LINK.0 as usize].propagation_ns = 3;
    image.channels[1].min_delay_ns = 4;
    image.host_states[0].next_origin_seq = 1;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: SOURCE,
            origin_seq: 0,
        },
        target: UPSTREAM,
        kind: EventKind::RemoteArrival,
        payload: DATA_0,
    });
    // The port sends one byte per ns. The PAUSE cannot arrive before
    // 1000 ns of service, 3 ns of propagation and 6 ns of reverse delay.
    add_control(&mut image, 1009, 0, false);
    let _ = checkpoint(image.clone(), 1);
    image.initial_events[1].key.time_ns += 1;
    assert_admission(&image, Some(LATE));
}

#[test]
fn pending_resume_on_an_idle_class_does_not_race_other_traffic() {
    let mut image = live_pfc_checkpoint_image(40);
    let ingress = monitor(&mut image);
    ingress.xoff_threshold_bytes[1] = 2;
    ingress.xon_threshold_bytes[1] = 1;
    ingress.buffer_capacity_bytes[1] = 100;
    ingress.max_frame_bytes[1] = 1;
    // Class 3 will assert and release before this imported command.
    // No packet can enter class 1.
    add_control(&mut image, 30, 2, false);
    let PacketKind::Pfc(header) = &mut image.initial_packets.last_mut().unwrap().kind else {
        unreachable!()
    };
    header.priority = 1;
    let _ = checkpoint(image, 15);
}

#[test]
fn pending_pause_never_reserves_controller_service() {
    let mut image = checkpoint(live_pfc_checkpoint_image(40), 2);
    // The tagged flow's reverse route also traverses this physical link.
    let last = LinkDescriptor {
        id: LinkId(5),
        source: UPSTREAM,
        target: SOURCE,
        rate_bps: 100_000_000_000,
        propagation_ns: 0,
    };
    image.links.push(last);
    image.flows[0].reverse_route = vec![SINK_EGRESS, CONTROL_LINK, last.id];
    assert_admission(&image, None);
    let pause = image
        .initial_events
        .iter_mut()
        .find(|e| e.target == UPSTREAM)
        .unwrap();
    pause.key.time_ns = 20;
    pause.key.origin_seq = 3;
    let payload = pause.payload;
    image.switch_states[1].next_origin_seq = 4;
    image.initial_events.sort_unstable_by_key(|e| e.key);
    assert_admission(&image, Some(LATE));

    // The real service completes at 8. A local event on the PAUSE
    // cannot extend that service until 20 and make the late PAUSE valid.
    for kind in [EventKind::TxComplete, EventKind::TxReady] {
        let mut duplicate = image.clone();
        duplicate.initial_events.push(Event {
            key: EventKey {
                time_ns: 20,
                phase: event_phase(kind),
                origin_node: DOWNSTREAM,
                origin_seq: 2,
            },
            target: DOWNSTREAM,
            kind,
            payload,
        });
        duplicate.initial_events.sort_unstable_by_key(|e| e.key);
        assert_admission(&duplicate, Some("cannot serve a control frame"));
    }
}
