//! Resume after every distinct event time. The public horizon never splits one instant.
use super::*;
use days_executor::scalar::run_scalar_with_event_count;

fn add(a: RunSummary, b: RunSummary) -> RunSummary {
    RunSummary {
        sourced_packets: a.sourced_packets + b.sourced_packets,
        sourced_bytes: a.sourced_bytes + b.sourced_bytes,
        departed_packets: a.departed_packets + b.departed_packets,
        departed_bytes: a.departed_bytes + b.departed_bytes,
        admitted_packets: a.admitted_packets + b.admitted_packets,
        admitted_bytes: a.admitted_bytes + b.admitted_bytes,
        received_packets: a.received_packets + b.received_packets,
        received_bytes: a.received_bytes + b.received_bytes,
        dropped_packets: a.dropped_packets + b.dropped_packets,
        dropped_bytes: a.dropped_bytes + b.dropped_bytes,
        feedback_packets: a.feedback_packets + b.feedback_packets,
        feedback_bytes: a.feedback_bytes + b.feedback_bytes,
    }
}

fn reject_wrong_frame(next: &SimulationImage) -> bool {
    let Some(frame) = next.initial_events.iter().rev().find_map(|e| {
        let i = next
            .initial_packets
            .binary_search_by_key(&e.payload, |p| p.id)
            .ok()?;
        matches!(next.initial_packets[i].kind, PacketKind::Pfc(_)).then_some(i)
    }) else {
        return false;
    };
    let mut bad = next.clone();
    let PacketKind::Pfc(header) = &mut bad.initial_packets[frame].kind else {
        unreachable!()
    };
    header.pause = !header.pause;
    let err = validate(&bad, Backend::Scalar).unwrap_err().to_string();
    assert!(err.contains("causal pause-state mismatch"), "{err}");
    let mut ranked = next.clone();
    let choices = &mut ranked.spray.as_mut().unwrap().packet_choices;
    let payload = ranked.initial_packets[frame].id;
    let slot = choices
        .binary_search_by_key(&payload, |c| c.payload)
        .unwrap_err();
    choices.insert(slot, SprayPacketChoice { payload, value: 0 });
    let err = validate(&ranked, Backend::Scalar).unwrap_err().to_string();
    assert!(err.contains("unexpected or un-injected payload"), "{err}");
    true
}

fn every_cut(image: SimulationImage, host: bool, all_engines: bool) -> (usize, usize, usize) {
    let (whole, count) = run_scalar_with_event_count(&image, None).unwrap();
    let mut time = image.initial_events[0].key.time_ns;
    let mut seen = Vec::new();
    let mut frames = 0;
    let mut horizons = 0;
    loop {
        let end = time + 1;
        let (prefix, dispatched) = run_scalar_with_event_count(&image, Some(end)).unwrap();
        let next = cut::resume(&image, &prefix);
        horizons += 1;
        validate(&next, Backend::Scalar).unwrap_or_else(|e| panic!("cut at {end}: {e}"));
        let in_flight = reject_wrong_frame(&next);
        frames += usize::from(in_flight);
        if host {
            let link = image.host_states[0].egress_link;
            let asking = next.switch_states[0]
                .queues
                .iter()
                .filter_map(SwitchQueueState::pfc_state)
                .flat_map(|p| &p.ingresses)
                .filter(|m| m.controlled_link == link && m.pause_asserted[0])
                .count();
            if seen.last().map(|&(_, n, _)| n) != Some(asking) {
                seen.push((end, asking, in_flight));
            }
        }
        let (mut suffix, rest) = run_scalar_with_event_count(&next, None).unwrap();
        if all_engines {
            let stop = everywhere(&image, Some(end), ObservationMode::Summary);
            let resume = everywhere(&next, None, ObservationMode::Summary);
            assert_eq!(stop, prefix, "stop at {end}");
            assert_eq!(resume, suffix, "restart at {end}");
        }
        assert_eq!(rest + dispatched, count);
        suffix.summary = add(prefix.summary, suffix.summary);
        assert_eq!(suffix, whole, "cut at {end}");
        let Some(event) = next.initial_events.first() else {
            break;
        };
        time = event.key.time_ns;
    }
    if host {
        assert_eq!(
            seen,
            [
                (1, 0, false),
                (1221, 1, true),
                (1301, 2, true),
                (1661, 1, true),
                (1741, 0, true)
            ]
        );
    }
    assert!(frames > 0);
    (count as usize, horizons, frames)
}

#[test]
fn ten_runs_resume_at_every_event() {
    ten_runs(false);
}

#[test]
#[ignore = "1,920 runs per engine and worker count, run in release mode"]
fn every_stop_and_restart_on_all_engines() {
    ten_runs(true);
}

fn ten_runs(all_engines: bool) {
    let mut total = 0;
    let mut times = 0;
    let mut in_flight = 0;
    for discipline in DISCIPLINES {
        for host in [true, false] {
            let (topology, flows) = if host {
                (fast_hosts(8_000_000_000), vec![burst(0, 9, 10, 80, 0, 0)])
            } else {
                let flows = (0..6)
                    .map(|i| burst(i, 8 + i % 2, 5, 1000, 0, u8::from(i < 4)))
                    .collect();
                (rail(8, 2, 100_000_000_000, 500), flows)
            };
            let image = lossless(
                Net {
                    seed: 7,
                    topology: &topology,
                    delay_ns: 500,
                    switch: &switch(discipline),
                },
                host,
                &flows,
            );
            let (cuts, horizons, frames) = every_cut(image, host, all_engines);
            total += cuts;
            times += horizons;
            in_flight += frames;
        }
    }
    eprintln!(
        "10 adaptive PFC runs, {total} dispatches, {times} distinct horizons, {in_flight} admitted cuts with frames in flight"
    );
}

/// A later completion on an unrelated port does not protect the first
/// PAUSE from being overtaken by the last RESUME (due at 2246 ns).
#[test]
fn resume_cannot_overtake_an_imported_pause() {
    let image = host_incast();
    let prefix = run_scalar(&image, Some(1221)).unwrap();
    let mut edited = cut::resume(&image, &prefix);
    let pause = edited
        .initial_events
        .iter_mut()
        .find(|e| e.target == NodeId(0) && e.key.origin_node == NodeId(16))
        .unwrap();
    assert_eq!(pause.key.time_ns, 1726);
    pause.key.time_ns = 2300;
    edited.initial_events.sort_by_key(|e| e.key);
    let err = validate(&edited, Backend::Scalar).unwrap_err().to_string();
    assert!(err.contains("overtaken"), "{err}");
}
