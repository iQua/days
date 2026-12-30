use super::*;

fn pairs(sources: &[usize]) -> String {
    let (common, body) = EXAMPLE.split_once("[[flow]]").unwrap();
    let mut text = common.to_owned();
    for src in sources {
        text.push_str("[[flow]]");
        text.push_str(&body.replace("[[0, 5]]", &format!("[[{src}, 5]]")));
    }
    text
}

fn incast() -> String {
    pairs(&[0, 1, 2, 3])
        .replace("duration = 0.001", "duration = 0.01")
        .replace("timeout_ns = 200000", "timeout_ns = 60000")
        .replace("initial_cwnd_packets = 4", "initial_cwnd_packets = 12")
        .replace("attempt_threshold = 2", "attempt_threshold = 1")
        .replace("base_target_ns = 1000", "base_target_ns = 9000")
}

fn assert_completed(run: &RunResult) {
    for g in run.host_states.iter().flat_map(|h| &h.generators) {
        let FlowGeneratorKind::Swift(sender) = g.kind else {
            panic!()
        };
        assert_eq!(sender.snd_una, sender.total_bytes);
    }
}

fn echoes(run: &RunResult) {
    use std::collections::BTreeMap;
    let choices = &run.spray.as_ref().unwrap().observed_choices;
    let mut sent = BTreeMap::new();
    for p in &run.observed_packets {
        if let PacketKind::SwiftData(h) = p.kind {
            let label = choices.iter().find(|c| c.payload == p.id).unwrap().value;
            assert!(sent.insert((p.flow, h.t1_ns), label).is_none());
        }
    }
    for p in &run.observed_packets {
        if let PacketKind::SwiftAck(h)
        | PacketKind::SwiftNack(h)
        | PacketKind::SwiftResourceNack(h) = p.kind
        {
            let label = choices.iter().find(|c| c.payload == p.id).unwrap().value;
            assert_eq!(sent[&(p.flow, h.t1_ns)], label);
        }
    }
}

#[test]
fn short_queue_loses_frames_and_repeats_on_new_paths() {
    let image = lower(&incast().replace("capacity = 64", "capacity = 2").replace(
        "ack_every_packets = 1",
        "ack_every_packets = 1\nnack_interval_ns = 0",
    ))
    .unwrap();
    let run = check(&image, None);
    assert!(run.summary.dropped_packets > 0);
    assert_completed(&run);
    let transitions = &run.diagnostics.as_ref().unwrap().mechanism_transitions;
    assert!(transitions.iter().any(
        |r| matches!(r, MechanismTransitionRecord::Swift(t) if t.kind==SwiftTransitionKind::Timeout)
    ));
    assert!(
        run.observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::SwiftNack(_)))
    );
    let choices = &run.spray.as_ref().unwrap().observed_choices;
    let mut by_seq = std::collections::BTreeMap::new();
    let mut changed = false;
    for p in &run.observed_packets {
        if let PacketKind::SwiftData(h) = p.kind {
            let label = choices.iter().find(|c| c.payload == p.id).unwrap().value;
            let earlier = by_seq.insert((p.flow, h.psn), label);
            changed |= h.retransmission && earlier.is_some_and(|old| old != label);
        }
    }
    assert!(changed);
    echoes(&run);
}

#[test]
fn a_burst_counts_smoothed_delay_instead_of_raw_samples() {
    // Three raw samples exceed the bound in a five-packet round. With
    // alpha = 1/4, just two smoothed samples do, so this round is clean.
    let image = lower(include_str!("gap_ewma.toml")).unwrap();
    assert_eq!(
        end_state(&check(&image, None)),
        plb::PlbState {
            acked: 5,
            ..Default::default()
        }
    );
}

#[test]
fn a_stale_reply_cannot_close_a_full_round() {
    // Cross traffic delays ACK 14000 until the frontier has reached 22000.
    // The two packets already counted would suffice to trigger a move.
    let image = lower(include_str!("gap_stale.toml")).unwrap();
    let full = plb::PlbState {
        acked: 2,
        congested: 2,
        congested_rounds: 0,
        moves: 3,
    };
    for horizon in [56_832, 56_833] {
        assert_eq!(end_state(&check(&image, Some(horizon))), full);
    }
    assert_eq!(
        end_state(&check(&image, None)),
        plb::PlbState {
            moves: 42,
            ..Default::default()
        }
    );
}

#[test]
fn a_slow_receiver_returns_the_data_label_even_on_resource_nacks() {
    let text = incast().replace(
        "ema_alpha = 1",
        "ema_alpha = 0.5\nrx_packets = 2\nrx_service_gbps = 1",
    );
    let run = check(&lower(&text).unwrap(), None);
    assert!(
        run.observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::SwiftResourceNack(_)))
    );
    assert_completed(&run);
    echoes(&run);
}

#[test]
fn pfc_covers_every_candidate_in_both_directions() {
    let text = incast()
        .replace("[link]", "[link]\nmode = \"Pfc\"")
        .replace("[[flow]]", "[[flow]]\npriority = 3")
        .replace(
            "propagation_ns = 500",
            r#"propagation_ns = 500
[link.pfc]
xoff = [0, 0, 0, 2000, 0, 0, 0, 0]
xon = [0, 0, 0, 1000, 0, 0, 0, 0]
pause_quanta = [0, 0, 0, 8, 0, 0, 0, 0]
buffer_capacity = [0, 0, 0, 100000, 0, 0, 0, 0]
"#,
        );
    let image = lower(&text).unwrap();
    let run = check(&image, None);
    assert!(run.diagnostics.as_ref().unwrap().mechanism_transitions.iter().any(|r| matches!(
        r, MechanismTransitionRecord::PfcControl(control) if control.action == PfcControlAction::Pause
    )));
    assert_eq!(run.summary.dropped_packets, 0);
    assert_completed(&run);
    assert!(end_state(&run).moves > 0);
    echoes(&run);
}

#[test]
fn duplicate_pairs_and_flow_sets_keep_independent_counters() {
    let text = pairs(&[0, 0, 0]);
    let set = EXAMPLE
        .replace("[flow", "[flow_set")
        .replace("graph = [[0, 5]]", "flow_count = 3");
    rejects(
        &set.replace("attempt_threshold = 2", "attempt_threshold = 0"),
        "flow_set.traffic.swift.plb.attempt_threshold",
    );
    for s in [text, set] {
        let run = check(&lower(&s).unwrap(), None);
        let rows = &run.spray.as_ref().unwrap().flows;
        assert_eq!(rows.len(), 3);
        let keys: std::collections::BTreeSet<_> = rows.iter().map(|sf| sf.flow_key).collect();
        assert_eq!(keys.len(), 3);
        assert!(rows.iter().all(|r| r.plb.as_ref().unwrap().state.moves > 0));
        assert_eq!(run.summary.received_bytes, 3 * 32000);
        echoes(&run);
    }
}

#[test]
fn sparse_fat_tree_keys_use_host_ids_and_paths_use_slots() {
    // A custom K4 tree, with only two hosts attached to switches 2 and 6.
    let mut edges = Vec::new();
    for pod in 0..4 {
        for g in 0..2 {
            let agg = 8 + 2 * pod + g;
            for j in 0..2 {
                edges.push([2 * pod + j, agg]);
                edges.push([agg, 16 + 2 * g + j]);
            }
        }
    }
    let scenario = |target| {
        format!(
            "seed = 42\nduration = 0.001\nedges = {edges:?}\nhosts = [2, {target}]\n[switch]{}",
            EXAMPLE
                .split_once("[switch]")
                .unwrap()
                .1
                .replace("[[0, 5]]", &format!("[[2, {target}]]"))
        )
    };
    let image = lower(&scenario(6)).unwrap();
    let plan = image.spray.as_ref().unwrap();
    let sf = &plan.flows[0];
    assert_eq!((sf.src_slot, sf.dst_slot), (0, 1));
    let rng = image.host_states[0].generators[0].rng_state;
    assert_eq!(sf.flow_key, spray::flow_key(42, rng, 0, 2, 6));
    assert_eq!(
        sf.plb.as_ref().unwrap().feedback_key,
        feedback_key(42, rng, 2, 6)
    );
    let run = check(&image, None);
    assert_eq!(run.summary.received_bytes, 32000);
    rejects(&scenario(8), "not a leaf");
    check(
        &lower(
            scenario(8)
                .split_once("[flow.traffic.swift.plb]")
                .unwrap()
                .0,
        )
        .unwrap(),
        None,
    );
}

#[test]
fn departure_marking_and_all_spray_policies_can_share_a_label() {
    let text = EXAMPLE.to_owned() + &dcqcn(true);
    let departure = text.replace(
        "[switch]",
        r#"[switch]
ecn_capacity_bytes = 100000
ecn = { kmin_bytes = 2000, kmax_bytes = 6000, pmax = 0.5 }
ecn_mark = "departure""#,
    );
    for opts in [
        "",
        "spray = \"random\"",
        "spray = \"permute\"",
        "spray = \"ecmp\"\nentropy_count = 16",
        "spray = \"feedback\"\nentropy_count = 7\nhold_ns = 5000\nsaturated_pct = 75",
    ] {
        let mut text = departure.clone();
        if !opts.is_empty() {
            text += &format!("\n[routing]\npolicy = \"Spray\"\n{opts}\n");
        }
        let image = lower(&text).unwrap();
        let run = check(&image, None);
        assert_eq!(run.summary.received_bytes, 40000);
        assert!(
            run.spray
                .as_ref()
                .unwrap()
                .flows
                .iter()
                .any(|f| f.plb.as_ref().is_some_and(|p| p.state.moves > 0))
        );
    }
}

fn invalid(image: &SimulationImage) {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 4 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        assert!(validate(image, backend).is_err(), "{backend:?}");
    }
}

#[test]
fn a_checkpoint_checks_keys_configuration_counters_and_each_live_label() {
    let image = lower(EXAMPLE).unwrap();
    let run = check(&image, Some(9500));
    let cut = checkpoint(&image, &run);
    let state = cut.spray.as_ref().unwrap();
    assert!(!state.packet_choices.is_empty());
    assert!(
        cut.initial_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::SwiftAck(_)))
    );
    assert!(
        cut.initial_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::SwiftData(_)))
    );
    check(&cut, None);
    let mut credit = cut.clone();
    let ack = credit
        .initial_packets
        .iter_mut()
        .find(|p| matches!(p.kind, PacketKind::SwiftAck(_)))
        .unwrap();
    ack.kind = PacketKind::CreditReturn(CreditReturnHeader {
        controlled_link: LinkId(0),
        credits: 1,
    });
    let error = validate(&credit, Backend::Scalar).unwrap_err().to_string();
    assert!(
        error.contains("PLB does not support link credits"),
        "{error}"
    );
    for i in 0..12 {
        let mut bad = cut.clone();
        let plan = bad.spray.as_mut().unwrap();
        let sf = &mut plan.flows[0];
        let row = sf.plb.as_mut().unwrap();
        match i {
            0 => row.state.congested = row.state.acked + 1,
            1 => row.state.congested_rounds = row.config.attempt_threshold,
            2 => row.state.acked = 65536,
            3 => row.state.moves = u64::MAX - 1,
            4 => row.config.target_multiplier_q16 = 0,
            5 => row.feedback_key ^= 1,
            6 => sf.flow_key ^= 1,
            7 => sf.send_ordinal = 1,
            8 => sf.plb = None,
            9 => sf.feedback = Some(SprayFeedbackState::new(8)),
            10 => {
                bad.host_states[5]
                    .swift_receivers
                    .as_mut()
                    .unwrap()
                    .receivers[0]
                    .ack_every_packets = 2
            }
            _ => bad.host_states[0].generators[0].rng_state ^= 1,
        }
        invalid(&bad);
    }
    for index in 0..state.packet_choices.len() {
        let mut bad = cut.clone();
        let choices = &mut bad.spray.as_mut().unwrap().packet_choices;
        choices[index].value = plb::LABEL_COUNT;
        invalid(&bad);
        bad.spray.as_mut().unwrap().packet_choices.remove(index);
        invalid(&bad);
    }
}
