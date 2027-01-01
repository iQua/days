//! Lossless networks, with and without host pauses. Every port has room for
//! the entire burst and every monitored class has its own reserve.
use super::*;
use rand::prelude::*;

/// Check the actual chooser before and after each frame, including ties with data.
/// Only earlier phase-zero arrivals at this switch can have changed its choices
/// during the same instant. Service starts and completions have later phases.
fn frame_choices(image: &SimulationImage, whole: &RunResult) -> usize {
    let mut count = 0;
    let mut current = image.clone();
    for r in records(whole) {
        let MechanismTransitionRecord::PfcControl(c) = r else {
            continue;
        };
        let payload =
            PayloadId::from_node_sequence(c.controller, image.nodes.len() as u64, c.key.origin_seq)
                .unwrap();
        let choices = &whole.spray.as_ref().unwrap().observed_choices;
        assert!(whole.observed_packets.iter().all(|p| p.id != payload));
        assert!(choices.iter().all(|c| c.payload != payload));
        let owner = image.nodes[c.node.0 as usize];
        if owner.kind == NodeKind::Host {
            continue;
        }
        let time = c.key.time_ns;
        let prefix = run_scalar(&current, Some(time)).unwrap();
        current = cut::resume(image, &prefix);
        let events = std::mem::take(&mut current.initial_events);
        current.initial_events.extend(
            events
                .iter()
                .take_while(|e| e.key <= c.key)
                .filter(|e| e.target == c.node),
        );
        let frame = current.initial_events.pop().unwrap();
        assert_eq!(frame.key, c.key);
        assert_eq!(frame.payload, payload);
        let live = &current.spray.as_ref().unwrap().packet_choices;
        assert!(live.iter().all(|c| c.payload != payload));
        let state = |im: &SimulationImage| {
            let run = run_scalar(im, Some(time + 1)).unwrap();
            run.spray.unwrap().switches[owner.state_slot as usize]
        };
        let before = state(&current);
        current.initial_events.push(frame);
        assert_eq!(state(&current), before, "chooser changed at {c:?}");
        current.initial_events = events;
        count += 1;
    }
    count
}

#[test]
fn random_fabrics_and_transports() {
    let mut random = StdRng::seed_from_u64(1_062_731);
    let mut marks = [0, 0];
    let mut silent = [0, 0];
    let mut scenarios = 0;
    let mut checked_frames = 0;
    for fabric in ["k4", "k6", "rail"] {
        for discipline in DISCIPLINES {
            for traffic in ["packet", "tcp", "sack", "dcqcn", "nscc"] {
                let delay_ns = random.random_range(100..=700);
                let seed = random.random::<u32>().into();
                let host_links = random.random_bool(0.5);
                let topology = match fabric {
                    "k4" => TREE.to_owned(),
                    "k6" => TREE.replace("k = 4", "k = 6"),
                    _ => rail(8, 2, 100_000_000_000, delay_ns),
                };
                let departure = traffic == "nscc";
                let mut policy = switch(discipline);
                if traffic != "packet" {
                    policy += "ecn_capacity_bytes = 2000000\n\
                               ecn = { kmin_bytes = 1000, kmax_bytes = 2000, pmax = 1.0 }\n";
                    if departure {
                        policy += "ecn_mark = \"departure\"\n";
                    }
                }
                let mut flows = Vec::new();
                for i in 0..8 {
                    let dest = if fabric == "k6" { 15 } else { 8 };
                    let ends = (i, dest + random.random_range(0..2));
                    let bytes = 1_000 * random.random_range(6..=12);
                    let at = random.random_range(0..=150);
                    flows.push(match traffic {
                        "packet" => burst(i, ends.1, bytes / 1000, 1000, at, u8::from(i < 6)),
                        "sack" | "tcp" => tcp(ends, bytes, at, "DCTCP", traffic == "sack"),
                        _ => roce(ends, bytes, at, traffic),
                    });
                }
                let net = Net {
                    seed,
                    topology: &topology,
                    delay_ns,
                    switch: &policy,
                };
                let image = lossless(net, host_links, &flows);
                let gpu = discipline != "WFQ";
                for backend in [Backend::Metal, Backend::Cuda] {
                    if gpu {
                        validate(&image, backend).unwrap();
                    } else {
                        assert!(
                            validate(&image, backend)
                                .unwrap_err()
                                .to_string()
                                .contains("WFQ")
                        );
                    }
                }
                let run = check(&image, None);
                network::finished(&run);
                let counts = audit(&image, &run);
                checked_frames += frame_choices(&image, &run);
                let quiet = counts.silent_host + counts.silent_switch;
                let marked = run.observed_packets.iter().filter(|p| p.ecn_marked).count();
                marks[usize::from(departure)] += marked;
                if quiet > 0 {
                    silent[usize::from(gpu)] += 1;
                }
                eprintln!(
                    "seed={seed} fabric={fabric} discipline={discipline} traffic={traffic} host_links={host_links} silent={quiet} marked={marked}"
                );
                scenarios += 1;
            }
        }
    }
    eprintln!(
        "scenarios={scenarios} gpu_eligible=60 silent_gpu={} silent_wfq={} arrival_marks={} departure_marks={} checked_frames={checked_frames}",
        silent[1], silent[0], marks[0], marks[1]
    );
    assert_eq!(scenarios, 75);
    assert!(checked_frames > 0);
    assert!(silent.into_iter().all(|n| n > 0));
    assert!(marks.into_iter().all(|n| n > 0));
}

/// The PAUSE at 6,234 ns reaches an aggregation switch with two upward
/// choices for the tagged flow. Link-local control has no route rank.
#[test]
fn pause_needs_no_rank_seed_2372015631() {
    let image = lower(include_str!("witness_pfc.toml")).unwrap();
    let before = check(&image, Some(6234));
    let after = check(&image, Some(6235));
    assert_eq!(
        before.spray.as_ref().unwrap().switches,
        after.spray.as_ref().unwrap().switches
    );
    assert!(records(&after).iter().any(|r| matches!(r,
        MechanismTransitionRecord::PfcControl(c) if c.key.time_ns==6234 && c.node==NodeId(25) &&
        c.controlled_link==LinkId(52) && c.action==PfcControlAction::Pause)));
    audit(&image, &check(&image, None));
}
