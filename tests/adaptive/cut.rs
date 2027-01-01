//! A run that stops and goes on is the whole run.
use super::*;

pub(crate) fn resume(image: &SimulationImage, cut: &RunResult) -> SimulationImage {
    let mut next = image.clone();
    next.host_states.clone_from(&cut.host_states);
    next.switch_states.clone_from(&cut.switch_states);
    next.initial_packets.clone_from(&cut.resident_packets);
    next.initial_events.clone_from(&cut.pending_events);
    let state = cut.spray.as_deref().unwrap();
    let plan = next.spray.as_mut().unwrap();
    plan.flows.clone_from(&state.flows);
    plan.packet_choices.clone_from(&state.packet_choices);
    plan.switches.clone_from(&state.switches);
    next
}

/// Cuts at every time of an event in a window, and at some later times, on every engine. The last
/// part of the rows and the final state are those of the whole run.
#[track_caller]
fn cuts(image: &SimulationImage, from: u64, to: u64) {
    let whole = check(image, None);
    let mut times: Vec<_> = whole.arrivals.iter().map(|a| a.time_ns).collect();
    times.extend(whole.departures.iter().map(|d| d.time_ns));
    times.retain(|t| (from..to).contains(t));
    times.sort_unstable();
    times.dedup();
    let (mut busy, mut waiting) = (0, 0);
    for t in times.into_iter().step_by(9) {
        // All engines stop with the same state, also with packets on the way between two processes.
        let cut = check(image, Some(t));
        for state in &cut.switch_states {
            let ports = |full: fn(&SwitchQueueState) -> bool| {
                state.queues.iter().filter(|q| full(q)).count()
            };
            busy = busy.max(ports(|q| q.in_service.is_some()));
            waiting = waiting.max(ports(|q| !q.queue.is_empty()));
        }
        let next = resume(image, &cut);
        validate(&next, Backend::Scalar).unwrap_or_else(|e| panic!("cut at {t}: {e}"));
        // The state of the cut is that of every engine, so a run on one goes on with another.
        let run = everywhere(&next, None, ObservationMode::Full);
        assert_eq!(run.host_states, whole.host_states, "cut at {t}");
        assert_eq!(run.switch_states, whole.switch_states, "cut at {t}");
        let [a, b] = [&run, &whole].map(|run| run.spray.as_deref().unwrap());
        assert_eq!(a.switches, b.switches, "cut at {t}");
        assert_eq!(a.flows, b.flows, "cut at {t}");
        assert_eq!(
            cut.arrivals.len() + run.arrivals.len(),
            whole.arrivals.len()
        );
        assert!(whole.arrivals.ends_with(&run.arrivals), "cut at {t}");
        assert!(whole.departures.ends_with(&run.departures), "cut at {t}");
    }
    // TCP alone sends too little at first for two ports of a switch with a queue.
    let ports = if image.has_selective_roce() { 2 } else { 1 };
    assert!(
        busy > 1 && waiting >= ports,
        "{busy} busy and {waiting} waiting"
    );
}

/// One image for each of the [`forms`] of the flows.
fn images(delay_ns: u64, switch: &str, control: &str) -> Vec<SimulationImage> {
    let mut flows = Vec::new();
    // Hosts h and h + 8 share the leaf h.
    for (a, b) in [(0, 6), (8, 14), (1, 7), (9, 15), (6, 1), (4, 6)] {
        flows.push(roce((a, b), 12_000, 0, control));
        flows.push(tcp((b, a), 9000, 100, "DCTCP", a % 2 == 0));
    }
    let net = Net {
        seed: 11,
        topology: TREE,
        delay_ns,
        switch,
    };
    forms(&flows).iter().map(|flows| net.image(flows)).collect()
}

#[test]
fn tail_drop() {
    for delay in [0, 500] {
        for image in images(delay, &FIFO.replace("64", "3"), "none") {
            cuts(&image, 1000, 20_000);
        }
    }
}

#[test]
fn drr_with_a_ramp() {
    let switch = "discipline = \"DRR\"\nweights = [500, 700]\ndrop = \"TailDrop\"\ncapacity = 0\n\
                  ecn_capacity_bytes = 6000\necn = { kmin_bytes = 1000, kmax_bytes = 5000, pmax = 0.5 }\n";
    for delay in [0, 500] {
        for image in images(delay, switch, "none") {
            cuts(&image, 1000, 20_000);
        }
    }
}

#[test]
fn priorities_and_clocks() {
    for discipline in [
        "SP\"\npriorities = [1, 2]",
        "WFQ\"\nweights = [1, 2]",
        "WRR\"\nweights = [1, 2]",
    ] {
        let switch = format!("discipline = \"{discipline}\ndrop = \"TailDrop\"\ncapacity = 4\n");
        for image in images(500, &switch, "dcqcn") {
            cuts(&image, 1000, 12_000);
        }
    }
}

#[test]
fn trimming() {
    let switch = format!(
        "{}[switch.trim]\ntrimmed_capacity_bytes = 1000\n",
        FIFO.replace("64", "2")
    );
    for delay in [0, 500] {
        for image in images(delay, &switch, "nscc") {
            cuts(&image, 1000, 20_000);
        }
    }
}

/// A packet that waits at its leaf when the run stops can still take every core switch, under a
/// discipline whose state is checked against the packets that can come.
#[test]
fn a_waiting_packet_takes_another_core() {
    let switch = "discipline = \"DRR\"\nweights = [500, 700]\ndrop = \"TailDrop\"\ncapacity = 64\n";
    let image = images(500, switch, "none").remove(0);
    let plan = image.spray.as_deref().unwrap();
    let whole = check(&image, None);
    let mut other = 0;
    for t in (2000..12_000).step_by(500) {
        let cut = run_scalar_with_observations(&image, Some(t), ObservationMode::Full).unwrap();
        let next = resume(&image, &cut);
        validate(&next, Backend::Scalar).unwrap();
        let last = |run: &RunResult| run.spray.as_deref().unwrap().observed_choices.clone();
        let run = run_scalar_with_observations(&next, None, ObservationMode::Full).unwrap();
        for leaf in &cut.switch_states[..plan.fabric.param_a as usize] {
            for id in leaf.queues.iter().flat_map(|q| &q.queue) {
                let choice = |list: &[SprayPacketChoice]| {
                    list[list.binary_search_by_key(id, |c| c.payload).unwrap()].value
                };
                let before = choice(&cut.spray.as_deref().unwrap().packet_choices);
                let after = choice(&last(&run));
                assert_eq!(after, choice(&last(&whole)));
                other += usize::from(before != after);
            }
        }
    }
    assert!(other > 0);
}
