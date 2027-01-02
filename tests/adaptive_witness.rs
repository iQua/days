//! Public Scalar traces for Proof.Adaptive.Witness. A checkpoint is checked by
//! validation and continuation as well as against the event-by-event replay.
use days::scenario::compile_config;
use days_executor::*;
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::{Path, PathBuf};

fn inputs() -> Vec<PathBuf> {
    let Some(dir) = std::env::var_os("ADAPTIVE_WITNESS_DIR") else {
        return ["rail", "tree", "overlap", "pfc"]
            .map(|s| format!("tests/adaptive/witness_{s}.toml").into())
            .to_vec();
    };
    let mut files: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|p| p.unwrap().path())
        .filter(|p| p.extension().is_some_and(|ext| ext == "toml"))
        .collect();
    files.sort();
    assert!(!files.is_empty());
    files
}

#[test]
fn adaptive_capture() {
    for file in inputs() {
        let rows = capture(&file);
        for tag in ["n", "s 0", "s 1", "s 2", "q"] {
            assert!(
                rows.lines()
                    .any(|line| line.starts_with(&format!("{tag} "))),
                "{} missing {tag}",
                file.display()
            );
        }
        if let Some(dir) = std::env::var_os("ADAPTIVE_WITNESS_OUT") {
            std::fs::write(
                Path::new(&dir)
                    .join(file.file_stem().unwrap())
                    .with_extension("trace"),
                rows,
            )
            .unwrap();
        }
    }
}

/// Check both arms of the guard outside the policy. A live random choice
/// assigned at injection survives the switches on the rest of its path.
#[test]
fn without_adaptive() {
    let file = tempfile::NamedTempFile::new().unwrap();
    let tree = include_str!("adaptive/witness_tree.toml");
    for routing in ["\"ShortestPath\"", "\"Spray\"\nspray = \"random\""] {
        std::fs::write(file.path(), tree.replace("\"Adaptive\"", routing)).unwrap();
        let image = compile_config(file.path()).unwrap();
        let full = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        assert!(!full.arrivals.is_empty());
        if routing == "\"ShortestPath\"" {
            assert!(image.spray.is_none() && full.spray.is_none());
            continue;
        }
        let plan = image.spray.as_ref().unwrap();
        let state = full.spray.as_ref().unwrap();
        assert!(plan.switches.is_empty() && state.switches.is_empty());
        let t = full.arrivals[full.arrivals.len() / 3].time_ns;
        let cut = run_scalar_with_observations(&image, Some(t), ObservationMode::Full).unwrap();
        let live = &cut.spray.as_ref().unwrap().packet_choices;
        assert!(!live.is_empty());
        for choice in live {
            assert!(state.observed_choices.contains(choice));
        }
    }
}

/// With zero propagation an upstream sender and the switch that shortened
/// the packet can both be sending it in a round. Workers keep local copies.
#[test]
fn overlapping_services() {
    let image = compile_config(Path::new("tests/adaptive/witness_overlap.toml")).unwrap();
    let expected = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    assert!(
        expected
            .arrivals
            .iter()
            .any(|a| a.disposition == ArrivalDisposition::Trimmed)
    );
    for workers in [1, 2, 4] {
        let config = CpuConfig {
            workers,
            ..Default::default()
        };
        let cpu = run_cpu_with_observations(&image, None, config, ObservationMode::Full).unwrap();
        assert_eq!(cpu.result, expected);
    }
}

#[test]
#[ignore = "run with the Lean proof package"]
fn adaptive_witness() {
    use std::io::Write;
    let mut input = tempfile::NamedTempFile::new_in(env!("CARGO_TARGET_TMPDIR")).unwrap();
    for file in inputs() {
        input.write_all(capture(&file).as_bytes()).unwrap();
    }
    let result = std::process::Command::new("lake")
        .env("CI", "true")
        .current_dir("proofs")
        .args([
            "--no-cache",
            "env",
            "lean",
            "--run",
            "../tests/CheckAdaptive.lean",
        ])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&result.stdout);
    assert!(
        result.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&result.stderr)
    );
    print!("{stdout}");
}

// Dense host slots follow physical switches in the trace's port numbers.
fn port(image: &SimulationImage, link: LinkId) -> u32 {
    let target = image.nodes[image.links[link.0 as usize].target.0 as usize];
    if target.kind == NodeKind::Switch {
        target.state_slot
    } else {
        image.switch_states.len() as u32 + target.state_slot
    }
}

fn snapshot(rows: &mut String, stage: u8, image: &SimulationImage, run: Option<&RunResult>) {
    let plan = image.spray.as_deref().unwrap();
    let (states, memory, residents) = match run {
        None => (&image.switch_states, &plan.switches, &image.initial_packets),
        Some(r) => (
            &r.switch_states,
            &r.spray.as_deref().unwrap().switches,
            &r.resident_packets,
        ),
    };
    let sizes: BTreeMap<_, _> = residents.iter().map(|p| (p.id, p.size_bytes)).collect();
    assert_eq!(states.len(), memory.len());
    for (s, (state, &m)) in states.iter().zip(memory).enumerate() {
        assert_eq!(state.physical_switch, s as u64);
        assert!(validate::adaptive::state_valid(
            &plan.fabric,
            s as u32,
            state.arrived_packets,
            m
        ));
        writeln!(
            rows,
            "s {stage} {s} {} {} {} {} {}",
            state.physical_switch,
            state.arrived_packets,
            state.dropped_packets,
            m.decisions,
            m.memory.map_or(0, |p| p + 1)
        )
        .unwrap();
        let mut ports = std::collections::BTreeSet::new();
        for q in &state.queues {
            let out = port(image, q.egress_link.unwrap());
            assert!(ports.insert(out));
            let main: u64 = q.queue.iter().map(|id| sizes[id]).sum();
            let (nh, high) = q.trim_state().map_or((0, 0), |t| {
                assert_eq!(t.high_bytes, t.high.iter().map(|id| sizes[id]).sum::<u64>());
                (t.high.len(), t.high_bytes)
            });
            let (busy, bytes) = q.in_service.map_or((0, 0), |id| (id.0 + 1, sizes[&id]));
            writeln!(
                rows,
                "q {s} {out} {} {main} {nh} {high} {busy} {bytes}",
                q.queue.len()
            )
            .unwrap();
        }
    }
}

fn checkpoint(image: &SimulationImage, whole: &RunResult, at: u64) -> RunResult {
    let cut = run_scalar_with_observations(image, Some(at), ObservationMode::Full).unwrap();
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
    validate(&next, Backend::Scalar).unwrap();
    let rest = run_scalar_with_observations(&next, None, ObservationMode::Full).unwrap();
    assert_eq!(rest.host_states, whole.host_states);
    assert_eq!(rest.switch_states, whole.switch_states);
    assert_eq!(rest.resident_packets, whole.resident_packets);
    assert_eq!(rest.pending_events, whole.pending_events);
    let [a, b] = [&rest, whole].map(|r| r.spray.as_deref().unwrap());
    assert_eq!(a.switches, b.switches);
    assert_eq!(a.flows, b.flows);
    assert_eq!(a.packet_choices, b.packet_choices);
    assert_eq!(
        cut.arrivals.len() + rest.arrivals.len(),
        whole.arrivals.len()
    );
    assert!(whole.arrivals.ends_with(&rest.arrivals));
    assert!(whole.departures.ends_with(&rest.departures));
    cut
}

fn ranks(run: &RunResult, progress: &BTreeMap<PayloadId, (usize, u32)>) {
    let state = run.spray.as_deref().unwrap();
    for choice in state.observed_choices.iter().chain(&state.packet_choices) {
        assert_eq!(
            choice.value,
            progress.get(&choice.payload).map_or(0, |p| p.1)
        );
    }
}

fn capture(file: &Path) -> String {
    let image = compile_config(file).unwrap();
    let plan = image.spray.as_deref().unwrap();
    assert!(plan.adaptive());
    let f = &plan.fabric;
    let (whole, trace) = run_scalar_with_witnesses(&image, None).unwrap();
    let horizon = whole
        .arrivals
        .get(whole.arrivals.len() / 3)
        .map_or(0, |a| a.time_ns);
    let cut = checkpoint(&image, &whole, horizon);
    let name = file.file_stem().unwrap().to_str().unwrap();
    let mut rows = format!(
        "n {name} {} {} {} {} {} {}\n",
        f.kind as u8,
        f.param_a,
        f.param_b,
        image.switch_states.len(),
        image.seed,
        image.trim_config().map_or(0, |t| t.size_bytes)
    );
    snapshot(&mut rows, 0, &image, None);

    // A descriptor can be shorter at the end than at creation.
    let mut original = BTreeMap::new();
    for line in trace.packets.lines().skip(1) {
        let p: Vec<_> = line.split(',').collect();
        if p[0] != "final" {
            original
                .entry(PayloadId(p[1].parse().unwrap()))
                .or_insert((p[3], p[4]));
        }
    }
    let mut progress = BTreeMap::new();
    let mut queued = BTreeMap::new();
    let mut now = 0;
    let mut copied = false;
    for line in trace.events.lines().skip(1) {
        let e: Vec<_> = line.split(',').collect();
        let time = e[2].parse::<u64>().unwrap();
        if e[1] == "dispatch" {
            now = time;
            if !copied && time >= horizon {
                ranks(&cut, &progress);
                snapshot(&mut rows, 1, &image, Some(&cut));
                copied = true;
            }
        }
        let node = image.nodes[e[7].parse::<usize>().unwrap()];
        if node.kind != NodeKind::Switch {
            continue;
        }
        let s = node.state_slot;
        let id = PayloadId(e[8].parse().unwrap());
        match (e[1], e[6]) {
            ("dispatch", "remote_arrival") => {
                let (kind, bytes) = original[&id];
                // Link-local controls have no hop, route rank or admission.
                if kind == "pfc" {
                    assert!(e[10].is_empty());
                    continue;
                }
                let p = &whole.observed_packets[whole
                    .observed_packets
                    .binary_search_by_key(&id, |p| p.id)
                    .unwrap()];
                let forward = p.kind.travels_forward();
                let (a, b) = plan.flows[p.flow.0 as usize].slots(!forward);
                let (src, dst) = (f.host_switch[a], f.host_switch[b]);
                let (hop, rank) = progress.entry(id).or_insert((1, 0));
                // The observed final rank determines the real link, even on a drop.
                let path = observed_route(&image.flows, Some((image.seed, plan)), &whole, p);
                let incoming = &image.links[path[*hop - 1].0 as usize];
                assert_eq!(incoming.source.0, e[4].parse::<u64>().unwrap());
                assert_eq!(incoming.target, node.id);
                let link = path[*hop];
                assert_eq!(image.links[link.0 as usize].source, node.id);
                let out = port(&image, link);
                let old = *rank;
                let hops = adaptive::next_hops(f, s, dst);
                if hops.count > 1 {
                    assert_eq!(adaptive::uplink(f, s, out), Some(link));
                    assert_eq!(adaptive::uplink_position(f, s, out), out - hops.first);
                    *rank = adaptive::refine(f, s, dst, old, out);
                }
                let before = spray::decode_path_links(f, a, b, old).unwrap();
                let after = spray::decode_path_links(f, a, b, *rank).unwrap();
                assert_eq!(before.links[..*hop], after.links[..*hop]);
                assert_eq!(after.links[..=*hop], path[..=*hop]);
                let disposition = match e[10] {
                    "admitted" => 0,
                    "dropped" => 1,
                    "trimmed" => 2,
                    _ => panic!("unexpected arrival {line}"),
                };
                writeln!(rows,"a {time} {} {} {s} {} {} {src} {dst} {b} {hop} {old} {rank} {out} {bytes} {disposition}",
                    e[4], e[5], id.0, u8::from(forward)).unwrap();
                *hop += 1;
                if disposition != 1 {
                    assert!(queued.insert((s, id), out).is_none());
                }
            }
            ("child", "tx_complete") => {
                writeln!(rows, "t {now} {s} {} {} {time}", queued[&(s, id)], id.0).unwrap();
            }
            ("dispatch", "tx_complete") => {
                writeln!(
                    rows,
                    "c {time} {s} {} {}",
                    queued.remove(&(s, id)).unwrap(),
                    id.0
                )
                .unwrap();
            }
            _ => {}
        }
    }
    if !copied {
        assert!(image.flows.is_empty());
        snapshot(&mut rows, 1, &image, Some(&cut));
    }
    if !image.flows.is_empty() {
        for tag in ["a ", "t ", "c "] {
            assert!(
                rows.lines().any(|l| l.starts_with(tag)),
                "{name} missing {tag}"
            );
        }
    }
    ranks(&whole, &progress);
    snapshot(&mut rows, 2, &image, Some(&whole));
    rows
}
