//! End-to-end single-domain NVLS. Expected slots and times are independent
//! of the compiler's geometry and the notification lane chosen for a pair.
use std::collections::BTreeMap;

use days::scenario::compile_config;
use days_executor::{
    Backend, CollectivePhase, FlowGeneratorKind, FlowId, GeneratorStatus, SimulationImage,
    StagePredecessors, StageRole, run_scalar, validate,
};

const INPUT: &str = include_str!("fixtures/nvls_witness.toml");
const HEADS: &str = "nvls_heads = [2, 0]";
const SOURCE: &str = "sources = [3, 1, 0, 2]";
const TAG: u64 = 1 << 62;

fn lower(text: &str) -> Result<SimulationImage, String> {
    let path = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(path.path(), text).unwrap();
    compile_config(path.path()).map_err(|e| e.to_string())
}

fn plain() -> String {
    let (header, rest) = INPUT.split_once("[[compute]]").unwrap();
    let (_, collective) = rest.split_once("collective_type").unwrap();
    let (body, _) = collective.split_once("[[compute]]").unwrap();
    format!("{header}[[collective]]\ncollective_type{body}")
}

#[test]
fn only_multicast_results_gate_the_successor() {
    let image = lower(INPUT).unwrap();
    let hosts = [3, 1, 0, 2];
    let heads = [2, 0, 2, 0];
    let ranges = [(0, 65536), (65536, 65536), (131072, 16384), (147456, 3617)];
    let mut elapsed = BTreeMap::new();
    let mut timers = 0;
    let mut result_bytes = [0; 4];
    let mut phases = [0; 2];
    assert_eq!(image.flows.len(), 36);
    assert_eq!(image.stage_joins.len(), 36);
    for host in &image.host_states {
        for (g, stage) in host.generators_with_stages() {
            let s = stage.unwrap();
            let d = s.dependencies;
            let f = &image.flows[g.flow.0 as usize];
            assert!(f.route.is_empty() && f.reverse_route.is_empty());
            let FlowGeneratorKind::Constant(t) = g.kind else {
                panic!("unexpected fabric traffic")
            };
            match s.role {
                StageRole::Compute(c) if c.compute_id >= TAG => {
                    let j = (c.compute_id - TAG) as usize;
                    assert_eq!(g.flow.0, [2, 4, 10, 12][j]);
                    assert_eq!((c.group_size, c.rank), (1, 0));
                    assert_eq!((f.source.0, f.target.0), (hosts[heads[j]], hosts[heads[j]]));
                    assert_eq!(d.local.count(), 1);
                    assert_eq!(d.inbound.count(), 3);
                    assert_eq!(d.inbound_predecessor_bytes, 3 * ranges[j].1);
                    assert_eq!(c.duration_ns, [474, 474, 147, 62][j]);
                    result_bytes[heads[j]] += ranges[j].1;
                    timers += 1;
                }
                StageRole::Compute(c) if c.duration_ns == 1000 => {
                    let head = matches!(f.source.0, 0 | 3);
                    assert_eq!(
                        (d.local.count(), d.inbound.count()),
                        if head { (6, 2) } else { (0, 4) }
                    );
                    assert!(
                        d.local
                            .iter(&image.stage_joins)
                            .chain(d.inbound.iter(&image.stage_joins))
                            .all(|id| (16..28).contains(&id.0))
                    );
                }
                StageRole::Compute(_) => assert!(d.prerequisites_complete()),
                StageRole::Collective(c) => {
                    assert_eq!(c.algorithm as u8, 11);
                    assert_eq!(c.channel_policy as u8, 8);
                    let j = (c.channel - 4) as usize;
                    let h = heads[j];
                    let r = (0..4).filter(|&r| r != h).nth(c.step as usize - 1).unwrap();
                    let back = c.phase == CollectivePhase::Broadcast;
                    assert!(back || c.phase == CollectivePhase::Reduce);
                    phases[usize::from(back)] += 1;
                    let (src, dst) = if back { (h, r) } else { (r, h) };
                    assert_eq!(c.rank as usize, src);
                    assert_eq!((f.source.0, f.target.0), (hosts[src], hosts[dst]));
                    assert_eq!((c.chunk_offset_bytes, c.chunk_bytes), ranges[j]);
                    assert_eq!(t.packet_size_bytes, c.chunk_bytes);
                    assert!(t.first_departure_ns > 0 && t.interval_ns > 0);
                    assert_eq!(t.first_departure_ns + t.interval_ns, [274, 274, 110, 68][j]);
                    assert_eq!(d.inbound.count(), 0);
                    let parent = if back {
                        result_bytes[dst] += c.chunk_bytes;
                        [2, 4, 10, 12][j]
                    } else {
                        28 + hosts[src]
                    };
                    assert_eq!(d.local, StagePredecessors::One(FlowId(parent)));
                    if back {
                        elapsed.insert(g.flow, (j, t.first_departure_ns));
                    }
                }
            }
        }
    }
    assert_eq!(phases, [12, 12]);
    assert_eq!(timers, 4);
    assert_eq!(result_bytes, [151073; 4]);
    let result = run_scalar(&image, None).unwrap();
    assert!(result.pending_events.is_empty());
    for host in &result.host_states {
        for (g, stage) in host.generators_with_stages() {
            let s = stage.unwrap();
            assert!(s.dependencies.prerequisites_complete());
            assert_eq!(g.next_emission.status, GeneratorStatus::Finished);
            let time = g.next_emission.departure_time_ns;
            if let Some(&(j, lane)) = elapsed.get(&g.flow) {
                assert_eq!(time + lane, [3022, 3022, 2367, 2198][j]);
            } else if matches!(s.role,StageRole::Compute(c) if c.duration_ns==1000) {
                assert_eq!(time, 4022);
            }
        }
    }
}

#[test]
fn omit_inactive_heads_and_align_only_an_incomplete_round() {
    for (s, k) in [
        (1, 1),
        (16384, 1),
        (16385, 2),
        (40000, 2),
        (131072, 2),
        (131073, 3),
        (151073, 4),
    ] {
        let text = plain().replace("size = 151073", &format!("size = {s}"));
        let image = lower(&text).unwrap();
        assert_eq!(image.flows.len(), k * 7);
        assert_eq!(image.initial_events.len(), k * 3);
        assert!(run_scalar(&image, None).unwrap().pending_events.is_empty());
    }
}

#[test]
fn two_ranks_use_a_single_input_a_single_timer_and_a_single_result() {
    let text = plain()
        .replace("flow_count = 4", "flow_count = 2")
        .replace(SOURCE, "sources = [7, 4]")
        .replace(HEADS, "nvls_heads = [1]")
        .replace("size = 151073", "size = 1")
        .replace("initial_delay = 0.0", "initial_delay = 0.000001");
    let image = lower(&text).unwrap();
    assert_eq!(image.flows.len(), 3);
    assert!(image.stage_joins.is_empty());
    let result = run_scalar(&image, None).unwrap();
    let last = result
        .host_states
        .iter()
        .flat_map(|h| h.generators.iter())
        .find(|g| g.flow.0 == 2)
        .unwrap();
    let FlowGeneratorKind::Constant(t) = last.kind else {
        unreachable!()
    };
    assert_eq!(
        last.next_emission.departure_time_ns + t.first_departure_ns,
        1000 + 52 + 38 + 52
    );
}

#[test]
fn unnamed_set_members_keep_private_timer_ids_and_duplicate_ordinals() {
    let one = plain();
    let (header, body) = one.split_once("[[collective]]").unwrap();
    let repeated = format!("{one}[[collective]]{body}");
    let set = format!(
        "{header}[[collective_set]]\ncollective_count = 2{}",
        body.replace(SOURCE, "sources = [[3,1,0,2],[3,1,0,2]]")
            .replace("[collective.", "[collective_set.")
    );
    let image = lower(&set).unwrap();
    assert!(image == lower(&repeated).unwrap());
    assert_eq!(image.flows.len(), 56);
    let result = run_scalar(&image, None).unwrap();
    assert!(result.pending_events.is_empty());
}

#[test]
fn reject_missing_heads_foreign_hosts_and_incompatible_overrides() {
    assert!(lower(INPUT).is_ok());
    for (old, new) in [
        (HEADS, ""),
        (HEADS, "nvls_heads = []"),
        (HEADS, "nvls_heads = [2, 2]"),
        (HEADS, "nvls_heads = [4]"),
        ("nvls_chunk_bytes = 65536", ""),
        ("reduce_ns = 37", ""),
        ("65536", "0"),
        ("37\n", "0\n"),
        ("151073", "0"),
        (SOURCE, "sources = [3, 1, 4, 2]"),
        (SOURCE, "sources = [3, 1, 0, 0]"),
        ("2400000000000", "0"),
        ("nvlink_rate_bps = 2400000000000", ""),
        ("NvlsAllReduce", "RingAllReduce"),
        ("NvlsAllReduce", "AllToAll"),
        (HEADS, "nvls_heads = [1]\nchannels = [[3,1,0,2]]"),
        (HEADS, "nvls_heads = [1]\nchunk = \"EqualRemainderLast\""),
        (HEADS, "nvls_heads = [1]\nroot_rank = 0"),
        (HEADS, "nvls_heads = [1]\ndimensions = [2, 2]"),
        (HEADS, "nvls_heads = [1]\ntree_channels = 2"),
        ("151073", "9223372036854775807"),
    ] {
        let bad = INPUT.replace(old, new);
        assert_ne!(bad, INPUT);
        assert!(lower(&bad).is_err(), "accepted {old} -> {new}");
    }
}

#[test]
fn reject_forged_head_timers_and_mismatched_return_legs() {
    let image = lower(INPUT).unwrap();
    for which in 0..10 {
        let mut bad = image.clone();
        let id = if which < 4 { 2 } else { 16 };
        let (g, stage) = bad
            .host_states
            .iter_mut()
            .flat_map(|h| h.generators_with_stages_mut())
            .find(|(g, _)| g.flow.0 == id)
            .unwrap();
        let s = stage.unwrap();
        let FlowGeneratorKind::Constant(ref mut t) = g.kind else {
            unreachable!()
        };
        match &mut s.role {
            StageRole::Compute(c) => match which {
                0 => c.compute_id += 8,
                1 => s.dependencies.local = StagePredecessors::None,
                2 => {
                    c.duration_ns += 1;
                    t.interval_ns += 1;
                }
                _ => s.dependencies.inbound_predecessor_bytes -= 1,
            },
            StageRole::Collective(c) => match which {
                4 => c.rank = 1,
                5 => c.channel += 1,
                6 => c.chunk_offset_bytes += 1,
                7 => s.dependencies.local = StagePredecessors::One(FlowId(10)),
                8 => t.interval_ns += 1,
                _ => t.first_departure_ns = 0,
            },
        }
        assert!(
            validate(&bad, Backend::Scalar).is_err(),
            "accepted change {which}"
        );
    }
}

#[test]
fn a_private_reduction_cannot_gate_another_stripe() {
    let mut bad = lower(INPUT).unwrap();
    // Timers 2 and 10 belong to the same physical head on different stripes.
    let (_, stage) = bad
        .host_states
        .iter_mut()
        .flat_map(|h| h.generators_with_stages_mut())
        .find(|(g, _)| g.flow.0 == 10)
        .unwrap();
    stage.unwrap().dependencies.local = StagePredecessors::One(FlowId(2));
    assert!(validate(&bad, Backend::Scalar).is_err());
}

#[cfg(feature = "test")]
#[test]
fn width_covers_every_later_activation_from_every_cut() {
    use days_executor::{ObservationMode, run_scalar_with_observations, stage_widths_for_testing};
    use std::collections::BTreeSet;

    for text in [
        INPUT.to_string(),
        plain(),
        plain().replace(HEADS, "nvls_heads = [1]"),
    ] {
        let image = lower(&text).unwrap();
        let full = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        let mut times = BTreeSet::from([0]);
        for event in full.diagnostics.unwrap().mechanism_transitions {
            let ns = event.key().time_ns;
            times.extend([ns, ns + 1]);
        }
        let mut peaks = vec![0; image.host_states.len()];
        for ns in times.into_iter().rev() {
            let run = run_scalar(&image, Some(ns)).unwrap();
            let mut cut = image.clone();
            cut.host_states = run.host_states;
            cut.switch_states = run.switch_states;
            cut.initial_packets = run.resident_packets;
            cut.initial_events = run.pending_events;
            validate(&cut, Backend::Scalar).unwrap();
            let widths = stage_widths_for_testing(&cut);
            let mut widths = widths.iter();
            for (host, peak) in cut.host_states.iter().zip(&mut peaks) {
                let mut active = 0;
                let mut unfinished = 0;
                for (g, s) in host.generators_with_stages() {
                    if matches!(
                        g.next_emission.status,
                        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                    ) {
                        unfinished += 1;
                        active += usize::from(s.unwrap().activated);
                    }
                }
                *peak = (*peak).max(active);
                let width = if unfinished > 0 {
                    *widths.next().unwrap()
                } else {
                    0
                };
                assert!(
                    *peak <= width && width <= unfinished,
                    "cut {ns} ns: peak {peak}, width {width}, unfinished {unfinished}"
                );
            }
            assert!(widths.next().is_none());
        }
        assert!(peaks.iter().any(|&n| n >= 4));
        println!(
            "record=nvls_width widths={:?} peaks={peaks:?}",
            stage_widths_for_testing(&image)
        );
    }
}

fn moved_deadline(cut: u64, id: u64, change: i64) -> Result<(), String> {
    move_at(INPUT, cut, id, change)
}

fn move_at(input: &str, cut: u64, id: u64, change: i64) -> Result<(), String> {
    let mut image = lower(input).unwrap();
    let run = run_scalar(&image, Some(cut)).unwrap();
    image.host_states = run.host_states;
    image.switch_states = run.switch_states;
    image.initial_packets = run.resident_packets;
    image.initial_events = run.pending_events;
    validate(&image, Backend::Scalar).unwrap();

    let timer = image
        .host_states
        .iter_mut()
        .flat_map(|h| &mut h.generators)
        .find(|g| g.flow == FlowId(id))
        .unwrap();
    let next = &mut timer.next_emission;
    assert_eq!(next.status, GeneratorStatus::Scheduled);
    let event = image
        .initial_events
        .iter_mut()
        .find(|e| e.kind == days_executor::EventKind::PacingTimer && e.payload == next.payload)
        .unwrap();
    assert_eq!(event.key.time_ns, next.departure_time_ns);
    next.departure_time_ns = next.departure_time_ns.checked_add_signed(change).unwrap();
    event.key.time_ns = next.departure_time_ns;
    image.initial_events.sort_by_key(|e| e.key);
    validate(&image, Backend::Scalar).map_err(|e| e.to_string())
}

#[test]
fn imported_timer_cannot_start_before_the_last_input() {
    // The three inputs arrive at 2274 ns. Even with a matching pending
    // event, a 474 ns reduction cannot have a deadline before 2748.
    assert!(moved_deadline(2300, 2, -1).is_err());
}

#[test]
fn imported_multicast_cannot_delay_one_recipient() {
    // Each lead depends on the lane. All three start at the same
    // completion of the private timer and arrive at 3022 ns.
    assert!(moved_deadline(2750, 16, 1).is_err());
}

#[test]
fn imports_check_entry_and_group_clocks() {
    // A gather cannot start before begin's timer at 2000 ns, or lag it.
    assert!(moved_deadline(2100, 1, -1).is_err());
    assert!(moved_deadline(2100, 1, 1).is_err());
    // When all of its predecessor times are known the reduction starts
    // at the last arrival. Its deadline cannot slip either.
    assert!(moved_deadline(2300, 2, 1).is_err());
}

#[test]
fn imports_need_one_rail_one_reduction_cost_and_one_packet_size() {
    let image = lower(INPUT).unwrap();
    for change in 0..5 {
        let mut bad = image.clone();
        match change {
            0 | 1 => {
                let link = bad
                    .links
                    .iter_mut()
                    .find(|l| l.source.0 < 8 && l.target.0 < 8)
                    .unwrap();
                if change == 0 {
                    link.rate_bps /= 2;
                } else {
                    link.propagation_ns += 2;
                }
            }
            2 => {
                // A change to just the short final stripe cannot come
                // from the same reduction cost as the rest.
                let (timer, stage) = bad
                    .host_states
                    .iter_mut()
                    .flat_map(|h| h.generators_with_stages_mut())
                    .find(|(g, _)| g.flow == FlowId(12))
                    .unwrap();
                let StageRole::Compute(c) = &mut stage.unwrap().role else {
                    unreachable!()
                };
                let FlowGeneratorKind::Constant(t) = &mut timer.kind else {
                    unreachable!()
                };
                c.duration_ns += 1;
                t.interval_ns += 1;
            }
            3 => {
                // Even with both directions changed alike, the short
                // stripe cannot have a larger packet delay than a full one.
                for (g, stage) in bad
                    .host_states
                    .iter_mut()
                    .flat_map(|h| h.generators_with_stages_mut())
                {
                    if let StageRole::Collective(s) = stage.unwrap().role {
                        if s.chunk_bytes == 3617 {
                            let FlowGeneratorKind::Constant(t) = &mut g.kind else {
                                unreachable!()
                            };
                            t.interval_ns += 1;
                        }
                    }
                }
            }
            _ => {
                // Reserved timers must belong to a stripe of an existing group.
                let (_, stage) = bad
                    .host_states
                    .iter_mut()
                    .flat_map(|h| h.generators_with_stages_mut())
                    .find(|(g, _)| g.flow == FlowId(32))
                    .unwrap();
                let StageRole::Compute(c) = &mut stage.unwrap().role else {
                    unreachable!()
                };
                c.compute_id = TAG + (1 << 32);
            }
        }
        assert!(
            validate(&bad, Backend::Scalar).is_err(),
            "accepted {change}"
        );
    }
}

#[test]
fn routed_predecessors_release_each_ranks_gathers_together() {
    let path = r#"
[[collective]]
name = "path"
collective_type = "Broadcast"
root_rank = 0
flow_type = "TCP"
flow_count = 5
sources = [3, 1, 2, 4, 0]

[collective.traffic]
initial_delay = 0.0
size = 5003
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 500, high = 500 }

[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#;
    let input = INPUT.replace("after = \"begin\"", "after = [\"begin\", \"path\"]") + path;
    // Host 0 waits on the same TCP receipt and compute stage for both
    // stripes. The receipt time is absent, but both starts must agree.
    for id in [10, 18] {
        assert!(move_at(&input, 15964, id, 0).is_ok());
        assert!(move_at(&input, 15964, id, 1).is_err());
    }
}
