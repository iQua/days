//! Replay the wire chunks as distinct symbolic blocks and contributor masks.
use std::collections::BTreeMap;

use days::scenario::compile_config;
use days_executor::{
    Backend,
    CollectivePhase::{AllGather, ReduceScatter},
    CollectiveStage, FlowId, GeneratorStatus, SimulationImage, StagePredecessors, StageRole,
    run_scalar, validate,
};

const WITNESS: &str = include_str!("fixtures/recursive_witness.toml");
const PLAIN: &str = include_str!("fixtures/recursive_unseeded.toml");
const RAIL: &str = include_str!("fixtures/recursive_rail.toml");
const ORDER: &str = "sources = [5, 0, 7, 3, 1, 6, 4, 2]";
const SLOTS: [usize; 8] = [0, 4, 2, 6, 1, 5, 3, 7];

fn lower(text: &str) -> Result<SimulationImage, String> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path()).map_err(|e| e.to_string())
}

fn stages(image: &SimulationImage) -> BTreeMap<FlowId, CollectiveStage> {
    image
        .host_states
        .iter()
        .flat_map(|h| h.generators_with_stages())
        .map(|(g, s)| (g.flow, s.expect("all generators are stages")))
        .collect()
}

fn finish(image: &SimulationImage) {
    let run = run_scalar(image, None).unwrap();
    assert!(run.pending_events.is_empty());
    for h in run.host_states {
        for (g, s) in h.generators_with_stages() {
            assert_eq!(g.next_emission.status, GeneratorStatus::Finished);
            assert!(s.unwrap().dependencies.prerequisites_complete());
        }
    }
}

#[test]
fn distinct_inputs_arrive_exactly_once_in_rank_order() {
    let image = lower(WITNESS).unwrap();
    let table = stages(&image);
    assert_eq!(table.len(), 48 + 24 + 24 + 24);
    let mut msgs = BTreeMap::new();
    let mut timers = BTreeMap::new();
    for (&id, stage) in &table {
        match stage.role {
            StageRole::Collective(s) => {
                assert_eq!(s.algorithm as u8, 6 + s.collective_id as u8);
                assert_eq!(s.channel_policy as u8, 5);
                assert_eq!(s.channel, 0);
                assert!(
                    msgs.insert((s.collective_id, s.phase, s.rank as usize, s.step), id)
                        .is_none()
                );
            }
            StageRole::Compute(c) => {
                timers.insert((c.compute_id, image.flows[id.0 as usize].source.0), id);
            }
        }
    }
    let check = |id: FlowId, mut local: Vec<FlowId>, incoming: Option<FlowId>| {
        local.sort_unstable();
        let deps = table[&id].dependencies;
        assert_eq!(
            deps.local.iter(&image.stage_joins).collect::<Vec<_>>(),
            local,
            "{id:?}"
        );
        assert_eq!(
            deps.inbound.iter(&image.stage_joins).collect::<Vec<_>>(),
            incoming.into_iter().collect::<Vec<_>>()
        );
        let bytes = incoming.map_or(0, |key| match table[&key].role {
            StageRole::Collective(s) => s.chunk_bytes,
            _ => panic!("timer cannot be inbound"),
        });
        assert_eq!(deps.inbound_predecessor_bytes, bytes);
    };
    let mut exits = BTreeMap::new();
    for group in 0..3 {
        let hosts = if group == 0 {
            [0, 1, 2, 3, 4, 5, 6, 7]
        } else {
            [5, 0, 7, 3, 1, 6, 4, 2]
        };
        let block = if group == 0 { 1000 } else { 501 };
        let mut data: [[u8; 8]; 8] = std::array::from_fn(|r| {
            if group == 2 {
                let mut inputs = [0; 8];
                inputs[r] = 1 << r;
                inputs
            } else {
                [1 << r; 8]
            }
        });
        let mut prior = [None; 8];
        for phase in [ReduceScatter, AllGather] {
            if (phase == ReduceScatter && group == 2) || (phase == AllGather && group == 1) {
                continue;
            }
            let mut volume = [0; 8];
            for step in 1..=3 {
                let distance = if phase == ReduceScatter {
                    1 << (step - 1)
                } else {
                    8 >> step
                };
                let mut next = data;
                for (r, &host) in hosts.iter().enumerate() {
                    let id = msgs[&(group, phase, r, step)];
                    let peer = r ^ distance;
                    let flow = &image.flows[id.0 as usize];
                    assert_eq!((flow.source.0, flow.target.0), (host, hosts[peer]));
                    let StageRole::Collective(s) = table[&id].role else {
                        panic!()
                    };
                    assert_eq!(s.chunk_bytes, block * (4 / distance) as u64);
                    assert_eq!(s.chunk_offset_bytes % s.chunk_bytes, 0);
                    volume[r] += s.chunk_bytes;
                    let a = (s.chunk_offset_bytes / block) as usize;
                    let b = a + (s.chunk_bytes / block) as usize;
                    for &logical in &SLOTS[a..b] {
                        assert_ne!(data[r][logical], 0);
                        assert_eq!(data[r][logical] & next[peer][logical], 0);
                        next[peer][logical] |= data[r][logical];
                        if phase == ReduceScatter {
                            next[r][logical] = 0;
                        }
                    }
                    if let Some((local, received)) = prior[r] {
                        check(id, vec![local], Some(received));
                    } else {
                        let mut local = vec![timers[&(group, host)]];
                        let mut inbound = None;
                        if group > 0 {
                            let (sent, received) = exits[&(group - 1, host)];
                            local.push(sent);
                            inbound = Some(received);
                        }
                        check(id, local, inbound);
                    }
                    prior[r] = Some((id, msgs[&(group, phase, peer, step)]));
                }
                data = next;
            }
            assert_eq!(volume, [7 * block; 8]);
            for (r, row) in data.iter().enumerate() {
                for (b, &v) in row.iter().enumerate() {
                    let wanted = if phase == ReduceScatter && r != b {
                        0
                    } else if group == 2 {
                        1 << b
                    } else {
                        255
                    };
                    assert_eq!(
                        v, wanted,
                        "group {group} phase {phase:?} rank {r} logical block {b}"
                    );
                }
            }
        }
        for (r, host) in hosts.into_iter().enumerate() {
            let (sent, received) = prior[r].unwrap();
            exits.insert((group, host), (sent, received));
            if group < 2 {
                check(timers[&(group + 1, host)], vec![sent], Some(received));
            }
        }
    }
    finish(&image);
}

#[test]
fn rank_and_chunk_admission_precedes_expansion() {
    for algorithm in [
        "RecursiveAllReduce",
        "RecursiveAllGather",
        "RecursiveReduceScatter",
    ] {
        let text = PLAIN.replace("RecursiveAllReduce", algorithm);
        for bad in [
            text.replace("size = 8000", "size = 7999"),
            text.replace("flow_count = 8", "flow_count = 5")
                .replace(ORDER, "sources = [0,1,2,3,4]"),
            text.replace(ORDER, "sources = [0,1,2,3,4,5,6,0]"),
            text.replace(ORDER, "sources = [0,1,2,3,4,5,6,9]"),
            text.replace(ORDER, "sinks = [0,1,2,3,4,5,6,7]"),
            text.replace(ORDER, "tree_channels = 2"),
            text.replace(ORDER, "channels = [[0,1,2,3,4,5,6,7]]"),
            text.replace(ORDER, "chunk = \"UniformFloor\""),
        ] {
            let error = lower(&bad).unwrap_err();
            assert!(
                !error.contains("unsupported collective algorithm"),
                "{error}"
            );
        }
        for (count, expected) in [(1, 0), (2, 1), (4, 2), (8, 3)] {
            let n = usize::try_from(count).unwrap();
            let sized = text
                .replace("flow_count = 8", &format!("flow_count = {n}"))
                .replace(
                    ORDER,
                    &format!("sources = {:?}", (0..n).collect::<Vec<_>>()),
                );
            let image = lower(&sized).unwrap();
            assert_eq!(
                image.flows.len(),
                n * expected
                    * if algorithm == "RecursiveAllReduce" {
                        2
                    } else {
                        1
                    }
            );
            finish(&image);
        }
    }
}

#[test]
fn rail_uses_local_and_remote_stages_without_a_fold() {
    let rail = lower(RAIL).unwrap();
    assert_eq!(rail.flows.len(), 48);
    assert_eq!(
        rail.flows
            .iter()
            .filter(|f| f.source.0 / 2 == f.target.0 / 2)
            .count(),
        16
    );
    finish(&rail);
    let local = RAIL
        .replace("flow_count = 8", "flow_count = 2")
        .replace("sources = [1, 0, 4, 5, 3, 2, 6, 7]", "sources = [1,0]");
    let image = lower(&local).unwrap();
    assert_eq!(image.flows.len(), 4);
    finish(&image);
}

#[test]
fn imported_exchanges_require_the_opposite_delivery_and_correct_half() {
    let image = lower(PLAIN).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    for which in 0..4 {
        let mut bad = image.clone();
        let s = bad
            .host_states
            .iter_mut()
            .flat_map(|h| h.stages.iter_mut().flatten())
            .find(|s| {
                matches!(s.role, StageRole::Collective(c)
                    if c.rank == 0 && c.phase == AllGather && c.step == 1)
            })
            .unwrap();
        let StageRole::Collective(c) = &mut s.role else {
            panic!()
        };
        match which {
            0 => c.chunk_offset_bytes = c.chunk_bytes,
            1 => c.step = 2,
            2 => {
                s.dependencies.inbound = StagePredecessors::None;
                s.dependencies.inbound_predecessor_bytes = 0;
            }
            _ => {
                s.dependencies.local = StagePredecessors::None;
            }
        }
        assert!(validate(&bad, Backend::Scalar).is_err(), "change {which}");
    }
}

#[test]
fn stage_and_byte_bounds_do_not_allocate_the_rank_table() {
    use days_executor::recursive::depth;
    for n in [0, 3, 5, 6, 1 << 32, u64::MAX] {
        assert_eq!(depth(n, n, false), None);
    }
    assert_eq!(depth(8, 0, false), None);
    assert_eq!(depth(8, u64::MAX - 7, true), Some(3));
    assert_eq!(depth(1 << 26, 1 << 26, true), Some(26));
    assert_eq!(depth(1 << 27, 1 << 27, true), None);
    assert_eq!(depth(1 << 27, 1 << 27, false), Some(27));
    assert_eq!(depth(1 << 28, 1 << 28, false), None);
}

#[test]
fn a_stageless_group_cannot_release_a_dependent() {
    let text = PLAIN
        .replace(ORDER, "name = \"one\"\nsources = [0]")
        .replace("flow_count = 8", "flow_count = 1");
    assert!(lower(&text).unwrap().flows.is_empty());
    let invalid = format!(
        "{text}\n[[compute]]\nname = \"next\"\nhosts = [0]\nafter = \"one\"\nduration_ns = 500\n"
    );
    let error = lower(&invalid).unwrap_err();
    assert!(error.contains("no stages"), "{error}");
}

#[test]
fn blocked_notify_duration_must_fit_the_progress_record() {
    let text = RAIL
        .replace("flow_count = 8", "flow_count = 2")
        .replace("sources = [1, 0, 4, 5, 3, 2, 6, 7]", "sources = [1,0]")
        .replace("RecursiveAllReduce", "RecursiveAllGather")
        .replace(
            "[[collective]]",
            "[[compute]]\nname = \"start\"\nhosts = [0,1]\nduration_ns = 20\n\
             [[collective]]\nafter = \"start\"",
        );
    let image = lower(&text).unwrap();
    for lead in [(1_u64 << 63) - 1, 1_u64 << 63] {
        let mut cut = image.clone();
        let g = cut
            .host_states
            .iter_mut()
            .flat_map(|h| &mut h.generators)
            .find(|g| g.next_emission.status == GeneratorStatus::Blocked)
            .unwrap();
        let days_executor::FlowGeneratorKind::Constant(timer) = &mut g.kind else {
            panic!("expected a blocked same-server notification")
        };
        timer.interval_ns = lead;
        timer.first_departure_ns = 1 << 63;
        let f = &cut.flows[g.flow.0 as usize];
        let lane = cut
            .channels
            .iter_mut()
            .find(|ch| (ch.source, ch.target) == (f.source, f.target))
            .unwrap();
        lane.min_delay_ns = timer.first_departure_ns;
        if lead < 1 << 63 {
            validate(&cut, Backend::Scalar).unwrap();
        } else {
            let error = validate(&cut, Backend::Scalar).unwrap_err().to_string();
            assert!(error.contains("stage notify"), "{error}");
        }
    }
}
