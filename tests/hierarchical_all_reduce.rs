//! Replay the actual stage DAG with one bit per original contributor.
use std::collections::BTreeMap;

use days::scenario::compile_config;
use days_executor::{
    Backend,
    CollectivePhase::{AllGather, ReduceScatter},
    FlowGeneratorKind, FlowId, GeneratorStatus, SimulationImage, StagePredecessors, StageRole,
    run_scalar, validate,
};

const RAIL: &str = include_str!("fixtures/hierarchy_rail.toml");
const DIMS: &str = "dimensions = [2, 4]";

fn lower(text: &str) -> Result<SimulationImage, String> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path()).map_err(|e| e.to_string())
}

fn subset(g: usize, s: usize, hosts: &[u64]) -> String {
    RAIL.replace("gpus = 8", "gpus = 16")
        .replace("gpus_per_server = 2", "gpus_per_server = 4")
        .replace("flow_count = 8", &format!("flow_count = {}", g * s))
        .replace("size = 8000", &format!("size = {}", g * s * 1000))
        .replace(
            DIMS,
            &format!("dimensions = [{g}, {s}]\nsources = {hosts:?}"),
        )
}

fn replay(text: &str, g: usize, s: usize, stride: u32, hosts: &[u64]) {
    let image = lower(text).unwrap();
    let n = g * s;
    let steps = g - 1 + s - 1;
    let mut messages = BTreeMap::new();
    for host in &image.host_states {
        for (generator, stage) in host.generators_with_stages() {
            let stage = stage.unwrap();
            let StageRole::Collective(c) = stage.role else {
                panic!("unexpected fold")
            };
            assert_eq!((c.algorithm as u8, c.channel_policy as u8), (9, 6));
            assert_eq!(c.channel, stride * 65536 + g as u32);
            let notify = matches!(generator.kind, FlowGeneratorKind::Constant(_));
            let key = (c.phase, c.step as usize, c.rank as usize);
            assert!(
                messages
                    .insert(key, (generator.flow, c, stage.dependencies, notify))
                    .is_none()
            );
        }
    }
    assert_eq!(messages.len(), 2 * n * steps);
    let mut data: Vec<Vec<u32>> = (0..n).map(|r| vec![1 << r; n]).collect();
    let mut previous = vec![None; n];
    let (mut local, mut routed) = (0, 0);
    for phase in [ReduceScatter, AllGather] {
        for step in 1..=steps {
            let across = if phase == ReduceScatter {
                step >= g
            } else {
                step < s
            };
            let mut next = data.clone();
            for r in 0..n {
                let (id, c, deps, notify) = messages[&(phase, step, r)];
                assert_ne!(notify, across);
                let (peer, inbound) = if across {
                    ((r + g) % n, (r + n - g) % n)
                } else {
                    (r / g * g + (r + 1) % g, r / g * g + (r + g - 1) % g)
                };
                let f = &image.flows[id.0 as usize];
                assert_eq!((f.source.0, f.target.0), (hosts[r], hosts[peer]));
                if let Some((send, receipt, bytes)) = previous[r] {
                    assert_eq!(deps.local.one(), Some(send));
                    assert_eq!(deps.inbound.one(), Some(receipt));
                    assert_eq!(deps.inbound_predecessor_bytes, bytes);
                } else {
                    assert!(deps.prerequisites_complete());
                }
                previous[r] = Some((id, messages[&(phase, step, inbound)].0, c.chunk_bytes));
                let first = (c.chunk_offset_bytes / 1000) as usize;
                assert_eq!(c.chunk_offset_bytes % c.chunk_bytes, 0);
                if across {
                    routed += c.chunk_bytes;
                    assert_eq!(first / s, r % g);
                    assert_eq!(c.chunk_bytes, 1000);
                } else {
                    local += c.chunk_bytes;
                    assert_eq!(c.chunk_bytes, 1000 * s as u64);
                }
                for b in first..first + (c.chunk_bytes / 1000) as usize {
                    let input = data[r][b];
                    assert_ne!(input, 0);
                    assert_eq!(input & next[peer][b], 0, "duplicate contribution");
                    next[peer][b] |= input;
                    if phase == ReduceScatter {
                        next[r][b] = 0;
                    }
                }
            }
            data = next;
        }
        for (r, row) in data.iter().enumerate() {
            for (b, &mask) in row.iter().enumerate() {
                let own = b == r % g * s + r / g;
                assert_eq!(
                    mask,
                    if phase == AllGather || own {
                        (1 << n) - 1
                    } else {
                        0
                    }
                );
            }
        }
    }
    assert_eq!(local, (2 * n * (g - 1) * s * 1000) as u64);
    assert_eq!(routed, (2 * n * (s - 1) * 1000) as u64);
    let run = run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());
    for host in run.host_states {
        for (gen_state, stage) in host.generators_with_stages() {
            assert_eq!(gen_state.next_emission.status, GeneratorStatus::Finished);
            assert!(stage.unwrap().dependencies.prerequisites_complete());
        }
    }
}

#[test]
fn the_reduced_slice_stays_on_its_rail_until_local_gather() {
    replay(RAIL, 2, 4, 2, &[0, 1, 2, 3, 4, 5, 6, 7]);
    for (g, s, hosts) in [
        (3, 3, &[1, 2, 3, 5, 6, 7, 13, 14, 15][..]),
        (1, 4, &[3, 7, 11, 15]),
        (3, 1, &[8, 10, 11]),
        (1, 1, &[6]),
    ] {
        replay(&subset(g, s, hosts), g, s, 4, hosts);
    }
}

#[test]
fn reject_invalid_shapes_and_misaligned_rails() {
    for routing in ["1", "[]", "{ path = [1, 3] }"] {
        let text = RAIL.replace(DIMS, &format!("{DIMS}\nrouting = {routing}"));
        let err = lower(&text).unwrap_err();
        assert!(
            err.contains("unsupported collective source routing"),
            "{err}"
        );
    }
    for text in [
        RAIL.replace(DIMS, ""),
        RAIL.replace(DIMS, "dimensions = [2, 3]"),
        RAIL.replace(DIMS, "dimensions = [0, 4]"),
        RAIL.replace(DIMS, "dimensions = [4, 2]"),
        RAIL.replace("size = 8000", "size = 8001"),
        RAIL.replace("HierarchicalAllReduce", "RingAllReduce"),
        RAIL.replace(DIMS, "dimensions = [2, 4]\nchannels = [[0,1,2,3,4,5,6,7]]"),
        RAIL.replace(DIMS, "dimensions = [2, 4]\nsinks = [0,1,2,3,4,5,6,7]"),
        RAIL.replace(DIMS, "dimensions = [2, 4]\nchunk = \"UniformFloor\""),
        RAIL.replace(DIMS, "dimensions = [2, 4]\ntree_channels = 2"),
        subset(2, 2, &[0, 1, 4, 6]),
        subset(2, 2, &[0, 4, 8, 12]),
        subset(2, 2, &[1, 0, 5, 4]),
        subset(2, 2, &[8, 9, 4, 5]),
        subset(2, 2, &[0, 1, 4, 4]),
        subset(2, 2, &[0, 1, 4, 17]),
        include_str!("fixtures/recursive_unseeded.toml").replace(
            "RecursiveAllReduce\"",
            "HierarchicalAllReduce\"\ndimensions = [2,4]",
        ),
    ] {
        let error = lower(&text).unwrap_err();
        assert!(
            !error.contains("unknown field") && !error.contains("unsupported collective algorithm"),
            "{error}"
        );
    }
}

#[test]
fn imported_groups_match_each_coordinate_chunk_and_join() {
    let image = lower(RAIL).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    for which in 0..7 {
        let mut bad = image.clone();
        let stage = bad
            .host_states
            .iter_mut()
            .flat_map(|h| h.stages.iter_mut().flatten())
            .find(|st| {
                matches!(st.role, StageRole::Collective(c)
                if c.rank == 0 && c.phase == AllGather && c.step == 4)
            })
            .unwrap();
        let StageRole::Collective(c) = &mut stage.role else {
            panic!()
        };
        match which {
            0 => c.channel += 1,
            1 => c.step = 5,
            2 => c.chunk_offset_bytes = c.chunk_bytes,
            3 => stage.dependencies.local = StagePredecessors::None,
            4 => {
                stage.dependencies.inbound = StagePredecessors::None;
                stage.dependencies.inbound_predecessor_bytes = 0;
            }
            5 => stage.dependencies.local = StagePredecessors::One(FlowId(0)),
            _ => {
                for st in bad
                    .host_states
                    .iter_mut()
                    .flat_map(|h| h.stages.iter_mut().flatten())
                {
                    let StageRole::Collective(s) = &mut st.role else {
                        panic!()
                    };
                    s.channel = 4 * 65536 + 2;
                }
            }
        }
        assert!(validate(&bad, Backend::Scalar).is_err(), "change {which}");
    }
}

#[test]
fn named_exit_needs_just_the_final_send_and_receipt() {
    let mut image = lower(include_str!("fixtures/hierarchy_witness.toml")).unwrap();
    let mut exits = 0;
    for h in &mut image.host_states {
        for stage in h.stages.iter_mut().flatten() {
            if matches!(stage.role, StageRole::Compute(c) if c.duration_ns == 1000) {
                assert!(stage.dependencies.local.one().is_some());
                assert!(stage.dependencies.inbound.one().is_some());
                assert_eq!(stage.dependencies.inbound_predecessor_bytes, 4000);
                exits += 1;
                if exits == 1 {
                    stage.dependencies.inbound = StagePredecessors::None;
                    stage.dependencies.inbound_predecessor_bytes = 0;
                }
            }
        }
    }
    assert_eq!(exits, 8);
    assert!(
        validate(&image, Backend::Scalar)
            .unwrap_err()
            .to_string()
            .contains("incomplete exit")
    );
}

#[test]
fn dimensions_are_checked_before_allocating_a_schedule() {
    use days_executor::hierarchy::{channel, placed, steps};

    // A single nontrivial axis has 2n(n−1) transfers.
    for (n, expected) in [(46_341_u32, Some(46_340)), (46_342, None)] {
        assert_eq!(steps(n.into(), 1, n, n.into()), expected);
        assert_eq!(steps(n.into(), n, 1, n.into()), expected);
    }
    let max = u32::MAX;
    assert_eq!(steps(max.into(), max, 1, max.into()), None);
    assert_eq!(steps(u64::from(max).pow(2), max, max, u64::MAX), None);
    assert_eq!(steps(1, 1, 1, 0), None);
    assert_eq!(steps(0, 0, 0, 0), None);
    assert_eq!(steps(3, 1, 3, u64::MAX), Some(2));
    assert!(placed(&[65_534, 131_069], 1, 65_535));
    assert!(!placed(&[65_535, 131_071], 1, 65_536));
    assert_eq!(channel(65_535, 1), 0xffff_0001);
}

#[test]
fn one_rank_cannot_gate_a_compute_stage() {
    let mut text = subset(1, 1, &[6]).replace(
        "dimensions = [1, 1]",
        "name = \"only\"\ndimensions = [1, 1]",
    );
    text.push_str(
        "\n[[compute]]\nname = \"out\"\nhosts = [6]\nduration_ns = 1000\nafter = \"only\"\n",
    );
    let message = lower(&text).unwrap_err();
    assert!(message.contains("has no stages"), "{message}");
}

#[test]
fn a_hierarchical_set_shares_dimensions_and_checks_each_member() {
    let (head, group) = RAIL.split_once("[[collective]]").unwrap();
    let first = "[0, 1, 2, 3]";
    let second = "[4, 5, 6, 7]";
    let group = group
        .replace("flow_count = 8", "flow_count = 4")
        .replace(DIMS, "dimensions = [2, 2]");
    let mut explicit = head.to_owned();
    for hosts in [first, second] {
        explicit.push_str(&format!("[[collective]]\nsources = {hosts}\n{group}"));
    }
    let set = format!(
        "{head}[[collective_set]]\ncollective_count = 2\nsources = [{first}, {second}]\n{}",
        group.replace("[collective.", "[collective_set.")
    );
    assert!(lower(&explicit).unwrap() == lower(&set).unwrap());
    for invalid in [
        set.replace(second, "[4, 5, 6, 3]"),
        set.replace("dimensions = [2, 2]", ""),
        set.replace("HierarchicalAllReduce", "AllToAll"),
    ] {
        assert!(lower(&invalid).is_err());
    }
}

#[test]
fn imported_width_must_partition_all_hosts() {
    let base = lower(&subset(2, 1, &[0, 1])).unwrap();
    validate(&base, Backend::Scalar).unwrap();
    for width in [3, 65_535] {
        let mut bad = base.clone();
        set_width(&mut bad, 0, width);
        assert!(validate(&bad, Backend::Scalar).is_err(), "width {width}");
    }
}

#[test]
fn imported_groups_share_one_physical_width() {
    let mut text = subset(2, 1, &[0, 1]);
    let peer = subset(2, 1, &[4, 5]);
    text.push_str(&peer[peer.find("[[collective]]").unwrap()..]);
    let base = lower(&text).unwrap();
    validate(&base, Backend::Scalar).unwrap();
    for id in [0, 1] {
        let mut bad = base.clone();
        set_width(&mut bad, id, 2);
        assert!(validate(&bad, Backend::Scalar).is_err(), "group {id}");
    }
}

fn set_width(image: &mut SimulationImage, group: u64, width: u32) {
    let mut changed = 0;
    for host in &mut image.host_states {
        for stage in host.stages.iter_mut().flatten() {
            let StageRole::Collective(c) = &mut stage.role else {
                panic!("unexpected stage")
            };
            if c.collective_id == group {
                c.channel = width * 65_536 + 2;
                changed += 1;
            }
        }
    }
    assert_eq!(changed, 4);
}
