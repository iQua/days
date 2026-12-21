//! Check the actual image, including local ACK and inbound delivery joins.
use std::collections::BTreeMap;

use days::scenario::compile_config;
use days_executor::{
    Backend, CollectiveAlgorithm, CollectiveChannelPolicy,
    CollectivePhase::{Broadcast, Reduce},
    CollectiveStage, FlowId, GeneratorStatus, SimulationImage, StagePredecessors, StageRole,
    run_scalar, validate,
};

const WITNESS: &str = include_str!("fixtures/tree_witness.toml");
const RAIL: &str = include_str!("fixtures/tree_rail.toml");
const ORDER: &str = "sources = [1, 0, 4, 5, 3, 2]";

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
        .map(|(g, s)| (g.flow, s.expect("every flow is a stage")))
        .collect()
}

fn completed(image: &SimulationImage) {
    let run = run_scalar(image, None).unwrap();
    assert!(run.pending_events.is_empty());
    for state in &run.host_states {
        for g in &state.generators {
            assert_eq!(g.next_emission.status, GeneratorStatus::Finished);
        }
    }
}

#[test]
fn paired_trees_resolve_every_entry_child_relay_and_receiver_join() {
    let image = lower(WITNESS).unwrap();
    let stages = stages(&image);
    assert_eq!(stages.len(), 16 + 24 + 10);
    let mut messages = BTreeMap::new();
    let mut computes = BTreeMap::new();
    for (&id, stage) in &stages {
        let flow = &image.flows[id.0 as usize];
        match stage.role {
            StageRole::Compute(c) => {
                computes.insert((c.compute_id, flow.source.0), id);
            }
            StageRole::Collective(s) => {
                assert_eq!(s.algorithm, CollectiveAlgorithm::TreeAllReduce);
                assert_eq!(s.channel_policy, CollectiveChannelPolicy::Tree);
                let key = (
                    s.collective_id,
                    s.channel,
                    s.phase,
                    flow.source.0,
                    flow.target.0,
                );
                assert!(messages.insert(key, id).is_none());
            }
        }
    }
    let mut exits = BTreeMap::<_, (Vec<_>, Vec<_>)>::new();
    let check = |id: FlowId, mut local: Vec<FlowId>, mut inbound: Vec<FlowId>| {
        local.sort_unstable();
        inbound.sort_unstable();
        let d = stages[&id].dependencies;
        assert_eq!(
            d.local.iter(&image.stage_joins).collect::<Vec<_>>(),
            local,
            "{id:?}"
        );
        assert_eq!(
            d.inbound.iter(&image.stage_joins).collect::<Vec<_>>(),
            inbound,
            "{id:?}"
        );
        let bytes: u64 = inbound
            .iter()
            .map(|i| match stages[i].role {
                StageRole::Collective(s) => s.chunk_bytes,
                _ => panic!("compute cannot be inbound"),
            })
            .sum();
        assert_eq!(d.inbound_predecessor_bytes, bytes);
    };
    // Expected parents in rank space. Every root is its own parent.
    let odd: &[&[usize]] = &[&[0, 2, 4, 2, 0], &[1, 1, 3, 0, 3]];
    let even: &[&[usize]] = &[&[0, 2, 0, 2], &[1, 3, 1, 3]];
    for (group, hosts, parents, sizes) in [
        (0, &[0, 1, 2, 3, 4][..], odd, &[1000, 1001][..]),
        (1, &[3, 1, 2, 0][..], even, &[1001, 1001, 1001, 1004][..]),
    ] {
        let mut offset = 0;
        for (k, &bytes) in sizes.iter().enumerate() {
            let tree = parents[k % 2];
            let get =
                |phase, a: usize, b: usize| messages[&(group, k as u32, phase, hosts[a], hosts[b])];
            for (child, &parent) in tree.iter().enumerate() {
                if parent == child {
                    continue;
                }
                for (phase, src, dst) in [(Reduce, child, parent), (Broadcast, parent, child)] {
                    let id = get(phase, src, dst);
                    let StageRole::Collective(s) = stages[&id].role else {
                        unreachable!()
                    };
                    assert_eq!(s.rank as usize, src);
                    assert_eq!(s.step as usize, (dst + hosts.len() - src) % hosts.len());
                    assert_eq!((s.chunk_offset_bytes, s.chunk_bytes), (offset, bytes));
                    let host = hosts[src];
                    if group == 0 {
                        exits.entry(host).or_default().0.push(id);
                        if phase == Broadcast {
                            exits.entry(hosts[dst]).or_default().1.push(id);
                        }
                    }
                    if phase == Broadcast && tree[src] != src {
                        check(id, vec![], vec![get(Broadcast, tree[src], src)]);
                        continue;
                    }
                    let (mut local, mut inbound) = if group == 0 {
                        (vec![], vec![])
                    } else {
                        exits[&host].clone()
                    };
                    // Compute groups are ordered by name (finish before start).
                    local.push(computes[&(1 - group, host)]);
                    for (rank, &up) in tree.iter().enumerate() {
                        if rank != src && up == src {
                            inbound.push(get(Reduce, rank, src));
                        }
                    }
                    check(id, local, inbound);
                }
            }
            offset += bytes;
        }
    }
    for (host, (local, inbound)) in exits {
        check(computes[&(0, host)], local, inbound);
    }
    completed(&image);
}

#[test]
fn rail_nodes_keep_declared_local_chains_even_with_one_server() {
    let image = lower(RAIL).unwrap();
    let stages = stages(&image);
    assert_eq!(stages.len(), 20);
    let mut local = 0;
    for (id, stage) in stages {
        let StageRole::Collective(s) = stage.role else {
            panic!("folded tree")
        };
        let flow = &image.flows[id.0 as usize];
        if flow.source.0 / 2 == flow.target.0 / 2 {
            local += 1;
            assert_eq!(s.rank % 2, u32::from(s.phase == Reduce));
        }
    }
    assert_eq!(local, 12);
    completed(&image);
    let single = RAIL
        .replace("flow_count = 6", "flow_count = 2")
        .replace(ORDER, "sources = [1, 0]");
    let image = lower(&single).unwrap();
    assert_eq!(image.flows.len(), 4);
    assert!(
        image
            .host_states
            .iter()
            .flat_map(|h| h.stages.iter().flatten())
            .all(|s| matches!(s.role, StageRole::Collective(_)))
    );
    completed(&image);
}

#[test]
fn admission_checks_stripes_before_reserving_the_table() {
    let config = |extra: &str| RAIL.replace(ORDER, &format!("{ORDER}\n{extra}"));
    for invalid in [
        config("tree_channels = 0"),
        config("tree_channels = 3"),
        config("tree_channels = 5004"),
        config("tree_channels = 4294967294").replace("size = 5003", "size = 5000000000"),
        config("channels = [[1,0,4,5,3,2]]"),
        config("chunk = \"UniformFloor\""),
        config("sinks = [0,4,5,3,2,1]"),
        config("tree_channels = 2").replace("TreeAllReduce", "AllToAll"),
        RAIL.replace(ORDER, "sources = [0,4,1,5,3,2]"),
        RAIL.replace(ORDER, "sources = [0,0,4,5,3,2]"),
        RAIL.replace(ORDER, "sources = [0,1,4,5,3,8]"),
        RAIL.replace(ORDER, "sources = [0]")
            .replace("flow_count = 6", "flow_count = 1"),
    ] {
        assert!(lower(&invalid).is_err(), "{invalid}");
    }
    let empty = RAIL
        .replace(ORDER, "")
        .replace("flow_count = 6", "flow_count = 0");
    let error = lower(&empty).unwrap_err();
    assert!(
        error.contains("TreeAllReduce flow_count must be at least 2"),
        "{error}"
    );
    let repeated = lower(&RAIL.replace(ORDER, "sources = [0,0,4,5,3,2]")).unwrap_err();
    assert!(
        repeated.contains("collective participants must be unique"),
        "{repeated}"
    );
    // Two nonempty stripes are enough even if there are more than two ranks.
    let tiny = lower(&RAIL.replace("size = 5003", "size = 2")).unwrap();
    assert_eq!(tiny.flows.len(), 20);
}

#[test]
fn imported_trees_refuse_missing_children_and_changed_stripes() {
    let image = lower(WITNESS).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let mut changed = image.clone();
    let stage = changed
        .host_states
        .iter_mut()
        .flat_map(|s| s.stages.iter_mut().flatten())
        .find(|s| {
            matches!(s.role, StageRole::Collective(c) if c.collective_id == 0 && c.phase == Reduce)
                && s.dependencies.inbound.count() == 2
        })
        .unwrap();
    let first = stage
        .dependencies
        .inbound
        .iter(&changed.stage_joins)
        .next()
        .unwrap();
    stage.dependencies.inbound = StagePredecessors::One(first);
    stage.dependencies.inbound_predecessor_bytes /= 2;
    assert!(validate(&changed, Backend::Scalar).is_err());
    let mut changed = image;
    for s in changed
        .host_states
        .iter_mut()
        .flat_map(|h| h.stages.iter_mut().flatten())
    {
        if let StageRole::Collective(c) = &mut s.role {
            if c.channel == 1 {
                c.chunk_offset_bytes -= 1;
            }
        }
    }
    assert!(validate(&changed, Backend::Scalar).is_err());
}

#[test]
fn imported_dependents_take_a_whole_tree_exit_and_avoid_cycles() {
    let image = lower(WITNESS).unwrap();
    let mut incomplete = image.clone();
    let stage = incomplete
        .host_states
        .iter_mut()
        .flat_map(|h| h.stages.iter_mut().flatten())
        .find(|s| {
            matches!(s.role, StageRole::Compute(c) if c.compute_id == 0)
                && s.dependencies.local.count() > 1
        })
        .unwrap();
    let one = stage
        .dependencies
        .local
        .iter(&incomplete.stage_joins)
        .next()
        .unwrap();
    stage.dependencies.local = StagePredecessors::One(one);
    assert!(
        validate(&incomplete, Backend::Scalar).is_err(),
        "missing tree sends"
    );

    let mut incomplete = image.clone();
    let stage = incomplete
        .host_states
        .iter_mut()
        .flat_map(|h| h.stages.iter_mut().flatten())
        .find(|s| {
            matches!(s.role, StageRole::Compute(c) if c.compute_id == 0)
                && s.dependencies.inbound.count() > 0
        })
        .unwrap();
    stage.dependencies.inbound = StagePredecessors::None;
    stage.dependencies.inbound_predecessor_bytes = 0;
    assert!(
        validate(&incomplete, Backend::Scalar).is_err(),
        "missing result receipt"
    );

    // Both channel gates now wait for the dependent compute on the same host.
    let mut cyclic = image;
    let host = &mut cyclic.host_states[0];
    let finish = host
        .generators_with_stages()
        .find_map(|(g, s)| {
            matches!(s?.role, StageRole::Compute(c) if c.compute_id == 0).then_some(g.flow)
        })
        .unwrap();
    for s in host.stages.iter_mut().flatten() {
        if matches!(s.role, StageRole::Collective(c) if c.collective_id == 0)
            && s.dependencies.local.count() > 0
        {
            s.dependencies.local = StagePredecessors::One(finish);
        }
    }
    assert!(validate(&cyclic, Backend::Scalar).is_err(), "group cycle");
}

#[test]
fn tree_gates_reject_a_ring_receipt_without_its_matching_ack() {
    let text = WITNESS
        .split_once("[[compute]]\nname = \"finish\"")
        .unwrap()
        .0;
    let ring = text
        .split_once("[[collective]]")
        .unwrap()
        .1
        .replace("after = \"start\"\n", "")
        .replace("name = \"odd\"", "name = \"ring\"")
        .replace("TreeAllReduce", "RingAllReduce")
        .replace("tree_channels = 2", "sinks = [1, 2, 3, 4, 0]");
    let tree = text.replace("after = \"start\"", "after = [\"start\", \"ring\"]");
    let extra = "[[compute]]\nname = \"other\"\nhosts = [0]\nduration_ns = 1000";
    let mut image = lower(&format!("{tree}\n[[collective]]{ring}\n{extra}")).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let all = stages(&image);
    let mut timers: Vec<_> = image.host_states[0]
        .generators_with_stages()
        .filter_map(|(g, s)| matches!(s?.role, StageRole::Compute(_)).then_some(g.flow))
        .collect();
    timers.sort_unstable();
    assert_eq!(timers.len(), 2);
    let mut removed = 0;
    for s in image.host_states[0].stages.iter_mut().flatten() {
        if matches!(s.role, StageRole::Collective(c) if c.algorithm == CollectiveAlgorithm::TreeAllReduce)
            && s.dependencies.local.count() > 0
        {
            let waits = &mut s.dependencies;
            assert_eq!(waits.local.count(), 2);
            let StagePredecessors::Join { first, count: 2 } = waits.local else {
                panic!("each gate depends on the ring and one timer");
            };
            assert!(waits.inbound.iter(&image.stage_joins).any(|id|
                matches!(all[&id].role, StageRole::Collective(c) if c.algorithm == CollectiveAlgorithm::RingAllReduce)));
            // Keep the table dense and the count unchanged. Both timers are local.
            let i = first as usize;
            image.stage_joins[i..i + 2].copy_from_slice(&timers);
            removed += 1;
        }
    }
    assert!(removed >= 2);
    assert!(validate(&image, Backend::Scalar).is_err());
}

#[test]
fn replacing_a_whole_tree_exit_cannot_orphan_its_join_runs() {
    let mut image = lower(WITNESS).unwrap();
    let host = &mut image.host_states[0];
    let start = host
        .generators_with_stages()
        .find_map(|(g, s)| {
            matches!(s?.role, StageRole::Compute(c) if c.compute_id == 1).then_some(g.flow)
        })
        .unwrap();
    let finish = host
        .stages
        .iter_mut()
        .flatten()
        .find(|s| matches!(s.role, StageRole::Compute(c) if c.compute_id == 0))
        .unwrap();
    let waits = &mut finish.dependencies;
    waits.local = StagePredecessors::One(start);
    waits.inbound = StagePredecessors::None;
    waits.inbound_predecessor_bytes = 0;
    assert!(validate(&image, Backend::Scalar).is_err());
}

#[test]
fn a_direct_dependency_cannot_swap_one_hosts_complete_tree_exit() {
    swapped_exit("");
}

#[test]
fn unrelated_seeded_pairs_cannot_hide_a_swapped_exit() {
    // Four senders in the dense case. Even in the sparse case at least
    // one sender witnesses a direct dependency on the original tree.
    let source = include_str!("fixtures/tree_sparse.toml");
    let dispatch = source
        .split_once("[[collective]]")
        .unwrap()
        .1
        .split_once("[[collective]]")
        .unwrap()
        .0
        .replace("after = [\"fwd\", \"tree\"]", "issue_ordinal = 2");
    let sparse = format!("[[collective]]{dispatch}");
    let dense = sparse
        .replace("topk = 1", "topk = 4")
        .replace("size = 2", "size = 8");
    swapped_exit(&dense);
    swapped_exit(&sparse);
}

fn swapped_exit(other: &str) {
    let first = WITNESS
        .split("[[compute]]\nname = \"finish\"")
        .next()
        .unwrap();
    let shadow = first
        .split_once("[[collective]]")
        .unwrap()
        .1
        .replace("name = \"odd\"", "name = \"shadow\"");
    let mut image = lower(&format!("{WITNESS}\n[[collective]]{shadow}\n{other}")).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let host = &mut image.host_states[0];
    let finish = host
        .stages
        .iter_mut()
        .flatten()
        .find(|s| matches!(s.role, StageRole::Compute(c) if c.compute_id == 0))
        .unwrap();
    let waits = &mut finish.dependencies;
    let StagePredecessors::Join { first, count } = waits.local else {
        panic!()
    };
    for id in &mut image.stage_joins[first as usize..(first + count) as usize] {
        assert!(id.0 < 16);
        id.0 += 16;
    }
    let StagePredecessors::One(id) = waits.inbound else {
        panic!()
    };
    assert!(id.0 < 16);
    waits.inbound = StagePredecessors::One(FlowId(id.0 + 16));
    assert!(
        validate(&image, Backend::Scalar).is_err(),
        "one host takes a different tree despite both being present on every host"
    );
}

#[test]
fn sparse_dispatch_inherits_tree_exits_only_at_zero_send_ranks() {
    let image = lower(include_str!("fixtures/tree_sparse.toml")).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let all = stages(&image);
    let mut inherited = 0;
    for stage in all.values() {
        if matches!(stage.role, StageRole::Compute(_))
            && stage.dependencies.local.iter(&image.stage_joins).any(|id|
                matches!(all[&id].role, StageRole::Collective(s) if s.algorithm == CollectiveAlgorithm::TreeAllReduce))
        {
            inherited += 1;
        }
    }
    assert!((1..4).contains(&inherited));
    completed(&image);
}

#[test]
fn a_tree_waits_for_both_endpoints_of_a_send_recv() {
    let text = WITNESS
        .split_once("[[compute]]\nname = \"finish\"")
        .unwrap()
        .0;
    let send = text
        .split_once("[[collective]]")
        .unwrap()
        .1
        .replace("after = \"start\"\n", "")
        .replace("name = \"odd\"", "name = \"push\"")
        .replace("TreeAllReduce", "SendRecv")
        .replace("flow_count = 5", "flow_count = 2")
        .replace("sources = [0, 1, 2, 3, 4]", "sources = [1, 0]")
        .replace("tree_channels = 2", "");
    let tree = text.replace("after = \"start\"", "after = [\"start\", \"push\"]");
    let tree = tree.replace("[4, 5]]", "[4, 5], [6, 5]]").replacen(
        "hosts = [0, 1, 2, 3, 4]",
        "hosts = [0, 1, 2, 3, 4, 6]",
        1,
    );
    let other = send
        .replace("push", "shadow")
        .replace("sources = [1, 0]", "sources = [6, 0]");
    let mut image = lower(&format!(
        "{tree}\n[[collective]]{send}\n[[collective]]{other}"
    ))
    .unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let all = stages(&image);
    let sends: Vec<_> = all.iter().filter_map(|(&id, stage)|
        matches!(stage.role, StageRole::Collective(c) if c.algorithm == CollectiveAlgorithm::SendRecv)
            .then_some(id)).collect();
    assert_eq!(sends.len(), 2);
    // Replace only the receiver's wait, with an equally large delivery.
    // Both trees see the same gate and no join offsets or counts change.
    let mut changed = 0;
    for stage in image.host_states[0].stages.iter_mut().flatten() {
        let deps = &mut stage.dependencies;
        let ids = match &mut deps.inbound {
            StagePredecessors::One(id) => std::slice::from_mut(id),
            StagePredecessors::Join { first, count } => {
                &mut image.stage_joins[*first as usize..(*first + *count) as usize]
            }
            StagePredecessors::None => continue,
        };
        for id in ids {
            if *id == sends[0] {
                *id = sends[1];
                changed += 1;
            }
        }
    }
    assert!(changed >= 2);
    assert!(validate(&image, Backend::Scalar).is_err());
}

fn mixed_groups() -> (&'static str, String) {
    let tree = WITNESS
        .split_once("[[compute]]\nname = \"finish\"")
        .unwrap()
        .0;
    let pairs = tree
        .split_once("[[collective]]")
        .unwrap()
        .1
        .replace("TreeAllReduce", "AllToAll")
        .replace("tree_channels = 2", "")
        .replace("after = \"start\"\n", "")
        .replace("name = \"odd\"", "name = \"pairs\"");
    (tree, pairs)
}

#[test]
fn tree_gates_need_every_all_to_all_ack() {
    let (tree, pairs) = mixed_groups();
    let tree = tree.replace("after = \"start\"", "after = [\"pairs\", \"start\"]");
    let extra = "[[compute]]\nname = \"other\"\nhosts = [0]\nduration_ns = 1000";
    let mut image = lower(&format!("{tree}\n[[collective]]{pairs}\n{extra}")).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let all = stages(&image);
    let host = &mut image.host_states[0];
    let timers: Vec<_> = host
        .generators_with_stages()
        .filter_map(|(g, s)| matches!(s?.role, StageRole::Compute(_)).then_some(g.flow))
        .collect();
    assert_eq!(timers.len(), 2);
    let mut changed = 0;
    for s in host.stages.iter_mut().flatten() {
        if !matches!(s.role, StageRole::Collective(c) if c.algorithm == CollectiveAlgorithm::TreeAllReduce)
        {
            continue;
        }
        let StagePredecessors::Join { first, count } = s.dependencies.local else {
            continue;
        };
        let run = &mut image.stage_joins[first as usize..(first + count) as usize];
        // Replace the same ACK at every gate, keeping every run dense and sorted.
        let timer = *timers.iter().find(|id| !run.contains(id)).unwrap();
        let ack = run.iter_mut().find(|id|
            matches!(all[id].role, StageRole::Collective(c) if c.algorithm == CollectiveAlgorithm::AllToAll)).unwrap();
        *ack = timer;
        run.sort_unstable();
        changed += 1;
    }
    assert!(changed >= 2);
    assert!(
        validate(&image, Backend::Scalar).is_err(),
        "missing all-to-all ACK"
    );
}

#[test]
fn all_to_all_sends_at_one_host_require_the_same_tree_exit() {
    let (tree, pairs) = mixed_groups();
    let shadow = tree
        .split_once("[[collective]]")
        .unwrap()
        .1
        .replace("name = \"odd\"", "name = \"shadow\"");
    let pairs = pairs.replace(
        "name = \"pairs\"",
        "name = \"pairs\"\nafter = [\"start\", \"odd\"]",
    );
    let mut image = lower(&format!(
        "{tree}\n[[collective]]{shadow}\n[[collective]]{pairs}"
    ))
    .unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let all = stages(&image);
    let mut changed = 0;
    for s in image
        .host_states
        .iter_mut()
        .flat_map(|h| h.stages.iter_mut().flatten())
    {
        if !matches!(s.role, StageRole::Collective(c) if c.algorithm == CollectiveAlgorithm::AllToAll && c.step == 1)
        {
            continue;
        }
        // At every host the first send now waits on the other tree, while
        // the remaining sends still take the original tree's complete exit.
        let d = &mut s.dependencies;
        for run in [&mut d.local, &mut d.inbound] {
            let ids = match run {
                StagePredecessors::None => continue,
                StagePredecessors::One(id) => std::slice::from_mut(id),
                StagePredecessors::Join { first, count } => {
                    &mut image.stage_joins[*first as usize..(*first + *count) as usize]
                }
            };
            for id in ids {
                let StageRole::Collective(c) = all[id].role else {
                    continue;
                };
                *id = all
                    .iter()
                    .find_map(|(&key, stage)| {
                        matches!(stage.role, StageRole::Collective(other) if
                        other.algorithm == c.algorithm && other.collective_id != c.collective_id &&
                        other.phase == c.phase && other.channel == c.channel &&
                        other.rank == c.rank && other.step == c.step)
                        .then_some(key)
                    })
                    .unwrap();
            }
        }
        changed += 1;
    }
    assert_eq!(changed, 5);
    assert!(
        validate(&image, Backend::Scalar).is_err(),
        "inconsistent tree per send"
    );
}

#[test]
fn all_local_pairs_preserve_inherited_waits_without_a_network_stage() {
    let mut image = lower(include_str!("fixtures/tree_silent.toml")).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    assert_eq!(image.seeded_all_to_alls.len(), 1);
    let all = stages(&image);
    assert!(all.values().all(|s| !matches!(s.role,
        StageRole::Collective(c) if c.algorithm == CollectiveAlgorithm::AllToAll)));
    let inherited = all
        .values()
        .filter(|s| {
            matches!(s.role, StageRole::Compute(_))
                && s.dependencies
                    .local
                    .iter(&image.stage_joins)
                    .any(|id| matches!(all[&id].role, StageRole::Collective(_)))
        })
        .count();
    assert_eq!(inherited, 4);
    completed(&image);
    image.seeded_all_to_alls.clear();
    assert!(validate(&image, Backend::Scalar).is_err());
}

#[test]
fn a_compute_group_cannot_depend_on_another_rank_of_itself() {
    let mut image = lower(&format!(
        r#"{WITNESS}
[[compute]]
name = "next"
hosts = [0, 1, 2, 3, 4]
duration_ns = 333
after = "start"
[[compute]]
name = "later"
hosts = [0, 1, 2, 3, 4]
duration_ns = 444
after = "next"
"#
    ))
    .unwrap();
    for host in &mut image.host_states {
        let later = host
            .generators_with_stages()
            .find_map(|(g, s)| {
                matches!(s?.role, StageRole::Compute(c) if c.duration_ns == 444).then_some(g.flow)
            })
            .unwrap();
        for s in host.stages.iter_mut().flatten() {
            let StageRole::Compute(c) = &mut s.role else {
                continue;
            };
            if matches!(c.duration_ns, 333 | 444) {
                c.compute_id = 20;
                c.group_size = 10;
                if c.duration_ns == 333 {
                    s.dependencies.local = StagePredecessors::One(later);
                } else {
                    c.rank += 5;
                }
            }
        }
    }
    assert!(validate(&image, Backend::Scalar).is_err());
}
