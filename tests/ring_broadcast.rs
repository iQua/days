//! Exercise broadcast through the public compiler and the stored stage graph.
use std::collections::BTreeMap;

use days::scenario::compile_config;
use days_executor::{
    Backend, CollectivePhase, FlowGeneratorKind, FlowId, GeneratorStatus, SimulationImage,
    StagePredecessors, StageRole, run_scalar, validate,
};

const RAIL: &str = include_str!("fixtures/hierarchy_rail.toml");
const ORDERS: &str = "channels = [[2,3,1,5,0], [3,0,2,5,1]]";
const ROOT: &str = "root_rank = 2";
const HOSTS: &str = "sources = [2,3,1,5,0]";

fn scenario() -> String {
    RAIL.replace("HierarchicalAllReduce", "Broadcast")
        .replace("flow_count = 8", "flow_count = 5")
        .replace("dimensions = [2, 4]", &format!("{ROOT}\n{HOSTS}\n{ORDERS}"))
        .replace("size = 8000", "size = 5003")
}

fn lower(text: &str) -> Result<SimulationImage, String> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path()).map_err(|e| e.to_string())
}

fn check(text: &str, root: usize, hosts: &[u64], orders: &[&[u64]], size: u64) {
    let image = lower(text).unwrap();
    let mut by_hop = BTreeMap::new();
    for h in &image.host_states {
        for (generator, stage) in h.generators_with_stages() {
            let stage = stage.unwrap();
            let StageRole::Collective(c) = stage.role else {
                panic!("unexpected fold")
            };
            assert_eq!(c.phase, CollectivePhase::Broadcast);
            assert_eq!(
                (
                    c.algorithm as u8,
                    c.channel_policy as u8,
                    c.chunk_policy as u8
                ),
                (10, 7, 0)
            );
            let notify = matches!(generator.kind, FlowGeneratorKind::Constant(_));
            assert!(
                by_hop
                    .insert(
                        (c.channel as usize, c.step as usize),
                        (generator.flow, c, stage.dependencies, notify)
                    )
                    .is_none()
            );
        }
    }
    assert_eq!(by_hop.len(), orders.len() * (hosts.len() - 1));
    let mut copied = vec![0; hosts.len()];
    copied[root] = size;
    let mut base = 0;
    for (k, &order) in orders.iter().enumerate() {
        let end = if k + 1 == orders.len() {
            size
        } else {
            base + size / orders.len() as u64
        };
        let bytes = end - base;
        let mut path = order.to_vec();
        path.rotate_left(order.iter().position(|h| *h == hosts[root]).unwrap());
        let mut previous = StagePredecessors::None;
        for (j, pair) in path.windows(2).enumerate() {
            let (id, c, deps, notify) = by_hop[&(k, j + 1)];
            let f = &image.flows[id.0 as usize];
            assert_eq!(hosts[c.rank as usize], pair[0]);
            assert_eq!([f.source.0, f.target.0], pair);
            assert_ne!(f.target.0, hosts[root]);
            assert_eq!(notify, pair[0] / 2 == pair[1] / 2);
            assert_eq!((c.chunk_offset_bytes, c.chunk_bytes), (base, bytes));
            assert_eq!(deps.inbound, previous);
            assert_eq!(deps.local, StagePredecessors::None);
            assert_eq!(
                deps.inbound_predecessor_bytes,
                if j == 0 { 0 } else { bytes }
            );
            previous = StagePredecessors::One(id);
            let to = hosts.iter().position(|h| *h == pair[1]).unwrap();
            assert_eq!(copied[to], base);
            copied[to] = end;
        }
        base = end;
    }
    assert!(copied.iter().all(|&got| got == size));
    let run = run_scalar(&image, None).unwrap();
    assert!(run.pending_events.is_empty());
    for host in &run.host_states {
        for (generator, stage) in host.generators_with_stages() {
            assert_eq!(generator.next_emission.status, GeneratorStatus::Finished);
            assert!(stage.unwrap().dependencies.prerequisites_complete());
        }
    }
}

#[test]
fn stripe_relay_stops_before_the_root_and_rotates_each_channel() {
    let hosts = [2, 3, 1, 5, 0];
    for r in 0..hosts.len() {
        check(
            &scenario().replace(ROOT, &format!("root_rank = {r}")),
            r,
            &hosts,
            &[&hosts, &[3, 0, 2, 5, 1]],
            5003,
        );
    }
    check(&scenario().replace(ORDERS, ""), 2, &hosts, &[&hosts], 5003);
    let all = [0, 1, 2, 3, 4, 5, 6, 7];
    check(
        &scenario()
            .replace(ORDERS, "")
            .replace(HOSTS, "")
            .replace("flow_count = 5", "flow_count = 8"),
        2,
        &all,
        &[&all],
        5003,
    );
}

#[test]
fn local_only_and_singleton_broadcast_keep_their_exact_transfers() {
    let text = scenario()
        .replace(ORDERS, "")
        .replace(ROOT, "root_rank = 0");
    check(
        &text
            .replace(HOSTS, "sources = [4,5]")
            .replace("flow_count = 5", "flow_count = 2"),
        0,
        &[4, 5],
        &[&[4, 5]],
        5003,
    );
    check(
        &text
            .replace(HOSTS, "sources = [6]")
            .replace("flow_count = 5", "flow_count = 1"),
        0,
        &[6],
        &[&[6]],
        5003,
    );
}

#[test]
fn root_and_channel_inventory_are_checked() {
    for invalid in [
        scenario().replace(ROOT, ""),
        scenario().replace(ROOT, "root_rank = 5"),
        scenario().replace(HOSTS, ""),
        scenario().replace(HOSTS, "sources = [2,3,1,1,0]"),
        scenario().replace(HOSTS, "sources = [2,3,9,5,0]"),
        scenario().replace(ORDERS, "channels = []"),
        scenario().replace(ORDERS, "channels = [[2,3,1,5,5]]"),
        scenario().replace(ORDERS, "channels = [[2,3,1,5]]"),
        scenario().replace(ORDERS, "channels = [[2,3,1,5,6]]"),
        scenario().replace("size = 5003", "size = 1"),
        scenario().replace(ORDERS, "sinks = [3,1,5,0,2]"),
        scenario().replace(ORDERS, "chunk = \"UniformFloor\""),
        scenario().replace(ORDERS, "tree_channels = 2"),
        scenario().replace(ORDERS, "dimensions = [1,5]"),
        scenario().replace("Broadcast", "AllGather"),
    ] {
        let e = lower(&invalid).unwrap_err();
        assert!(
            !e.contains("unknown field") && !e.contains("unsupported collective algorithm"),
            "{e}"
        );
    }
}

#[test]
fn reject_malformed_imported_paths_and_stripe_bounds() {
    let image = lower(&scenario()).unwrap();
    for which in 0..8 {
        let mut bad = image.clone();
        let stage = bad
            .host_states
            .iter_mut()
            .flat_map(|h| h.stages.iter_mut().flatten())
            .find(|s| matches!(s.role,StageRole::Collective(c) if c.channel==1 && c.step==2))
            .unwrap();
        let StageRole::Collective(c) = &mut stage.role else {
            unreachable!()
        };
        match which {
            0 => c.rank = 2,
            1 => c.step = 1,
            2 => c.step = 3,
            3 => c.channel = 2,
            4 => c.chunk_offset_bytes -= 1,
            5 => c.chunk_bytes -= 1,
            6 => stage.dependencies.local = StagePredecessors::One(FlowId(0)),
            _ => {
                stage.dependencies.inbound = StagePredecessors::None;
                stage.dependencies.inbound_predecessor_bytes = 0;
            }
        }
        assert!(validate(&bad, Backend::Scalar).is_err(), "change {which}");
    }
}

#[test]
fn a_relay_rejects_a_same_size_receipt_from_the_other_channel() {
    let text = scenario()
        .replace(ORDERS, "channels = [[2,3,1,5,0], [2,3,1,5,0]]")
        .replace("size = 5003", "size = 5000");
    let mut image = lower(&text).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    // Both first hops are 2,500 bytes from host 1 to host 5. Skipping
    // terminal rank 1 puts the root second in each four-transfer block.
    let relay = image
        .host_states
        .iter_mut()
        .flat_map(|h| h.stages.iter_mut().flatten())
        .find(|s| matches!(s.role, StageRole::Collective(c) if c.channel == 1 && c.step == 2))
        .unwrap();
    assert_eq!(
        relay.dependencies.inbound,
        StagePredecessors::One(FlowId(5))
    );
    assert_eq!(relay.dependencies.inbound_predecessor_bytes, 2500);
    relay.dependencies.inbound = StagePredecessors::One(FlowId(1));
    let why = validate(&image, Backend::Scalar).unwrap_err().to_string();
    assert!(why.contains("invalid broadcast path"), "{why}");
}

#[test]
fn a_receiver_only_rank_gates_a_named_successor_on_every_stripe() {
    let text = include_str!("fixtures/broadcast_witness.toml");
    let mut image = lower(text).unwrap();
    let ready = run_scalar(&image, None).unwrap();
    assert!(ready.pending_events.is_empty());
    let stage = image
        .host_states
        .iter_mut()
        .flat_map(|h| h.stages.iter_mut().flatten())
        .find(|s| matches!(s.role, StageRole::Compute(c) if c.duration_ns==1000))
        .unwrap();
    let deps = &mut stage.dependencies;
    assert_eq!(deps.local, StagePredecessors::None);
    assert_eq!(
        deps.inbound.join_run(&image.stage_joins),
        [FlowId(0), FlowId(6)]
    );
    assert_eq!(deps.inbound_predecessor_bytes, 5003);
    deps.inbound = StagePredecessors::One(FlowId(6));
    deps.inbound_predecessor_bytes = 2502;
    image.stage_joins.clear();
    let why = validate(&image, Backend::Scalar).unwrap_err().to_string();
    assert!(why.contains("incomplete exit"), "{why}");
    for hosts in ["[3]", "[2, 5]"] {
        let wrong = text.replace("hosts = [1]", &format!("hosts = {hosts}"));
        assert!(lower(&wrong).is_err());
    }
}

#[test]
fn named_successors_distinguish_root_relay_and_terminal_per_channel() {
    let mut text = scenario().replace(ROOT, &format!("{ROOT}\nname = \"cast\""));
    text.push_str("\n[[compute]]\nname = \"after\"\nhosts = [2,3,1,5,0]\nafter = \"cast\"\nduration_ns = 500\n");
    let image = lower(&text).unwrap();
    let mut roles = BTreeMap::new();
    for host in &image.host_states {
        for (generator, stage) in host.generators_with_stages() {
            let s = stage.unwrap();
            if let StageRole::Compute(_) = s.role {
                let h = image.flows[generator.flow.0 as usize].source.0;
                let d = s.dependencies;
                roles.insert(
                    h,
                    (
                        d.local.count(),
                        d.inbound.count(),
                        d.inbound_predecessor_bytes,
                    ),
                );
            }
        }
    }
    // The second order must give a different terminal from the first.
    assert_eq!(roles.len(), 5);
    assert_eq!(roles[&1], (2, 0, 0));
    assert_eq!(roles[&3], (1, 2, 5003));
    assert_eq!(roles[&5], (1, 2, 5003));
    for h in [0, 2] {
        assert_eq!(roles[&h], (2, 2, 5003));
    }
    let ready = run_scalar(&image, None).unwrap();
    assert!(ready.pending_events.is_empty());
}

#[test]
fn implicit_broadcast_set_matches_individual_groups_and_checks_its_root() {
    let text = scenario().replace(ORDERS, "").replace(HOSTS, "");
    let (head, group) = text.split_once("[[collective]]").unwrap();
    let first = "[2,3,1,5,0]";
    let second = "[7,1,4,6,3]";
    let mut explicit = head.to_owned();
    for hosts in [first, second] {
        explicit.push_str(&format!("[[collective]]\nsources = {hosts}\n{group}"));
    }
    let set = format!(
        "{head}[[collective_set]]\ncollective_count = 2\nsources = [{first}, {second}]\n{}",
        group.replace("[collective.", "[collective_set.")
    );
    assert!(lower(&explicit).unwrap() == lower(&set).unwrap());
    let empty = format!(
        "{explicit}\n[[collective_set]]\ncollective_count = 0\nsources = []\n{}",
        group.replace("[collective.", "[collective_set.")
    );
    assert!(lower(&empty).unwrap() == lower(&explicit).unwrap());
    let (base, declaration) = empty.split_once("[[collective_set]]").unwrap();
    let invalid = format!(
        "{base}[[collective_set]]{}",
        declaration.replace(ROOT, "root_rank = 5")
    );
    assert!(matches!(lower(&invalid), Err(e) if e.contains("root_rank")));

    for input in [&explicit, &set] {
        for id in ["0", "42"] {
            let text = input.replace(ROOT, &format!("{ROOT}\nfirst_flow_id = {id}"));
            assert!(
                lower(&text)
                    .unwrap_err()
                    .contains("unsupported explicit collective flow IDs")
            );
        }
        for invalid in ["-1", "false", "\"not a number\""] {
            let text = input.replace(ROOT, &format!("{ROOT}\nfirst_flow_id = {invalid}"));
            let error = lower(&text).unwrap_err();
            assert!(!error.contains("unsupported explicit collective flow IDs"));
        }
    }
    for invalid in [
        set.replace(second, "[7,1,4,6,7]"),
        set.replace(ROOT, ""),
        set.replace(ROOT, "root_rank = 5"),
        set.replace("Broadcast", "AllGather"),
    ] {
        assert!(lower(&invalid).is_err());
    }
}

#[test]
fn broadcast_order_is_invariant_under_equivalent_parent_lists() {
    let text = scenario();
    let (head, group) = text.split_once("[[collective]]").unwrap();
    let timer = "[[compute]]\nname = \"begin\"\nhosts = [1,2]\nduration_ns = 2\n";
    for (base, list) in [
        ("after = \"begin\"", "after = [\"begin\"]"),
        ("", "after = []"),
    ] {
        let pair = |second: &str| {
            format!(
                "{head}{timer}[[collective]]\n{base}\n{group}\n[[collective]]\n{second}\n{}",
                group.replace(ROOT, "root_rank = 0")
            )
        };
        assert!(lower(&pair(base)).unwrap() == lower(&pair(list)).unwrap());
    }
}

#[test]
fn legacy_scatter_style_sources_need_an_explicit_root_and_an_order() {
    let file = include_str!("../configs/collective_tcp.toml");
    assert!(lower(file).is_err());
    let misspelled = lower(&scenario().replace("Broadcast", "Bcast")).unwrap_err();
    assert!(misspelled.contains("unsupported collective algorithm `Bcast`"));
}

#[test]
fn admission_uses_checked_machine_bounds_and_full_width_stripes() {
    use days_executor::broadcast::{fits, inverse, stripe};
    let m = u64::from(u32::MAX);
    assert!(fits(m, u64::MAX, u32::MAX - 1, 1));
    assert!(!fits(m, u64::MAX, u32::MAX, 1));
    assert!(!fits(m + 1, u64::MAX, 0, 1));
    assert!(!fits(m, u64::MAX, 0, 2));
    assert!(!fits(0, u64::MAX, 0, m));
    assert!(!fits(1, u64::MAX, 0, 0));
    assert!(!fits(2, m - 1, 1, m));
    assert!(fits(2, m, 1, m));
    assert!(!fits(2, u64::MAX, 1, m + 1));
    for c in [1, 2, 3, 7, u32::MAX] {
        let (off, bytes) = stripe(u64::MAX, c, c - 1);
        assert_eq!(off, (u64::MAX / u64::from(c)) * u64::from(c - 1));
        assert_eq!(off + bytes, u64::MAX);
        assert!(bytes > 0);
    }
    assert_eq!(inverse(&[1, 3, 0, 2]), Some(vec![2, 0, 3, 1]));
    for bad in [[0, 2, 2], [1, 2, 3], [0, 0, 1], [1, 0, u32::MAX]] {
        assert_eq!(inverse(&bad), None);
    }
}
