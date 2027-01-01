//! LeanGuard inputs taken at lowering, before routing or dispatch.
use days::scenario::{
    EcmpManifestPolicy, EcmpTopologyParams, LoweringWitnesses, compile_config,
    compile_config_with_ecmp_manifest, compile_config_with_witnesses,
};

fn capture(text: &str) -> LoweringWitnesses {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    let (image, inputs) = compile_config_with_witnesses(file.path()).unwrap();
    assert_eq!(image, compile_config(file.path()).unwrap());
    for csv in [&inputs.groups_csv, &inputs.stages_csv, &inputs.rail_csv] {
        let mut rows = csv.lines();
        let width = rows.next().unwrap().split(',').count();
        for row in rows {
            assert_eq!(row.split(',').count(), width, "{row}");
        }
    }
    inputs
}

#[test]
fn shortest_path_keeps_both_tied_branches_and_original_starts() {
    let text = include_str!("../configs/leanguard/sched_fifo.toml")
        .replace("[2, 3]", "[2, 3], [0, 4], [2, 4]")
        .replace("initial_delay = 0.0", "initial_delay = 0.000002");
    let inputs = capture(&text);
    assert_eq!(inputs.routing.policy, EcmpManifestPolicy::ShortestPath);
    let csv = inputs.routing.to_csv();
    assert!(csv.contains("config,shortest_path,16,5,"));
    assert_eq!(inputs.routing.hosts.len(), 3);
    assert_eq!(inputs.routing.links.len(), 16);
    for via in [3, 4] {
        for node in [0, 2] {
            assert!(csv.contains(&format!(",S:{node},S:{via},")));
            assert!(csv.contains(&format!(",S:{via},S:{node},")));
        }
    }
    assert!(csv.contains("2000;500;1000;bytes;6000;constant"));
    assert_eq!(inputs.groups_csv.lines().count(), 1);
    assert_eq!(inputs.stages_csv.lines().count(), 1);
    assert_eq!(inputs.rail_csv.lines().count(), 1);
    assert!(compile_config_with_ecmp_manifest("configs/leanguard/sched_fifo.toml").is_err());
}

#[test]
fn explicit_fat_tree_ecmp_witnesses() {
    let mut edges = vec![];
    for i in 0..8 {
        for j in 0..2 {
            edges.push([i, 8 + 2 * (i / 2) + j]);
            edges.push([8 + i, 16 + 2 * (i % 2) + j]);
        }
    }
    let text = include_str!("../configs/leanguard/sched_fifo.toml")
        .replace("[[0, 3], [1, 3], [2, 3]]", &format!("{edges:?}"))
        + "\n[routing]\npolicy = \"FatTreeEcmp\"\n";
    let path = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(path.path(), text).unwrap();
    let image = compile_config(path.path()).unwrap();
    let (full, w) = days_executor::run_scalar_with_witnesses(&image, None).unwrap();
    assert_eq!(full.summary.received_packets, 12);
    assert!(w.run.contains("16,100000,,228"));
    let (captured, inputs) = compile_config_with_witnesses(path.path()).unwrap();
    assert_eq!(image, captured);
    assert_eq!(
        inputs.routing.topology,
        EcmpTopologyParams::FatTree { k: 4 }
    );
}

#[test]
fn ecmp_exports_keep_their_existing_input_bytes() {
    for name in ["ecmp_fattree_short", "ecmp_rail_multi"] {
        let path = format!("configs/leanguard/{name}.toml");
        let (image, inputs) = compile_config_with_witnesses(&path).unwrap();
        assert_eq!(image, compile_config(&path).unwrap());
        let expected = std::fs::read_to_string(format!(
            "lean/fixtures/days/protocols/{name}_compiled_executor_accept.manifest.csv"
        ))
        .unwrap();
        assert_eq!(inputs.routing.to_csv(), expected);
    }
}

#[test]
fn both_routing_exports_keep_each_empty_random_set_without_adding_flows() {
    let base = include_str!("../configs/leanguard/ecmp_fattree_short.toml");
    let empty = r#"
[[flow_set]]
flow_type = "PacketDistribution"
flow_count = 0
traffic = { size = 1000, arr_dist = { type = "Uniform", low = 1, high = 1 }, pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 } }
"#;
    let structural = empty.replace(
        "flow_count = 0",
        "flow_count = 0\npairing = \"SameSwitchNext\"",
    );
    let text = format!("{base}{empty}{structural}{empty}");
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), &text).unwrap();
    let (image, routing) = compile_config_with_ecmp_manifest(file.path()).unwrap();
    assert_eq!(image, compile_config(file.path()).unwrap());
    assert_eq!(routing, capture(&text).routing);

    let original = capture(base).routing.to_csv();
    let marker = format!("empty_random_set{}\n", ",".repeat(17));
    let csv = routing.to_csv();
    assert_eq!(csv.matches(&marker).count(), 2);
    assert_eq!(csv.replace(&marker, ""), original);
}

const RAIL: &str = include_str!("../configs/rail/rail_mini_tcp_allgather.toml");
const SINKS: &str = "sinks = [1, 2, 3, 4, 5, 6, 7, 0]";

#[test]
fn ungated_notify_and_tcp_roots_keep_group_label_start_and_lane() {
    let inputs = capture(RAIL);
    assert_eq!(inputs.rail_csv.lines().nth(1), Some("2,2400000000000,25"));
    assert_eq!(
        inputs.groups_csv.lines().nth(1),
        Some(
            "collective,0,,,0;1;2;3;4;5;6;7,1;2;3;4;5;6;7;0,,allgather,equal_remainder_last,tcp,,0,5000,0,4008003,9000,"
        )
    );
    let rows = inputs.stages_csv.lines().skip(1).collect::<Vec<_>>();
    assert_eq!(rows.len(), 56);
    assert_eq!(
        rows[0],
        "0,collective,0,0,allgather,0,1,0,1,notify,0,501000,1,1749"
    );
    assert!(rows[1].ends_with(",notify,3507000,501003,2,1749"));
    assert_eq!(
        rows[7],
        "7,collective,0,1,allgather,0,1,1,2,tcp,501000,501000,0,0"
    );
}

#[test]
fn named_join_keeps_both_dependencies_issue_order_and_channel_permutations() {
    // A collective with `after` cannot have a delay of its own.
    let ungated = RAIL.replace("initial_delay = 0.000005", "initial_delay = 0.0");
    let text = ungated.replace(
        SINKS,
        r#"
name = "x,y"
after = ["b", "a"]
issue_ordinal = 9
stream = 2
chunk = "UniformFloor"
channels = [[0,1,2,3,4,5,6,7], [3,2,1,0,7,6,5,4]]
"#,
    ) + r#"
[[compute]]
name = "a"
hosts = [0,1,2,3,4,5,6,7]
duration_ns = 7
[[compute]]
name = "b"
hosts = [7,6,5,4,3,2,1,0]
duration_ns = 8
"#;
    let inputs = capture(&text);
    assert!(inputs.groups_csv.contains(
        "collective,0,0x782c79,0x62;0x61,0;1;2;3;4;5;6;7,,0;1;2;3;4;5;6;7|3;2;1;0;7;6;5;4,allgather,uniform_floor,tcp,9,2,0,"
    ));
    assert!(
        inputs
            .groups_csv
            .contains("compute,1,0x62,,7;6;5;4;3;2;1;0,")
    );
    assert_eq!(inputs.stages_csv.lines().count(), 1 + 2 * 8 * 7 + 16);
}

#[test]
fn folded_ring_keeps_original_start_separate_from_lowered_timer() {
    let text = RAIL
        .replace("flow_count = 8", "flow_count = 2")
        .replace("sources = [0, 1, 2, 3, 4, 5, 6, 7]", "sources = [0, 1]")
        .replace(SINKS, "sinks = [1, 0]");
    let inputs = capture(&text);
    assert!(inputs.groups_csv.contains(
        "folded,0,,,0;1,1;0,,allgather,equal_remainder_last,tcp,,0,5000,11760,4008003,9000,"
    ));
    assert_eq!(inputs.stages_csv.lines().count(), 3);
}

#[test]
fn sparse_groups_keep_input_ranks_and_matrix_before_pair_omission() {
    let inputs = capture(include_str!("fixtures/leanguard_seeded_collective.toml"));
    assert!(inputs.groups_csv.contains(
        "collective,0,0x6469737061746368,0x667764,0;1;2;3,,,all_to_all,seeded,roce,,0,0,0,2,500,7;1;0;0;4;1;2;1;zipf1"
    ));
    assert!(
        inputs
            .stages_csv
            .lines()
            .filter(|row| row.contains(",roce,"))
            .count()
            < 12
    );
}

#[test]
fn adapted_workloads_export_their_lowered_operation_order() {
    let path = "tests/fixtures/aicb/gpt13b-simai.toml";
    let (image, inputs) = compile_config_with_witnesses(path).unwrap();
    assert!(image == compile_config(path).unwrap());
    assert_eq!(inputs.groups_csv.lines().count(), 10);
    assert_eq!(inputs.stages_csv.lines().count(), 1 + image.flows.len());
    assert_eq!(inputs.groups_csv.matches(",0x4030,0;").count(), 1);
    assert_eq!(inputs.groups_csv.matches(",roce,0,1,").count(), 8);
}

#[test]
fn rendezvous_exports_the_table_and_the_physical_tasks() {
    let text = include_str!("../configs/collective_rendezvous.toml");
    let inputs = capture(text);
    let routing = inputs.routing.to_csv();
    assert!(routing.contains("3;0;6;0;0;0"));
    assert!(routing.contains("3;0;7;0;2;11"));
    assert!(
        inputs
            .groups_csv
            .lines()
            .nth(1)
            .unwrap()
            .ends_with(",4,1000,64,6,50")
    );
    let rows: Vec<_> = inputs.stages_csv.lines().skip(1).collect();
    assert_eq!(rows.len(), 111);
    assert!(rows[0].starts_with("0,collective,0,0,cts,0,0,1,0,tcp,0,64,"));
    assert!(rows[71].starts_with("71,collective,0,2,chunk,0,11,2,0,tcp,8000,1000,"));
    assert!(rows[72].starts_with("72,compute,2305843009213693952,0,"));
}
