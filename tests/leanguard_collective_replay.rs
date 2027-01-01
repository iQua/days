//! Replay collective witnesses against the lowering tables. Check dependencies,
//! sparse ranks, channel rotation, host identity, mixed joins and timing.

use std::{fs, path::Path, process::Command};

use days::scenario::compile_config_with_witnesses;
use days_executor::{
    CollectiveTraceError, collective_transitions_csv, dcqcn_transitions_csv, pfc_transitions_csv,
    roce_receiver_transitions_csv, roce_sender_transitions_csv, run_scalar_with_witnesses,
    tcp_transitions_csv,
};
use tempfile::TempDir;

const COLLECTIVE: &str = "lean/.lake/build/bin/days_collective_check";

fn capture_path(path: impl AsRef<Path>, cut: Option<u64>) -> TempDir {
    let (image, lowering) = compile_config_with_witnesses(path).unwrap();
    let (result, witnesses) = run_scalar_with_witnesses(&image, cut).unwrap();
    let diagnostics = result.diagnostics.unwrap();
    let records = &diagnostics.mechanism_transitions;
    let dir = tempfile::tempdir().unwrap();
    for (name, csv) in [
        ("routing", lowering.routing.to_csv()),
        ("groups", lowering.groups_csv),
        ("messages", lowering.stages_csv),
        ("rail", lowering.rail_csv),
    ] {
        fs::write(dir.path().join(format!("{name}.csv")), csv).unwrap();
    }
    for (name, csv) in witnesses.tables() {
        fs::write(dir.path().join(format!("{name}.csv")), csv).unwrap();
    }
    for (name, csv) in [
        (
            "tcp_events",
            tcp_transitions_csv(&diagnostics.tcp_transitions).unwrap(),
        ),
        ("dcqcn", dcqcn_transitions_csv(records).unwrap()),
        ("roce_sender", roce_sender_transitions_csv(records).unwrap()),
        (
            "roce_receiver",
            roce_receiver_transitions_csv(records).unwrap(),
        ),
        ("pfc", pfc_transitions_csv(records).unwrap()),
    ] {
        fs::write(dir.path().join(format!("{name}.csv")), csv).unwrap();
    }
    dir
}

fn capture_toml(toml: &str, cut: Option<u64>) -> TempDir {
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), toml).unwrap();
    capture_path(file.path(), cut)
}

fn check_witnesses(dir: &Path, expected: i32) {
    let output = Command::new(COLLECTIVE)
        .args(["witnesses"])
        .arg(dir)
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn accept(dir: &Path) {
    check_witnesses(dir, 0);
}

fn reject(dir: &Path) {
    check_witnesses(dir, 1);
}

fn mutate_and_reject(dir: &Path, stem: &str, edit: impl FnOnce(&str) -> String) {
    let path = dir.join(format!("{stem}.csv"));
    let original = fs::read_to_string(&path).unwrap();
    let changed = edit(&original);
    assert_ne!(original, changed, "mutation on {stem}.csv must change text");
    fs::write(&path, &changed).unwrap();
    reject(dir);
    fs::write(&path, original).unwrap();
}

fn check_standalone(csv: &str, expected: i32) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("collective.csv");
    fs::write(&path, csv).unwrap();
    let output = Command::new(COLLECTIVE).arg(&path).output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

const STAR_HEADER: &str = r#"
seed = 26
edges = [[0, 4], [1, 4], [2, 4], [3, 4]]
hosts = [0, 1, 2, 3]
duration = 0.05

[switch]
port_rate = 8000000000
capacity = 200
discipline = "FIFO"
drop = "TailDrop"
"#;

const RAIL_BASE: &str = include_str!("../configs/rail/rail_mini_tcp_allgather.toml");

#[test]
#[ignore = "requires lake build days_collective_check"]
fn original_dependencies_and_starts_check_independently() {
    // 1. The ring waits for `fwd` and `aux`. The `post` compute joins the ring and `aux`.
    let dag = format!(
        r#"{STAR_HEADER}
[[compute]]
name = "fwd"
hosts = [0, 1, 2, 3]
duration_ns = 2000

[[compute]]
name = "aux"
hosts = [0, 1, 2, 3]
duration_ns = 3000

[[collective]]
name = "ring"
collective_type = "AllGather"
flow_type = "TCP"
flow_count = 4
sources = [0, 1, 2, 3]
sinks = [1, 2, 3, 0]
after = ["fwd", "aux"]

[collective.traffic]
initial_delay = 0.0
size = 8000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.tcp]
cc_algorithm = "TCPReno"

[[compute]]
name = "post"
hosts = [0, 1, 2, 3]
duration_ns = 1000
after = ["ring", "aux"]
"#
    );
    let dir = capture_toml(&dag, None);
    accept(dir.path());
    // The standalone certificate must also accept the ring's two compute predecessors.
    let dag_file = tempfile::NamedTempFile::new().unwrap();
    fs::write(dag_file.path(), &dag).unwrap();
    let (dag_image, _) = compile_config_with_witnesses(dag_file.path()).unwrap();
    let (dag_result, _) = run_scalar_with_witnesses(&dag_image, None).unwrap();
    let dag_csv = collective_transitions_csv(
        &dag_result.diagnostics.unwrap().mechanism_transitions,
        &dag_image,
    )
    .unwrap();
    check_standalone(&dag_csv, 0);
    // Dropping a predecessor from groups.csv must be rejected.
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen("0x667764;0x617578", "0x667764", 1)
    });
    // Removing `aux` from `post`'s after list must be rejected.
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen("0x72696e67;0x617578", "0x72696e67", 1)
    });

    // 2. Ungated TCP + ungated RoCE roots with distinct non-zero starts.
    let ungated = format!(
        r#"{STAR_HEADER}
[[collective]]
name = "tcp_root"
collective_type = "SendRecv"
flow_type = "TCP"
flow_count = 2
sources = [0, 1]

[collective.traffic]
initial_delay = 0.000004
size = 2000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.tcp]
cc_algorithm = "TCPReno"

[[collective]]
name = "roce_root"
collective_type = "SendRecv"
flow_type = "RoCE"
flow_count = 2
sources = [2, 3]

[collective.traffic]
initial_delay = 0.000007
size = 2000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.dcqcn]
max_rate_gbps = 8.0

[collective.traffic.roce]
retransmit_timeout_ns = 1000000
"#
    );
    let dir = capture_toml(&ungated, None);
    accept(dir.path());
    // Changing original start_ns of either ungated root must reject.
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen(",0,4000,0,2000,", ",0,4001,0,2000,", 1)
    });
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen(",0,7000,0,2000,", ",0,6999,0,2000,", 1)
    });

    // 3. Ungated rail notify root with 5000 ns start_ns.
    let rail_dir = capture_path("configs/rail/rail_mini_tcp_allgather.toml", None);
    accept(rail_dir.path());
    mutate_and_reject(rail_dir.path(), "groups", |s| {
        s.replacen(",0,5000,0,4008003,", ",0,5001,0,4008003,", 1)
    });
    // Shifting every root notify timer by -2000 ns without changing groups.csv must reject.
    mutate_and_reject(rail_dir.path(), "events", |s| {
        s.replace(",5001,1,", ",3001,1,")
    });
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn sparse_ranks_and_zero_send_inheritance_check_independently() {
    // 1. Two bytes per rank across four ranks leave some ranks isolated.
    let dir = capture_path("tests/fixtures/leanguard_seeded_collective.toml", None);
    accept(dir.path());
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen(
            ",2,500,7;1;0;0;4;1;2;1;zipf1",
            ",3,500,7;1;0;0;4;1;2;1;zipf1",
            1,
        )
    });
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen("7;1;0;0;4;1;2;1;zipf1", "7;1;0;1;4;1;2;1;zipf1", 1)
    });
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen("7;1;0;0;4;1;2;1;zipf1", "8;1;0;0;4;1;2;1;zipf1", 1)
    });

    // 2. Sparse dispatch -> downstream compute (tests zero-send gate inheritance) -> transposed combine.
    let sparse_chain = format!(
        r#"{}
[[compute]]
name = "expert"
hosts = [0, 1, 2, 3]
duration_ns = 1000
after = "dispatch"

[[collective]]
name = "combine"
collective_type = "AllToAll"
flow_type = "RoCE"
flow_count = 4
sources = [0, 1, 2, 3]
after = "expert"

[collective.alltoall]
seed = 7
matrix = 1
experts = 4
topk = 1
tokens = 2
bytes_per_copy = 1
transpose = true

[collective.traffic]
initial_delay = 0.0
size = 2
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.dcqcn]
max_rate_gbps = 8.0

[collective.traffic.roce]
retransmit_timeout_ns = 1000000
"#,
        include_str!("fixtures/leanguard_seeded_collective.toml")
    );
    let dir = capture_toml(&sparse_chain, None);
    accept(dir.path());
    // Prefix cut through the sparse chain also certifies.
    accept(capture_toml(&sparse_chain, Some(2_500)).path());
    // Dropping a stage from messages.csv must reject.
    mutate_and_reject(dir.path(), "messages", |s| {
        let mut lines: Vec<_> = s.lines().collect();
        let idx = lines.iter().position(|l| l.contains(",roce,")).unwrap();
        lines.remove(idx);
        lines.join("\n") + "\n"
    });
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn channel_rotation_and_one_channel_rings_check_independently() {
    // 1. Two-channel ring with non-identity second channel.
    let two_ch = format!(
        r#"{STAR_HEADER}
[[compute]]
name = "fwd"
hosts = [0, 1, 2, 3]
duration_ns = 2000

[[collective]]
name = "ring2"
collective_type = "RingAllReduce"
flow_type = "TCP"
flow_count = 4
sources = [0, 1, 2, 3]
channels = [[0, 1, 2, 3], [0, 2, 1, 3]]
chunk = "UniformFloor"
after = "fwd"

[collective.traffic]
initial_delay = 0.0
size = 16003
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#
    );
    let dir = capture_toml(&two_ch, None);
    accept(dir.path());
    // Swapping two ranks in channel 1's permutation in groups.csv must reject.
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen("0;1;2;3|0;2;1;3", "0;1;2;3|0;3;1;2", 1)
    });
    // Mutating one stage's chunk offset in messages.csv must reject.
    mutate_and_reject(dir.path(), "messages", |s| {
        s.replacen(",tcp,4000,2000,", ",tcp,0,2000,", 1)
    });

    // 2. Explicit 1-channel non-identity ring with UniformFloor (standalone + witnesses).
    let one_ch = format!(
        r#"{STAR_HEADER}
[[compute]]
name = "fwd"
hosts = [0, 1, 2, 3]
duration_ns = 2000

[[collective]]
name = "ring1"
collective_type = "AllGather"
flow_type = "TCP"
flow_count = 4
sources = [0, 1, 2, 3]
channels = [[0, 2, 1, 3]]
chunk = "UniformFloor"
after = "fwd"

[collective.traffic]
initial_delay = 0.0
size = 8003
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#
    );
    let dir = capture_toml(&one_ch, None);
    accept(dir.path());
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen(",0;2;1;3,", ",0;1;2;3,", 1)
    });
    // Standalone 56-column collective CSV accepts valid 1-channel UniformFloor and rejects owner-0 forgery.
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), &one_ch).unwrap();
    let (image, _) = compile_config_with_witnesses(file.path()).unwrap();
    let (result, _) = run_scalar_with_witnesses(&image, None).unwrap();
    let csv =
        collective_transitions_csv(&result.diagnostics.unwrap().mechanism_transitions, &image)
            .unwrap();
    check_standalone(&csv, 0);
    let forged_owner_zero = csv
        .lines()
        .map(|row| {
            let mut fields: Vec<_> = row.split(',').collect();
            if fields[43] == "channels" {
                fields[17] = "0";
                fields[18] = "2000";
            }
            fields.join(",")
        })
        .collect::<Vec<_>>()
        .join("\n");
    check_standalone(&forged_owner_zero, 1);

    // 3. Ungated 3-rank explicit channel ring (step-1 roots unlogged; step-2 inferred owner cycle).
    let ungated_3 = r#"
seed = 26
edges = [[0, 3], [1, 3], [2, 3]]
hosts = [0, 1, 2]
duration = 0.05

[switch]
port_rate = 8000000000
capacity = 200
discipline = "FIFO"
drop = "TailDrop"

[[collective]]
collective_type = "AllGather"
flow_type = "TCP"
flow_count = 3
sources = [0, 1, 2]
channels = [[0, 2, 1]]
chunk = "UniformFloor"

[collective.traffic]
initial_delay = 0.0
size = 6000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 500, high = 500 }

[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#;
    let dir = capture_toml(ungated_3, None);
    accept(dir.path());
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), ungated_3).unwrap();
    let (image, _) = compile_config_with_witnesses(file.path()).unwrap();
    let (result, _) = run_scalar_with_witnesses(&image, None).unwrap();
    let csv =
        collective_transitions_csv(&result.diagnostics.unwrap().mechanism_transitions, &image)
            .unwrap();
    check_standalone(&csv, 0);
    let forged_ungated = csv
        .lines()
        .map(|row| {
            let mut fields: Vec<_> = row.split(',').collect();
            if fields[43] == "channels" {
                fields[17] = "0";
            }
            fields.join(",")
        })
        .collect::<Vec<_>>()
        .join("\n");
    check_standalone(&forged_ungated, 1);
}

/// Edits `stem.csv`, requires the checker to refuse it for `reason`, then restores it.
fn mutate_and_refuse(dir: &Path, stem: &str, edit: impl FnOnce(&str) -> String, reason: &str) {
    let path = dir.join(format!("{stem}.csv"));
    let original = fs::read_to_string(&path).unwrap();
    let changed = edit(&original);
    assert_ne!(original, changed, "mutation on {stem}.csv must change text");
    fs::write(&path, &changed).unwrap();
    let output = Command::new(COLLECTIVE)
        .args(["witnesses"])
        .arg(dir)
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains(reason), "expected `{reason}`: {text}");
    fs::write(&path, original).unwrap();
}

/// A one-rank ring sends nothing, so a single channel needs no `UniformFloor` chunk (the false
/// refusal N6 recorded). Its neighbours stay refused: two channels, a channel that is not a
/// permutation, a channel with sinks, a one-rank all-reduce, and one `EqualRemainderLast` channel
/// over two ranks, which emits stages.
#[test]
#[ignore = "requires lake build days_collective_check"]
fn one_rank_channel_rings_need_no_chunk_policy() {
    let singleton = |algorithm: &str| {
        format!(
            r#"{STAR_HEADER}
[[collective]]
collective_type = "{algorithm}"
flow_type = "TCP"
flow_count = 1
sources = [0]
channels = [[0]]

[collective.traffic]
initial_delay = 0.0
size = 10
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 3, high = 3 }}

[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#
        )
    };
    let policy = "invalid ring channels or chunk policy";
    for (algorithm, label) in [
        ("AllGather", "allgather"),
        ("ReduceScatter", "reduce_scatter"),
    ] {
        let dir = capture_toml(&singleton(algorithm), None);
        let row = format!(",0,,,0,,0,{label},equal_remainder_last,");
        let groups = fs::read_to_string(dir.path().join("groups.csv")).unwrap();
        assert!(groups.contains(&row), "{groups}");
        assert_eq!(
            fs::read_to_string(dir.path().join("messages.csv"))
                .unwrap()
                .lines()
                .count(),
            1,
            "a one-rank ring emits no stage"
        );
        accept(dir.path());
        let edit = |to: String| {
            let row = row.clone();
            move |csv: &str| csv.replacen(&row, &to, 1)
        };
        let two = format!(",0,,,0,,0|0,{label},equal_remainder_last,");
        mutate_and_refuse(dir.path(), "groups", edit(two), policy);
        let foreign = format!(",0,,,0,,1,{label},equal_remainder_last,");
        mutate_and_refuse(
            dir.path(),
            "groups",
            edit(foreign),
            "channel ring is not a permutation of ranks",
        );
        let sinks = format!(",0,,,0,0,0,{label},equal_remainder_last,");
        mutate_and_refuse(dir.path(), "groups", edit(sinks), policy);
        let all_reduce = ",0,,,0,,0,ring_allreduce,equal_remainder_last,".to_owned();
        mutate_and_refuse(dir.path(), "groups", edit(all_reduce), policy);
    }
    let pair = format!(
        r#"{STAR_HEADER}
[[collective]]
collective_type = "AllGather"
flow_type = "TCP"
flow_count = 2
sources = [0, 1]
channels = [[1, 0]]
chunk = "UniformFloor"

[collective.traffic]
initial_delay = 0.0
size = 10
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 3, high = 3 }}

[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#
    );
    let dir = capture_toml(&pair, None);
    accept(dir.path());
    mutate_and_refuse(
        dir.path(),
        "groups",
        |csv| {
            csv.replacen(
                ",1;0,allgather,uniform_floor,",
                ",1;0,allgather,equal_remainder_last,",
                1,
            )
        },
        policy,
    );
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn local_identity_folded_rings_and_compute_only_check_independently() {
    // 1. Ungated folded single-server ring with 5000 ns start_ns on Spectrum-X rail.
    let folded_root = RAIL_BASE
        .replace("flow_count = 8", "flow_count = 2")
        .replace("sources = [0, 1, 2, 3, 4, 5, 6, 7]", "sources = [0, 1]")
        .replace("sinks = [1, 2, 3, 4, 5, 6, 7, 0]", "sinks = [1, 0]");
    let dir = capture_toml(&folded_root, None);
    accept(dir.path());
    // Changing folded duration or start_ns must reject.
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen(",5000,11760,", ",5000,11761,", 1)
    });
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen(",5000,11760,", ",4999,11760,", 1)
    });
    // Changing host_lp mapping in routing.csv must reject.
    mutate_and_reject(dir.path(), "routing", |s| {
        s.replacen("host,,,,0,0,", "host,,,,0,99,", 1)
    });

    // 2. Gated folded ring after compute, followed by another compute.
    let folded_gated = format!(
        r#"{folded_root}
[[compute]]
name = "pre"
hosts = [0, 1]
duration_ns = 1500

[[compute]]
name = "post"
hosts = [0, 1]
duration_ns = 500
after = "local_ring"
"#
    )
    // A collective with `after` cannot have a delay of its own.
    .replace("initial_delay = 0.000005", "initial_delay = 0.0")
    .replace(
        "sinks = [1, 0]",
        "name = \"local_ring\"\nsinks = [1, 0]\nafter = \"pre\"",
    );
    let dir = capture_toml(&folded_gated, None);
    accept(dir.path());
    // Shifting the gated folded compute's timer deadline must reject.
    mutate_and_reject(dir.path(), "events", |s| {
        s.replacen(",8260,1,", ",8261,1,", 1)
    });

    // 3. Pure compute-only chain (no network flows at all), including a stopped-past-horizon stage.
    let compute_only = format!(
        r#"{STAR_HEADER}
[[compute]]
name = "c1"
hosts = [0, 1, 2, 3]
duration_ns = 2000

[[compute]]
name = "c2"
hosts = [0, 1, 2, 3]
duration_ns = 3000
after = "c1"

[[compute]]
name = "c_late"
hosts = [0, 1, 2, 3]
duration_ns = 60000000
after = "c2"
"#
    );
    let dir = capture_toml(&compute_only, None);
    accept(dir.path());
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen(",0,3000,0,0,", ",0,3001,0,0,", 1)
    });
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn mixed_tcp_and_roce_joins_check_with_prefixes_and_mutations() {
    // 1. fixtures/leanguard_mixed_transport.toml across zero prefix, mid-run prefix, and full run.
    for cut in [Some(0), Some(13_000), None] {
        accept(capture_path("tests/fixtures/leanguard_mixed_transport.toml", cut).path());
    }
    let dir = capture_path("tests/fixtures/leanguard_mixed_transport.toml", None);
    accept(dir.path());
    // Mutating carrier in progress.csv, transport in groups.csv, or dropping one join input must reject.
    mutate_and_reject(dir.path(), "progress", |s| s.replacen(",roce,", ",tcp,", 1));
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen(
            ",all_to_all,uniform_floor,roce,",
            ",all_to_all,uniform_floor,tcp,",
            1,
        )
    });
    mutate_and_reject(dir.path(), "groups", |s| {
        s.replacen("0x72696e67;0x613261", "0x72696e67", 1)
    });
    mutate_and_reject(dir.path(), "stages", |s| {
        s.replacen(",8000,0,0,0", ",8001,0,0,0", 1)
    });

    // Confirm the legacy single-carrier collective CSV still refuses mixed inbound joins.
    let (image, _) =
        compile_config_with_witnesses("tests/fixtures/leanguard_mixed_transport.toml").unwrap();
    let (result, _) = run_scalar_with_witnesses(&image, None).unwrap();
    let err =
        collective_transitions_csv(&result.diagnostics.unwrap().mechanism_transitions, &image)
            .unwrap_err();
    assert!(matches!(
        err,
        CollectiveTraceError::MixedInboundTransports { .. }
    ));

    // 2. Rail mixed join: TCP ring + RoCE AllToAll (both using same-server notifies AND fabric) -> compute join.
    let rail_mixed = format!(
        r#"{}
[[compute]]
name = "fwd"
hosts = [0, 1, 2, 3, 4, 5, 6, 7]
duration_ns = 1000

[[collective]]
name = "roce_a2a"
collective_type = "AllToAll"
flow_type = "RoCE"
flow_count = 8
sources = [0, 1, 2, 3, 4, 5, 6, 7]
after = "fwd"

[collective.traffic]
initial_delay = 0.0
size = 16000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[collective.traffic.dcqcn]
max_rate_gbps = 100.0

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = "post"
hosts = [0, 1, 2, 3, 4, 5, 6, 7]
duration_ns = 500
after = ["tcp_ring", "roce_a2a"]
"#,
        // `tcp_ring` waits with `after`, so it cannot have a delay of its own.
        RAIL_BASE
            .replace("size = 4008003", "size = 16000")
            .replace("initial_delay = 0.000005", "initial_delay = 0.0")
            .replace(
                "sinks = [1, 2, 3, 4, 5, 6, 7, 0]",
                "name = \"tcp_ring\"\nsinks = [1, 2, 3, 4, 5, 6, 7, 0]\nafter = \"fwd\""
            )
    );
    let dir = capture_toml(&rail_mixed, None);
    accept(dir.path());
    mutate_and_reject(dir.path(), "rail", |s| {
        s.replacen("2,2400000000000,25", "2,2400000000000,26", 1)
    });
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn timing_nvlink_lanes_and_real_configs_certify() {
    // Mid-notify in-flight cut (notify fires at 5001, arrives at 6750) and full run.
    accept(capture_path("configs/rail/rail_mini_tcp_allgather.toml", Some(5_500)).path());
    let dir = capture_path("configs/rail/rail_mini_tcp_allgather.toml", None);
    accept(dir.path());
    // Mutating rail NVLink parameters, notify lead/lane, channel min_delay, or notify delivery time must reject.
    mutate_and_reject(dir.path(), "rail", |s| {
        s.replacen("2,2400000000000,25", "2,2400000000000,24", 1)
    });
    mutate_and_reject(dir.path(), "rail", |s| {
        s.replacen("2,2400000000000,25", "2,2000000000000,25", 1)
    });
    mutate_and_reject(dir.path(), "messages", |s| {
        s.replacen(",notify,0,501000,1,1749", ",notify,0,501000,2,1748", 1)
    });
    mutate_and_reject(dir.path(), "channels", |s| {
        s.replacen(",remote_arrival,1749", ",remote_arrival,1748", 1)
    });
    mutate_and_reject(dir.path(), "events", |s| {
        s.replacen(",6750,0,0,", ",6751,0,0,", 1)
    });

    // Replay RoCE, mixed transport, rail and AICB prefixes, plus a TCP control without collectives.
    for (config, cut) in [
        ("configs/roce/roce_compute_dag.toml", Some(50_000)),
        ("configs/roce/roce_ring_lossy.toml", Some(50_000)),
        ("configs/roce/roce_tcp_mixed_collectives.toml", Some(50_000)),
        ("configs/rail/rail_mini_roce.toml", Some(50_000)),
        ("tests/fixtures/aicb/gpt13b-simai.toml", Some(100_000)),
        ("configs/leanguard/tcp_reno.toml", Some(100_000)),
        ("tests/fixtures/leanguard_tcp_timeout.toml", None),
    ] {
        accept(capture_path(config, cut).path());
    }

    // 4-GPU-per-server rail AllToAll (concurrency = 3 same-server notify peers per rank) + host-matched permuted after.
    let rail_4gpu = r#"
seed = 11
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 4
nics_per_asw = 2
psws = 2
gpu_type = "H100"
nic_rate_bps = 100000000000
uplink_rate_bps = 400000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 500
nvlink_delay_ns = 25

[switch]
capacity = 300
discipline = "FIFO"
drop = "TailDrop"

[[compute]]
name = "fwd"
hosts = [0, 1, 2, 3, 4, 5, 6, 7]
duration_ns = 1000

[[collective]]
name = "ep_a2a"
collective_type = "AllToAll"
flow_type = "RoCE"
flow_count = 8
sources = [0, 1, 2, 3, 4, 5, 6, 7]
after = "fwd"

[collective.traffic]
initial_delay = 0.0
size = 32000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[collective.traffic.dcqcn]
max_rate_gbps = 100.0

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = "post_permuted"
hosts = [7, 5, 3, 1, 6, 4, 2, 0]
duration_ns = 500
after = "ep_a2a"
"#;
    let dir = capture_toml(rail_4gpu, None);
    accept(dir.path());
    // Mutating concurrency-dependent notify lead/lane must reject.
    mutate_and_reject(dir.path(), "rail", |s| {
        s.replacen("4,2400000000000,25", "2,2400000000000,25", 1)
    });

    // Diamond of two zero-send seeded AllToAlls inheriting the same upstream ring once (no double count).
    let diamond = format!(
        r#"{STAR_HEADER}
[[compute]]
name = "fwd"
hosts = [0, 1, 2, 3]
duration_ns = 1000

[[collective]]
name = "ring"
collective_type = "AllGather"
flow_type = "RoCE"
flow_count = 4
sources = [0, 1, 2, 3]
sinks = [1, 2, 3, 0]
after = "fwd"

[collective.traffic]
initial_delay = 0.0
size = 4000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.dcqcn]
max_rate_gbps = 8.0

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[collective]]
name = "a2a_left"
collective_type = "AllToAll"
flow_type = "RoCE"
flow_count = 4
sources = [0, 1, 2, 3]
after = ["fwd", "ring"]

[collective.alltoall]
seed = 7
matrix = 1
experts = 4
topk = 1
tokens = 2
bytes_per_copy = 500

[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.dcqcn]
max_rate_gbps = 8.0

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[collective]]
name = "a2a_right"
collective_type = "AllToAll"
flow_type = "RoCE"
flow_count = 4
sources = [0, 1, 2, 3]
after = ["fwd", "ring"]

[collective.alltoall]
seed = 7
matrix = 1
experts = 4
topk = 1
tokens = 2
bytes_per_copy = 500

[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}

[collective.traffic.dcqcn]
max_rate_gbps = 8.0

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = "join"
hosts = [0, 1, 2, 3]
duration_ns = 500
after = ["a2a_left", "a2a_right"]
"#
    );
    accept(capture_toml(&diamond, None).path());

    // Load-aware NVLink delay model (`nvlink_delay_model = "load"`): witness replay independently
    // derives row and column sums R_s, C_d and rejects switching rail.csv back to `port`.
    let load_a2a = r#"
seed = 19
duration = 0.05

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 4
gpus_per_server = 4
nics_per_asw = 1
psws = 1
gpu_type = "Rubin"
nic_rate_bps = 1600000000000
uplink_rate_bps = 1600000000000
nvlink_rate_bps = 12000000000000
link_delay_ns = 500
nvlink_delay_ns = 25
nvlink_delay_model = "load"

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 400
discipline = "FIFO"
drop = "TailDrop"

[[compute]]
name = "pre"
hosts = [0, 1, 2, 3]
duration_ns = 1000

[[collective]]
name = "dispatch"
collective_type = "AllToAll"
flow_type = "RoCE"
flow_count = 4
sources = [0, 1, 2, 3]
after = "pre"

[collective.alltoall]
seed = 19
matrix = 0
group = 0
experts = 8
topk = 2
tokens = 32
bytes_per_copy = 4608
skew = "Zipf1"

[collective.traffic]
initial_delay = 0.0
size = 294912
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = "post"
hosts = [0, 1, 2, 3]
duration_ns = 500
after = "dispatch"
"#;
    let load_dir = capture_toml(load_a2a, None);
    accept(load_dir.path());
    mutate_and_reject(load_dir.path(), "rail", |s| {
        s.replacen(",25,load", ",25,port", 1)
    });
    mutate_and_reject(load_dir.path(), "rail", |s| {
        s.replacen(",25,load", ",25,bogus", 1)
    });
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn tree_stripes_and_typed_joins_are_reconstructed_from_the_declarations() {
    for fixture in [
        "tests/fixtures/tree_silent.toml",
        "tests/fixtures/tree_sparse.toml",
    ] {
        accept(capture_path(fixture, None).path());
    }
    let path = "tests/fixtures/tree_witness.toml";
    for cut in [Some(0), Some(10_000)] {
        accept(capture_path(path, cut).path());
    }
    let dir = capture_path(path, None);
    accept(dir.path());
    mutate_and_refuse(
        dir.path(),
        "groups",
        |s| s.replacen(",2,tree_allreduce,", ",3,tree_allreduce,", 1),
        "invalid tree group or stripe count",
    );
    // Dropping the named tree from the unnamed tree's entry must change the waits.
    mutate_and_refuse(
        dir.path(),
        "groups",
        |s| s.replacen("0x66696e697368;0x6f6464", "0x66696e697368", 1),
        "initial stages.csv disagrees with derived DAG",
    );
    mutate_and_refuse(
        dir.path(),
        "messages",
        |s| s.replacen(",tcp,1000,1001,", ",tcp,1001,1000,", 1),
        "messages.csv disagrees with derived stage",
    );
    // Rank 2's reduction on the first tree waits for both children, ranks 1 and 3.
    mutate_and_reject(dir.path(), "stages", |s| {
        s.replacen(",0;2,2000,", ",2,1000,", 1)
    });
    // Rank 2 exits through four ACKs and two parent deliveries, even though
    // its compute successor declares the hosts in reverse order.
    mutate_and_reject(dir.path(), "stages", |s| {
        s.replacen(",1;5;9;10,11;15,2001,", ",1;5;10,11;15,2001,", 1)
    });
    mutate_and_reject(dir.path(), "stages", |s| {
        s.replacen(",1;5;9;10,11;15,2001,", ",1;5;9;10,15,1001,", 1)
    });
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn tree_rails_and_ungated_leaf_sends_have_exact_coverage() {
    let path = "tests/fixtures/tree_rail.toml";
    let dir = capture_path(path, None);
    accept(dir.path());
    mutate_and_refuse(
        dir.path(),
        "groups",
        |s| s.replacen("1;0;4;5;3;2", "1;4;0;5;3;2", 1),
        "tree server ranks are not contiguous",
    );
    // One server still emits both directions on each stripe. A stripe can be
    // smaller than the group size, provided every channel carries a byte.
    let local = include_str!("fixtures/tree_rail.toml")
        .replace("gpus_per_server = 2", "gpus_per_server = 4")
        .replace("flow_count = 6", "flow_count = 3")
        .replace("sources = [1, 0, 4, 5, 3, 2]", "sources = [1, 0, 3]")
        .replace("size = 5003", "size = 2");
    accept(capture_toml(&local, None).path());
    for fixture in [path, "tests/fixtures/tree_witness.toml"] {
        let csv = collective_progress(fixture);
        check_standalone(&csv, 0);
        let corrupt = csv.replace(",broadcast,", ",reduce,");
        assert_ne!(csv, corrupt);
        check_standalone(&corrupt, 1);
        if fixture == path {
            // The leaf has no release row. Rename it in every cause and every
            // wait, preserving sorted lists and totals but breaking edge order.
            let renamed = csv
                .replace(",inbound_arrival,0,", ",inbound_arrival,1000,")
                .replace(",tree,,0;3,", ",tree,,3;1000,");
            assert_ne!(csv, renamed);
            check_standalone(&renamed, 1);
        }
    }
}

fn collective_progress(path: impl AsRef<Path>) -> String {
    let (image, _) = compile_config_with_witnesses(path).unwrap();
    let (result, _) = run_scalar_with_witnesses(&image, None).unwrap();
    collective_transitions_csv(&result.diagnostics.unwrap().mechanism_transitions, &image).unwrap()
}

fn two_roce_groups_with_different_mtu() -> String {
    let source = include_str!("fixtures/tree_witness.toml");
    let roce = &source[source.find("[collective.traffic.dcqcn]").unwrap()..];
    source
        .replace("flow_type = \"TCP\"", "flow_type = \"RoCE\"")
        .replace("[collective.traffic.tcp]\ncc_algorithm = \"TCPReno\"", roce)
        .replacen("low = 500, high = 500", "low = 250, high = 250", 1)
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn broadcast_ungated_roce_uses_its_own_mtu_at_a_ring_entry() {
    let text = two_roce_groups_with_different_mtu()
        .replace("after = \"start\"\n", "")
        .replacen("TreeAllReduce", "Broadcast", 1)
        .replace("tree_channels = 2", "root_rank = 0")
        .replace("TreeAllReduce", "AllGather")
        .replace("tree_channels = 4", "sinks = [1, 2, 0, 3]");
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), text).unwrap();
    accept(capture_path(file.path(), None).path());
    check_standalone(&collective_progress(file.path()), 0);
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn tree_entry_replays_roce_at_the_predecessors_mtu() {
    let toml = two_roce_groups_with_different_mtu();
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), &toml).unwrap();
    accept(capture_path(file.path(), None).path());
    check_standalone(&collective_progress(file.path()), 0);

    // An ungated send/recv has no release row. Its receiver gates the tree
    // with the same 250-byte packets, while the tree itself still sends 500.
    let unlogged = toml
        .replace("after = \"start\"\n", "")
        .replace("after = \"odd\"", "after = [\"start\", \"odd\"]")
        .replacen("TreeAllReduce", "SendRecv", 1)
        .replace("flow_count = 5", "flow_count = 2")
        .replace("sources = [0, 1, 2, 3, 4]", "sources = [0, 1]")
        .replace("tree_channels = 2\n", "");
    fs::write(file.path(), unlogged).unwrap();
    accept(capture_path(file.path(), None).path());
    check_standalone(&collective_progress(file.path()), 0);
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn recursive_profiles_have_equal_blocks_including_the_single_rank_identity() {
    for algorithm in [
        "RecursiveAllReduce",
        "RecursiveReduceScatter",
        "RecursiveAllGather",
    ] {
        let toml = format!(
            r#"{STAR_HEADER}
[[collective]]
collective_type = "{algorithm}"
flow_type = "TCP"
flow_count = 4

[collective.traffic]
initial_delay = 0.0
size = 32
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 8, high = 8 }}

[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#
        );
        let single = toml.replace("flow_count = 4", "flow_count = 1\nsources = [2]");
        let dir = capture_toml(&single, None);
        assert_eq!(
            fs::read_to_string(dir.path().join("messages.csv"))
                .unwrap()
                .lines()
                .count(),
            1
        );
        accept(dir.path());

        let dir = capture_toml(&toml, None);
        accept(dir.path());
        for (old, new) in [
            (",32,8,", ",31,8,"),
            ("0;1;2;3,,,", "0;1;2,,,"),
            ("0;1;2;3,,,", "0;1;2;3,,0|1,"),
            ("equal_remainder_last", "uniform_floor"),
        ] {
            mutate_and_refuse(
                dir.path(),
                "groups",
                |csv| csv.replacen(old, new, 1),
                "invalid recursive group",
            );
        }
        if algorithm == "RecursiveAllReduce" {
            // Rank 0's first gather sends the block retained at physical slot 0.
            // It waits for the last scatter at ranks 0 and 2, flows 1 and 5.
            mutate_and_refuse(
                dir.path(),
                "messages",
                |csv| csv.replacen("allgather,0,1,0,2,tcp,0,8", "allgather,0,1,0,2,tcp,8,8", 1),
                "messages.csv disagrees with derived stage",
            );
            mutate_and_reject(dir.path(), "stages", |csv| {
                csv.replacen("allgather,0,1,0,8,1,5,8,", "allgather,0,1,0,8,1,3,8,", 1)
            });
        }
    }
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn recursive_phases_and_terminal_joins_match_the_original_declarations() {
    let path = "tests/fixtures/recursive_witness.toml";
    for cut in [Some(0), Some(10_000)] {
        accept(capture_path(path, cut).path());
    }
    let dir = capture_path(path, None);
    accept(dir.path());
    // Physical slot four belongs to logical rank one at the start of gather.
    mutate_and_refuse(
        dir.path(),
        "messages",
        |s| {
            s.replacen(
                "allgather,0,1,1,5,tcp,4000,",
                "allgather,0,1,1,5,tcp,1000,",
                1,
            )
        },
        "messages.csv disagrees with derived stage",
    );
    // Rank 0 of the separate scatter exits after its own last send and
    // the last delivery from rank 4. Both gate the unnamed gather.
    mutate_and_reject(dir.path(), "stages", |s| {
        s.replacen(",50;112,62,501,", ",112,62,501,", 1)
    });
    mutate_and_reject(dir.path(), "stages", |s| {
        s.replacen(",50;112,62,501,", ",50;112,,0,", 1)
    });
    mutate_and_refuse(
        dir.path(),
        "groups",
        |s| s.replacen("0x6f7574;0x7368617264", "0x6f7574", 1),
        "initial stages.csv disagrees with derived DAG",
    );
    check_standalone(&collective_progress(path), 0);
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn recursive_progress_binds_unlogged_first_sends_and_reverse_strides() {
    for path in [
        "tests/fixtures/recursive_unseeded.toml",
        "tests/fixtures/recursive_rail.toml",
    ] {
        accept(capture_path(path, None).path());
        let csv = collective_progress(path);
        check_standalone(&csv, 0);
        for (old, new) in [
            (",recursive,", ",ring_next,"),
            (",allgather,1,4000,1000,", ",allgather,1,1000,1000,"),
            (
                ",reduce_scatter,2,2000,2000,",
                ",reduce_scatter,4,2000,2000,",
            ),
        ] {
            let corrupt = csv.replace(old, new);
            assert_ne!(csv, corrupt);
            check_standalone(&corrupt, 1);
        }
        // Flow zero never logs its own release. A consistent renaming in
        // both directions must still disagree with the derived flow order.
        let corrupt = csv
            .replace(",local_completion,0,", ",local_completion,1000,")
            .replace(",inbound_arrival,0,", ",inbound_arrival,1000,")
            .replace(",recursive,0,3,", ",recursive,1000,3,")
            .replace(",recursive,3,0,", ",recursive,3,1000,");
        assert_ne!(csv, corrupt);
        check_standalone(&corrupt, 1);
    }
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn hierarchy_replays_local_and_rail_handoffs_and_the_skipped_dimension() {
    for path in [
        "tests/fixtures/hierarchy_witness.toml",
        "tests/fixtures/hierarchy_witness_singleton.toml",
    ] {
        let dir = capture_path(path, None);
        accept(dir.path());
        check_standalone(&collective_progress(path), 0);
    }
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn hierarchy_binds_the_physical_rectangle_and_both_handoffs() {
    let path = "tests/fixtures/hierarchy_witness.toml";
    for cut in [0, 2001, 5123] {
        accept(capture_path(path, Some(cut)).path());
    }
    let dir = capture_path(path, None);
    for (old, new) in [
        ("0;1;2;3;4;5;6;7", "0;1;2;3;6;7;4;5"),
        ("0;1;2;3;4;5;6;7", "0;1;2;3;4;5;7;6"),
        (",2;4,hierarchical_", ",4;2,hierarchical_"),
        (",2;4,hierarchical_", ",1;4,hierarchical_"),
        (",8000,500,", ",7999,500,"),
    ] {
        mutate_and_refuse(
            dir.path(),
            "groups",
            |csv| csv.replacen(old, new, 1),
            "invalid hierarchical group or rail placement",
        );
    }
    mutate_and_reject(dir.path(), "rail", |s| s.replace("2,2400", "4,2400"));
    for (old, new) in [
        ("0,2,tcp,3000,1000", "0,3,tcp,3000,1000"),
        ("notify,4000,4000,1,65", "notify,4000,4000,2,64"),
    ] {
        mutate_and_refuse(
            dir.path(),
            "messages",
            |csv| csv.replacen(old, new, 1),
            "messages.csv disagrees with derived stage",
        );
    }
    // Rank 0 starts its network ring on the 4000-byte delivery from rank 1.
    // It returns to the local ring on 1000 bytes from rank 6. Its successor
    // waits for both the final ACK and the 4000-byte delivery from rank 1.
    for (old, new) in [
        (",0,4,4000,0,", ",0,24,1000,0,"),
        (",34,58,1000,0,", ",34,38,1000,0,"),
        (",35,39,4000,0,", ",35,,0,0,"),
    ] {
        mutate_and_reject(dir.path(), "stages", |s| s.replacen(old, new, 1));
    }
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn hierarchy_checks_unlogged_first_sends_and_nonconsecutive_rails() {
    let path = "tests/fixtures/hierarchy_rail.toml";
    let csv = collective_progress(path);
    check_standalone(&csv, 0);
    for (old, new) in [
        (",hierarchy,", ",recursive,"),
        (",131074,", ",262146,"),
        (
            ",reduce_scatter,2,3000,1000,",
            ",reduce_scatter,2,2000,1000,",
        ),
        (",hierarchy,0,4,", ",hierarchy,0,24,"),
        (",hierarchy,34,58,", ",hierarchy,34,38,"),
        (",64,,notify,0,", ",64,,tcp,,"),
    ] {
        let changed = csv.replace(old, new);
        assert_ne!(csv, changed);
        check_standalone(&changed, 1);
    }
    let rail = include_str!("fixtures/hierarchy_rail.toml")
        .replace("gpus = 8", "gpus = 24")
        .replace("gpus_per_server = 2", "gpus_per_server = 4")
        .replace(
            "flow_count = 8",
            "flow_count = 8\nsources = [0,3,4,7,12,15,20,23]",
        );
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), &rail).unwrap();
    let dir = capture_path(file.path(), None);
    accept(dir.path());
    check_standalone(&collective_progress(file.path()), 0);
    mutate_and_refuse(
        dir.path(),
        "groups",
        |s| s.replace("0;3;4;7;12;15;20;23", "0;3;4;6;12;15;20;23"),
        "invalid hierarchical group or rail placement",
    );

    let identity = rail
        .replace("flow_count = 8", "flow_count = 1")
        .replace("[0,3,4,7,12,15,20,23]", "[7]")
        .replace("[2, 4]", "[1, 1]");
    let dir = capture_toml(&identity, None);
    accept(dir.path());
    assert_eq!(
        fs::read_to_string(dir.path().join("messages.csv"))
            .unwrap()
            .lines()
            .count(),
        1
    );
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn broadcast_relays_only_after_delivery_and_keeps_the_terminal_receipts() {
    let path = "tests/fixtures/broadcast_witness.toml";
    for cut in [0, 2001, 5123] {
        accept(capture_path(path, Some(cut)).path());
    }
    let dir = capture_path(path, None);
    accept(dir.path());
    let csv = collective_progress(path);
    check_standalone(&csv, 0);
    for (old, new) in [
        (
            ",equal_remainder_last,broadcast,",
            ",equal_remainder_last,tree,",
        ),
        (",broadcast,2,0,2501,", ",broadcast,2,1,2501,"),
        (",broadcast,,1,0,", ",broadcast,,5,0,"),
        (",broadcast,8,,1,", ",broadcast,9,,1,"),
    ] {
        let changed = csv.replace(old, new);
        assert_ne!(csv, changed);
        check_standalone(&changed, 1);
    }
    for bad in [
        "",
        "5",
        "1;2",
        "2|0;1;2;3;4|3;1;2;4;4",
        "2|0;2;1;3;4|3;1;2;4;0",
    ] {
        mutate_and_reject(dir.path(), "groups", |s| {
            s.replace("2|0;1;2;3;4|3;1;2;4;0", bad)
        });
    }
    // Keep both IDs but swap one receipt for a local completion.
    mutate_and_reject(dir.path(), "stages", |s| {
        s.replace(",,0;6,5003,", ",0,6,2502,")
    });
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn broadcast_silent_roots_and_partial_senders() {
    let text = include_str!("fixtures/broadcast_witness.toml");
    let ungated = text
        .replace("after = \"begin\"\n", "")
        .replace("[5, 3, 1, 0, 2]", "[5, 3, 0, 1, 2]")
        .replace("hosts = [3]", "hosts = [0, 1, 3]");
    // Host 3 is the terminal in one channel and a sender in the other.
    // The root at host 1 has no progress row, but both ACKs are still required.
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), &ungated).unwrap();
    accept(capture_path(file.path(), None).path());
    let csv = collective_progress(file.path());
    check_standalone(&csv, 0);
    let renamed = csv
        .replace(",inbound_arrival,1,", ",inbound_arrival,100,")
        .replace(",local_completion,1,", ",local_completion,100,")
        .replace(",broadcast,,1,", ",broadcast,,100,")
        .replace(",1;6,,", ",6;100,,");
    assert_ne!(renamed, csv);
    check_standalone(&renamed, 1);

    // Omission gives a single stripe. Its size can be smaller than the group.
    let small = text
        .replace("channels = [[2, 3, 1, 5, 0], [5, 3, 1, 0, 2]]", "")
        .replace("size = 5003", "size = 1");
    fs::write(file.path(), &small).unwrap();
    accept(capture_path(file.path(), None).path());
    check_standalone(&collective_progress(file.path()), 0);

    let identity = small
        .split_once("[[compute]]\nname = \"out\"")
        .unwrap()
        .0
        .replace("flow_count = 5", "flow_count = 1")
        .replace("[2, 3, 1, 5, 0]", "[1]")
        .replace("root_rank = 2", "root_rank = 0");
    let one = capture_toml(&identity, None);
    accept(one.path());
    assert_eq!(
        fs::read_to_string(one.path().join("messages.csv"))
            .unwrap()
            .lines()
            .count(),
        2, // header and initial timer only
    );
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn broadcast_terminal_gates_a_ring_without_a_local_send() {
    let mut text = include_str!("fixtures/broadcast_witness.toml").to_owned();
    text.push_str(
        r#"
[[collective]]
collective_type = "AllGather"
flow_type = "TCP"
flow_count = 2
sources = [1, 3]
sinks = [3, 1]
after = ["begin", "cast"]

[collective.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 500, high = 500 }
[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#,
    );
    let file = tempfile::NamedTempFile::new().unwrap();
    fs::write(file.path(), &text).unwrap();
    // Only host 1 runs the entry compute. Host 3 waits on the two
    // terminal receipts and has no broadcast send to acknowledge.
    for cut in [None, Some(15_000)] {
        accept(capture_path(file.path(), cut).path());
    }
    let csv = collective_progress(file.path());
    check_standalone(&csv, 0);
    for (old, new) in [
        (",ring_next,,2;8,", ",ring_next,,2;9,"), // different sender
        (",2502,8,,tcp,,3,5", ",2502,8,,tcp,,2,5"), // wrong destination
        (",2000,500,0,10000000,5003,", ",2000,500,0,10000000,5002,"),
    ] {
        let changed = csv.replace(old, new);
        assert_ne!(csv, changed);
        check_standalone(&changed, 1);
    }
    let dropped = csv
        .lines()
        .filter(|line| !line.contains(",broadcast,4,2501,2502,"))
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(dropped, csv.trim_end());
    check_standalone(&dropped, 1);

    // A silent two-rank predecessor leaves no broadcast row. The manifest
    // identifies the terminal. Standalone progress lacks that evidence.
    let silent = text
        .replace("after = \"begin\"\n", "")
        .replace("flow_count = 5", "flow_count = 2")
        .replace("sources = [2, 3, 1, 5, 0]", "sources = [1, 3]")
        .replace("root_rank = 2", "root_rank = 0")
        .replace("channels = [[2, 3, 1, 5, 0], [5, 3, 1, 0, 2]]\n", "");
    fs::write(file.path(), silent).unwrap();
    for cut in [None, Some(2_020)] {
        accept(capture_path(file.path(), cut).path());
    }
    check_standalone(&collective_progress(file.path()), 1);
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn broadcast_equivalent_after_forms_share_duplicate_ordinals() {
    let base = include_str!("fixtures/broadcast_witness.toml");
    let (lead, groups) = base.split_once("[[collective]]").unwrap();
    let cast = groups
        .split_once("[[compute]]")
        .unwrap()
        .0
        .replace("name = \"cast\"\n", "");
    for (first, second) in [
        ("after = \"begin\"", "after = [\"begin\"]"),
        ("", "after = []"),
    ] {
        let group = |entry: &str| cast.replace("after = \"begin\"", entry);
        let text = format!(
            "{lead}[[collective]]{}\n[[collective]]{}",
            group(first),
            group(second)
        );
        accept(capture_toml(&text, None).path());
    }
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn nvls_reductions_release_one_multicast_after_every_input() {
    let path = "tests/fixtures/nvls_witness.toml";
    for cut in [0, 2000, 2130, 3021, 3022] {
        accept(capture_path(path, Some(cut)).path());
    }
    let dir = capture_path(path, None);
    accept(dir.path());
    let csv = collective_progress(path);
    assert_eq!(csv.lines().count(), 65);
    check_standalone(&csv, 0);
    for (old, new) in [
        (",0;1;3,1,", ",0;1;5,1,"),     // wrong head input
        (",nvls,2,,1,", ",nvls,4,,1,"), // wrong release timer
        (",4611686018427387904,", ",4611686018427387908,"),
        (",broadcast,1,147456,3617,", ",broadcast,1,147455,3617,"),
        (",equal_remainder_last,nvls,", ",equal_remainder_last,tree,"),
    ] {
        let changed = csv.replace(old, new);
        assert_ne!(csv, changed);
        check_standalone(&changed, 1);
    }
    // Same total delay, but the lane is no longer the directed minimum.
    mutate_and_reject(dir.path(), "messages", |s| {
        s.replace("notify,0,65536,207,67", "notify,0,65536,206,68")
    });
    mutate_and_reject(dir.path(), "messages", |s| {
        s.replace("compute,0,0,474,0", "compute,0,0,475,0")
    });
    mutate_and_reject(dir.path(), "stages", |s| {
        s.replace(",28,0;1;3,196608,", ",28,0;1,131072,")
    });
    for heads in ["0;2", "2;2", "2;4"] {
        mutate_and_reject(dir.path(), "groups", |s| {
            s.replace("2;0|65536|37", &format!("{heads}|65536|37"))
        });
    }
    for wrong in ["2;0|32768|37", "2;0|65536|38"] {
        mutate_and_reject(dir.path(), "groups", |s| s.replace("2;0|65536|37", wrong));
    }
}

#[test]
#[ignore = "requires lake build days_collective_check"]
fn nvls_ungated_entries_and_inbound_only_successors() {
    let base = include_str!("fixtures/nvls_witness.toml");
    let (lead, groups) = base.split_once("[[collective]]").unwrap();
    let nvls = groups
        .split_once("[[compute]]")
        .unwrap()
        .0
        .replace("after = \"begin\"\n", "");
    let later = nvls
        .replace("name = \"nvls\"", "after = [\"begin\", \"nvls\"]")
        .replace("nvls_heads = [2, 0]", "nvls_heads = [1, 3]")
        .replace("size = 151073", "size = 1");
    let ring = later
        .split_once("nvls_heads")
        .unwrap()
        .0
        .replace("NvlsAllReduce", "AllGather")
        .replace("flow_count = 4", "flow_count = 5")
        .replace("sources = [3, 1, 0, 2]", "sources = [3, 1, 0, 2, 4]")
        + "sinks = [1, 0, 2, 4, 3]\n"
        + &nvls[nvls.find("[collective.traffic]").unwrap()..]
            .replace("size = 151073", "size = 4000");
    let file = tempfile::NamedTempFile::new().unwrap();
    // The first collective has no logged contribution releases. Of its hosts, only 3
    // has an external compute. Hosts 1 and 2 enter solely on result delivery.
    let lead = lead.replace("hosts = [0, 1, 2, 3]", "hosts = [3, 4]");
    // The shorter NVLS and the ring sort before their predecessor.
    for (next, base) in [(later, 7), (ring, 20)] {
        let text = format!("{lead}[[collective]]{nvls}\n[[collective]]{next}");
        fs::write(file.path(), text).unwrap();
        for cut in [Some(925), None] {
            accept(capture_path(file.path(), cut).path());
        }
        let csv = collective_progress(file.path());
        check_standalone(&csv, 0);
        // Relabel an unseen contribution throughout the timer's transitions.
        let renamed = csv
            .replace(
                &format!(",inbound_arrival,{},65536,", base + 1),
                ",inbound_arrival,111,65536,",
            )
            .replace(
                &format!(",{base};{};{},", base + 1, base + 3),
                &format!(",{base};{};111,", base + 3),
            );
        assert_ne!(csv, renamed);
        check_standalone(&renamed, 1);
    }
}
