//! P21 L24b: close the four producer-reachable LeanGuard coverage gaps from reviews/l24.md.
//!
//! 1. Derive flow-set endpoints from pairing policy, seed and host attachment grid.
//! 2. Derive SimAI per-pair message order from native collective issue order.
//! 3. Bind an ordinary TCP flow's first send to its declared initial_delay.
//! 4. Derive NoCC RoCE rate and tick interval from the source host's egress link and MTU.
//!
//! Run with `cd lean && lake build` plus all executables in `lean/lakefile.lean` first.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use days::scenario::compile_config_with_witnesses;
use days_executor::{
    SimulationImage, dcqcn_transitions_csv, pfc_transitions_csv, roce_receiver_transitions_csv,
    roce_sender_transitions_csv, run_scalar_with_witnesses, tcp_transitions_csv,
};
use tempfile::TempDir;

const MECH: &str = "lean/.lake/build/bin/days_mechanisms_check";
const ROCE: &str = "lean/.lake/build/bin/days_roce_check";
const COLL: &str = "lean/.lake/build/bin/days_collective_check";

struct Bundle {
    _root: TempDir,
    routing_path: PathBuf,
    windows: Vec<PathBuf>,
    joined: PathBuf,
}

fn write_window(
    dir: &Path,
    lowering: &days::scenario::LoweringWitnesses,
    image: &mut SimulationImage,
    cut: Option<u64>,
) -> u64 {
    fs::create_dir_all(dir).unwrap();
    let (result, witnesses) = run_scalar_with_witnesses(image, cut).unwrap();
    let diagnostics = result.diagnostics.unwrap();
    let records = &diagnostics.mechanism_transitions;

    for (name, csv) in [
        ("routing", lowering.routing.to_csv()),
        ("groups", lowering.groups_csv.clone()),
        ("messages", lowering.stages_csv.clone()),
        ("rail", lowering.rail_csv.clone()),
    ] {
        fs::write(dir.join(format!("{name}.csv")), csv).unwrap();
    }
    for (name, csv) in witnesses.tables() {
        fs::write(dir.join(format!("{name}.csv")), csv).unwrap();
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
        fs::write(dir.join(format!("{name}.csv")), csv).unwrap();
    }

    let run_row = witnesses.run.lines().nth(1).unwrap();
    let dispatches = run_row.split(',').nth(3).unwrap().parse::<u64>().unwrap();

    image.host_states = result.host_states;
    image.switch_states = result.switch_states;
    image.initial_packets = result.resident_packets;
    image.initial_events = result.pending_events;
    dispatches
}

/// Joins two consecutive checkpoint windows into one continuous directory for T and C,
/// matching the audit procedure in `reviews/l24.md`.
fn join_two_windows(prefix: &Path, suffix: &Path, out: &Path) {
    fs::create_dir_all(out).unwrap();

    // Static lowering and topology tables come verbatim from the prefix.
    for stem in [
        "routing", "groups", "messages", "rail", "flows", "links", "channels", "sources",
    ] {
        fs::copy(
            prefix.join(format!("{stem}.csv")),
            out.join(format!("{stem}.csv")),
        )
        .unwrap();
    }

    // run.csv: sum dispatches, keep suffix horizon.
    let pre_run = fs::read_to_string(prefix.join("run.csv")).unwrap();
    let suf_run = fs::read_to_string(suffix.join("run.csv")).unwrap();
    let pre_cols: Vec<_> = pre_run.lines().nth(1).unwrap().split(',').collect();
    let suf_cols: Vec<_> = suf_run.lines().nth(1).unwrap().split(',').collect();
    assert_eq!(pre_cols[0], suf_cols[0]);
    assert_eq!(pre_cols[1], suf_cols[1]);
    let offset = pre_cols[3].parse::<u64>().unwrap();
    let total = offset + suf_cols[3].parse::<u64>().unwrap();
    let run_joined = format!(
        "{}\n{},{},{},{total}\n",
        pre_run.lines().next().unwrap(),
        pre_cols[0],
        pre_cols[1],
        suf_cols[2]
    );
    fs::write(out.join("run.csv"), run_joined).unwrap();

    // Boundary + step-indexed tables: keep prefix initial + steps, verify boundary match,
    // append suffix steps with `at` offset by `offset`, then suffix final.
    for stem in [
        "nodes",
        "queues",
        "monitors",
        "pauses",
        "senders",
        "events",
        "packets",
        "ledger",
        "tcp",
        "tcp_receivers",
        "dcqcn_receivers",
        "roce_receivers",
        "controllers",
        "roce",
        "stages",
        "progress",
    ] {
        let pre = fs::read_to_string(prefix.join(format!("{stem}.csv"))).unwrap();
        let suf = fs::read_to_string(suffix.join(format!("{stem}.csv"))).unwrap();
        let header = pre.lines().next().unwrap();
        assert_eq!(header, suf.lines().next().unwrap(), "{stem} header");

        let pre_final: Vec<_> = pre
            .lines()
            .skip(1)
            .filter_map(|l| l.strip_prefix("final,"))
            .collect();
        let suf_init: Vec<_> = suf
            .lines()
            .skip(1)
            .filter_map(|l| l.strip_prefix("initial,"))
            .collect();
        assert_eq!(pre_final, suf_init, "{stem} checkpoint boundary mismatch");

        let mut merged = String::from(header);
        merged.push('\n');
        for line in pre.lines().skip(1) {
            if !line.starts_with("final,") {
                merged.push_str(line);
                merged.push('\n');
            }
        }
        for line in suf.lines().skip(1) {
            if line.starts_with("initial,") {
                continue;
            }
            if let Some((at, rest)) = line.split_once(',') {
                if let Ok(step) = at.parse::<u64>() {
                    merged.push_str(&(step + offset).to_string());
                    merged.push(',');
                    merged.push_str(rest);
                    merged.push('\n');
                    continue;
                }
            }
            merged.push_str(line);
            merged.push('\n');
        }
        fs::write(out.join(format!("{stem}.csv")), merged).unwrap();
    }

    // Diagnostic CSVs: simple row concatenation.
    for stem in ["tcp_events", "dcqcn", "roce_sender", "roce_receiver", "pfc"] {
        let pre = fs::read_to_string(prefix.join(format!("{stem}.csv"))).unwrap();
        let suf = fs::read_to_string(suffix.join(format!("{stem}.csv"))).unwrap();
        let header = pre.lines().next().unwrap();
        assert_eq!(header, suf.lines().next().unwrap(), "{stem} header");
        let mut merged = pre;
        for line in suf.lines().skip(1) {
            merged.push_str(line);
            merged.push('\n');
        }
        fs::write(out.join(format!("{stem}.csv")), merged).unwrap();
    }
}

fn capture_toml(toml: &str, cuts: &[Option<u64>]) -> (Bundle, Vec<u64>) {
    let root = tempfile::tempdir().unwrap();
    let cfg_path = root.path().join("scenario.toml");
    fs::write(&cfg_path, toml).unwrap();
    let (mut image, lowering) = compile_config_with_witnesses(&cfg_path).unwrap();
    let routing_path = root.path().join("routing.csv");
    fs::write(&routing_path, lowering.routing.to_csv()).unwrap();

    let mut windows = Vec::new();
    let mut dispatches = Vec::new();
    for (idx, &cut) in cuts.iter().enumerate() {
        let win = root.path().join(format!("w{idx}"));
        dispatches.push(write_window(&win, &lowering, &mut image, cut));
        windows.push(win);
    }

    let joined = if windows.len() == 1 {
        windows[0].clone()
    } else {
        assert_eq!(windows.len(), 2, "helper joins one or two windows");
        let joined = root.path().join("joined");
        join_two_windows(&windows[0], &windows[1], &joined);
        joined
    };

    (
        Bundle {
            _root: root,
            routing_path,
            windows,
            joined,
        },
        dispatches,
    )
}

fn run_l(routing: &Path, windows: &[PathBuf]) -> (i32, String, String) {
    let out = Command::new(MECH)
        .arg("replay")
        .arg(routing)
        .args(windows)
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn run_t(dir: &Path) -> (i32, String, String) {
    let out = Command::new(ROCE)
        .arg("witnesses")
        .arg(dir)
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn run_c(dir: &Path) -> (i32, String, String) {
    let out = Command::new(COLL)
        .arg("witnesses")
        .arg(dir)
        .output()
        .unwrap();
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn assert_accept(label: &str, res: (i32, String, String)) {
    assert_eq!(
        res.0, 0,
        "{label} expected ACCEPT (0), got {}\nstdout: {}\nstderr: {}",
        res.0, res.1, res.2
    );
    assert!(
        res.1.contains("ACCEPT"),
        "{label} missing ACCEPT: {}",
        res.1
    );
}

fn assert_reject(label: &str, res: (i32, String, String)) {
    assert_eq!(
        res.0, 1,
        "{label} expected REJECT (1), got {}\nstdout: {}\nstderr: {}",
        res.0, res.1, res.2
    );
}

fn assert_all_accept(label: &str, bundle: &Bundle) {
    assert_accept(
        &format!("{label} L"),
        run_l(&bundle.routing_path, &bundle.windows),
    );
    assert_accept(&format!("{label} T"), run_t(&bundle.joined));
    assert_accept(&format!("{label} C"), run_c(&bundle.joined));
}

fn mutate_file(path: &Path, edit: impl FnOnce(&str) -> String) -> String {
    let orig = fs::read_to_string(path).unwrap();
    let next = edit(&orig);
    assert_ne!(
        orig,
        next,
        "mutation on {} must change content",
        path.display()
    );
    fs::write(path, next).unwrap();
    orig
}

fn flow_endpoints(dir: &Path) -> Vec<(u64, u64)> {
    let csv = fs::read_to_string(dir.join("flows.csv")).unwrap();
    csv.lines()
        .skip(1)
        .map(|line| {
            let cols: Vec<_> = line.split(',').collect();
            (cols[1].parse().unwrap(), cols[2].parse().unwrap())
        })
        .collect()
}

fn flow_routes(dir: &Path) -> BTreeMap<u64, (u64, u64, String)> {
    let csv = fs::read_to_string(dir.join("flows.csv")).unwrap();
    csv.lines()
        .skip(1)
        .map(|line| {
            let cols: Vec<_> = line.split(',').collect();
            (
                cols[0].parse().unwrap(),
                (
                    cols[1].parse().unwrap(),
                    cols[2].parse().unwrap(),
                    cols[5].to_owned(),
                ),
            )
        })
        .collect()
}

// ============================================================================
// Gap 1: Derive flow-set endpoints from pairing policy, seed and membership
// ============================================================================

fn gap1_toml(pairing: &str) -> String {
    let base = include_str!("../configs/benchmarks/evaluation/f_het_k8_tiered_delays.toml");
    let first_set_only = base.split("# Inter-pod phase:").next().unwrap();
    first_set_only
        .replace("k = 8", "k = 4")
        .replace("hosts_per_edge = 4", "hosts_per_edge = 2")
        .replace("flow_count = 128", "flow_count = 1")
        .replace("size = 38_500", "size = 3080")
        .replace(
            "pairing = \"SameSwitchNext\"",
            &format!("pairing = \"{pairing}\""),
        )
}

#[test]
#[ignore = "requires lake build days_mechanisms_check days_roce_check days_collective_check"]
fn gap1_flow_set_endpoints_derive_from_pairing_seed_and_membership() {
    // Verify the three fresh producer configurations match the audit's exact endpoints.
    let (same_fresh, _) = capture_toml(&gap1_toml("SameSwitchNext"), &[None]);
    let (same_ckpt, _) = capture_toml(&gap1_toml("SameSwitchNext"), &[Some(501), None]);
    let (half_fresh, _) = capture_toml(&gap1_toml("SwitchOffsetHalf"), &[None]);
    let (half_ckpt, _) = capture_toml(&gap1_toml("SwitchOffsetHalf"), &[Some(501), None]);
    let (rand_fresh, _) = capture_toml(&gap1_toml("Random"), &[None]);
    let (rand_ckpt, _) = capture_toml(&gap1_toml("Random"), &[Some(501), None]);

    assert_eq!(flow_endpoints(&same_fresh.joined), vec![(0, 8)]);
    assert_eq!(flow_endpoints(&half_fresh.joined), vec![(0, 4)]);
    assert_eq!(flow_endpoints(&rand_fresh.joined), vec![(7, 3)]);

    // All valid producer traces must ACCEPT fresh and checkpointed.
    assert_all_accept("gap1 SameSwitchNext fresh", &same_fresh);
    assert_all_accept("gap1 SameSwitchNext ckpt", &same_ckpt);
    assert_all_accept("gap1 SwitchOffsetHalf fresh", &half_fresh);
    assert_all_accept("gap1 SwitchOffsetHalf ckpt", &half_ckpt);
    assert_all_accept("gap1 Random fresh", &rand_fresh);
    assert_all_accept("gap1 Random ckpt", &rand_ckpt);

    // Audit reproduction: change ONLY `same_switch_next` to `switch_offset_half` in routing.csv.
    let orig = mutate_file(&same_fresh.routing_path, |s| {
        s.replacen("same_switch_next", "switch_offset_half", 1)
    });
    assert_reject(
        "gap1 mutated pairing fresh L",
        run_l(&same_fresh.routing_path, &same_fresh.windows),
    );
    fs::write(&same_fresh.routing_path, orig).unwrap();

    let orig = mutate_file(&same_ckpt.routing_path, |s| {
        s.replacen("same_switch_next", "switch_offset_half", 1)
    });
    assert_reject(
        "gap1 mutated pairing chained L",
        run_l(&same_ckpt.routing_path, &same_ckpt.windows),
    );
    fs::write(&same_ckpt.routing_path, orig).unwrap();

    let orig = mutate_file(&same_fresh.joined.join("routing.csv"), |s| {
        s.replacen("same_switch_next", "switch_offset_half", 1)
    });
    assert_reject("gap1 mutated pairing fresh C", run_c(&same_fresh.joined));
    fs::write(same_fresh.joined.join("routing.csv"), orig).unwrap();

    // Random pairing negative control: mutating pairing from random -> same_switch_next must reject.
    let orig = mutate_file(&rand_fresh.routing_path, |s| {
        s.replacen(";random;", ";same_switch_next;", 1)
    });
    assert_reject(
        "gap1 random->same_switch_next L",
        run_l(&rand_fresh.routing_path, &rand_fresh.windows),
    );
    fs::write(&rand_fresh.routing_path, orig).unwrap();

    // Non-distinct-source random sampling (1 host per switch on explicit graph) + multi-set control.
    let graph_rand = r#"
seed = 21008
edges = [[0, 4], [1, 4], [2, 4], [3, 4]]
hosts = [0, 1, 2, 3]
duration = 0.001

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[[flow_set]]
flow_type = "PacketDistribution"
flow_count = 2
pairing = "Random"
traffic = { initial_delay = 0.0, size = 2000, arr_dist = { type = "Uniform", low = 0.000005, high = 0.000005 }, pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 } }
"#;
    let (graph_fresh, _) = capture_toml(graph_rand, &[None]);
    let (graph_ckpt, _) = capture_toml(graph_rand, &[Some(2000), None]);
    assert_all_accept("gap1 graph Random fresh", &graph_fresh);
    assert_all_accept("gap1 graph Random ckpt", &graph_ckpt);
    let orig = mutate_file(&graph_fresh.routing_path, |s| {
        s.replacen(";random;0;0", ";switch_offset_half;0;0", 1)
            .replacen(";random;0;1", ";switch_offset_half;0;1", 1)
    });
    assert_reject(
        "gap1 graph random->switch_offset_half L",
        run_l(&graph_fresh.routing_path, &graph_fresh.windows),
    );
    fs::write(&graph_fresh.routing_path, orig).unwrap();

    // Multi-set FatTree: SameSwitchNext (does not consume RNG) + two identical Random sets.
    let multi_set = format!(
        "{}\n[[flow_set]]\nflow_type = \"PacketDistribution\"\nflow_count = 2\npairing = \"Random\"\n\
         traffic = {{ initial_delay = 0.0, size = 3080, arr_dist = {{ type = \"Uniform\", low = 0.000002, high = 0.000002 }}, pkt_size_dist = {{ type = \"DiscreteUniform\", low = 1540, high = 1540 }} }}\n\n\
         [[flow_set]]\nflow_type = \"PacketDistribution\"\nflow_count = 2\npairing = \"Random\"\n\
         traffic = {{ initial_delay = 0.0, size = 3080, arr_dist = {{ type = \"Uniform\", low = 0.000002, high = 0.000002 }}, pkt_size_dist = {{ type = \"DiscreteUniform\", low = 1540, high = 1540 }} }}\n",
        gap1_toml("SameSwitchNext")
    );
    let (multi_fresh, _) = capture_toml(&multi_set, &[None]);
    let (multi_ckpt, _) = capture_toml(&multi_set, &[Some(501), None]);
    assert_all_accept("gap1 multi-set fresh", &multi_fresh);
    assert_all_accept("gap1 multi-set ckpt", &multi_ckpt);
    let orig = mutate_file(&multi_fresh.routing_path, |s| {
        s.replacen(";random;0;0", ";random;1;0", 1)
    });
    assert_reject(
        "gap1 multi-set bad duplicate_ordinal L",
        run_l(&multi_fresh.routing_path, &multi_fresh.windows),
    );
    fs::write(&multi_fresh.routing_path, orig).unwrap();
}

// ============================================================================
// Gap 2: Derive SimAI per-pair message order from native collective issue order
// ============================================================================

fn gap2_toml(a2a_issue: u64, ring_issue: u64, with_computes: bool) -> String {
    let base = r#"seed = 7
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 2
nics_per_asw = 2
psws = 2
gpu_type = "H100"
nic_rate_bps = 100000000000
uplink_rate_bps = 400000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 500
nvlink_delay_ns = 25

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 3729
discipline = "FIFO"
drop = "TailDrop"
"#;
    let traffic = r#"initial_delay = 0.0
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }

[collective.traffic.dcqcn]
max_rate_gbps = 100.0
pacing_interval_ns = 720

[collective.traffic.roce]
retransmit_timeout_ns = 0
ack_size_bytes = 60
"#;
    if with_computes {
        format!(
            r#"{base}
[[compute]]
name = "c0"
hosts = [0, 4]
duration_ns = 1000

[[collective]]
name = "a2a"
after = "c0"
collective_type = "AllToAll"
flow_type = "RoCE"
priority = 3
flow_count = 2
sources = [0, 4]
issue_ordinal = {a2a_issue}

[collective.traffic]
size = 18000
{traffic}
[[compute]]
name = "c1"
hosts = [0, 4]
duration_ns = 100
after = "a2a"

[[collective]]
name = "ring"
after = "c1"
collective_type = "RingAllReduce"
flow_type = "RoCE"
priority = 3
flow_count = 2
sources = [0, 4]
sinks = [4, 0]
issue_ordinal = {ring_issue}

[collective.traffic]
size = 36000
{traffic}"#
        )
    } else {
        format!(
            r#"{base}
[[collective]]
name = "a2a"
collective_type = "AllToAll"
flow_type = "RoCE"
priority = 3
flow_count = 2
sources = [0, 4]
issue_ordinal = {a2a_issue}

[collective.traffic]
size = 18000
{traffic}
[[collective]]
name = "ring"
collective_type = "RingAllReduce"
flow_type = "RoCE"
priority = 3
flow_count = 2
sources = [0, 4]
sinks = [4, 0]
issue_ordinal = {ring_issue}

[collective.traffic]
size = 36000
{traffic}"#
        )
    }
}

#[test]
#[ignore = "requires lake build days_mechanisms_check days_roce_check days_collective_check"]
fn gap2_simai_per_pair_order_derives_from_collective_issue_order() {
    let (b1_fresh, _) = capture_toml(&gap2_toml(1, 3, true), &[None]);
    let (b1_ckpt, _) = capture_toml(&gap2_toml(1, 3, true), &[Some(3_000), None]);
    let (b2_fresh, _) = capture_toml(&gap2_toml(4, 3, true), &[None]);
    let (b2_ckpt, _) = capture_toml(&gap2_toml(4, 3, true), &[Some(3_000), None]);

    // Verify producer shifts a2a's 0->4 message from flow 0 (0;11;30;16) to flow 4 (0;10;26;16).
    let r1 = flow_routes(&b1_fresh.joined);
    let r2 = flow_routes(&b2_fresh.joined);
    assert_eq!(r1[&0], (0, 4, "0;11;30;16".to_owned()));
    assert_eq!(r2[&4], (0, 4, "0;10;26;16".to_owned()));

    assert_all_accept("gap2 issue=(1,3) fresh", &b1_fresh);
    assert_all_accept("gap2 issue=(1,3) ckpt", &b1_ckpt);
    assert_all_accept("gap2 issue=(4,3) fresh", &b2_fresh);
    assert_all_accept("gap2 issue=(4,3) ckpt", &b2_ckpt);

    // Audit reproduction: change ONLY `groups.issue` 1->4 in bundle 1.
    let orig = mutate_file(&b1_fresh.joined.join("groups.csv"), |s| {
        s.replacen(
            ",all_to_all,uniform_floor,roce,1,",
            ",all_to_all,uniform_floor,roce,4,",
            1,
        )
    });
    assert_reject(
        "gap2 mutated groups.issue 1->4 fresh C",
        run_c(&b1_fresh.joined),
    );
    fs::write(b1_fresh.joined.join("groups.csv"), orig).unwrap();

    // Also tie issue 1->3: with equal issue=3, RingAllReduce sorts before AllToAll.
    let orig = mutate_file(&b1_fresh.joined.join("groups.csv"), |s| {
        s.replacen(
            ",all_to_all,uniform_floor,roce,1,",
            ",all_to_all,uniform_floor,roce,3,",
            1,
        )
    });
    assert_reject(
        "gap2 mutated groups.issue 1->3 fresh C",
        run_c(&b1_fresh.joined),
    );
    fs::write(b1_fresh.joined.join("groups.csv"), orig).unwrap();

    // Ungated variant rejoined across a cut (audit note).
    let (ungated_ckpt, _) = capture_toml(&gap2_toml(1, 3, false), &[Some(2_000), None]);
    assert_all_accept("gap2 ungated ckpt", &ungated_ckpt);
    let orig = mutate_file(&ungated_ckpt.joined.join("groups.csv"), |s| {
        s.replacen(
            ",all_to_all,uniform_floor,roce,1,",
            ",all_to_all,uniform_floor,roce,4,",
            1,
        )
    });
    assert_reject(
        "gap2 ungated mutated groups.issue 1->4 rejoined C",
        run_c(&ungated_ckpt.joined),
    );
    fs::write(ungated_ckpt.joined.join("groups.csv"), orig).unwrap();
}

// ============================================================================
// Gap 3: Bind an ordinary TCP flow's first send to its declared initial_delay
// ============================================================================

fn gap3_toml(initial_delay: &str) -> String {
    let base = include_str!("../configs/leanguard/tcp_reno.toml");
    // Keep only the header and the first [[flow]].
    let mut parts = base.split("[[flow]]");
    let header = parts.next().unwrap();
    let first_flow = parts.next().unwrap();
    format!("{header}[[flow]]{first_flow}").replace(
        "initial_delay = 0.0",
        &format!("initial_delay = {initial_delay}"),
    )
}

#[test]
#[ignore = "requires lake build days_mechanisms_check days_roce_check days_collective_check"]
fn gap3_ordinary_tcp_first_send_binds_to_declared_delay() {
    let (r0_fresh, d0_fresh) = capture_toml(&gap3_toml("0.0"), &[Some(9_001)]);
    let (r0_ckpt, d0_ckpt) = capture_toml(&gap3_toml("0.0"), &[Some(5_001), Some(9_001)]);
    let (r10_fresh, d10_fresh) = capture_toml(&gap3_toml("0.00001"), &[Some(9_001)]);
    let (r10_ckpt, d10_ckpt) = capture_toml(&gap3_toml("0.00001"), &[Some(5_001), Some(9_001)]);

    assert_eq!(d0_fresh, vec![6]);
    assert_eq!(d0_ckpt.iter().sum::<u64>(), 6);
    assert_eq!(d10_fresh, vec![0]);
    assert_eq!(d10_ckpt.iter().sum::<u64>(), 0);

    // Valid runs must ACCEPT fresh and checkpointed (including full completion).
    assert_all_accept("gap3 delay=0 fresh", &r0_fresh);
    assert_all_accept("gap3 delay=0 ckpt", &r0_ckpt);
    assert_all_accept("gap3 delay=10us fresh", &r10_fresh);
    assert_all_accept("gap3 delay=10us ckpt", &r10_ckpt);
    let (r10_full, _) = capture_toml(&gap3_toml("0.00001"), &[Some(50_000), None]);
    assert_all_accept("gap3 delay=10us full ckpt", &r10_full);

    // Audit reproduction: supply run 1's untouched routing.csv (initial_delay=0) with run 2's
    // runtime tables (initial_delay=10_000, dispatches=0).
    let r0_routing = fs::read_to_string(&r0_fresh.routing_path).unwrap();

    assert_reject(
        "gap3 mismatched routing.csv fresh L",
        run_l(&r0_fresh.routing_path, &r10_fresh.windows),
    );
    assert_reject(
        "gap3 mismatched routing.csv chained L",
        run_l(&r0_fresh.routing_path, &r10_ckpt.windows),
    );

    let orig = mutate_file(&r10_fresh.joined.join("routing.csv"), |_| {
        r0_routing.clone()
    });
    assert_reject(
        "gap3 mismatched routing.csv fresh C",
        run_c(&r10_fresh.joined),
    );
    fs::write(r10_fresh.joined.join("routing.csv"), orig).unwrap();

    let orig = mutate_file(&r10_ckpt.joined.join("routing.csv"), |_| r0_routing);
    assert_reject(
        "gap3 mismatched routing.csv joined C",
        run_c(&r10_ckpt.joined),
    );
    fs::write(r10_ckpt.joined.join("routing.csv"), orig).unwrap();

    // Direct T check: mutating first_ns in sources.csv (10000 -> 0) must reject in T (and L/C).
    let orig = mutate_file(&r10_fresh.joined.join("sources.csv"), |s| {
        s.replacen(",tcp,10000,,", ",tcp,0,,", 1)
    });
    assert_reject(
        "gap3 mutated sources.first_ns fresh T",
        run_t(&r10_fresh.joined),
    );
    assert_reject(
        "gap3 mutated sources.first_ns fresh C",
        run_c(&r10_fresh.joined),
    );
    fs::write(r10_fresh.joined.join("sources.csv"), orig).unwrap();
}

// ============================================================================
// Gap 4: Derive NoCC RoCE rate and tick interval from host link and MTU
// ============================================================================

fn gap4_toml(port_rate: u64) -> String {
    let base = include_str!("../configs/p17/nocc_marked.toml");
    let mut parts = base.split("[[flow]]");
    let header = parts.next().unwrap();
    let first_flow = parts.next().unwrap();
    format!("{header}[[flow]]{first_flow}")
        .replace(
            "port_rate = 1000000000",
            &format!("port_rate = {port_rate}"),
        )
        .replace("size = 200000", "size = 22000")
}

#[test]
#[ignore = "requires lake build days_mechanisms_check days_roce_check days_collective_check"]
fn gap4_nocc_roce_rate_and_interval_derive_from_host_link_and_mtu() {
    let (r1_fresh, _) = capture_toml(&gap4_toml(1_000_000_000), &[None]);
    let (r1_ckpt, _) = capture_toml(&gap4_toml(1_000_000_000), &[Some(100_000), None]);
    let (r2_fresh, _) = capture_toml(&gap4_toml(1_000_100_000), &[None]);
    let (r2_ckpt, _) = capture_toml(&gap4_toml(1_000_100_000), &[Some(100_000), None]);
    let (r3_fresh, _) = capture_toml(&gap4_toml(1_500_000_000), &[None]);
    let (r3_ckpt, _) = capture_toml(&gap4_toml(1_500_000_000), &[Some(100_000), None]);

    // Verify audit numbers: 1.0 Gbps -> 8000 ns & credit 0; 1.0001 Gbps -> 8000 ns & credit 17.6e9;
    // 1.5 Gbps -> 5334 ns grid.
    let s1 = fs::read_to_string(r1_fresh.joined.join("sources.csv")).unwrap();
    let s2 = fs::read_to_string(r2_fresh.joined.join("sources.csv")).unwrap();
    let s3 = fs::read_to_string(r3_fresh.joined.join("sources.csv")).unwrap();
    assert!(s1.contains(",roce,0,8000,1000,bytes,22000,1000000000,1,,none"));
    assert!(s2.contains(",roce,0,8000,1000,bytes,22000,1000100000,1,,none"));
    assert!(s3.contains(",roce,0,5334,1000,bytes,22000,1500000000,1,,none"));
    let final_credit = |dir: &Path| -> (u128, u64) {
        let csv = fs::read_to_string(dir.join("senders.csv")).unwrap();
        let row = csv.lines().find(|l| l.starts_with("final,")).unwrap();
        let cols: Vec<_> = row.split(',').collect();
        (cols[11].parse().unwrap(), cols[12].parse().unwrap())
    };
    assert_eq!(final_credit(&r1_fresh.joined), (0, 1_000_000_000));
    assert_eq!(
        final_credit(&r2_fresh.joined),
        (17_600_000_000, 1_000_100_000)
    );

    // All valid producer runs must ACCEPT fresh and checkpointed.
    assert_all_accept("gap4 1.0G fresh", &r1_fresh);
    assert_all_accept("gap4 1.0G ckpt", &r1_ckpt);
    assert_all_accept("gap4 1.0001G fresh", &r2_fresh);
    assert_all_accept("gap4 1.0001G ckpt", &r2_ckpt);
    assert_all_accept("gap4 1.5G fresh", &r3_fresh);
    assert_all_accept("gap4 1.5G ckpt", &r3_ckpt);

    // Audit reproduction: change ONLY link 2's rate_bps to 1_000_100_000 in Run 1.
    let orig = mutate_file(&r1_fresh.joined.join("links.csv"), |s| {
        s.replacen("2,2,9,1000000000,", "2,2,9,1000100000,", 1)
    });
    assert_reject(
        "gap4 mutated link 2 rate fresh L",
        run_l(&r1_fresh.routing_path, &r1_fresh.windows),
    );
    assert_reject("gap4 mutated link 2 rate fresh T", run_t(&r1_fresh.joined));
    assert_reject("gap4 mutated link 2 rate fresh C", run_c(&r1_fresh.joined));
    fs::write(r1_fresh.joined.join("links.csv"), orig).unwrap();

    // Same across a checkpoint (both chained L and joined T/C).
    let orig_w0 = mutate_file(&r1_ckpt.windows[0].join("links.csv"), |s| {
        s.replacen("2,2,9,1000000000,", "2,2,9,1000100000,", 1)
    });
    let orig_w1 = mutate_file(&r1_ckpt.windows[1].join("links.csv"), |s| {
        s.replacen("2,2,9,1000000000,", "2,2,9,1000100000,", 1)
    });
    assert_reject(
        "gap4 mutated link 2 rate chained L",
        run_l(&r1_ckpt.routing_path, &r1_ckpt.windows),
    );
    fs::write(r1_ckpt.windows[0].join("links.csv"), orig_w0).unwrap();
    fs::write(r1_ckpt.windows[1].join("links.csv"), orig_w1).unwrap();

    let orig_j = mutate_file(&r1_ckpt.joined.join("links.csv"), |s| {
        s.replacen("2,2,9,1000000000,", "2,2,9,1000100000,", 1)
    });
    assert_reject("gap4 mutated link 2 rate joined T", run_t(&r1_ckpt.joined));
    assert_reject("gap4 mutated link 2 rate joined C", run_c(&r1_ckpt.joined));
    fs::write(r1_ckpt.joined.join("links.csv"), orig_j).unwrap();

    // Complete second links.csv on Run 1 must also reject.
    let links2 = fs::read_to_string(r2_fresh.joined.join("links.csv")).unwrap();
    let orig = mutate_file(&r1_fresh.joined.join("links.csv"), |_| links2);
    assert_reject(
        "gap4 complete links2 on Run 1 fresh L",
        run_l(&r1_fresh.routing_path, &r1_fresh.windows),
    );
    assert_reject(
        "gap4 complete links2 on Run 1 fresh T",
        run_t(&r1_fresh.joined),
    );
    assert_reject(
        "gap4 complete links2 on Run 1 fresh C",
        run_c(&r1_fresh.joined),
    );
    fs::write(r1_fresh.joined.join("links.csv"), orig).unwrap();

    // Standalone RoCE sender check: valid 5334 ns accepts, wrong 8000 ns at 1.5 Gbit/s rejects.
    let ok_out = Command::new(ROCE)
        .arg("sender")
        .arg(r3_fresh.joined.join("roce_sender.csv"))
        .arg(r3_fresh.joined.join("dcqcn.csv"))
        .arg("--pfc")
        .arg(r3_fresh.joined.join("pfc.csv"))
        .output()
        .unwrap();
    assert_eq!(
        ok_out.status.code(),
        Some(0),
        "standalone NoCC valid interval expected ACCEPT: {}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    let sender_csv = fs::read_to_string(r3_fresh.joined.join("roce_sender.csv")).unwrap();
    let bad_dir = tempfile::tempdir().unwrap();
    let bad_sender = bad_dir.path().join("roce_sender.csv");
    let mutated = sender_csv.replace(",1000,22000,5334,", ",1000,22000,8000,");
    assert_ne!(sender_csv, mutated);
    fs::write(&bad_sender, mutated).unwrap();
    let out = Command::new(ROCE)
        .arg("sender")
        .arg(&bad_sender)
        .arg(r3_fresh.joined.join("dcqcn.csv"))
        .arg("--pfc")
        .arg(r3_fresh.joined.join("pfc.csv"))
        .output()
        .unwrap();
    assert_eq!(
        out.status.code(),
        Some(1),
        "standalone NoCC wrong interval expected REJECT: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}
