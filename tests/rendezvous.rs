//! A grant is an ordinary reverse flow. The data and optional copy are gated
//! by the same local and inbound predecessors on every backend.
use days::scenario::compile_config;
use days_executor::{
    Backend, CollectiveStage, CollectiveStageIdentity, CpuConfig, FlowId, GeneratorStatus,
    ObservationMode, RunResult, SimulationImage, StageRole, run_cpu_with_observations,
    run_scalar_with_observations, state_digest, validate,
};
use std::num::NonZeroUsize;

const STAR: &str = r#"seed = 7
duration = 0.05
edges = [[0, 4], [1, 4], [2, 4], [3, 4]]
hosts = [0, 1, 2, 3]
[switch]
port_rate = 8000000000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"
[link]
propagation_ns = 500
"#;

fn declaration(algorithm: &str, hosts: &[u64], bytes: u64, options: &str, table: &str) -> String {
    let n = hosts.len();
    let mut shape = String::new();
    if matches!(algorithm, "RingAllReduce" | "ReduceScatter" | "AllGather") {
        let mut sinks = hosts.to_vec();
        sinks.rotate_left(1);
        shape = format!("sinks = {sinks:?}");
    }
    format!(
        r#"
[[collective]]
collective_type = "{algorithm}"
flow_type = "TCP"
priority = 3
flow_count = {n}
sources = {hosts:?}
{shape}
{options}
[collective.rendezvous]
{table}
[collective.traffic]
initial_delay = 0.0
size = {bytes}
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#
    )
}

fn pair(bytes: u64, table: &str) -> String {
    STAR.to_owned() + &declaration("SendRecv", &[0, 1], bytes, "", table)
}

fn lower(text: &str) -> Result<SimulationImage, String> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path()).map_err(|e| e.to_string())
}

fn stage(image: &SimulationImage, id: u64) -> CollectiveStage {
    image
        .host_states
        .iter()
        .flat_map(|h| h.generators_with_stages())
        .find(|(g, _)| g.flow == FlowId(id))
        .unwrap()
        .1
        .unwrap()
}

fn bytes(image: &SimulationImage, id: u64) -> u64 {
    let StageRole::Collective(c) = stage(image, id).role else {
        panic!("timer")
    };
    c.chunk_bytes
}

fn compare(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    compare_mode(image, cut, ObservationMode::Summary)
}

fn compare_mode(image: &SimulationImage, cut: Option<u64>, mode: ObservationMode) -> RunResult {
    let expected = run_scalar_with_observations(image, cut, mode).unwrap();
    let check = |name: &str, reference: &RunResult, actual: RunResult| {
        assert_eq!(actual.summary, reference.summary, "{name}");
        assert_eq!(
            state_digest(&actual, NonZeroUsize::MIN),
            state_digest(reference, NonZeroUsize::MIN),
            "{name}"
        );
        assert!(
            &actual == reference,
            "{name} complete state differs from Scalar"
        );
    };
    for workers in [1, 4] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        check(
            "cpu",
            &expected,
            run_cpu_with_observations(image, cut, config, mode)
                .unwrap()
                .result,
        );
    }
    // Full observation on a device returns all measurements and state
    // but omits the Scalar/CPU-only transition diagnostics.
    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    let device = RunResult {
        diagnostics: None,
        ..expected.clone()
    };
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    check(
        "metal",
        &device,
        days_executor::run_metal_with_observations(image, cut, Default::default(), mode)
            .unwrap()
            .result,
    );
    #[cfg(feature = "cuda")]
    check(
        "cuda",
        &device,
        days_executor::run_cuda_with_observations(image, cut, Default::default(), mode)
            .unwrap()
            .result,
    );
    expected
}

fn complete(text: &str) -> SimulationImage {
    let image = lower(text).unwrap();
    let result = compare(&image, None);
    assert!(
        result
            .host_states
            .iter()
            .flat_map(|h| &h.generators)
            .all(|g| g.next_emission.status == GeneratorStatus::Finished)
    );
    image
}

#[test]
fn chunks_and_priorities() {
    for (size, chunks) in [
        (2_500_000, vec![1_048_576, 1_048_576, 402_848]),
        (3000, vec![1000, 1000, 1000]),
        (3001, vec![1000, 1000, 1000, 1]),
        (1, vec![1]),
    ] {
        let table = if size == 2_500_000 {
            ""
        } else {
            "chunk_bytes = 1000\ncts_priority = 6"
        };
        let text = if size == 1 {
            STAR.to_owned() + &declaration("Broadcast", &[0, 1], size, "root_rank = 0", table)
        } else {
            pair(size, table)
        };
        let image = complete(&text);
        let n = chunks.len();
        assert_eq!(image.flows.len(), 2 * n);
        for (i, chunk) in chunks.iter().enumerate() {
            let cts = &image.flows[i];
            let data = &image.flows[n + i];
            assert_eq!((cts.source, cts.target), (data.target, data.source));
            assert_eq!(cts.priority, if table.is_empty() { 3 } else { 6 });
            assert_eq!(data.priority, 3);
            assert_eq!(bytes(&image, i as u64), 64);
            assert_eq!(bytes(&image, (n + i) as u64), *chunk);
        }
    }
}

#[test]
fn ring_order_and_exit_windows() {
    let text = STAR.to_owned()
        + &declaration(
            "RingAllReduce",
            &[0, 1, 2],
            9000,
            "name = \"ring\"",
            "chunk_bytes = 1000",
        );
    let image = complete(&text);
    assert_eq!(image.flows.len(), 72);
    let deps = |id| stage(&image, id).dependencies;
    let ids = |p: days_executor::StagePredecessors| {
        p.iter(&image.stage_joins)
            .map(|id| id.0)
            .collect::<Vec<_>>()
    };
    assert_eq!(ids(deps(15).inbound), [36, 39]);
    assert_eq!(ids(deps(51).local), [36, 39, 42]);
    assert_eq!(ids(deps(51).inbound), [6, 9, 12, 15, 38, 41, 44]);
    let exit = complete(
        &(text
            + "\n[[compute]]\nname = \"done\"\nhosts = [0]\nduration_ns = 50\nafter = \"ring\"\n"),
    );
    let d = stage(&exit, 72).dependencies;
    assert_eq!(
        (
            d.local.count(),
            d.inbound.count(),
            d.inbound_predecessor_bytes
        ),
        (4, 4, 4000)
    );
}

#[test]
fn refused_by_name() {
    for (table, name) in [
        ("slots = 0", "slots"),
        ("slots = 33", "slots"),
        ("chunk_bytes = 0", "chunk_bytes"),
        ("cts_bytes = 0", "cts_bytes"),
        ("cts_priority = 8", "cts_priority"),
        ("surprise = 1", "surprise"),
    ] {
        let error = lower(&pair(3000, table)).unwrap_err();
        assert!(error.contains(name), "{error}");
    }
    let count = lower(&pair(1 << 32, "chunk_bytes = 1")).unwrap_err();
    assert!(count.contains("u32::MAX"), "{count}");
    let late = pair(4000, "")
        .replace("[[collective]]", "[[collective]]\nafter = \"late\"")
        .replace("initial_delay = 0.0", "initial_delay = 0.001")
        + "\n[[compute]]\nname = \"late\"\nhosts = [1]\nduration_ns = 50\n";
    let error = lower(&late).unwrap_err();
    assert!(
        error.contains("initial_delay") && error.contains("after"),
        "{error}"
    );
}

#[test]
fn plain_identity_and_size_stay_fixed() {
    let text = pair(1000, "").replace("[collective.rendezvous]", "");
    let image = lower(&text).unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let StageRole::Collective(c) = stage(&image, 0).role else {
        panic!("message")
    };
    assert_eq!(
        format!("{c:?}"),
        "CollectiveStageIdentity { collective_id: 0, algorithm: SendRecv, channel: 0, group_size: 2, declared_total_bytes: 1000, rank: 0, phase: SendRecv, step: 1, chunk_policy: EqualRemainderLast, channel_policy: Pair, chunk_offset_bytes: 0, chunk_bytes: 1000 }"
    );
    assert_eq!(std::mem::size_of::<CollectiveStageIdentity>(), 64);
    assert_eq!(std::mem::size_of::<CollectiveStage>(), 136);
}

#[test]
fn late_entry_and_slot_reuse() {
    for (host, ns, wait) in [(1, 500, 0), (0, 300, 4)] {
        let text = pair(4000, "chunk_bytes = 1000\nslots = 2\nconsume_ns = 50").replace(
            "[[collective]]",
            "[[collective]]\nafter = \"begin\"\nname = \"exchange\"",
        ) + &format!(
            "\n[[compute]]\nname = \"begin\"\nhosts = [{host}]\nduration_ns = {ns}\n"
        ) + "\n[[compute]]\nname = \"done\"\nhosts = [1]\nduration_ns = 10\nafter = \"exchange\"\n";
        let image = complete(&text);
        let d = |id| stage(&image, id).dependencies;
        assert_eq!(d(wait).local.one(), Some(FlowId(12)));
        assert_eq!(d(2).local.one(), Some(FlowId(8)));
        assert_eq!(d(9).inbound.one(), Some(FlowId(5)));
        assert_eq!(d(9).local.one(), Some(FlowId(8)));
        assert_eq!(d(13).local.one(), Some(FlowId(11)));
        assert_eq!(d(13).inbound_predecessor_bytes, 0);
        let StageRole::Compute(timer) = stage(&image, 8).role else {
            panic!("consumption")
        };
        assert_eq!((timer.compute_id, timer.duration_ns), (1 << 61, 50));
    }
}

fn transport(text: &str, transport: &str) -> String {
    if transport == "TCP" {
        return text.to_owned();
    }
    let mut roce =
        "[collective.traffic.roce]\ncongestion_control = \"none\"\nretransmit_timeout_ns = 100000"
            .to_owned();
    if transport == "selective" {
        roce.push_str("\nrecovery = \"selective\"\nreorder_packets = 32\nretry_limit = 16");
    }
    text.replace("flow_type = \"TCP\"", "flow_type = \"RoCE\"")
        .replace(
            "[collective.traffic.tcp]\ncc_algorithm = \"TCPReno\"",
            &roce,
        )
}

#[test]
fn algorithm_and_receiver_matrix() {
    for slots in [1, 4, 32] {
        for consume in [0, 50] {
            let table = format!("slots = {slots}\nchunk_bytes = 1000\nconsume_ns = {consume}");
            let mut plain = STAR.to_owned();
            for (kind, params) in [
                ("SendRecv", ""),
                ("RingAllReduce", ""),
                ("AllGather", ""),
                ("ReduceScatter", ""),
                ("AllToAll", ""),
                ("Broadcast", "root_rank = 1"),
                ("TreeAllReduce", "tree_channels = 2"),
                ("RecursiveAllReduce", ""),
                ("RecursiveAllGather", ""),
                ("RecursiveReduceScatter", ""),
            ] {
                let hosts = if kind == "SendRecv" {
                    &[0, 1][..]
                } else {
                    &[0, 1, 2, 3][..]
                };
                plain += &declaration(kind, hosts, 8000, params, &table);
            }
            let hierarchy = format!(
                "{}\n[collective.rendezvous]\n{table}",
                include_str!("fixtures/hierarchy_rail.toml")
            );
            for wire in ["TCP", "Go-back-N", "selective"] {
                eprintln!("{wire} slots {slots}, consumption {consume}");
                complete(&transport(&plain, wire));
                complete(&transport(&hierarchy, wire));
            }
        }
    }
}

#[test]
fn mixed_locality_and_selective() {
    for text in [
        include_str!("fixtures/hierarchy_rail.toml"),
        include_str!("fixtures/tree_rail.toml"),
        include_str!("fixtures/recursive_rail.toml"),
        include_str!("fixtures/tree-selective-8.toml"),
        include_str!("fixtures/seeded_witness.toml"),
    ] {
        for consume in [0, 50] {
            let table = format!(
                "[collective.rendezvous]\nchunk_bytes = 1000\nconsume_ns = {consume}\n[collective.traffic]"
            );
            eprintln!(
                "{}",
                text.lines()
                    .find(|s| s.contains("collective_type"))
                    .unwrap()
            );
            complete(&text.replace("[collective.traffic]", &table));
        }
    }
}

mod leanguard_transport;

#[test]
#[ignore = "requires days_roce_check"]
fn replay_transport() {
    for text in [
        pair(5000, "chunk_bytes = 1000\nconsume_ns = 50"),
        include_str!("fixtures/tree-selective-8.toml")
            .split("recovery =")
            .next()
            .unwrap()
            .to_owned()
            + "\n[collective.rendezvous]\nchunk_bytes = 1000\n",
    ] {
        let image = lower(&text).unwrap();
        let dir = leanguard_transport::capture(&image, None);
        leanguard_transport::accept(dir.path());
        let file = dir.path().join("stages.csv");
        let csv = std::fs::read_to_string(&file).unwrap();
        let mut rows = csv.lines().collect::<Vec<_>>();
        rows.remove(1);
        std::fs::write(file, rows.join("\n") + "\n").unwrap();
        leanguard_transport::reject(dir.path());
    }
}

#[cfg(feature = "test")]
#[test]
fn initial_width_uses_slots_at_both_ends() {
    for slots in [1, 4, 32] {
        for consume in [0, 50] {
            let text = pair(
                40000,
                &format!("chunk_bytes = 1000\nslots = {slots}\nconsume_ns = {consume}"),
            );
            let image = lower(&text).unwrap();
            assert_eq!(
                days_executor::stage_widths_for_testing(&image),
                [slots, slots + usize::from(consume > 0)]
            );
        }
    }
}

#[test]
fn gated_recursive_second_phase() {
    let source = STAR.to_owned()
        + &declaration(
            "RecursiveAllReduce",
            &[1, 0],
            8220,
            "after = \"begin\"",
            "chunk_bytes = 1000\nslots = 2\nconsume_ns = 700",
        )
        + "\n[[compute]]\nname = \"begin\"\nhosts = [1,0]\nduration_ns = 500\n";
    complete(&source);
}

fn resume_at(image: &SimulationImage, cut: u64, end: &RunResult) -> SimulationImage {
    let result = compare(image, Some(cut));
    assert!(!result.pending_events.is_empty());
    let saved = SimulationImage {
        initial_events: result.pending_events,
        initial_packets: result.resident_packets,
        host_states: result.host_states,
        switch_states: result.switch_states,
        ..image.clone()
    };
    let resumed = compare(&saved, None);
    assert_eq!(resumed.host_states, end.host_states);
    assert_eq!(resumed.switch_states, end.switch_states);
    assert_eq!(resumed.resident_packets, end.resident_packets);
    assert_eq!(resumed.pending_events, end.pending_events);
    saved
}

#[test]
fn resume_with_consumption_and_join_in_progress() {
    let text = pair(15000, "chunk_bytes = 1000\nslots = 4\nconsume_ns = 3000");
    let image = lower(&text).unwrap();
    let end = compare(&image, None);
    for cut in [2_500, 11_000, 30_000] {
        resume_at(&image, cut, &end);
    }
}

#[test]
fn explicit_set_duplicates_and_early_refusals() {
    let ring = declaration("RingAllReduce", &[0, 1, 2], 9000, "", "chunk_bytes = 1000");
    let set = ring
        .replace("[[collective]]", "[[collective_set]]\ncollective_count = 2")
        .replace("[collective.", "[collective_set.")
        .replace("sources = [0, 1, 2]", "sources = [[0, 1, 2], [0, 1, 2]]")
        .replace("sinks = [1, 2, 0]", "sinks = [[1, 2, 0], [1, 2, 0]]");
    let explicit = complete(&(STAR.to_owned() + &ring + &ring));
    let members = complete(&(STAR.to_owned() + &set));
    assert_eq!(members, explicit);
    let empty = set
        .replace("collective_count = 2", "collective_count = 0")
        .replace("[[0, 1, 2], [0, 1, 2]]", "[]")
        .replace("[[1, 2, 0], [1, 2, 0]]", "[]")
        .replace("chunk_bytes = 1000", "slots = 0");
    assert!(
        lower(&(STAR.to_owned() + &empty))
            .unwrap_err()
            .contains("slots")
    );
    let nvls = include_str!("fixtures/nvls_witness.toml").replace(
        "[collective.traffic]",
        "[collective.rendezvous]\n[collective.traffic]",
    );
    let error = lower(&nvls).unwrap_err();
    assert!(
        error.contains("NvlsAllReduce") && error.contains("rendezvous"),
        "{error}"
    );
    let rail = include_str!("fixtures/tree_rail.toml")
        .split("[[collective]]")
        .next()
        .unwrap();
    for (kind, ranks) in [
        ("RingAllReduce", &[0, 1][..]),
        ("AllGather", &[0][..]),
        ("SendRecv", &[0, 1][..]),
    ] {
        let input = rail.to_owned() + &declaration(kind, ranks, 2000, "", "");
        let error = lower(&input).unwrap_err();
        assert!(error.contains("rendezvous"), "{error}");
    }
}

fn activation(result: &RunResult, flow: FlowId) -> u64 {
    result
        .diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions
        .iter()
        .find_map(|record| {
            let days_executor::MechanismTransitionRecord::Collective(row) = record else {
                return None;
            };
            (row.flow == flow && row.activated).then_some(row.key.time_ns)
        })
        .unwrap_or_else(|| panic!("no activation of {flow:?}"))
}

fn gated_start(image: SimulationImage, delay: u64, label: &str) -> (FlowId, u64) {
    let rows = || {
        image
            .host_states
            .iter()
            .flat_map(|h| h.generators_with_stages())
    };
    let (gate, _) = rows()
        .find(|(_, s)| matches!(s.unwrap().role, StageRole::Compute(c) if c.duration_ns == delay))
        .unwrap();
    let (waiting, _) = rows()
        .find(|(_, s)| {
            s.unwrap()
                .dependencies
                .local
                .iter(&image.stage_joins)
                .any(|p| p == gate.flow)
        })
        .unwrap_or_else(|| panic!("{label} has no wait"));
    assert_eq!(
        image.flows[gate.flow.0 as usize].source, image.flows[waiting.flow.0 as usize].source,
        "{label}"
    );
    let result = compare_mode(&image, None, ObservationMode::Full);
    (waiting.flow, activation(&result, waiting.flow))
}

#[test]
fn every_entry_host_waits_for_its_own_group() {
    let rail = include_str!("fixtures/tree_rail.toml")
        .split("[[collective]]")
        .next()
        .unwrap();
    for fabric in [STAR, rail] {
        let on_rail = fabric == rail;
        for (kind, params) in [
            ("SendRecv", ""),
            ("RingAllReduce", ""),
            ("AllGather", ""),
            ("ReduceScatter", ""),
            ("AllToAll", ""),
            ("TreeAllReduce", "tree_channels = 2"),
            ("RecursiveAllReduce", ""),
            ("RecursiveAllGather", ""),
            ("RecursiveReduceScatter", ""),
            ("HierarchicalAllReduce", "dimensions = [2, 2]"),
            (
                "NvlsAllReduce",
                "nvls_heads = [0]\nnvls_chunk_bytes = 4096\nreduce_ns = 37",
            ),
            ("Broadcast", "root_rank = 0"),
            (
                "Broadcast",
                "root_rank = 2\nchannels = [[2, 3, 0, 1], [2, 3, 1, 0]]",
            ),
        ] {
            let hosts = match kind {
                "SendRecv" => &[0, 2][..],
                "NvlsAllReduce" => &[0, 1],
                _ => &[0, 1, 2, 3],
            };
            for cts in [false, true] {
                let mut input = fabric.to_owned() + &declaration(kind, hosts, 8000, params, "");
                if !cts {
                    input = input.replace("[collective.rendezvous]", "");
                }
                if (!on_rail && matches!(kind, "HierarchicalAllReduce" | "NvlsAllReduce"))
                    || (kind == "NvlsAllReduce" && cts)
                {
                    assert!(lower(&input).unwrap_err().contains(kind));
                    continue;
                }
                // The common gate covers all plain starts. The extra name can
                // pass the disjointness check only at a real entry host.
                input = input.replace(
                    "[[collective]]",
                    "[[collective]]\nafter = [\"base\", \"gate\"]",
                );
                for &host in hosts {
                    let enters = match kind {
                        "SendRecv" => cts || host == 0,
                        "Broadcast" if params.contains("channels") => {
                            host == 2 || (cts && (!on_rail || host != 3))
                        }
                        "Broadcast" => host == 0 || (cts && (!on_rail || host == 2)),
                        _ => true,
                    };
                    let probe = |delay| {
                        lower(&format!(
                            "{input}\n[[compute]]\nname = \"base\"\nhosts = {hosts:?}\nduration_ns = 1\n[[compute]]\nname = \"gate\"\nhosts = [{host}]\nduration_ns = {delay}\n"
                        ))
                    };
                    let label = format!("{kind} {params} rail={on_rail} cts={cts} host={host}");
                    let first = probe(200);
                    if !enters {
                        assert!(first.is_err_and(|e| e.contains("runs on none")), "{label}");
                        continue;
                    }
                    let early = gated_start(first.unwrap(), 200, &label);
                    let late = gated_start(probe(5_000_000).unwrap(), 5_000_000, &label);
                    assert_eq!(early.0, late.0, "{label}");
                    assert!(late.1 >= 5_000_000 && early.1 < late.1, "{label}");
                }
            }
        }
    }
}

#[test]
fn initial_delay_gates_the_grant_and_data_and_preserves_feedback_priority() {
    for wire in ["TCP", "Go-back-N"] {
        let input = transport(&pair(1000, "cts_priority = 6"), wire)
            .replace("initial_delay = 0.0", "initial_delay = 0.001")
            .replace(
                "[collective.traffic.roce]",
                "[collective.traffic.roce]\nfeedback_priority = 1",
            );
        let image = lower(&input).unwrap();
        let [grant, data] = &image.flows[..] else {
            panic!("one chunk")
        };
        assert_eq!((grant.priority, data.priority), (6, 3));
        if wire != "TCP" {
            assert_eq!((grant.feedback_priority, data.feedback_priority), (1, 1));
        }
        let before = compare(&image, Some(999_999));
        assert!(
            before
                .host_states
                .iter()
                .flat_map(|h| &h.generators)
                .all(|g| g.packets_emitted == 0)
        );
        let start = compare(&image, Some(1_000_001));
        let sent = |flow| {
            start
                .host_states
                .iter()
                .flat_map(|h| &h.generators)
                .find(|g| g.flow == flow)
                .unwrap()
                .packets_emitted
        };
        assert_eq!((sent(grant.id), sent(data.id)), (1, 0));
        let full = compare_mode(&image, None, ObservationMode::Full);
        assert!(activation(&full, data.id) > 1_000_000);
    }
}

#[test]
fn receiver_only_broadcast_and_reverse_group_order() {
    let text = STAR.to_owned()
        + &declaration(
            "Broadcast",
            &[0, 1, 2, 3],
            4000,
            "name = \"cast\"\nafter = \"late\"\nroot_rank = 0\nissue_ordinal = 1",
            "chunk_bytes = 1000\nconsume_ns = 50",
        )
        + &declaration(
            "AllGather",
            &[0, 1, 2, 3],
            8000,
            "name = \"gather\"\nafter = [\"bridge\",\"cast\"]\nissue_ordinal = 0",
            "chunk_bytes = 1000",
        )
        + "\n[[compute]]\nname = \"late\"\nhosts = [3]\nduration_ns = 5000\n[[compute]]\nname = \"bridge\"\nhosts = [0,1,2,3]\nduration_ns = 400\nafter = \"cast\"\n";
    let times = |delay| {
        use days_executor::CollectiveAlgorithm::{AllGather, Broadcast};
        let image =
            lower(&text.replace("duration_ns = 5000", &format!("duration_ns = {delay}"))).unwrap();
        let result = compare_mode(&image, None, ObservationMode::Full);
        let rows = || image.host_states[3].generators_with_stages();
        let grant = |kind| {
            let (g, _) = rows()
                .find(|(_, s)| {
                    let StageRole::Collective(c) = s.unwrap().role else {
                        return false;
                    };
                    let p = c.rendezvous.unwrap();
                    c.algorithm == kind
                        && p.task == days_executor::RendezvousTask::Cts
                        && p.chunk == 0
                })
                .unwrap();
            activation(&result, g.flow)
        };
        let (bridge, _) = rows()
            .find(|(_, s)| matches!(s.unwrap().role, StageRole::Compute(c) if c.duration_ns == 400))
            .unwrap();
        let starts = (
            grant(Broadcast),
            activation(&result, bridge.flow),
            grant(AllGather),
        );
        assert_eq!(starts.0, delay);
        assert!(starts.1 > starts.0 && starts.2 >= starts.1 + 400);
        starts
    };
    let early = times(5000);
    let late = times(5_000_000);
    assert!(late.1 > early.1 && late.2 > early.2);
}

#[test]
fn dcqcn_with_pfc_and_no_timeout() {
    let text = include_str!("../configs/roce/roce_allgather_lossless.toml").to_owned()
        + "\n[collective.rendezvous]\nslots = 4\nchunk_bytes = 20000\nconsume_ns = 50\n";
    complete(&text);
}

#[test]
fn selective_spray_joins() {
    let text = include_str!("fixtures/tree-selective-8.toml")
        .replace(
            "edges = [[0, 8], [1, 8], [2, 8], [3, 8], [4, 8], [5, 8], [6, 8], [7, 8]]",
            "",
        )
        .replace("hosts = [0, 1, 2, 3, 4, 5, 6, 7]", "")
        .replace(
            "[switch]",
            r#"[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 2
[routing]
policy = "Spray"
spray = "feedback"
entropy_count = 16
hold_ns = 10000
saturated_pct = 67
[switch]"#,
        )
        + "\n[collective.rendezvous]\nchunk_bytes = 1000\n";
    let image = complete(&text);
    assert!(image.spray.is_some());
    assert!(!image.stage_joins.is_empty());
}

fn change(image: &mut SimulationImage, id: u64) -> &mut CollectiveStage {
    image
        .host_states
        .iter_mut()
        .flat_map(|h| h.generators_with_stages_mut())
        .find(|(g, _)| g.flow == FlowId(id))
        .unwrap()
        .1
        .unwrap()
}

#[test]
fn corrupted_slot_gates_are_refused() {
    use days_executor::StagePredecessors as P;
    let phase = lower(&pair(
        4000,
        "slots = 2\nchunk_bytes = 1000\nconsume_ns = 50",
    ))
    .unwrap();
    for (id, inbound, substitute) in [
        (4, true, 1),
        (6, false, 5),
        (2, false, 9),
        (9, false, 10),
        (9, true, 6),
    ] {
        let mut broken = phase.clone();
        let d = &mut change(&mut broken, id).dependencies;
        if inbound {
            d.inbound = P::One(FlowId(substitute));
        } else {
            d.local = P::One(FlowId(substitute));
        }
        let error = validate(&broken, Backend::Scalar).unwrap_err();
        assert!(error.to_string().contains("rendezvous"), "{error}");
    }
    let mut broken = phase.clone();
    let StageRole::Collective(c) = &mut change(&mut broken, 7).role else {
        panic!()
    };
    c.chunk_offset_bytes += 1;
    assert!(validate(&broken, Backend::Scalar).is_err());
}

#[test]
fn incomplete_logical_ring_is_refused() {
    use days_executor::StagePredecessors as P;
    let text = STAR.to_owned()
        + &declaration(
            "AllGather",
            &[0, 1, 2],
            3000,
            "",
            "slots = 1\nchunk_bytes = 1000",
        );
    let mut broken = lower(&text).unwrap();
    // Chunk 1 of the first connection waits for grant 3 and inbound data 8.
    // Charging only the grant keeps valid byte counters but loses the prior step.
    let d = &mut change(&mut broken, 9).dependencies;
    d.inbound = P::One(FlowId(3));
    d.inbound_predecessor_bytes = 64;
    broken.stage_joins.drain(0..2);
    for id in [10, 11] {
        if let P::Join { first, .. } = &mut change(&mut broken, id).dependencies.inbound {
            *first -= 2;
        }
    }
    assert!(validate(&broken, Backend::Scalar).is_err());
}

fn aicb(
    trace: &str,
    fidelity: &str,
    gpus: u32,
    per_server: u32,
) -> Result<SimulationImage, String> {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("ring.txt"), trace).unwrap();
    let conf = include_str!("fixtures/aicb/SimAI.conf");
    std::fs::write(dir.path().join("SimAI.conf"), conf).unwrap();
    let (topology, _) = include_str!("../configs/serving/mini.toml")
        .split_once("[routing]")
        .unwrap();
    let topology = topology
        .replace("gpus = 8", &format!("gpus = {gpus}"))
        .replace(
            "gpus_per_server = 2",
            &format!("gpus_per_server = {per_server}"),
        )
        .replace("duration = 0.000050", "duration = 0.01");
    let scenario = format!(
        r#"{topology}
[workload.aicb]
trace = "ring.txt"
trace_sha256 = "{}"
fidelity = "{fidelity}"
expert_routing = "uniform"
[workload.aicb.simai]
conf = "SimAI.conf"
conf_sha256 = "{}"
send_lat_us = 3
nvls_enable = true
pxn_enable = false
[workload.aicb.rendezvous]
chunk_bytes = 4000
consume_ns = 10
"#,
        days::utils::sha256::sha256_hex(trace.as_bytes()),
        days::utils::sha256::sha256_hex(conf.as_bytes())
    );
    let path = dir.path().join("ring.toml");
    std::fs::write(&path, scenario).unwrap();
    let (image, manifest) = days::scenario::compile_config_with_manifest(
        &path,
        days::topos::route::RouteWorkers::serial(),
    )
    .map_err(|e| e.to_string())?;
    assert!(!manifest.unwrap().ecmp_ordinals_exact);
    Ok(image)
}

#[test]
fn aicb_pipeline_grants_only_between_servers() {
    let trace = "HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 1 pp: 4 vpp: 1 ga: 1 all_gpus: 16 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 4000
2
grad_norm -1 1 NONE 0 1 NONE 0 1 ALLREDUCE 32000 100
layer -1 100 NONE 0 1 NONE 0 1 NONE 0 100
";
    let image = aicb(trace, "megatron", 16, 8).unwrap();
    let (mut local, mut grants) = (0, 0);
    for flow in &image.flows {
        let StageRole::Collective(c) = stage(&image, flow.id.0).role else {
            continue;
        };
        if c.algorithm != days_executor::CollectiveAlgorithm::SendRecv {
            continue;
        }
        if flow.source.0 / 8 == flow.target.0 / 8 {
            assert!(c.rendezvous.is_none());
            local += 1;
        } else if c.rendezvous.unwrap().task == days_executor::RendezvousTask::Cts {
            grants += 1;
        }
    }
    assert!(local > 0 && grants > 0);
    compare(&image, None);
    let err = aicb(trace, "megatron", 16, 16).unwrap_err();
    assert!(
        err.contains("rendezvous needs a network collective"),
        "{err}"
    );
}

#[test]
fn aicb_grants_on_a_small_data_parallel_ring() {
    let trace = "HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 1 pp: 1 vpp: 1 ga: 1 all_gpus: 8 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 0.0\n1\nweights -1 1 NONE 0 1 NONE 0 1 ALLREDUCE 32000 100\n";
    let image = aicb(trace, "simai", 8, 2).unwrap();
    assert!(image.host_states.iter().flat_map(|h| h.generators_with_stages()).any(|(_, s)|
        matches!(s.unwrap().role, StageRole::Compute(c) if c.consumption_of().is_some())));
    compare(&image, None);
}

#[test]
fn reference_timelines_follow_the_compiled_waits() {
    use days_executor::RendezvousTask;

    // Examples.lean §5 uses fixed wire delays. Evaluate those delays on the
    // actual image's edges, independently of serialization in the packet run.
    fn start(image: &SimulationImage, id: u64, ack: u64) -> u64 {
        let d = stage(image, id).dependencies;
        [d.local, d.inbound]
            .into_iter()
            .enumerate()
            .flat_map(|(side, pred)| {
                pred.iter(&image.stage_joins).map(move |key| {
                    let role = stage(image, key.0).role;
                    let delay = match role {
                        StageRole::Compute(c) => c.duration_ns,
                        StageRole::Collective(c) => match c.rendezvous.unwrap().task {
                            RendezvousTask::Cts => 10,
                            // In the two-message example the other rank's
                            // first delivery makes the next step ready at 400.
                            RendezvousTask::Data if c.rank == 1 => 390,
                            RendezvousTask::Data => 100,
                            RendezvousTask::Local => unreachable!(),
                        },
                    };
                    start(image, key.0, ack)
                        + delay
                        + if side == 0 && matches!(role, StageRole::Collective(_)) {
                            ack
                        } else {
                            0
                        }
                })
            })
            .max()
            .unwrap_or(0)
    }

    for (slots, consume, ack, ready, expected) in [
        (
            2,
            0,
            10,
            None,
            vec![(0, 10, 110), (0, 10, 110), (110, 120, 220), (110, 120, 220)],
        ),
        (
            2,
            0,
            10,
            Some((1, 500)),
            vec![(500, 510, 610), (500, 510, 610)],
        ),
        (2, 0, 10, Some((0, 300)), vec![(0, 300, 400), (0, 300, 400)]),
        (
            2,
            50,
            10,
            None,
            vec![(0, 10, 110), (0, 10, 110), (160, 170, 270), (210, 220, 320)],
        ),
        (1, 0, 60, None, vec![(0, 10, 110), (110, 170, 270)]),
    ] {
        let n = expected.len() as u64;
        let mut text = pair(
            n * 1000,
            &format!("slots = {slots}\nchunk_bytes = 1000\nconsume_ns = {consume}"),
        );
        if let Some((host, ns)) = ready {
            text = text.replace("[[collective]]", "[[collective]]\nafter = \"wait\"")
                + &format!(
                    "\n[[compute]]\nname = \"wait\"\nhosts = [{host}]\nduration_ns = {ns}\n"
                );
        }
        let image = complete(&text);
        for (i, times) in (0..n).zip(expected) {
            let send = start(&image, n + i, ack);
            assert_eq!((start(&image, i, ack), send, send + 100), times);
        }
    }
    let ring = complete(
        &(STAR.to_owned()
            + &declaration(
                "RingAllReduce",
                &[0, 1],
                2000,
                "",
                "slots = 2\nchunk_bytes = 1000",
            )),
    );
    assert_eq!((start(&ring, 0, 10), start(&ring, 4, 10)), (0, 10));
    assert_eq!((start(&ring, 2, 10), start(&ring, 6, 10)), (0, 400));
}

#[test]
fn short_queue_drops_grants_and_data() {
    let table = "slots = 2\nchunk_bytes = 3000\ncts_bytes = 256";
    let text = STAR.replace("capacity = 128", "capacity = 3")
        + "\n[[compute]]\nname = \"start\"\nhosts = [0, 1, 2, 3]\nduration_ns = 1\n"
        + &declaration(
            "AllToAll",
            &[0, 1, 2, 3],
            96_000,
            "after = \"start\"",
            table,
        );
    let text = transport(&text, "Go-back-N").replace("timeout_ns = 100000", "timeout_ns = 50000");
    let image = lower(&text).unwrap();
    let result = compare_mode(&image, None, ObservationMode::Full);
    assert_eq!(result.summary.dropped_packets, 62);
    assert!(
        result
            .host_states
            .iter()
            .flat_map(|h| &h.generators)
            .all(|g| g.next_emission.status == GeneratorStatus::Finished)
    );
    let stalled = lower(&text.replace("timeout_ns = 50000", "timeout_ns = 0")).unwrap();
    let stop = compare_mode(&stalled, None, ObservationMode::Full);
    assert!(stop.pending_events.is_empty());
    assert!(
        stop.host_states
            .iter()
            .flat_map(|h| &h.generators)
            .any(|g| g.next_emission.status != GeneratorStatus::Finished)
    );

    // A data arrival frees the receiver slot even if the grant ACK was lost.
    let image = lower(&text.replace("chunk_bytes = 3000", "chunk_bytes = 1000")).unwrap();
    let saved = resume_at(&image, 15_000, &compare(&image, None));
    let mut unacknowledged = [0; 12];
    for (g, stage) in saved
        .host_states
        .iter()
        .flat_map(|h| h.generators_with_stages())
    {
        let Some(StageRole::Collective(c)) = stage.map(|s| s.role) else {
            continue;
        };
        let p = c.rendezvous.unwrap();
        if p.task == days_executor::RendezvousTask::Cts
            && g.bytes_emitted > 0
            && g.next_emission.status != GeneratorStatus::Finished
        {
            unacknowledged[p.connection as usize] += 1;
        }
    }
    assert!(unacknowledged.iter().any(|&n| n > 2));
}

#[test]
fn example_and_trace_labels() {
    let image = complete(include_str!("../configs/collective_rendezvous.toml"));
    let full = compare_mode(&image, None, ObservationMode::Full);
    let csv = days_executor::collective_transitions_csv(
        &full.diagnostics.unwrap().mechanism_transitions,
        &image,
    )
    .unwrap();
    assert!(csv.contains(",cts,"));
    assert!(csv.contains(",chunk,"));
    assert_eq!(image.flows.len(), 111);
}

#[test]
fn physical_task_numbers_have_one_canonical_encoding() {
    let mut image = lower(&pair(3000, "chunk_bytes = 1000")).unwrap();
    for host in &mut image.host_states {
        for (_, row) in host.generators_with_stages_mut() {
            let StageRole::Collective(c) = &mut row.unwrap().role else {
                unreachable!()
            };
            c.rendezvous.as_mut().unwrap().connection = 1;
        }
    }
    assert!(
        validate(&image, Backend::Scalar).is_err(),
        "missing connection 0"
    );

    let text = include_str!("fixtures/tree_rail.toml").to_owned() + "\n[collective.rendezvous]\n";
    let mut image = lower(&text).unwrap();
    let local = image
        .host_states
        .iter_mut()
        .flat_map(|host| host.generators_with_stages_mut())
        .find_map(|(_, row)| match &mut row?.role {
            StageRole::Collective(c) => c
                .rendezvous
                .as_mut()
                .filter(|p| p.task == days_executor::RendezvousTask::Local),
            _ => None,
        })
        .unwrap();
    local.chunk = 1;
    assert!(
        validate(&image, Backend::Scalar).is_err(),
        "local message with a chunk index"
    );
}

#[test]
fn seeded_receiver_inherits_the_entry_wait_even_when_it_sends_grants() {
    use days_executor::RendezvousTask::{Cts, Data};
    for consume in [0, 50] {
        let input = STAR.to_owned()
            + &declaration(
                "AllToAll",
                &[0, 1, 2, 3],
                1000,
                r#"name = "dispatch"
after = "begin"
[collective.alltoall]
seed = 1
experts = 4
topk = 1
tokens = 1
bytes_per_copy = 1000"#,
                &format!("chunk_bytes = 1000\nconsume_ns = {consume}"),
            )
            + r#"
[[compute]]
name = "begin"
hosts = [0, 1, 2, 3]
duration_ns = 100
[[compute]]
name = "done"
hosts = [0, 1, 2, 3]
duration_ns = 200
after = "dispatch"
"#;
        let image = complete(&input);
        assert!(image.host_states.iter().any(|host| {
            let rows = || host.generators_with_stages();
            let sends = |task| {
                rows().any(|(_, s)| {
                    matches!(s.unwrap().role, StageRole::Collective(c) if c.rendezvous.unwrap().task == task)
                })
            };
            let timer = |ns| {
                rows()
                    .find(|(_, s)| matches!(s.unwrap().role, StageRole::Compute(c) if c.duration_ns == ns))
                    .unwrap()
            };
            let waits = timer(200).1.unwrap().dependencies.local;
            sends(Cts) && !sends(Data) && waits.iter(&image.stage_joins).any(|id| id == timer(100).0.flow)
        }));
    }
}

#[test]
fn silent_seeded_group_keeps_its_certificate_beside_a_granted_ring() {
    let silent = declaration(
        "AllToAll",
        &[0, 1],
        1000,
        r#"name = "silent"
after = "begin"
[collective.alltoall]
seed = 4
experts = 2
topk = 1
tokens = 1
bytes_per_copy = 1000
skew = "Uniform""#,
        "",
    )
    .replace("[collective.rendezvous]", "");
    let input = STAR.to_owned()
        + &silent
        + &declaration(
            "RingAllReduce",
            &[0, 1, 2, 3],
            4000,
            "name = \"ring\"",
            "chunk_bytes = 1000",
        )
        + r#"
[[compute]]
name = "begin"
hosts = [0, 1, 2, 3]
duration_ns = 100
[[compute]]
name = "done"
hosts = [0, 1, 2, 3]
duration_ns = 100
after = ["silent", "ring"]
"#;
    let mut image = complete(&input);
    assert_eq!(image.seeded_all_to_alls.len(), 1);
    let silent = image.seeded_all_to_alls[0].collective_id;
    assert!(image.host_states.iter().flat_map(|h| h.generators_with_stages())
        .all(|(_, s)| !matches!(s.unwrap().role, StageRole::Collective(c) if c.collective_id == silent)));
    image.seeded_all_to_alls.clear();
    assert!(validate(&image, Backend::Scalar).is_err());
}
