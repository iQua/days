//! Collectives over HPCC queue pairs must give the same result on every engine.
//!
//! Each scenario runs on Scalar, on CPU with one, two and four workers, and on Metal or CUDA in a
//! build with that backend. The comparisons cover the complete final state, Full observation, and
//! runs that continue from a checkpoint with stages that have not started.

use days::scenario::compile_config;
use days_executor::{
    Backend, CollectiveStage, CpuConfig, FlowGeneratorKind, FlowGeneratorState, GeneratorStatus,
    HostState, HpccGenerator, ObservationMode, RunResult, SimulationImage,
    collective_transitions_csv, hpcc, run_cpu_with_observations, run_scalar_with_observations,
    validate,
};

/// Four switches in a line, one host each. The ring order 0, 2, 1, 3 puts two flows on each
/// direction of the middle link.
const LINE: &str = "edges = [[0, 1], [1, 2], [2, 3]]\nhosts = [0, 1, 2, 3]";
/// Two groups of four hosts, joined by the single link between switches 8 and 9.
const GROUPS: &str = "edges = [[0, 8], [1, 8], [2, 8], [3, 8], [8, 9], [4, 9], [5, 9], [6, 9], [7, 9]]\nhosts = [0, 1, 2, 3, 4, 5, 6, 7]";

const PLAIN: &str = r#"mode = "None""#;
const PFC: &str = r#"mode = "Pfc"

[link.pfc]
host_links = true
buffer_capacity = [64000, 0, 0, 0, 0, 0, 0, 0]
xoff = [8000, 0, 0, 0, 0, 0, 0, 0]
xon = [4000, 0, 0, 0, 0, 0, 0, 0]"#;
const CREDIT: &str = r#"mode = "Credit"

[link.credit]
initial_credits = 8
unit_bytes = 1024
coalesce_units = 2"#;

const RING: &str = r#"collective_type = "RingAllReduce"
flow_count = 4
sources = [0, 2, 1, 3]
sinks = [2, 1, 3, 0]
"#;
const RING_OF_THREE: &str = r#"collective_type = "RingAllReduce"
flow_count = 3
sources = [0, 1, 2]
sinks = [1, 2, 0]
"#;
const RING_OF_TWO: &str = r#"collective_type = "RingAllReduce"
flow_count = 2
sources = [0, 1]
sinks = [1, 0]
"#;
/// Fan-in: a parent waits for all its children before it sends.
const TREE: &str = r#"collective_type = "TreeAllReduce"
flow_count = 8
sources = [0, 4, 1, 5, 2, 6, 3, 7]
tree_channels = 2
"#;
/// Recursive halving, then doubling.
const HALVING: &str = r#"collective_type = "RecursiveAllReduce"
flow_count = 8
sources = [0, 1, 2, 3, 4, 5, 6, 7]
"#;
const BROADCAST: &str = r#"collective_type = "Broadcast"
flow_count = 4
sources = [0, 1, 2, 3]
root_rank = 0
"#;
const TWO_BROADCASTS: &str = r#"collective_type = "Broadcast"
flow_count = 4
sources = [0, 1, 2, 3]
root_rank = 0
channels = [[0, 2, 1, 3], [0, 3, 1, 2]]
"#;

/// A name, the topology, the packets that a switch queue holds, the link mode, the collective, and
/// its bytes.
type Scenario = (
    &'static str,
    &'static str,
    u64,
    &'static str,
    &'static str,
    u64,
);

const SCENARIOS: [Scenario; 13] = [
    ("two hosts", LINE, 256, PLAIN, RING_OF_TWO, 2_000),
    ("ring", LINE, 256, PLAIN, RING, 200_000),
    ("ring, PFC", LINE, 256, PFC, RING, 200_000),
    ("ring, credits", LINE, 256, CREDIT, RING, 200_000),
    ("ring, loss", LINE, 6, PLAIN, RING, 200_000),
    ("tree", GROUPS, 256, PLAIN, TREE, 100_000),
    ("tree, credits", GROUPS, 256, CREDIT, TREE, 100_000),
    ("halving", GROUPS, 256, PLAIN, HALVING, 200_000),
    ("halving, PFC", GROUPS, 256, PFC, HALVING, 200_000),
    ("halving, credits", GROUPS, 256, CREDIT, HALVING, 200_000),
    ("halving, loss", GROUPS, 8, PLAIN, HALVING, 200_000),
    ("broadcast", LINE, 256, PLAIN, BROADCAST, 100_000),
    ("two broadcasts", LINE, 256, PLAIN, TWO_BROADCASTS, 100_000),
];

/// The largest window, 10 Gbps for the base round-trip time of 15 us.
const LARGEST_WINDOW: u64 = 18_750;

fn text((_, topology, capacity, link, collective, bytes): Scenario) -> String {
    format!(
        r#"seed = 30
{topology}
duration = 0.004

[switch]
port_rate = 10000000000
capacity = {capacity}
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = 1000
{link}

[[collective]]
flow_type = "RoCE"
priority = 0
{collective}
[collective.traffic]
initial_delay = 0.0
size = {bytes}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[collective.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 200000
nack_interval_ns = 20000

[collective.traffic.hpcc]
base_rtt_ns = 15000
ai_bytes = 100
int_bytes_per_hop = 8
"#
    )
}

fn lower(scenario: Scenario) -> SimulationImage {
    lower_text(scenario.0, &text(scenario))
}

fn lower_text(name: &str, text: &str) -> SimulationImage {
    let file = tempfile::NamedTempFile::new().expect("a temporary file");
    std::fs::write(file.path(), text).expect("write the scenario");
    let image =
        compile_config(file.path()).unwrap_or_else(|error| panic!("{name} must lower: {error}"));
    validate(&image, Backend::Scalar).unwrap_or_else(|error| panic!("{name}: {error}"));
    image
}

/// The Scalar result, after checking that every other engine gives the same one.
fn run_everywhere(
    label: &str,
    image: &SimulationImage,
    horizon: Option<u64>,
    mode: ObservationMode,
) -> RunResult {
    let scalar = run_scalar_with_observations(image, horizon, mode)
        .unwrap_or_else(|error| panic!("{label}: Scalar: {error}"));
    for workers in [1, 2, 4] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        let cpu = run_cpu_with_observations(image, horizon, config, mode)
            .unwrap_or_else(|error| panic!("{label}: CPU with {workers} workers: {error}"));
        assert!(
            cpu.result == scalar,
            "{label}: CPU with {workers} workers differs from Scalar"
        );
    }
    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    compare_devices(label, image, horizon, mode, &scalar);
    scalar
}

/// The devices keep no diagnostics; everything else must be equal.
#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
fn compare_devices(
    label: &str,
    image: &SimulationImage,
    horizon: Option<u64>,
    mode: ObservationMode,
    scalar: &RunResult,
) {
    let mut expected = scalar.clone();
    expected.diagnostics = None;
    // The device planners give each stream of credit returns two records, because they count only
    // packets. A run learns the right sizes from failed attempts, a few streams at a time. The tree
    // needs 26 retries on Metal (21 without congestion control), above the default limit of 16.
    let max_capacity_retries = if label.starts_with("tree, credits") {
        256
    } else {
        16
    };
    for streams_enabled in [true, false] {
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let config = days_executor::metal::MetalConfig {
                streams_enabled,
                max_capacity_retries,
                ..days_executor::metal::MetalConfig::default()
            };
            let run =
                days_executor::metal::run_metal_with_observations(image, horizon, config, mode)
                    .unwrap_or_else(|error| panic!("{label}: Metal: {error}"));
            assert!(
                run.result == expected,
                "{label}: Metal (streams {streams_enabled}) differs from Scalar"
            );
        }
        #[cfg(feature = "cuda")]
        {
            let config = days_executor::cuda::CudaConfig {
                streams_enabled,
                max_capacity_retries,
                ..days_executor::cuda::CudaConfig::default()
            };
            let run = days_executor::cuda::run_cuda_with_observations(image, horizon, config, mode)
                .unwrap_or_else(|error| panic!("{label}: CUDA: {error}"));
            assert!(
                run.result == expected,
                "{label}: CUDA (streams {streams_enabled}) differs from Scalar"
            );
        }
    }
}

/// Every sender, its status, and whether its stage has started.
fn senders(
    hosts: &[HostState],
) -> impl Iterator<Item = (HpccGenerator, GeneratorStatus, bool)> + '_ {
    hosts
        .iter()
        .flat_map(|host| host.generators_with_stages())
        .map(|(generator, stage)| {
            let FlowGeneratorKind::Hpcc(sender) = generator.kind else {
                panic!("every stage is an HPCC queue pair");
            };
            assert_eq!(hpcc::window_max(sender.config), LARGEST_WINDOW);
            let released = stage.expect("every sender is a stage").activated;
            (sender, generator.next_emission.status, released)
        })
}

fn smallest_window(hosts: &[HostState]) -> u64 {
    senders(hosts)
        .map(|(sender, _, _)| sender.window_bytes)
        .min()
        .expect("a sender")
}

/// Senders that a paused class or missing credit holds back.
fn held_back(hosts: &[HostState]) -> usize {
    hosts
        .iter()
        .filter_map(|host| host.pfc.as_deref())
        .flat_map(|link| &link.waiting)
        .map(|parked| parked.len())
        .sum()
}

#[test]
fn every_engine_reaches_the_same_final_state() {
    for scenario in SCENARIOS {
        let name = scenario.0;
        let done = run_everywhere(name, &lower(scenario), None, ObservationMode::Summary);
        assert!(done.pending_events.is_empty(), "{name}");
        assert!(
            senders(&done.host_states).all(|(_, status, _)| status == GeneratorStatus::Finished),
            "{name}: every stage finishes"
        );
        assert_eq!(
            done.summary.dropped_packets > 0,
            name.ends_with("loss"),
            "{name}"
        );
        // A pair alone on its path keeps 94% of the largest window. Where pairs share a link,
        // the telemetry must have cut some window below three quarters.
        let window = smallest_window(&done.host_states);
        let alone = ["two hosts", "broadcast"].contains(&name);
        assert_eq!(
            window * 4 < LARGEST_WINDOW * 3,
            !alone,
            "{name}: window {window}"
        );
    }
}

#[test]
fn every_engine_records_the_same_full_observation() {
    for scenario in SCENARIOS {
        let full = run_everywhere(scenario.0, &lower(scenario), None, ObservationMode::Full);
        assert!(!full.departures.is_empty() && !full.arrivals.is_empty());
    }
}

/// Eight GPUs on two servers. The messages inside a server are stage notifies, which have no HPCC
/// sender.
#[test]
fn same_server_messages_have_no_hpcc_sender() {
    let rail = r#"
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

[routing]
policy = "SimAiEcmp"

[switch]
"#;
    let all_to_all = r#"collective_type = "AllToAll"
flow_count = 8
sources = [0, 1, 2, 3, 4, 5, 6, 7]
"#;
    let config = text(("rail", "", 400, "", all_to_all, 64_000))
        .replace("\n[switch]\nport_rate = 10000000000\n", rail)
        .replace("\n[link]\npropagation_ns = 1000\n", "");
    let image = lower_text("rail", &config);
    let count = |hpcc: bool| {
        let senders = image.host_states.iter().flat_map(|host| &host.generators);
        senders
            .filter(|sender| matches!(sender.kind, FlowGeneratorKind::Hpcc(_)) == hpcc)
            .count()
    };
    assert_eq!((count(true), count(false)), (32, 24));
    let done = run_everywhere("rail", &image, None, ObservationMode::Full);
    let mut senders = done.host_states.iter().flat_map(|host| &host.generators);
    assert!(senders.all(|sender| sender.next_emission.status == GeneratorStatus::Finished));
}

/// Two cuts for each scenario: one while stages wait for others and a later one. The telemetry
/// must have cut some window to less than 70% by the second: a pair alone on its path keeps 94%
/// of the largest window, so the pairs that share a link did it.
#[test]
fn runs_continue_from_a_checkpoint_on_every_engine() {
    for (name, cuts) in [
        ("ring", [100_000, 500_000]),
        ("ring, PFC", [120_000, 440_000]),
        ("tree", [80_000, 440_000]),
        ("tree, credits", [80_000, 580_000]),
        ("halving, loss", [100_000, 640_000]),
    ] {
        let scenario = SCENARIOS.into_iter().find(|scenario| scenario.0 == name);
        let image = lower(scenario.expect("a scenario of the table"));
        let full = run_everywhere(name, &image, None, ObservationMode::Summary);
        for (position, cut_ns) in cuts.into_iter().enumerate() {
            let label = format!("{name} at {cut_ns} ns");
            let cut = run_everywhere(&label, &image, Some(cut_ns), ObservationMode::Summary);
            let active = senders(&cut.host_states)
                .filter(|&(_, status, released)| released && status != GeneratorStatus::Finished)
                .count();
            let waiting = senders(&cut.host_states)
                .filter(|&(_, _, released)| !released)
                .count();
            assert!(active > 0, "{label}: no stage is running");
            if position == 0 {
                assert!(waiting > 0, "{label}: no stage is waiting");
            } else {
                let window = smallest_window(&cut.host_states);
                assert!(window * 10 < LARGEST_WINDOW * 7, "{label}: window {window}");
            }
            if name.ends_with("PFC") || name.ends_with("credits") {
                assert!(
                    held_back(&cut.host_states) > 0,
                    "{label}: no sender is held back"
                );
            }

            let checkpoint = SimulationImage {
                host_states: cut.host_states,
                switch_states: cut.switch_states,
                initial_packets: cut.resident_packets,
                initial_events: cut.pending_events,
                ..image.clone()
            };
            let resumed = run_everywhere(
                &format!("{label}, continued"),
                &checkpoint,
                None,
                ObservationMode::Summary,
            );
            assert!(
                resumed.host_states == full.host_states
                    && resumed.switch_states == full.switch_states
                    && resumed.resident_packets == full.resident_packets
                    && resumed.pending_events == full.pending_events,
                "{label}: the continued run ends in another state"
            );
        }
    }
}

/// The first pair of `image` whose stage has not started.
fn waiting(image: &mut SimulationImage) -> Option<&mut FlowGeneratorState> {
    image.host_states.iter_mut().find_map(|host| {
        let waits =
            |stage: &Option<CollectiveStage>| stage.as_ref().is_some_and(|stage| !stage.activated);
        let position = host.stages.iter().position(waits)?;
        Some(&mut host.generators[position])
    })
}

/// Validation refuses a pair that has sent a packet before its stage starts. It accepts the image
/// of the compiler and each checkpoint of a run.
#[test]
fn a_pair_has_sent_nothing_before_its_stage_starts() {
    let mut refused = 0;
    for name in ["ring", "tree, credits", "halving, loss"] {
        let scenario = SCENARIOS.into_iter().find(|scenario| scenario.0 == name);
        let image = lower(scenario.expect("a scenario of the table"));
        for cut_ns in (0..600_000).step_by(40_000) {
            let cut = run_scalar_with_observations(&image, Some(cut_ns), ObservationMode::Summary)
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            let mut checkpoint = SimulationImage {
                host_states: cut.host_states,
                switch_states: cut.switch_states,
                initial_packets: cut.resident_packets,
                initial_events: cut.pending_events,
                ..image.clone()
            };
            validate(&checkpoint, Backend::Scalar)
                .unwrap_or_else(|error| panic!("{name} at {cut_ns} ns: {error}"));
            let Some(generator) = waiting(&mut checkpoint) else {
                continue;
            };
            // One packet, sent and acknowledged.
            let FlowGeneratorKind::Hpcc(sender) = &mut generator.kind else {
                panic!("{name}: every stage is an HPCC queue pair");
            };
            let sent = sender.pacer.mtu_bytes;
            (sender.next_psn, sender.snd_una) = (sent, sent);
            (generator.packets_emitted, generator.bytes_emitted) = (1, sent);
            let error = validate(&checkpoint, Backend::Scalar)
                .expect_err("the edited image is rejected")
                .to_string();
            assert!(
                error.contains("unreleased stage cannot have sent data"),
                "{name} at {cut_ns} ns: {error}"
            );
            refused += 1;
        }
    }
    assert!(refused > 10, "{refused}");
}

/// The collective trace names an HPCC stage as a RoCE carrier, with its bytes, its MTU and its
/// pacing interval, also where it is the cause of a compute stage.
#[test]
fn the_trace_describes_hpcc_stages_as_roce_carriers() {
    let ring = text(SCENARIOS[1]);
    let with_compute = format!(
        "{}\n[[compute]]\nname = \"update\"\nhosts = [0, 1, 2, 3]\nduration_ns = 7000\nafter = \"ring\"\n",
        ring.replace("[[collective]]\n", "[[collective]]\nname = \"ring\"\n")
    );
    for (name, text, computes) in [("ring", ring, 0), ("ring, compute", with_compute, 4)] {
        let image = lower_text(name, &text);
        let full = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .unwrap_or_else(|error| panic!("{name}: {error}"));
        let records = full
            .diagnostics
            .expect("Full diagnostics")
            .mechanism_transitions;
        let csv = collective_transitions_csv(&records, &image).expect("the trace");
        let senders = image
            .host_states
            .iter()
            .flat_map(|host| &host.generators)
            .filter_map(|generator| match generator.kind {
                FlowGeneratorKind::Hpcc(sender) => Some((generator.flow.0, sender.pacer)),
                _ => None,
            })
            .collect::<std::collections::BTreeMap<_, _>>();
        let mut lines = csv.lines();
        let header = lines
            .next()
            .expect("a header")
            .split(',')
            .collect::<Vec<_>>();
        let mut compute_rows = std::collections::BTreeSet::new();
        for line in lines {
            let fields = line.split(',').collect::<Vec<_>>();
            let field = |name: &str| {
                fields[header
                    .iter()
                    .position(|column| *column == name)
                    .expect("a column")]
            };
            let number = |name: &str| field(name).parse::<u64>().expect("a number");
            let cause = senders[&number("cause_flow_id")];
            // A compute row describes the sender that feeds it. The interval of an HPCC sender
            // grows with its path, because each switch adds telemetry to the packet.
            let (kind, described) = match senders.get(&number("flow_id")) {
                Some(own) => ("roce", own),
                None => {
                    compute_rows.insert(number("flow_id"));
                    let inbound = field("inbound_predecessors").parse::<u64>();
                    ("compute", &senders[&inbound.expect("one inbound sender")])
                }
            };
            assert_eq!(
                (field("stage_kind"), field("cause_kind")),
                (kind, "roce"),
                "{name}: {line}"
            );
            assert_eq!(
                (
                    number("cause_total_bytes"),
                    number("packet_size_bytes"),
                    number("interval_ns"),
                ),
                (
                    cause.total_bytes,
                    described.mtu_bytes,
                    described.pacing_interval_ns
                ),
                "{name}: {line}"
            );
        }
        assert_eq!(compute_rows.len(), computes, "{name}");
    }
}

/// The LeanGuard campaign (`lean/scripts/run-days-collective-campaign.sh`) accepts this trace and
/// rejects its mutations. The path from host 2 to host 0 crosses one switch more than the others,
/// and each switch adds telemetry to the packet, so this ring has two pacing intervals.
/// Set `DAYS_UPDATE_COLLECTIVE_TRACE_FIXTURES=1` to regenerate.
#[test]
fn the_ring_certificate_is_the_scalar_trace() {
    let line_of_three = "edges = [[0, 1], [1, 2]]\nhosts = [0, 1, 2]";
    let scenario = (
        "ring of three",
        line_of_three,
        256,
        PLAIN,
        RING_OF_THREE,
        3_000,
    );
    let image = lower(scenario);
    let full = run_scalar_with_observations(&image, None, ObservationMode::Full).expect("Scalar");
    let records = full
        .diagnostics
        .expect("Full diagnostics")
        .mechanism_transitions;
    let csv = collective_transitions_csv(&records, &image).expect("the trace");
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("lean/fixtures/days/protocols/collective_hpcc_ring_executor_accept.csv");
    if std::env::var_os("DAYS_UPDATE_COLLECTIVE_TRACE_FIXTURES").is_some() {
        std::fs::write(&path, &csv).expect("write the certificate");
    }
    assert_eq!(
        csv,
        std::fs::read_to_string(path).expect("read the certificate")
    );
}
