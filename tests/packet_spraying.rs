//! Semantic, refusal, checkpoint, backend-parity, and layout-budget tests for R26
//! per-packet spraying (`[routing] policy = "Spray"`).

#[path = "packet_spraying/feedback.rs"]
mod feedback;

use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::partition::{
    PartitionKind, PartitionPolicy, PartitionedConfig, run_partitioned,
};
use days_executor::{
    Backend, CaptureRequest, CpuConfig, Event, FlowDescriptor, FlowGeneratorState, HostHpccState,
    HostLinkExtra, HostPfcState, HostState, LinkId, MechanismTransitionRecord, NodeId,
    ObservationMode, PacketDescriptor, PacketKind, PayloadId, RoceAckHeader, RunResult,
    SimulationImage, SprayImage, SprayPacketChoice, SwitchLinkControl, SwitchQueueState,
    SwitchState, fifo_transitions_csv, observed_route, run_cpu_with_observations,
    run_scalar_with_certificate_capture, run_scalar_with_observations, validate,
};

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

fn lower(toml: &str) -> Result<SimulationImage, days::scenario::CompileError> {
    let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
    let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("packet_spraying_{}_{id}.toml", std::process::id()));
    fs::write(&path, toml).expect("write temporary scenario TOML");
    let res = compile_config_with_route_workers(&path, RouteWorkers::serial());
    let _ = fs::remove_file(&path);
    res
}

fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    hash
}

fn fingerprint(value: &impl std::fmt::Debug) -> (usize, u64) {
    let rendered = format!("{value:#?}");
    (rendered.len(), fnv1a64(rendered.as_bytes()))
}

fn strip_diagnostics(mut run: RunResult) -> RunResult {
    run.diagnostics = None;
    run
}

fn run_all_backends(image: &SimulationImage, label: &str) -> RunResult {
    validate(image, Backend::Scalar).unwrap_or_else(|e| panic!("{label}: scalar validate: {e}"));
    let scalar = run_scalar_with_observations(image, None, ObservationMode::Summary)
        .unwrap_or_else(|e| panic!("{label}: scalar run: {e}"));
    let cpu1 = run_cpu_with_observations(
        image,
        None,
        CpuConfig {
            workers: 1,
            ..CpuConfig::default()
        },
        ObservationMode::Summary,
    )
    .unwrap_or_else(|e| panic!("{label}: cpu-1 run: {e}"))
    .result;
    let cpu4 = run_cpu_with_observations(
        image,
        None,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
        ObservationMode::Summary,
    )
    .unwrap_or_else(|e| panic!("{label}: cpu-4 run: {e}"))
    .result;
    assert_eq!(
        fingerprint(&cpu1),
        fingerprint(&scalar),
        "{label}: cpu-1 fingerprint mismatch"
    );
    assert_eq!(cpu1, scalar, "{label}: cpu-1 state mismatch");
    assert_eq!(
        fingerprint(&cpu4),
        fingerprint(&scalar),
        "{label}: cpu-4 fingerprint mismatch"
    );
    assert_eq!(cpu4, scalar, "{label}: cpu-4 state mismatch");

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        validate(image, Backend::Metal).unwrap_or_else(|e| panic!("{label}: metal validate: {e}"));
        let metal = days_executor::run_metal_with_observations(
            image,
            None,
            days_executor::MetalConfig::default(),
            ObservationMode::Summary,
        )
        .unwrap_or_else(|e| panic!("{label}: metal run: {e}"))
        .result;
        assert_eq!(
            fingerprint(&metal),
            fingerprint(&scalar),
            "{label}: metal fingerprint mismatch"
        );
        assert_eq!(
            strip_diagnostics(metal),
            strip_diagnostics(scalar.clone()),
            "{label}: metal state mismatch"
        );
    }

    #[cfg(feature = "cuda")]
    {
        validate(image, Backend::Cuda).unwrap_or_else(|e| panic!("{label}: cuda validate: {e}"));
        let cuda = days_executor::run_cuda_with_observations(
            image,
            None,
            days_executor::CudaConfig::default(),
            ObservationMode::Summary,
        )
        .unwrap_or_else(|e| panic!("{label}: cuda run: {e}"))
        .result;
        assert_eq!(
            fingerprint(&cuda),
            fingerprint(&scalar),
            "{label}: cuda fingerprint mismatch"
        );
        assert_eq!(
            strip_diagnostics(cuda),
            strip_diagnostics(scalar.clone()),
            "{label}: cuda state mismatch"
        );
    }

    check_full_observation(image, label);
    scalar
}

/// A Full run records the choice of every data packet or reply that moved. Every backend agrees, the
/// recorded path contains each switch queue the packet entered, and the packet and FIFO exports
/// follow that path instead of `FlowDescriptor::route`.
fn check_full_observation(image: &SimulationImage, label: &str) {
    let scalar = run_scalar_with_observations(image, None, ObservationMode::Full)
        .unwrap_or_else(|e| panic!("{label}: full scalar run: {e}"));
    for workers in [1, 4] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        let cpu = run_cpu_with_observations(image, None, config, ObservationMode::Full)
            .unwrap_or_else(|e| panic!("{label}: full cpu-{workers} run: {e}"))
            .result;
        assert_eq!(cpu, scalar, "{label}: full cpu-{workers} state mismatch");
    }
    let spray = image.spray.as_deref().map(|spray| (image.seed, spray));
    let route = |payload: PayloadId| {
        let packet = scalar.observed_packets.iter().find(|p| p.id == payload);
        observed_route(&image.flows, spray, &scalar, packet.unwrap())
    };
    for departure in &scalar.departures {
        assert!(!route(departure.payload).is_empty(), "{label}: no path");
    }
    for record in &scalar.diagnostics.as_ref().unwrap().mechanism_transitions {
        if let MechanismTransitionRecord::Fifo(record) = record {
            let path = route(record.packet.payload);
            assert!(
                path.iter()
                    .any(|link| image.links[link.0 as usize].source == record.node),
                "{label}: {:?} entered {:?} outside its recorded path {path:?}",
                record.packet.payload,
                record.node
            );
        }
    }
    fifo_transitions_csv(&scalar, image).unwrap_or_else(|e| panic!("{label}: FIFO export: {e}"));

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let metal = days_executor::run_metal_with_observations(
            image,
            None,
            days_executor::MetalConfig::default(),
            ObservationMode::Full,
        )
        .unwrap_or_else(|e| panic!("{label}: full metal run: {e}"))
        .result;
        assert_eq!(
            strip_diagnostics(metal),
            strip_diagnostics(scalar.clone()),
            "{label}: full metal state mismatch"
        );
    }
    #[cfg(feature = "cuda")]
    {
        let cuda = days_executor::run_cuda_with_observations(
            image,
            None,
            days_executor::CudaConfig::default(),
            ObservationMode::Full,
        )
        .unwrap_or_else(|e| panic!("{label}: full cuda run: {e}"))
        .result;
        assert_eq!(
            strip_diagnostics(cuda),
            strip_diagnostics(scalar.clone()),
            "{label}: full cuda state mismatch"
        );
    }
    let _ = strip_diagnostics;
}

fn fat_tree_k6_spray_toml(routing_block: &str, flow_block: &str) -> String {
    format!(
        r#"
seed = 42
duration = 0.0005

[topology]
category = "FatTree"

[topology.fat_tree]
k = 6
hosts_per_edge = 1

[switch]
port_rate = 100000000000
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 100

{routing_block}

{flow_block}
"#
    )
}

fn rail_psws3_spray_toml(routing_block: &str, flow_block: &str) -> String {
    format!(
        r#"
seed = 77
duration = 0.0005

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 4
nics_per_asw = 1
psws = 3
gpu_type = "H100"
nic_rate_bps = 100000000000
uplink_rate_bps = 100000000000
nvlink_rate_bps = 400000000000
link_delay_ns = 100
nvlink_delay_ns = 25

[switch]
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

{routing_block}

{flow_block}
"#
    )
}

#[test]
fn spray_preserves_hot_struct_size_budgets() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(std::mem::size_of::<HostState>(), 208);
        assert_eq!(std::mem::size_of::<FlowGeneratorState>(), 344);
        assert_eq!(std::mem::size_of::<FlowDescriptor>(), 80);
        assert_eq!(std::mem::size_of::<PacketDescriptor>(), 64);
        assert_eq!(std::mem::size_of::<PacketKind>(), 32);
        assert_eq!(std::mem::size_of::<Event>(), 56);
        assert_eq!(std::mem::size_of::<RoceAckHeader>(), 24);
        assert_eq!(std::mem::size_of::<SwitchState>(), 64);
        assert_eq!(std::mem::size_of::<SwitchQueueState>(), 496);
    }
    // Static policies must never allocate `SprayImage` (`image.spray == None`).
    let flow = r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 3]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    for static_routing in [
        "[routing]\npolicy = \"ShortestPath\"",
        "[routing]\npolicy = \"FatTreeEcmp\"",
    ] {
        let img =
            lower(&fat_tree_k6_spray_toml(static_routing, flow)).expect("static routing lowers");
        assert!(
            img.spray.is_none(),
            "static image must not allocate SprayImage"
        );
        let run = run_scalar_with_observations(&img, None, ObservationMode::Summary).unwrap();
        assert!(
            run.spray.is_none(),
            "static run must not allocate SprayRunState"
        );
    }
}

#[test]
fn fat_tree_k6_non_power_of_two_all_modes_disperse_and_match_backends() {
    // k=6 FatTree: width = 3 (non-power-of-two), cross-pod fanout m = 9 (edge 0 -> edge 3).
    let flow = r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 3]]

[flow.traffic]
initial_delay = 0.0
size = 18000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    for (name, routing) in [
        (
            "random",
            "[routing]\npolicy = \"Spray\"\nspray = \"random\"",
        ),
        (
            "permute",
            "[routing]\npolicy = \"Spray\"\nspray = \"permute\"",
        ),
        (
            "ecmp",
            "[routing]\npolicy = \"Spray\"\nspray = \"ecmp\"\nentropy_count = 9",
        ),
        (
            "feedback",
            "[routing]\npolicy = \"Spray\"\nspray = \"feedback\"\nentropy_count = 9\nhold_ns = 5000\nsaturated_pct = 100",
        ),
    ] {
        let toml = fat_tree_k6_spray_toml(routing, flow);
        let image = lower(&toml).unwrap_or_else(|e| panic!("k6 {name} lowering failed: {e}"));
        let run = run_all_backends(&image, &format!("k6_{name}"));
        assert_eq!(
            run.summary.received_packets, 18,
            "k6 {name}: expected all 18 packets delivered"
        );
        // Check that multiple distinct core/agg switch ports actually carried departures.
        let active_switch_lps = run
            .switch_states
            .iter()
            .filter(|s| s.departed_packets > 0)
            .count();
        assert!(
            active_switch_lps > 5,
            "k6 {name}: packets must spread across multiple equal-cost paths, saw only {active_switch_lps} active switch LPs"
        );
        if name == "permute" {
            // k=6 FatTree: leaves=18, agg=18 (switches 18..36), cores=9 (switches 36..45).
            // Two full epochs of 9 packets must visit every one of the 9 cores exactly twice.
            let mut core_hits = [0_u64; 9];
            for s in &run.switch_states {
                if (36..45).contains(&s.physical_switch) {
                    core_hits[(s.physical_switch - 36) as usize] += s.departed_packets;
                }
            }
            assert_eq!(
                core_hits, [2; 9],
                "permute over 2 epochs of m=9 must visit every core exactly twice"
            );
        }
    }
}

fn checkpoint_from(original: &SimulationImage, cut: &RunResult) -> SimulationImage {
    let spray = original.spray.as_deref().map(|orig| {
        let state = cut
            .spray
            .as_deref()
            .expect("spray run result must carry SprayRunState");
        Box::new(SprayImage {
            config: orig.config,
            fabric: orig.fabric.clone(),
            flows: state.flows.clone(),
            packet_choices: state.packet_choices.clone(),
            switches: state.switches.clone(),
        })
    });
    SimulationImage {
        stop_time_ns: original.stop_time_ns,
        nodes: original.nodes.clone(),
        host_states: cut.host_states.clone(),
        switch_states: cut.switch_states.clone(),
        flows: original.flows.clone(),
        initial_packets: cut.resident_packets.clone(),
        links: original.links.clone(),
        channels: original.channels.clone(),
        initial_events: cut.pending_events.clone(),
        seed: original.seed,
        stage_joins: original.stage_joins.clone(),
        seeded_all_to_alls: original.seeded_all_to_alls.clone(),
        stage_streams: original.stage_streams.clone(),
        spray,
    }
}

/// Rail fabric with psws=3 (non-power-of-two), ECN marking at tiny threshold so packets get marked
/// when two flows converge on the receiver ASW downlink, driving feedback penalization, cursor skips,
/// saturation bypass (all 3 EVs blocked), and expiry.
const RAIL_FEEDBACK_DCQCN: &str = include_str!("fixtures/spray_feedback.toml");

#[test]
fn feedback_mode_penalizes_expires_and_bypasses_when_all_paths_saturated() {
    let image = lower(RAIL_FEEDBACK_DCQCN).expect("feedback DCQCN rail scenario lowers");
    let full = run_all_backends(&image, "rail_feedback_dcqcn");
    assert_eq!(full.summary.received_packets, 80);

    // Cut with all three values blocked and another congestion echo in flight.
    let prefix = |end| {
        run_scalar_with_observations(&image, Some(end), ObservationMode::Summary)
            .expect("mid-run feedback cut")
    };
    let cut = prefix(15_000);
    let cut_spray = cut.spray.as_deref().expect("cut carries SprayRunState");
    assert!(
        cut.resident_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::RoceSelectiveAck(ack) if ack.ce_echo))
    );
    // Both pairs send again before the earliest expiry, despite saturation.
    let next = prefix(19_000).spray.unwrap();
    for (flow, after) in cut_spray.flows.iter().zip(&next.flows) {
        let feedback = flow.feedback.as_ref().unwrap();
        assert_eq!(feedback.fifo_count, 3, "all paths must be penalized");
        assert!(feedback.blocked_until.iter().all(|&t| t > 19_000));
        assert!(
            feedback.cursor > flow.send_ordinal,
            "no blocked path skipped"
        );
        assert!(
            after.send_ordinal > flow.send_ordinal,
            "saturation blocked a send"
        );
    }
    // A hold interval later at least one penalty has expired without renewal.
    let later = prefix(25_000).spray.unwrap();
    assert!(
        later
            .flows
            .iter()
            .any(|flow| flow.feedback.as_ref().unwrap().fifo_count < 3)
    );
    let resumed_img = checkpoint_from(&image, &cut);
    validate(&resumed_img, Backend::Scalar).expect("feedback checkpoint validates");
    // Check the first echo before a later ACK can refresh the same penalty.
    let early = run_scalar_with_observations(&resumed_img, Some(16_000), ObservationMode::Summary)
        .expect("resume through the next echo");
    assert_eq!(early.spray, prefix(16_000).spray, "lost the in-flight echo");

    let resumed = run_all_backends(&resumed_img, "rail_feedback_dcqcn_resumed");
    assert_eq!(resumed.host_states, full.host_states);
    assert_eq!(resumed.switch_states, full.switch_states);
    assert_eq!(resumed.spray, full.spray);
}

/// Time of the earliest pending event, of the whole image and of one host.
fn earliest(image: &SimulationImage, host: Option<NodeId>) -> Option<u64> {
    (image.initial_events.iter())
        .filter(|event| host.is_none_or(|host| event.target == host))
        .map(|event| event.key.time_ns)
        .min()
}

/// The hold time counts from the earliest pending event of the image. A pending event of another host
/// can reach the source before its own next event, and no checkpoint of a run blocks a value for longer.
#[test]
fn a_feedback_checkpoint_blocks_a_value_for_at_most_the_hold_time() {
    let image = lower(RAIL_FEEDBACK_DCQCN).expect("feedback DCQCN rail scenario lowers");
    let (mut live, mut refused) = (0, 0);
    for end in (500..=100_000).step_by(500) {
        let cut = run_scalar_with_observations(&image, Some(end), ObservationMode::Summary)
            .expect("the scenario runs");
        let cut = checkpoint_from(&image, &cut);
        validate(&cut, Backend::Scalar).expect("each checkpoint of a run validates");
        let Some(first) = earliest(&cut, None) else {
            continue;
        };
        let spray = cut.spray.as_deref().expect("a sprayed image");
        for (index, state) in spray.flows.iter().enumerate() {
            let Some(feedback) = (state.feedback.as_ref()).filter(|state| state.fifo_count > 0)
            else {
                continue;
            };
            live += 1;
            // One nanosecond too long, but not for an event of the source itself.
            let limit = first + spray.config.hold_ns;
            if earliest(&cut, Some(cut.flows[index].source)).is_some_and(|own| own <= first) {
                continue;
            }
            let last = feedback.fifo_tail as usize;
            let mut edited = cut.clone();
            let flows = &mut edited.spray.as_deref_mut().expect("a sprayed image").flows;
            let feedback = flows[index].feedback.as_mut().expect("the same flow");
            feedback.blocked_until[last] = limit + 1;
            let error =
                validate(&edited, Backend::Scalar).expect_err("the value is blocked too long");
            assert!(error.to_string().contains("invalid spray state"), "{error}");
            refused += 1;
        }
    }
    assert!(live > 100 && refused > 50, "{live} {refused}");
}

#[test]
fn selective_roce_retry_across_checkpoint_cut_matches_uninterrupted() {
    // Tiny switch buffer (capacity = 2) with 3 converging selective RoCE flows forces drops
    // and retransmissions; cut mid-flight and resume to prove exact checkpoint + retry parity.
    let toml = r#"
seed = 202
duration = 0.002

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 4
nics_per_asw = 1
psws = 3
gpu_type = "H100"
nic_rate_bps = 10000000000
uplink_rate_bps = 10000000000
nvlink_rate_bps = 400000000000
link_delay_ns = 100
nvlink_delay_ns = 25

[switch]
capacity = 2
discipline = "FIFO"
drop = "TailDrop"

[routing]
policy = "Spray"
spray = "feedback"
entropy_count = 3
hold_ns = 10000
saturated_pct = 67

[[flow]]
flow_type = "RoCE"
graph = [[0, 4]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 8000
ack_every_packets = 1
duplicate_ack = true
ack_size_bytes = 64

[[flow]]
flow_type = "RoCE"
graph = [[1, 4]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 8000
ack_every_packets = 1
duplicate_ack = true
ack_size_bytes = 64

[[flow]]
flow_type = "RoCE"
graph = [[2, 4]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 32
retry_limit = 16
retransmit_timeout_ns = 8000
ack_every_packets = 1
duplicate_ack = true
ack_size_bytes = 64
"#;
    let image = lower(toml).expect("lossy selective RoCE rail scenario lowers");
    let full = run_all_backends(&image, "selective_roce_retry_full");
    assert!(
        full.summary.dropped_packets > 0,
        "expected drops forcing retransmissions"
    );
    // The longer second interval lets all 36 segments arrive once.
    assert_eq!(full.summary.received_packets, 36);
    let full_spray = full.spray.as_deref().expect("spray state");
    let total_ordinals: u64 = full_spray.flows.iter().map(|f| f.send_ordinal).sum();
    assert!(
        total_ordinals > 36,
        "retransmissions must advance send_ordinal beyond 36, saw {total_ordinals}"
    );

    // The certificate capture asks for the hop of a packet that the switch has just dropped.
    let (captured, _) = run_scalar_with_certificate_capture(&image, None, CaptureRequest::both())
        .expect("certificate capture of a lossy sprayed run");
    assert_eq!(captured.summary, full.summary);

    // Cut mid-flight while packets are in transit and retries are pending.
    let cut = run_scalar_with_observations(&image, Some(10_000), ObservationMode::Summary)
        .expect("cut run");
    let cut_img = checkpoint_from(&image, &cut);
    validate(&cut_img, Backend::Scalar).expect("checkpoint image validates");
    let resumed = run_all_backends(&cut_img, "selective_roce_retry_resumed");
    assert_eq!(resumed.host_states, full.host_states);
    assert_eq!(resumed.switch_states, full.switch_states);
    assert_eq!(resumed.spray, full.spray);
    assert_eq!(resumed.pending_events, full.pending_events);
}

#[test]
fn spray_with_dctcp_pfc_and_credit_matches_backends() {
    // 1. DCTCP + feedback spray on FatTree k=4.
    let dctcp = r#"
seed = 303
duration = 0.001

[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 1

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 64000
ecn = { kmin_bytes = 1000, kmax_bytes = 1000, pmax = 1 }

[link]
mode = "None"
propagation_ns = 100

[routing]
policy = "Spray"
spray = "feedback"
entropy_count = 4
hold_ns = 20000
saturated_pct = 75

[[flow]]
flow_type = "TCP"
graph = [[0, 4]]
[flow.traffic]
initial_delay = 0.0
size = 20000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.tcp]
cc_algorithm = "DCTCP"
"#;
    let img_dctcp = lower(dctcp).expect("DCTCP spray lowers");
    let run_dctcp = run_all_backends(&img_dctcp, "dctcp_feedback_spray");
    assert!(run_dctcp.summary.received_packets > 0);

    // 2. PFC + permute spray on FatTree k=4.
    let pfc = r#"
seed = 304
duration = 0.0005

[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 1

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"
propagation_ns = 100
[link.pfc]
xoff = [8000, 0, 0, 0, 0, 0, 0, 0]
xon = [4000, 0, 0, 0, 0, 0, 0, 0]
buffer_capacity = [64000, 0, 0, 0, 0, 0, 0, 0]
host_links = true

[routing]
policy = "Spray"
spray = "permute"

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 4]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 0.0000005, high = 0.0000005 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let img_pfc = lower(pfc).expect("PFC spray lowers");
    let run_pfc = run_all_backends(&img_pfc, "pfc_permute_spray");
    assert_eq!(run_pfc.summary.received_packets, 16);

    // 3. Credit + permute spray on FatTree k=4.
    let credit = r#"
seed = 305
duration = 0.0005

[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 1

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 100
[link.credit]
initial_credits = 8
unit_bytes = 1000
coalesce_units = 1

[routing]
policy = "Spray"
spray = "permute"

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 4]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 0.0000005, high = 0.0000005 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let img_credit = lower(credit).expect("Credit spray lowers");
    let run_credit = run_all_backends(&img_credit, "credit_permute_spray");
    assert_eq!(run_credit.summary.received_packets, 16);
}

/// Every backend continues a sprayed run in which packets wait at switch ports with PFC monitors.
/// The path that a packet drew decides which monitor holds its bytes.
#[test]
fn a_cut_with_sprayed_packets_in_monitored_queues_matches_backends() {
    let mut scenario = r#"
seed = 306
duration = 0.0005

[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 1

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"
propagation_ns = 100
[link.pfc]
xoff = [8000, 0, 0, 0, 0, 0, 0, 0]
xon = [4000, 0, 0, 0, 0, 0, 0, 0]
buffer_capacity = [64000, 0, 0, 0, 0, 0, 0, 0]
host_links = true

[routing]
policy = "Spray"
spray = "permute"

"#
    .to_string();
    for source in [0, 1, 2] {
        scenario.push_str(&format!(
            r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[{source}, 4]]
[flow.traffic]
initial_delay = 0.0
size = 32000
arr_dist = {{ type = "Uniform", low = 0.0000005, high = 0.0000005 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
"#
        ));
    }
    let image = lower(&scenario).expect("three sprayed flows into one host lower");
    let cut = run_scalar_with_observations(&image, Some(12_000), ObservationMode::Summary)
        .expect("the scenario runs");
    let monitored = cut.switch_states.iter().flat_map(|state| &state.queues);
    let monitors: usize = monitored
        .filter_map(|queue| queue.pfc_state())
        .flat_map(|pfc| &pfc.ingresses)
        .filter(|ingress| ingress.occupancy_bytes[0] > 0)
        .count();
    assert!(monitors > 1, "{monitors} monitors hold bytes at the cut");
    run_all_backends(&checkpoint_from(&image, &cut), "sprayed_pfc_cut");
}

/// Nine packets of one flow. One comes every 10 ns, and each takes 80 ns on a link.
fn burst() -> SimulationImage {
    let flow = r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 3]]

[flow.traffic]
initial_delay = 0.0
size = 9000
arr_dist = { type = "Uniform", low = 0.00000001, high = 0.00000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let routing = "[routing]\npolicy = \"Spray\"\nspray = \"permute\"";
    lower(&fat_tree_k6_spray_toml(routing, flow)).expect("the scenario lowers")
}

fn has_choice(choices: &[SprayPacketChoice], packet: PayloadId) -> bool {
    choices.iter().any(|choice| choice.payload == packet)
}

/// A host draws the path of a packet when it injects it. A run that ends while the packet still waits
/// at the host has to return this choice, or no other run can continue from there.
#[test]
fn a_cut_keeps_the_choices_of_the_packets_that_wait_at_a_host() {
    let image = burst();
    let cut = run_scalar_with_observations(&image, Some(200), ObservationMode::Summary)
        .expect("the scenario runs");
    let choices = &cut.spray.as_deref().expect("a sprayed run").packet_choices;
    let queues = cut.host_states.iter().map(|host| &host.queue);
    let waiting: Vec<PayloadId> = queues.flatten().copied().collect();
    assert!(waiting.len() > 3, "packets wait at the host: {waiting:?}");
    for packet in waiting {
        assert!(has_choice(choices, packet), "{packet:?} lost its choice");
    }
    validate(&checkpoint_from(&image, &cut), Backend::Scalar).expect("the checkpoint validates");
}

/// A packet on its last link at a cut arrives in the next run without a departure there. The
/// choice of this packet is observed too.
#[test]
fn a_resumed_run_observes_the_choice_of_a_packet_that_only_arrives() {
    let image = burst();
    let cut = run_scalar_with_observations(&image, Some(1_000), ObservationMode::Summary)
        .expect("the scenario runs");
    let resumed = checkpoint_from(&image, &cut);
    let run = run_scalar_with_observations(&resumed, None, ObservationMode::Full)
        .expect("the checkpoint runs");
    let choices = &run
        .spray
        .as_deref()
        .expect("a sprayed run")
        .observed_choices;
    let departed = |packet| run.departures.iter().any(|row| row.payload == packet);
    let arrived = run.arrivals.iter().map(|row| row.payload);
    let only_arrived: Vec<PayloadId> = arrived.filter(|packet| !departed(*packet)).collect();
    assert!(!only_arrived.is_empty(), "a packet is on its last link");
    for packet in only_arrived {
        assert!(has_choice(choices, packet), "{packet:?} has no choice");
    }
}

#[test]
fn spray_validator_refuses_a_noncanonical_return_path() {
    let mut image = lower(include_str!("accept/Spray.toml")).expect("two paths on the rail");
    validate(&image, Backend::Scalar).expect("the compiled routes validate");
    let plan = image.spray.as_ref().unwrap();
    let flow = &plan.flows[0];
    assert!(flow.routed());
    let other = days_executor::spray::decode_path_links(
        &plan.fabric,
        flow.dst_slot as usize,
        flow.src_slot as usize,
        1,
    )
    .expect("a second path from destination to source");
    let links = &other.links[..other.len as usize];
    assert_ne!(image.flows[0].reverse_route, links);
    image.flows[0].reverse_route = links.to_vec();
    let error = validate(&image, Backend::Scalar).expect_err("the return path must have rank zero");
    assert!(
        error.to_string().contains("canonical rank-0 path"),
        "{error}"
    );
}

#[test]
fn spray_validator_refuses_corrupted_cuts_and_partitioned_runs() {
    let flow = r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 3]]

[flow.traffic]
initial_delay = 0.0
size = 9000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let toml = fat_tree_k6_spray_toml(
        "[routing]\npolicy = \"Spray\"\nspray = \"feedback\"\nentropy_count = 9\nhold_ns = 5000\nsaturated_pct = 100",
        flow,
    );
    let image = lower(&toml).expect("valid feedback k6 image");

    // Partitioned CPU (partitions = 2) must explicitly reject spray images.
    let part_err = run_partitioned(
        &image,
        None,
        &PartitionedConfig {
            kinds: vec![
                PartitionKind::Cpu {
                    config: CpuConfig::default(),
                },
                PartitionKind::Cpu {
                    config: CpuConfig::default(),
                },
            ],
            policy: PartitionPolicy::Lpt,
            hint: None,
            round_records: false,
            timing: false,
            cross_channel_capacity: None,
        },
        ObservationMode::Summary,
    );
    assert!(
        part_err.is_err(),
        "partitioned execution must explicitly reject spray images"
    );

    // Cut mid-flight while at least one packet is live in the network.
    let cut = run_scalar_with_observations(&image, Some(1_150), ObservationMode::Summary)
        .expect("mid-flight cut");
    let cut_img = checkpoint_from(&image, &cut);
    assert!(
        !cut_img.spray.as_ref().unwrap().packet_choices.is_empty(),
        "expected at least one live packet choice at cut"
    );
    validate(&cut_img, Backend::Scalar).expect("uncorrupted cut validates");

    // 1. Missing live packet choice -> refused.
    let mut missing = cut_img.clone();
    missing.spray.as_mut().unwrap().packet_choices.clear();
    assert!(validate(&missing, Backend::Scalar).is_err());

    // 2. Out-of-range packet choice -> refused.
    let mut oor = cut_img.clone();
    oor.spray.as_mut().unwrap().packet_choices[0].value = 9;
    assert!(validate(&oor, Backend::Scalar).is_err());

    // 3. Extra un-injected packet choice -> refused.
    let mut extra = cut_img.clone();
    extra
        .spray
        .as_mut()
        .unwrap()
        .packet_choices
        .push(SprayPacketChoice {
            payload: PayloadId(999_999),
            value: 0,
        });
    assert!(validate(&extra, Backend::Scalar).is_err());

    // 4. Broken feedback FIFO (count mismatch) -> refused.
    let mut bad_fifo = cut_img.clone();
    bad_fifo.spray.as_mut().unwrap().flows[0]
        .feedback
        .as_mut()
        .unwrap()
        .fifo_count = 1;
    assert!(validate(&bad_fifo, Backend::Scalar).is_err());

    // 5. Missing candidate channel from forward union -> refused.
    let mut missing_chan = image.clone();
    missing_chan.channels.pop();
    assert!(validate(&missing_chan, Backend::Scalar).is_err());
}

#[test]
fn rail_psws3_non_power_of_two_selective_roce_sprays_and_matches_backends() {
    let routing = r#"
[routing]
policy = "Spray"
spray = "permute"
"#;
    let flow = r#"
[[flow]]
flow_type = "RoCE"
graph = [[0, 4]]

[flow.traffic]
initial_delay = 0.0
size = 24000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 64
retry_limit = 8
retransmit_timeout_ns = 20000
ack_every_packets = 1
duplicate_ack = true
ack_size_bytes = 64
"#;
    let toml = rail_psws3_spray_toml(routing, flow);
    let image = lower(&toml).expect("rail psws=3 selective spray lowers");
    let run = run_all_backends(&image, "rail_psws3_selective_permute");
    assert_eq!(run.summary.received_packets, 24);
}

#[test]
fn spray_refuses_gbn_roce_and_invalid_options() {
    let gbn_flow = r#"
[[flow]]
flow_type = "RoCE"
graph = [[0, 3]]

[flow.traffic]
initial_delay = 0.0
size = 8000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "none"
retransmit_timeout_ns = 20000
"#;
    let gbn_toml = fat_tree_k6_spray_toml(
        "[routing]\npolicy = \"Spray\"\nspray = \"permute\"",
        gbn_flow,
    );
    assert!(
        lower(&gbn_toml).is_err(),
        "Go-Back-N RoCE QP must be refused under policy = Spray"
    );

    // Swift uses Go-back-N. Only a labelled pair can share a sprayed image.
    let swift_flow = gbn_flow.replace("\"none\"", "\"swift\"")
        + r#"
[flow.traffic.swift]
base_target_ns = 3000
hop_ns = 200
flow_scale_ns = 1000
min_cwnd_packets = 0.25
max_cwnd_packets = 16
initial_cwnd_packets = 4
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 0.5
rx_packets = 16
rx_bytes = 16000
rx_service_gbps = 10
rx_target = 16
"#;
    let swift_toml = fat_tree_k6_spray_toml(
        "[routing]\npolicy = \"Spray\"\nspray = \"permute\"",
        &swift_flow,
    );
    let refusal = lower(&swift_toml).expect_err("a sprayed Swift flow must be refused");
    assert!(
        refusal
            .to_string()
            .contains("Swift under Spray requires PLB"),
        "unexpected refusal: {refusal}"
    );
    let mut swift = lower(&fat_tree_k6_spray_toml(
        "[routing]\npolicy = \"FatTreeEcmp\"",
        &swift_flow,
    ))
    .expect("the Swift flow lowers without spraying");

    let udp_flow = r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 3]]

[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let mixed = format!("{swift_toml}\n[flow.traffic.swift.plb]\n{udp_flow}");
    let labelled = lower(&mixed).expect("labelled Swift alongside sprayed UDP");
    let run = run_all_backends(&labelled, "Swift with PLB beside sprayed UDP");
    assert_eq!(run.summary.received_bytes, 12_000);

    // A checkpoint without PLB on the Swift flow must also be refused.
    // Borrow the paths and channels of a sprayed selective pair.
    let selective_flow = gbn_flow.replace(
        "\"none\"",
        "\"none\"\nrecovery = \"selective\"\nreorder_packets = 64\nretry_limit = 5",
    );
    let sprayed = lower(&fat_tree_k6_spray_toml(
        "[routing]\npolicy = \"Spray\"\nspray = \"permute\"",
        &selective_flow,
    ))
    .expect("the selective flow is sprayed");
    (swift.flows, swift.channels, swift.spray) = (sprayed.flows, sprayed.channels, sprayed.spray);
    assert_eq!(
        validate(&swift, Backend::Scalar)
            .expect_err("an unlabelled Swift pair under Spray must be refused")
            .to_string(),
        "Swift under Spray requires PLB"
    );

    // HPCC state has its own handlers too, also at a port or host that no HPCC flow uses.
    let sprayed = lower(&fat_tree_k6_spray_toml(
        "[routing]\npolicy = \"Spray\"\nspray = \"permute\"",
        udp_flow,
    ))
    .expect("the open-loop flow is sprayed");
    let (mut port, mut host) = (sprayed.clone(), sprayed);
    port.switch_states[0].queues[0].pfc = Some(SwitchLinkControl::Int(Box::default()));
    host.host_states[0].pfc = Some(Box::new(HostPfcState {
        extra: Some(Box::new(HostLinkExtra::Hpcc(HostHpccState::default()))),
        ..Default::default()
    }));
    for image in [host, port] {
        assert_eq!(
            validate(&image, Backend::Scalar)
                .expect_err("an image with HPCC state and spraying must be refused")
                .to_string(),
            "an image cannot combine HPCC with per-packet spraying"
        );
    }

    for bad_routing in [
        "[routing]\npolicy = \"Spray\"",
        "[routing]\npolicy = \"Spray\"\nspray = \"ecmp\"\nentropy_count = 0",
        "[routing]\npolicy = \"Spray\"\nspray = \"ecmp\"\nentropy_count = 65537",
        "[routing]\npolicy = \"Spray\"\nspray = \"random\"\nentropy_count = 4",
        "[routing]\npolicy = \"Spray\"\nspray = \"feedback\"\nentropy_count = 4\nhold_ns = 0\nsaturated_pct = 100",
        "[routing]\npolicy = \"Spray\"\nspray = \"feedback\"\nentropy_count = 4\nhold_ns = 1000\nsaturated_pct = 0",
        "[routing]\npolicy = \"Spray\"\nspray = \"feedback\"\nentropy_count = 4\nhold_ns = 1000\nsaturated_pct = 101",
        "[routing]\npolicy = \"Spray\"\nspray = \"ecmp\"\nentropy_count = 4\nhold_ns = 1000",
        "[routing]\npolicy = \"ShortestPath\"\nspray = \"random\"",
    ] {
        let toml = fat_tree_k6_spray_toml(bad_routing, udp_flow);
        assert!(
            lower(&toml).is_err(),
            "expected refusal for invalid routing config:\n{bad_routing}"
        );
    }
}

/// The first refusal of the validator for each edit of the wiring, of a flow and of a choice.
#[test]
fn spray_refusals_name_the_link_the_host_the_flow_or_the_packet() {
    let flow = r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 3]]

[flow.traffic]
initial_delay = 0.0
size = 9000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let toml = fat_tree_k6_spray_toml("[routing]\npolicy = \"Spray\"\nspray = \"permute\"", flow);
    let start = lower(&toml).expect("the image lowers");
    let cut = run_scalar_with_observations(&start, Some(1_150), ObservationMode::Summary)
        .expect("the run stops with packets on their way");
    let image = checkpoint_from(&start, &cut);
    validate(&image, Backend::Scalar).expect("the checkpoint validates");
    let refusal = |edit: &dyn Fn(&mut SprayImage)| {
        let mut edited = image.clone();
        edit(edited.spray.as_mut().unwrap());
        validate(&edited, Backend::Scalar)
            .expect_err("an edited image is refused")
            .to_string()
    };
    let unknown = LinkId(1 << 40);
    let refusals = [
        refusal(&|spray| {
            spray.fabric.host_switch.pop();
            spray.fabric.host_uplink.pop();
            spray.fabric.host_downlink.pop();
        }),
        refusal(&|spray| {
            let last = spray.flows[spray.flows.len() - 1].clone();
            spray.flows.push(last);
        }),
        refusal(&|spray| spray.fabric.link_c[4] = unknown),
        refusal(&|spray| spray.fabric.link_a.swap(0, 1)),
        refusal(&|spray| spray.fabric.host_switch[2] = 18),
        refusal(&|spray| spray.fabric.host_uplink.swap(0, 1)),
        refusal(&|spray| spray.fabric.host_switch[0] = 1),
        refusal(&|spray| spray.fabric.host_downlink[1] = unknown),
        refusal(&|spray| spray.fabric.host_downlink.swap(0, 1)),
        refusal(&|spray| spray.flows[0].src_slot = 1),
        refusal(&|spray| spray.packet_choices.clear()),
        refusal(&|spray| spray.packet_choices[0].value = 9),
        refusal(&|spray| {
            spray.packet_choices.push(SprayPacketChoice {
                payload: PayloadId(999_999),
                value: 0,
            });
        }),
    ];
    assert_eq!(
        refusals,
        [
            "spray fabric host table length disagrees with host_states",
            "spray flow table length disagrees with image.flows",
            "spray fabric references unknown link LinkId(1099511627776)",
            "spray fabric link LinkId(20) connects Some(0)->Some(19), expected S(0)->S(18)",
            "spray host slot 2 attachment switch 18 out of range 18",
            "spray host slot 0 uplink LinkId(1) disagrees with HostState::egress_link",
            "spray host slot 0 uplink LinkId(0) endpoints disagree with attachment switch 1",
            "unknown spray downlink LinkId(1099511627776)",
            "spray host slot 0 downlink LinkId(22) endpoints disagree with attachment switch 0",
            "spray flow FlowId(0) host slots disagree with FlowDescriptor endpoints",
            "live sprayed packet PayloadId(252) of flow FlowId(0) is missing its spray choice",
            "live sprayed packet PayloadId(252) choice 9 outside domain 9",
            "spray packet_choices contains unexpected or un-injected payload PayloadId(999999)",
        ]
    );
}
