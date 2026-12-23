//! Integration tests for INT-based HPCC (Protocol row R30).

use std::fs;
use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    Backend, ChunkGranularity, CpuConfig, FlowGeneratorKind, ObservationMode, PacketDescriptor,
    PacketKind, RunResult, SimulationImage, run_cpu, run_cpu_with_observations, run_scalar,
    run_scalar_with_observations, validate,
};

fn compile_toml(name: &str, text: &str) -> Result<SimulationImage, days::scenario::CompileError> {
    let path: PathBuf = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("hpcc_{name}_{}.toml", std::process::id()));
    fs::write(&path, text).expect("write temp HPCC scenario");
    let result = compile_config(&path);
    let _ = fs::remove_file(&path);
    result
}

fn assert_scalar_cpu_identical(image: &SimulationImage, horizon: Option<u64>) -> RunResult {
    validate(image, Backend::Scalar).expect("scalar validation passes");
    validate(image, Backend::Cpu { workers: 1 }).expect("cpu-1 validation passes");
    validate(image, Backend::Cpu { workers: 4 }).expect("cpu-4 validation passes");
    let scalar = run_scalar(image, horizon).expect("scalar succeeds");
    let cpu1 = run_cpu(
        image,
        horizon,
        CpuConfig {
            workers: 1,
            ..CpuConfig::default()
        },
    )
    .expect("cpu-1 succeeds");
    let cpu4 = run_cpu(
        image,
        horizon,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
    )
    .expect("cpu-4 succeeds");
    assert_eq!(scalar, cpu1.result, "Scalar vs CPU-1 mismatch");
    assert_eq!(scalar, cpu4.result, "Scalar vs CPU-4 mismatch");
    // INT prefixes cross workers on three paths: static owners above, stolen chunks and
    // straggler classes here.
    for (label, straggler_threshold_events, dedicated_straggler_workers) in
        [("dynamic", None, 0), ("classified", Some(2), 1)]
    {
        let run = run_cpu(
            image,
            horizon,
            CpuConfig {
                workers: 4,
                granularity: ChunkGranularity::Fixed(2),
                straggler_threshold_events,
                dedicated_straggler_workers,
                ..CpuConfig::default()
            },
        )
        .unwrap_or_else(|error| panic!("cpu-4 {label}: {error}"));
        assert_eq!(scalar, run.result, "Scalar vs CPU-4 {label} mismatch");
    }

    let scalar_full = run_scalar_with_observations(image, horizon, ObservationMode::Full)
        .expect("scalar full succeeds");
    let cpu4_full = run_cpu_with_observations(
        image,
        horizon,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("cpu-4 full succeeds");
    assert_eq!(
        scalar_full, cpu4_full.result,
        "Scalar Full vs CPU-4 Full mismatch"
    );
    scalar
}

fn checkpoint_from(image: &SimulationImage, cut: &RunResult) -> SimulationImage {
    SimulationImage {
        seed: image.seed,
        stop_time_ns: image.stop_time_ns,
        nodes: image.nodes.clone(),
        links: image.links.clone(),
        channels: image.channels.clone(),
        flows: image.flows.clone(),
        stage_joins: image.stage_joins.clone(),
        stage_streams: image.stage_streams.clone(),
        seeded_all_to_alls: image.seeded_all_to_alls.clone(),
        host_states: cut.host_states.clone(),
        switch_states: cut.switch_states.clone(),
        initial_packets: cut.resident_packets.clone(),
        initial_events: cut.pending_events.clone(),
        spray: None,
    }
}

#[test]
fn two_bottleneck_handoff_and_cross_traffic() {
    // Topology: H0 -- Sw4 -- Sw5 -- H1, plus cross traffic H2 -> Sw4 -> Sw5 -> H3
    // (bottleneck 1: Sw4->Sw5) and late cross traffic H4 -> Sw5 -> H1 (bottleneck 2: Sw5->H1).
    let toml = r#"
seed = 30
edges = [[0, 4], [2, 4], [4, 5], [5, 1], [5, 3], [6, 5]]
hosts = [0, 1, 2, 3, 6]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 200000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 6000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 8

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[2, 3]]

[flow.traffic]
initial_delay = 0.00001
duration = 0.00015
arr_dist = { type = "Uniform", low = 0.0000009, high = 0.0000009 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[6, 1]]

[flow.traffic]
initial_delay = 0.00020
duration = 0.00015
arr_dist = { type = "Uniform", low = 0.0000009, high = 0.0000009 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let image = compile_toml("two_bottleneck", toml).expect("two-bottleneck HPCC lowers");
    // Check intermediate window reduction during bottleneck 1 (100 us) and bottleneck 2 (260 us).
    let mid1 = assert_scalar_cpu_identical(&image, Some(100_000));
    let mid2 = assert_scalar_cpu_identical(&image, Some(260_000));
    let done = assert_scalar_cpu_identical(&image, None);

    let hpcc_of = |res: &RunResult| match res.host_states[0].generators[0].kind {
        FlowGeneratorKind::Hpcc(g) => g,
        other => panic!("expected Hpcc generator, got {other:?}"),
    };
    let g1 = hpcc_of(&mid1);
    let g2 = hpcc_of(&mid2);
    let g_done = hpcc_of(&done);

    // W_max = floor(10e9 * 6000 / 8e9) = 7500 B. Congestion must push W below W_max.
    assert!(
        g1.window_bytes < 7500,
        "bottleneck 1 should reduce window, got {}",
        g1.window_bytes
    );
    assert!(
        g2.window_bytes < 7500,
        "bottleneck 2 should reduce window, got {}",
        g2.window_bytes
    );
    assert_eq!(
        g_done.snd_una, 200_000,
        "HPCC flow should complete all payload bytes"
    );
    assert_eq!(done.host_states[0].generators[0].bytes_emitted, 200_000);
    assert_eq!(
        done.host_states[1].roce_receivers.as_deref().unwrap()[0].expected_psn,
        200_000
    );
}

/// Pacing runs on while the window is closed. When a reply opens the window after the pacing floor,
/// the sender has the credit of the whole time since its last tick, at the rate after the reply. If
/// this credit covers the next packet, the packet leaves with the reply.
#[test]
fn a_reply_that_opens_the_window_sends_the_paced_packet_at_once() {
    let image = compile_config("configs/roce/hpcc_int.toml").expect("shipped HPCC config lowers");
    // Flow 0 before the first event at `time`: packets sent, pacing floor and sender.
    let before = |time: u64| {
        let run = run_scalar(&image, Some(time)).expect("scalar prefix succeeds");
        let generator = run.host_states[0].generators[0];
        let FlowGeneratorKind::Hpcc(sender) = generator.kind else {
            panic!("expected an HPCC sender");
        };
        let floor = generator.next_emission.departure_time_ns;
        (generator.packets_emitted, floor, sender)
    };
    let full = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar full succeeds");
    let reply = |payload| {
        full.observed_packets.iter().any(|packet| {
            packet.id == payload
                && matches!(
                    packet.kind,
                    PacketKind::HpccAck(_) | PacketKind::HpccNack(_)
                )
        })
    };
    let (mut at_once, mut later) = (Vec::new(), 0);
    let early = full.arrivals.iter().filter(|a| a.time_ns < 150_000);
    for arrival in early.filter(|a| reply(a.payload)) {
        let now = arrival.time_ns;
        let (waiting, floor, held) = before(now);
        let (sent, _, sender) = before(now + 1);
        if !held.window_parked || sender.window_parked && sent == waiting || now <= floor {
            continue;
        }
        let rate = u128::from(sender.current_rate_bps);
        let tick = held.pacer.credit_quanta + rate * u128::from(held.pacer.pacing_interval_ns);
        let credit = tick + rate * u128::from(now - floor);
        let wire = 1_000.min(held.pacer.total_bytes - held.next_psn) + held.int_wire_bytes;
        let cost = u128::from(wire) * 8_000_000_000;
        assert_eq!(
            sent,
            waiting + u64::from(credit >= cost),
            "reply at {now} ns"
        );
        if credit >= cost {
            // The wait leaves nothing for a second packet. One tick can have more than the cost.
            let left = tick.saturating_sub(cost);
            assert_eq!(sender.pacer.credit_quanta, left, "reply at {now} ns");
            at_once.push(now);
        } else {
            assert_eq!(sender.pacer.credit_quanta, credit, "reply at {now} ns");
            later += 1;
        }
    }
    assert!(at_once.len() > 10 && later > 0);
}

#[test]
fn wire_overhead_charged_separately_from_payload_psns() {
    // Two switches (0 and 1), host 0 attached to switch 0 and host 1 attached to switch 1:
    // forward route = [H0->Sw0, Sw0->Sw1, Sw1->H1] => H = 2 measured switch hops.
    let toml = r#"
seed = 31
edges = [[0, 1]]
hosts = [0, 1]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 10500
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 6000
target_ppm = 950000
ai_bytes = 1000
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 16
"#;
    let image = compile_toml("wire_overhead", toml).expect("wire-overhead HPCC lowers");
    let done = assert_scalar_cpu_identical(&image, None);

    // 11 data packets (10 * 1000 + 500 = 10500 payload), H = 2 switch hops, 32 B INT overhead/pkt:
    // data wire bytes = 10500 + 11 * 32 = 10852.
    // 11 ACK packets, each 64 + 32 = 96 B wire -> 1056 B feedback.
    let FlowGeneratorKind::Hpcc(g) = done.host_states[0].generators[0].kind else {
        panic!("expected Hpcc");
    };
    assert_eq!(
        image.flows[0].route.len(),
        3,
        "expected H=2 switch hops (3 links)"
    );
    assert_eq!(
        g.int_wire_bytes, 32,
        "expected 2 * 16 = 32 B INT wire overhead"
    );
    assert_eq!(done.host_states[0].generators[0].bytes_emitted, 10_500);
    assert_eq!(done.summary.received_bytes, 10_500 + 11 * 32);
    assert_eq!(done.summary.feedback_bytes, 11 * (64 + 32));
}

#[test]
fn loss_recovery_nack_and_rto_timeout() {
    // Two flows converge on switch 2 -> host 1 with tight queue capacity 2, causing drops
    // that exercise Go-Back-N NACKs and fixed-RTO timeout recovery.
    let toml = r#"
seed = 32
edges = [[0, 2], [3, 2], [2, 1]]
hosts = [0, 1, 3]
duration = 0.005

[switch]
port_rate = 1000000000
capacity = 2
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 30000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 100000
ack_every_packets = 1
nack_interval_ns = 20000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 100000
target_ppm = 950000
ai_bytes = 1000
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 1000000000
int_bytes_per_hop = 8

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[3, 1]]

[flow.traffic]
initial_delay = 0.0
duration = 0.0002
arr_dist = { type = "Uniform", low = 0.000008, high = 0.000008 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let image = compile_toml("loss_recovery", toml).expect("lossy HPCC lowers");
    let done = assert_scalar_cpu_identical(&image, None);
    assert!(
        done.summary.dropped_packets > 0,
        "expected packet drops under tight queue"
    );
    assert_eq!(done.host_states[0].generators[0].bytes_emitted, 30_000);
    let FlowGeneratorKind::Hpcc(g) = done.host_states[0].generators[0].kind else {
        panic!("expected Hpcc");
    };
    assert_eq!(g.snd_una, 30_000, "flow must complete despite losses");
}

#[test]
fn pfc_and_credit_coexistence() {
    let pfc_toml = r#"
seed = 33
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"
propagation_ns = 1000

[link.pfc]
host_links = true
buffer_capacity = [64000, 0, 0, 0, 0, 0, 0, 0]
xoff = [16000, 0, 0, 0, 0, 0, 0, 0]
xon = [8000, 0, 0, 0, 0, 0, 0, 0]

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 40000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 4000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 8
"#;
    let pfc_img = compile_toml("pfc_hpcc", pfc_toml).expect("PFC+HPCC lowers");
    let pfc_done = assert_scalar_cpu_identical(&pfc_img, None);
    let FlowGeneratorKind::Hpcc(g) = pfc_done.host_states[0].generators[0].kind else {
        panic!("expected Hpcc");
    };
    assert_eq!(g.snd_una, 40_000);

    let credit_toml = r#"
seed = 34
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 1000

[link.credit]
initial_credits = 8
unit_bytes = 1024
coalesce_units = 2

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 40000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 4000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 8
"#;
    let credit_img = compile_toml("credit_hpcc", credit_toml).expect("Credit+HPCC lowers");
    let credit_done = assert_scalar_cpu_identical(&credit_img, None);
    let FlowGeneratorKind::Hpcc(g2) = credit_done.host_states[0].generators[0].kind else {
        panic!("expected Hpcc");
    };
    assert_eq!(g2.snd_una, 40_000);
}

#[test]
fn checkpoint_cut_and_resume_round_trip() {
    let toml = r#"
seed = 35
edges = [[0, 2], [2, 3], [3, 1]]
hosts = [0, 1]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 50000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 6000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 8
"#;
    let image = compile_toml("checkpoint", toml).expect("checkpoint HPCC lowers");
    let full_run = assert_scalar_cpu_identical(&image, None);

    // Cut across every phase: hop 1 in flight, hop 2 queued/in flight, receiver/ACK in flight,
    // mid-flow steady state.
    for horizon in [2_500_u64, 4_500, 6_500, 9_000, 25_000] {
        let cut = assert_scalar_cpu_identical(&image, Some(horizon));
        let resumed_image = checkpoint_from(&image, &cut);
        let resumed = assert_scalar_cpu_identical(&resumed_image, None);
        assert_eq!(
            resumed.host_states, full_run.host_states,
            "resumed host_states mismatch at cut {horizon}"
        );
        assert_eq!(
            resumed.switch_states, full_run.switch_states,
            "resumed switch_states mismatch at cut {horizon}"
        );
        assert_eq!(
            resumed.pending_events, full_run.pending_events,
            "resumed pending_events mismatch at cut {horizon}"
        );
        assert_eq!(
            resumed.resident_packets, full_run.resident_packets,
            "resumed resident_packets mismatch at cut {horizon}"
        );
    }
}

#[test]
fn invalid_hpcc_configs_are_refused() {
    let cases = [
        (
            "zero_base_rtt",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
[flow.traffic.hpcc]
base_rtt_ns = 0
"#,
        ),
        (
            "target_ppm_above_million",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
[flow.traffic.hpcc]
base_rtt_ns = 6000
target_ppm = 1000001
"#,
        ),
        (
            "zero_ai_bytes",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
[flow.traffic.hpcc]
base_rtt_ns = 6000
ai_bytes = 0
"#,
        ),
        (
            "zero_max_stage",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
[flow.traffic.hpcc]
base_rtt_ns = 6000
max_stage = 0
"#,
        ),
        (
            "min_rate_exceeds_max",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
[flow.traffic.hpcc]
base_rtt_ns = 6000
min_rate_bps = 20000000000
max_rate_bps = 10000000000
"#,
        ),
        (
            "missing_hpcc_table",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
"#,
        ),
        (
            "hpcc_with_window_bytes",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
window_bytes = 4000
[flow.traffic.hpcc]
base_rtt_ns = 6000
"#,
        ),
        (
            "hpcc_with_dcqcn_table",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
[flow.traffic.dcqcn]
max_rate_gbps = 10.0
[flow.traffic.hpcc]
base_rtt_ns = 6000
"#,
        ),
        (
            "unknown_hpcc_field",
            r#"
[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
[flow.traffic.hpcc]
base_rtt_ns = 6000
eta = 0.95
"#,
        ),
    ];

    for (name, suffix) in cases {
        let toml = format!(
            r#"
seed = 36
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "None"
propagation_ns = 1000
[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 10000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
{suffix}
"#
        );
        assert!(
            compile_toml(name, &toml).is_err(),
            "{name}: invalid HPCC config must be refused"
        );
    }
}

#[test]
fn checkpoint_corruption_and_cross_traffic_tx_bytes() {
    // 1. Cross-traffic tx_bytes accounting: switch egress tx_bytes must count cross traffic too.
    let base_toml = |with_cross: bool| {
        let cross = if with_cross {
            r#"
[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[3, 1]]

[flow.traffic]
initial_delay = 0.0
duration = 0.0005
arr_dist = { type = "Uniform", low = 0.0000010, high = 0.0000010 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#
        } else {
            ""
        };
        format!(
            r#"
seed = 37
edges = [[0, 2], [3, 2], [2, 1]]
hosts = [0, 1, 3]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 1000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 100000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000
ack_every_packets = 1
nack_interval_ns = 50000
ack_size_bytes = 64

[flow.traffic.hpcc]
base_rtt_ns = 10000
target_ppm = 950000
ai_bytes = 500
max_stage = 5
min_rate_bps = 100000000
max_rate_bps = 10000000000
int_bytes_per_hop = 8
{cross}
"#
        )
    };
    let quiet_img = compile_toml("quiet", &base_toml(false)).unwrap();
    let cross_img = compile_toml("cross", &base_toml(true)).unwrap();
    let quiet_mid = assert_scalar_cpu_identical(&quiet_img, Some(60_000));
    let cross_mid = assert_scalar_cpu_identical(&cross_img, Some(60_000));

    // On the shared bottleneck egress (Sw2->Sw1, link index 2 of HPCC flow 0), tx_bytes
    // counts cross-traffic bytes on top of HPCC data bytes, and HPCC reduces its window.
    let shared_link = cross_img.flows[0].route[2];
    let bottleneck_tx = |res: &RunResult| {
        res.switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .find(|q| q.egress_link == Some(shared_link))
            .and_then(|q| q.int_state())
            .expect("shared bottleneck switch carries SwitchIntState")
            .tx_bytes
    };
    let quiet_bn_tx = bottleneck_tx(&quiet_mid);
    let cross_bn_tx = bottleneck_tx(&cross_mid);
    assert!(
        cross_bn_tx > quiet_bn_tx,
        "shared bottleneck switch tx_bytes must grow with cross traffic: cross={cross_bn_tx}, quiet={quiet_bn_tx}"
    );
    let FlowGeneratorKind::Hpcc(g_quiet) = quiet_mid.host_states[0].generators[0].kind else {
        panic!("expected Hpcc");
    };
    let FlowGeneratorKind::Hpcc(g_cross) = cross_mid.host_states[0].generators[0].kind else {
        panic!("expected Hpcc");
    };
    assert!(
        g_cross.window_bytes < g_quiet.window_bytes,
        "cross traffic must drive a smaller HPCC window: cross={}, quiet={}",
        g_cross.window_bytes,
        g_quiet.window_bytes
    );

    // 2. Checkpoint validation refusals on corrupted HPCC state.
    let cut = assert_scalar_cpu_identical(&quiet_img, Some(5_500));
    let valid_ckpt = checkpoint_from(&quiet_img, &cut);
    validate(&valid_ckpt, Backend::Scalar).expect("clean checkpoint validates");

    // 2a. Corrupt current_rate_bps != rate_from_window(config, window_bytes).
    let mut bad_rate = valid_ckpt.clone();
    if let FlowGeneratorKind::Hpcc(ref mut g) = bad_rate.host_states[0].generators[0].kind {
        g.current_rate_bps -= 1;
    }
    assert!(
        validate(&bad_rate, Backend::Scalar).is_err(),
        "stale current_rate_bps must be refused"
    );

    // 2b. Corrupt window_bytes above W_max.
    let mut bad_win = valid_ckpt.clone();
    if let FlowGeneratorKind::Hpcc(ref mut g) = bad_win.host_states[0].generators[0].kind {
        g.window_bytes = u64::MAX;
    }
    assert!(
        validate(&bad_win, Backend::Scalar).is_err(),
        "window_bytes > W_max must be refused"
    );

    // 2c. Drop a live_int record from a host or switch that currently owns one.
    let mut missing_int = valid_ckpt.clone();
    let mut removed = false;
    for host in &mut missing_int.host_states {
        if let Some(h) = host.hpcc_state_mut() {
            if !h.live_int.is_empty() {
                h.live_int.pop();
                removed = true;
                break;
            }
        }
    }
    if !removed {
        for sw in &mut missing_int.switch_states {
            for q in &mut sw.queues {
                if let Some(i) = q.int_state_mut() {
                    if !i.live_int.is_empty() {
                        i.live_int.pop();
                        removed = true;
                        break;
                    }
                }
            }
        }
    }
    assert!(
        removed,
        "cut at 5500ns should hold at least one live_int record"
    );
    assert!(
        validate(&missing_int, Backend::Scalar).is_err(),
        "missing live_int record must be refused"
    );

    // 2d. Corrupt hop count of a live_int record.
    let mut bad_hops = valid_ckpt.clone();
    for host in &mut bad_hops.host_states {
        if let Some(h) = host.hpcc_state_mut() {
            if let Some(rec) = h.live_int.first_mut() {
                rec.hops.pop();
            }
        }
    }
    for sw in &mut bad_hops.switch_states {
        for q in &mut sw.queues {
            if let Some(i) = q.int_state_mut() {
                if let Some(rec) = i.live_int.first_mut() {
                    rec.hops.pop();
                }
            }
        }
    }
    assert!(
        validate(&bad_hops, Backend::Scalar).is_err(),
        "truncated INT prefix must be refused"
    );

    // 2e. The timer token of a sender is an empty, unmarked HPCC token.
    let FlowGeneratorKind::Hpcc(sender) = valid_ckpt.host_states[0].generators[0].kind else {
        panic!("expected Hpcc");
    };
    let changes: [fn(&mut PacketDescriptor); 3] = [
        |token| token.kind = PacketKind::RocePacingTimer,
        |token| token.size_bytes = 1,
        |token| token.ecn_marked = true,
    ];
    for change in changes {
        let mut bad_token = valid_ckpt.clone();
        let token = bad_token
            .initial_packets
            .iter_mut()
            .find(|packet| packet.id == sender.pacing_timer_payload)
            .expect("the token is resident");
        change(token);
        assert_eq!(
            validate(&bad_token, Backend::Scalar)
                .expect_err("a wrong token must be refused")
                .to_string(),
            "flow FlowId(0) HPCC has an invalid HpccPacingTimer token packet"
        );
    }

    // 2f. A reply names a packet boundary that the receiver has reached.
    let mut bad_reply = (1..60)
        .map(|step| run_scalar(&quiet_img, Some(step * 1000)).expect("the prefix runs"))
        .map(|cut| checkpoint_from(&quiet_img, &cut))
        .find(|image| {
            image.initial_packets.iter().any(
                |packet| matches!(packet.kind, PacketKind::HpccAck(header) if header.acknowledgment > 1),
            )
        })
        .expect("a reply is in flight at some cut");
    validate(&bad_reply, Backend::Scalar).expect("the cut validates");
    let (id, header) = bad_reply
        .initial_packets
        .iter_mut()
        .find_map(|packet| match &mut packet.kind {
            PacketKind::HpccAck(header) if header.acknowledgment > 1 => Some((packet.id, header)),
            _ => None,
        })
        .expect("the reply");
    header.acknowledgment -= 1;
    assert_eq!(
        validate(&bad_reply, Backend::Scalar)
            .expect_err("a reply between two boundaries must be refused")
            .to_string(),
        format!(
            "HPCC feedback packet {id:?} of flow FlowId(0) violates frontier/wire-size invariants"
        )
    );

    // 2g. Move the next packet below the acknowledged data. A sender that is done would send again.
    let mut behind = checkpoint_from(&quiet_img, &quiet_mid);
    validate(&behind, Backend::Scalar).expect("checkpoint with acknowledged data validates");
    if let FlowGeneratorKind::Hpcc(ref mut g) = behind.host_states[0].generators[0].kind {
        assert!(g.snd_una > 0, "the cut must follow the first ACK");
        g.next_psn = 0;
    }
    let refusal = validate(&behind, Backend::Scalar).expect_err("next_psn < snd_una is refused");
    assert!(
        refusal
            .to_string()
            .contains("snd_una or next_psn out of range"),
        "{refusal}"
    );
}

/// HPCC runs over Go-Back-N. One queue pair cannot combine it with selective recovery, and one
/// image cannot hold an HPCC pair and a selective pair: no device module compiles both.
#[test]
fn hpcc_with_selective_recovery_is_refused() {
    let hpcc = fs::read_to_string("configs/roce/hpcc_int.toml").expect("read the HPCC config");
    let selective = "recovery = \"selective\"\nreorder_packets = 64\nretry_limit = 7\n";

    let same_pair = hpcc.replacen(
        "congestion_control = \"hpcc\"\n",
        &format!("congestion_control = \"hpcc\"\n{selective}"),
        1,
    );
    assert_ne!(same_pair, hpcc);
    let error = compile_toml("hpcc_selective_pair", &same_pair)
        .expect_err("an HPCC queue pair with selective recovery must be refused");
    assert!(
        error
            .to_string()
            .contains("HPCC requires Go-Back-N recovery"),
        "{error}"
    );

    let two_pairs = format!(
        "{hpcc}
[[flow]]
flow_type = \"RoCE\"
priority = 0
graph = [[2, 3]]

[flow.traffic]
initial_delay = 0.0
size = 20000
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = 1000, high = 1000 }}

[flow.traffic.roce]
congestion_control = \"none\"
retransmit_timeout_ns = 500000
{selective}"
    );
    let error = compile_toml("hpcc_selective_image", &two_pairs)
        .expect_err("an image with an HPCC pair and a selective pair must be refused");
    assert!(
        error
            .to_string()
            .contains("cannot combine HPCC with selective RoCE recovery"),
        "{error}"
    );
}

/// HPCC and Swift are two controllers. A queue pair has one, and an image cannot mix them, because
/// no kernel module or dispatch path compiles both.
#[test]
fn hpcc_with_swift_is_refused() {
    let hpcc = fs::read_to_string("configs/roce/hpcc_int.toml").expect("read the HPCC config");
    let swift = fs::read_to_string("configs/roce/swift_example.toml").expect("read Swift's");
    let flow = swift.find("[[flow]]").expect("the Swift config has a flow");
    let table = swift
        .find("[flow.traffic.swift]")
        .expect("the Swift config has its table");

    let both = hpcc.replacen(
        "[flow.traffic.hpcc]",
        &format!("{}\n[flow.traffic.hpcc]", &swift[table..]),
        1,
    );
    assert_ne!(both, hpcc);
    let error = compile_toml("hpcc_swift_pair", &both)
        .expect_err("a queue pair with both controller tables must be refused");
    assert!(
        error
            .to_string()
            .contains("`[flow.traffic.swift]` with `congestion_control = \"hpcc\"`"),
        "{error}"
    );

    let other = swift[flow..].replace("graph = [[0, 1]]", "graph = [[2, 3]]");
    assert_ne!(other, swift[flow..]);
    let error = compile_toml("hpcc_swift_image", &format!("{hpcc}\n{other}"))
        .expect_err("an image with an HPCC pair and a Swift pair must be refused");
    assert!(
        error.to_string().contains("cannot combine HPCC with Swift"),
        "{error}"
    );
}

/// Spraying admits a RoCE pair only with selective recovery, which HPCC does not support.
#[test]
fn hpcc_under_spraying_is_refused() {
    let text = r#"
seed = 26
duration = 0.0005

[topology]
category = "FatTree"

[topology.fat_tree]
k = 4
hosts_per_edge = 1

[routing]
policy = "Spray"
spray = "permute"

[switch]
port_rate = 100000000000
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "None"
propagation_ns = 100

[[flow]]
flow_type = "RoCE"
graph = [[0, 3]]

[flow.traffic]
initial_delay = 0.0
size = 8000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "hpcc"
retransmit_timeout_ns = 500000

[flow.traffic.hpcc]
base_rtt_ns = 10000
"#;
    compile_toml(
        "hpcc_static_fat_tree",
        &text.replace(
            "policy = \"Spray\"\nspray = \"permute\"",
            "policy = \"FatTreeEcmp\"",
        ),
    )
    .expect("the same scenario lowers with static routing");
    let error = compile_toml("hpcc_spray", text).expect_err("HPCC under spraying must be refused");
    assert!(
        error.to_string().contains("requires selective recovery"),
        "{error}"
    );
}
