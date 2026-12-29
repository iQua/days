//! Integration and semantic tests for Swift delay-based congestion control (R28).

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, Event, FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, HostState,
    MechanismTransitionRecord, ObservationMode, PacketDescriptor, PacketKind, RunResult, SWIFT_Q16,
    SimulationImage, SwiftTransitionKind, run_cpu, run_cpu_with_observations,
    run_scalar_with_observations, validate,
};

fn compile_str(name: &str, text: &str) -> Result<SimulationImage, days::scenario::CompileError> {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("swift_cc_{name}_{}.toml", std::process::id()));
    std::fs::write(&path, text).expect("write temp Swift config");
    let result = compile_config(&path);
    let _ = std::fs::remove_file(&path);
    result
}

fn repo_path(relative: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
fn assert_device_eq(label: &str, actual: &RunResult, expected: &RunResult) {
    let mut expected_no_diag = expected.clone();
    expected_no_diag.diagnostics = None;
    assert_eq!(actual, &expected_no_diag, "{label} RunResult mismatch");
}

fn assert_scalar_cpu_identical(image: &SimulationImage, mode: ObservationMode) -> RunResult {
    validate(image, Backend::Scalar).expect("Scalar validation accepts image");
    validate(image, Backend::Cpu { workers: 4 }).expect("CPU validation accepts image");
    let scalar = run_scalar_with_observations(image, None, mode).expect("Scalar run succeeds");
    let cpu1 = run_cpu_with_observations(
        image,
        None,
        CpuConfig {
            workers: 1,
            ..CpuConfig::default()
        },
        mode,
    )
    .expect("CPU-1 run succeeds");
    let cpu4 = run_cpu_with_observations(
        image,
        None,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
        mode,
    )
    .expect("CPU-4 run succeeds");
    assert_eq!(scalar, cpu1.result, "Scalar vs CPU-1 mismatch ({mode:?})");
    assert_eq!(scalar, cpu4.result, "Scalar vs CPU-4 mismatch ({mode:?})");

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        validate(image, Backend::Metal).expect("Metal validation accepts image");
        for streams_enabled in [true, false] {
            let metal = days_executor::run_metal_with_observations(
                image,
                None,
                days_executor::MetalConfig {
                    streams_enabled,
                    ..days_executor::MetalConfig::default()
                },
                mode,
            )
            .unwrap_or_else(|e| {
                panic!("Metal run failed (streams={streams_enabled}, {mode:?}): {e}")
            });
            assert_device_eq(
                &format!("Metal(streams={streams_enabled}, {mode:?})"),
                &metal.result,
                &scalar,
            );
        }
    }

    #[cfg(feature = "cuda")]
    {
        validate(image, Backend::Cuda).expect("CUDA validation accepts image");
        for streams_enabled in [true, false] {
            let cuda = days_executor::run_cuda_with_observations(
                image,
                None,
                days_executor::CudaConfig {
                    streams_enabled,
                    ..days_executor::CudaConfig::default()
                },
                mode,
            )
            .unwrap_or_else(|e| {
                panic!("CUDA run failed (streams={streams_enabled}, {mode:?}): {e}")
            });
            assert_device_eq(
                &format!("CUDA(streams={streams_enabled}, {mode:?})"),
                &cuda.result,
                &scalar,
            );
        }
    }

    scalar
}

fn cut_image(base: &SimulationImage, cut: &RunResult) -> SimulationImage {
    SimulationImage {
        host_states: cut.host_states.clone(),
        switch_states: cut.switch_states.clone(),
        initial_packets: cut.resident_packets.clone(),
        initial_events: cut.pending_events.clone(),
        ..base.clone()
    }
}

fn swift_records(result: &RunResult) -> Vec<days_executor::SwiftTransitionRecord> {
    result
        .diagnostics
        .as_ref()
        .expect("Full mode retains diagnostics")
        .mechanism_transitions
        .iter()
        .filter_map(|r| match r {
            MechanismTransitionRecord::Swift(rec) => Some(**rec),
            _ => None,
        })
        .collect()
}

#[cfg(target_pointer_width = "64")]
#[test]
fn swift_preserves_hot_struct_sizes() {
    assert_eq!(std::mem::size_of::<FlowGeneratorState>(), 344);
    assert_eq!(std::mem::size_of::<HostState>(), 208);
    assert_eq!(std::mem::size_of::<SimulationImage>(), 280);
    assert_eq!(std::mem::size_of::<RunResult>(), 432);
    assert_eq!(std::mem::size_of::<FlowDescriptor>(), 80);
    assert_eq!(std::mem::size_of::<PacketDescriptor>(), 64);
    assert_eq!(std::mem::size_of::<PacketKind>(), 32);
    assert_eq!(std::mem::size_of::<Event>(), 56);
    assert_eq!(std::mem::size_of::<MechanismTransitionRecord>(), 368);
}

#[test]
fn swift_example_completes_and_matches_scalar_and_cpu() {
    let image = compile_config(repo_path("configs/roce/swift_example.toml"))
        .expect("swift_example.toml must compile");
    let summary = assert_scalar_cpu_identical(&image, ObservationMode::Summary);
    let full = assert_scalar_cpu_identical(&image, ObservationMode::Full);
    assert_eq!(summary.host_states[0].generators[0].bytes_emitted, 16_000);
    assert_eq!(
        summary.host_states[0].generators[0].next_emission.status,
        days_executor::GeneratorStatus::Finished
    );
    assert_eq!(summary.host_states, full.host_states);
    assert_eq!(summary.switch_states, full.switch_states);
    assert!(!swift_records(&full).is_empty());
}

#[test]
fn swift_requires_an_ack_for_every_packet() {
    let example = include_str!("../configs/roce/swift_example.toml");
    let no_timer = example.replace("retransmit_timeout_ns = 50000", "retransmit_timeout_ns = 0");
    for text in [example, &no_timer] {
        for every in [2, 16, 0] {
            let input = text.replace(
                "ack_every_packets = 1",
                &format!("ack_every_packets = {every}"),
            );
            let error = compile_str("swift_ack", &input).unwrap_err().to_string();
            assert!(
                error.contains("Swift requires `ack_every_packets = 1`"),
                "{error}"
            );
        }
        let implicit = text.replace("ack_every_packets = 1\n", "");
        assert_eq!(
            compile_str("default_ack", &implicit).unwrap(),
            compile_str("single_ack", text).unwrap()
        );
    }
}

#[test]
fn swift_rejects_contradictory_and_invalid_configs() {
    let invalid_configs = [
        // flow_scale_ns > 0 with min_cwnd_packets == max_cwnd_packets
        r#"
seed = 1
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 16
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
[flow.traffic.swift]
base_target_ns = 2000
hop_ns = 100
flow_scale_ns = 500
min_cwnd_packets = 1
max_cwnd_packets = 1
initial_cwnd_packets = 1
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 8
rx_bytes = 8000
rx_service_gbps = 10
rx_target = 16
"#,
        // zero rx_service_gbps
        r#"
seed = 1
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 16
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
[flow.traffic.swift]
base_target_ns = 2000
hop_ns = 100
flow_scale_ns = 0
min_cwnd_packets = 1
max_cwnd_packets = 4
initial_cwnd_packets = 1
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 8
rx_bytes = 8000
rx_service_gbps = 0
rx_target = 16
"#,
        // rx_target = 0 (zero divisor on decrease)
        r#"
seed = 1
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 16
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
[flow.traffic.swift]
base_target_ns = 2000
hop_ns = 100
flow_scale_ns = 0
min_cwnd_packets = 1
max_cwnd_packets = 4
initial_cwnd_packets = 1
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 8
rx_bytes = 8000
rx_service_gbps = 10
rx_target = 0
"#,
        // Swift + DCQCN table conflict
        r#"
seed = 1
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 16
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
[flow.traffic.dcqcn]
max_rate_gbps = 10
[flow.traffic.swift]
base_target_ns = 2000
"#,
        // Swift + window_bytes conflict
        r#"
seed = 1
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 16
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
window_bytes = 4000
[flow.traffic.swift]
base_target_ns = 2000
"#,
        // max_cut = 1.0 (must be < 1)
        r#"
seed = 1
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 16
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
[flow.traffic.swift]
base_target_ns = 2000
max_cut = 1.0
"#,
    ];
    for (i, cfg) in invalid_configs.iter().enumerate() {
        let err = compile_str(&format!("invalid_{i}"), cfg)
            .expect_err(&format!("invalid Swift config #{i} must be rejected"));
        assert!(
            !err.to_string().contains("unknown field"),
            "config #{i} failed due to schema typo rather than semantic check: {err}"
        );
    }
}

/// Witness 1: Exact tie `smoothed_delay == target` takes the increase branch (`<=`),
/// whereas `smoothed_delay == target + 1` takes the decrease branch (`>`).
#[test]
fn swift_target_tie_increases_and_one_ns_over_decreases() {
    // 4 hops (h0 -> sw0 -> sw2 -> sw1 -> h1) at 10 Gbps (0 prop):
    // 1000B data = 800 ns/hop * 4 = 3200 ns; 64B ack = ceil(512/10) = 52 ns/hop * 4 = 208 ns.
    // Unloaded fabric delay = 3200 + 208 = 3408 ns (T3 == T2 since receiver egress is idle).
    // With hop_ns = 100, forward_hops = 4, flow_scale_ns = 0:
    //   base_target_ns = 3008 -> target = 3408 == fabric_delay -> MUST INCREASE!
    //   base_target_ns = 3007 -> target = 3407 <  fabric_delay -> MUST DECREASE!
    let make = |base_target_ns: u64| {
        format!(
            r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = {base_target_ns}
hop_ns = 100
flow_scale_ns = 0
min_cwnd_packets = 0.1
max_cwnd_packets = 16
initial_cwnd_packets = 2
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 64
rx_bytes = 64000
rx_service_gbps = 100
rx_target = 31
"#
        )
    };
    let tie_img = compile_str("tie", &make(3008)).unwrap();
    let tie_res = assert_scalar_cpu_identical(&tie_img, ObservationMode::Full);
    let first_tie_ack = swift_records(&tie_res)
        .into_iter()
        .find(|r| r.kind == SwiftTransitionKind::Ack)
        .expect("must have at least one Ack");
    assert_eq!(first_tie_ack.fabric_delay_ns, Some(3408));
    assert!(
        first_tie_ack.fcwnd_after_q16 > first_tie_ack.fcwnd_before_q16,
        "exact target tie must increase fcwnd: {first_tie_ack:?}"
    );

    let over_img = compile_str("over", &make(3007)).unwrap();
    let over_res = assert_scalar_cpu_identical(&over_img, ObservationMode::Full);
    let first_over_ack = swift_records(&over_res)
        .into_iter()
        .find(|r| r.kind == SwiftTransitionKind::Ack)
        .expect("must have at least one Ack");
    assert_eq!(first_over_ack.fabric_delay_ns, Some(3408));
    assert!(
        first_over_ack.fcwnd_after_q16 < first_over_ack.fcwnd_before_q16,
        "1 ns above target must decrease fcwnd: {first_over_ack:?}"
    );
}

/// Witness 2: Two high-delay ACKs arriving within one RTT cut `fcwnd` only once (fabric RTT guard).
#[test]
fn swift_fabric_rtt_guard_blocks_second_cut_within_one_rtt() {
    // initial_cwnd = 4 sends 4 packets back-to-back at t=0.
    // All 4 ACKs arrive well within 1 RTT of the first ACK; target is 500 ns (< 1704 ns).
    // First ACK cuts fcwnd and sets fabric_marker = now; second ACK arrives ~800 ns later (< RTT ~1704 ns)
    // and MUST NOT cut fcwnd again!
    let cfg = r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 8000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = 300
hop_ns = 100
flow_scale_ns = 0
min_cwnd_packets = 0.1
max_cwnd_packets = 16
initial_cwnd_packets = 4
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 64
rx_bytes = 64000
rx_service_gbps = 100
rx_target = 31
"#;
    let image = compile_str("rtt_guard", cfg).unwrap();
    let full = assert_scalar_cpu_identical(&image, ObservationMode::Full);
    let acks: Vec<_> = swift_records(&full)
        .into_iter()
        .filter(|r| r.kind == SwiftTransitionKind::Ack)
        .collect();
    assert!(acks.len() >= 2);
    assert!(
        acks[0].fcwnd_after_q16 < acks[0].fcwnd_before_q16,
        "first over-target ACK must cut fcwnd"
    );
    assert!(
        acks[1].key.time_ns - acks[0].key.time_ns < acks[1].rtt_ns.unwrap(),
        "second ACK must arrive within one RTT of first cut"
    );
    assert_eq!(
        acks[1].fcwnd_after_q16,
        acks[1].fcwnd_before_q16,
        "fabric RTT guard must prevent a second cut within one RTT: {:?}",
        &acks[..2]
    );
}

/// Witness 3: Receiver pool pressure raises quantized `rx_buffer_level >= rx_target` (cutting
/// `ncwnd`) and pool exhaustion emits `SwiftResourceNack` (cutting `ncwnd` by `max_cut`).
#[test]
fn swift_receiver_pool_pressure_and_resource_nack() {
    // Slow receiver drain (`rx_service_gbps = 1`, 8000 ns per 1000B pkt) and tiny pool
    // (`rx_packets = 2`, `rx_target = 8`) with `initial_cwnd = 4` -> packets 1 & 2 fill the pool,
    // packet 3 hits pool exhaustion and emits SwiftResourceNack, drain timers release reservations,
    // and the flow still completes cleanly!
    let cfg = r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.005
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 6000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = 50000
hop_ns = 1000
flow_scale_ns = 0
min_cwnd_packets = 0.5
max_cwnd_packets = 16
initial_cwnd_packets = 4
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 2
rx_bytes = 2000
rx_service_gbps = 1
rx_target = 8
"#;
    let image = compile_str("rx_pressure", cfg).unwrap();
    let full = assert_scalar_cpu_identical(&image, ObservationMode::Full);
    let recs = swift_records(&full);
    let rnacks: Vec<_> = recs
        .iter()
        .filter(|r| r.kind == SwiftTransitionKind::ResourceNack)
        .collect();
    let drains: Vec<_> = recs
        .iter()
        .filter(|r| r.kind == SwiftTransitionKind::Drain)
        .collect();
    assert!(
        !rnacks.is_empty(),
        "must observe SwiftResourceNack under pool exhaustion"
    );
    assert!(
        !drains.is_empty(),
        "must observe receiver pool Drain events"
    );
    assert!(
        rnacks
            .iter()
            .any(|r| r.ncwnd_after_q16 < r.ncwnd_before_q16),
        "ResourceNack must cut ncwnd"
    );
    assert_eq!(full.host_states[0].generators[0].bytes_emitted, 6_000);
    assert_eq!(
        full.host_states[0].generators[0].next_emission.status,
        days_executor::GeneratorStatus::Finished
    );
    let rx = &full.host_states[1]
        .swift_receivers
        .as_ref()
        .unwrap()
        .receivers[0];
    assert_eq!(
        rx.used_packets, 0,
        "all reservations must drain by completion"
    );
    assert_eq!(rx.used_bytes, 0);
}

/// Witness 4: Fractional window (`cwnd < 1`) enforces `inter_packet_gap_ns = ceil(rtt / cwnd)`.
#[test]
fn swift_fractional_window_enforces_inter_packet_gap() {
    // initial_cwnd = 0.5 (Q16 = 32768), target = 100 ns (< fabric delay ~1704 ns),
    // min_cwnd = 0.25 -> after first ACK, cwnd stays < 1 and IPG = ceil(rtt * 65536 / cwnd) > rtt!
    let cfg = r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.005
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = 100
hop_ns = 0
flow_scale_ns = 0
min_cwnd_packets = 0.25
max_cwnd_packets = 4
initial_cwnd_packets = 0.5
ai = 0.05
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 16
rx_bytes = 16000
rx_service_gbps = 100
rx_target = 31
"#;
    let image = compile_str("fractional", cfg).unwrap();
    let full = assert_scalar_cpu_identical(&image, ObservationMode::Full);
    let recs = swift_records(&full);
    let acks: Vec<_> = recs
        .iter()
        .filter(|r| r.kind == SwiftTransitionKind::Ack)
        .collect();
    let paces: Vec<_> = recs
        .iter()
        .filter(|r| r.kind == SwiftTransitionKind::Frame)
        .collect();
    assert!(acks[0].fcwnd_after_q16 < SWIFT_Q16);
    assert!(
        acks[0].inter_packet_gap_ns > acks[0].rtt_ns.unwrap(),
        "sub-unity cwnd must set inter_packet_gap_ns > rtt_ns: {:?}",
        acks[0]
    );
    assert!(paces.len() >= 2);
    assert!(
        paces[1].key.time_ns - paces[0].key.time_ns >= acks[0].inter_packet_gap_ns,
        "second send must wait at least inter_packet_gap_ns after first send"
    );
}

/// Witness 5: Cut/restart byte-identity at intermediate horizons and invalid-cut refusals.
#[test]
fn swift_cut_restart_is_byte_identical_and_rejects_corrupt_cuts() {
    let cfg = r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.005
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 10000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = 5000
hop_ns = 100
flow_scale_ns = 1000
min_cwnd_packets = 0.25
max_cwnd_packets = 16
initial_cwnd_packets = 4
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 0.5
rx_packets = 3
rx_bytes = 3000
rx_service_gbps = 2
rx_target = 12
"#;
    let base = compile_str("cut_restart", cfg).unwrap();
    let whole = assert_scalar_cpu_identical(&base, ObservationMode::Summary);

    // Cut across multiple active timestamps (in-flight data, queued replies, active drain ring,
    // armed RTO, armed pacing timer).
    for horizon in [850_u64, 1_750, 3_500, 7_000, 15_000] {
        let prefix = run_scalar_with_observations(&base, Some(horizon), ObservationMode::Summary)
            .expect("prefix run succeeds");
        let resumed_img = cut_image(&base, &prefix);
        validate(&resumed_img, Backend::Scalar).expect("cut image must validate");
        validate(&resumed_img, Backend::Cpu { workers: 4 }).expect("CPU validates cut");
        let suffix = run_scalar_with_observations(&resumed_img, None, ObservationMode::Summary)
            .expect("suffix run succeeds");
        let suffix_cpu = run_cpu(
            &resumed_img,
            None,
            CpuConfig {
                workers: 4,
                ..CpuConfig::default()
            },
        )
        .expect("CPU suffix succeeds");
        assert_eq!(
            suffix, suffix_cpu.result,
            "horizon {horizon}: Scalar vs CPU"
        );
        assert_eq!(
            suffix.host_states, whole.host_states,
            "horizon {horizon}: host_states"
        );
        assert_eq!(
            suffix.switch_states, whole.switch_states,
            "horizon {horizon}: switch_states"
        );
        assert_eq!(
            suffix.resident_packets, whole.resident_packets,
            "horizon {horizon}: resident_packets"
        );
        assert_eq!(
            suffix.pending_events, whole.pending_events,
            "horizon {horizon}: pending_events"
        );
    }

    // Corrupt cut checks: unstamped in-flight packet, corrupted ring used_bytes, out-of-range fcwnd.
    let prefix =
        run_scalar_with_observations(&base, Some(3_500), ObservationMode::Summary).unwrap();
    let valid_cut = cut_image(&base, &prefix);

    let mut bad_fcwnd = valid_cut.clone();
    if let FlowGeneratorKind::Swift(ref mut s) = bad_fcwnd.host_states[0].generators[0].kind {
        s.fcwnd_q16 = s.min_cwnd_q16 - 1;
    }
    assert!(validate(&bad_fcwnd, Backend::Scalar).is_err());

    // The timer token of a sender is an empty, unmarked Swift token.
    let FlowGeneratorKind::Swift(sender) = valid_cut.host_states[0].generators[0].kind else {
        panic!("expected Swift");
    };
    let changes: [fn(&mut PacketDescriptor); 3] = [
        |token| token.kind = PacketKind::RocePacingTimer,
        |token| token.size_bytes = 1,
        |token| token.ecn_marked = true,
    ];
    for change in changes {
        let mut bad_token = valid_cut.clone();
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
            "flow FlowId(0) Swift queue pair pacing timer token is inconsistent"
        );
    }

    let mut bad_ipg = valid_cut.clone();
    if let FlowGeneratorKind::Swift(ref mut s) = bad_ipg.host_states[0].generators[0].kind {
        s.fcwnd_q16 = SWIFT_Q16 * 2;
        s.ncwnd_q16 = SWIFT_Q16 * 2;
        s.inter_packet_gap_ns = 100;
    }
    assert!(validate(&bad_ipg, Backend::Scalar).is_err());

    let mut bad_ring = valid_cut.clone();
    bad_ring.host_states[1]
        .swift_receivers
        .as_mut()
        .unwrap()
        .receivers[0]
        .used_bytes += 1;
    assert!(validate(&bad_ring, Backend::Scalar).is_err());

    let mut unstamped = valid_cut.clone();
    let mut mutated = false;
    for p in &mut unstamped.initial_packets {
        if let PacketKind::SwiftData(ref mut h) = p.kind {
            if h.departed {
                h.departed = false;
                mutated = true;
                break;
            }
        }
    }
    if mutated {
        assert!(validate(&unstamped, Backend::Scalar).is_err());
    }
}

/// Witness 6: Coexistence on one fabric with DCQCN, fixed-rate RoCE, and TCP.
#[test]
fn swift_coexists_with_dcqcn_fixed_rate_roce_and_tcp() {
    let cfg = r#"
seed = 28
edges = [[0, 4], [1, 4], [2, 4], [3, 4], [4, 5]]
hosts = [0, 1, 2, 3, 5]
duration = 0.005

[switch]
port_rate = 10000000000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 5]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
[flow.traffic.swift]
base_target_ns = 3000
hop_ns = 200
flow_scale_ns = 1000
min_cwnd_packets = 0.25
max_cwnd_packets = 16
initial_cwnd_packets = 2
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 0.5
rx_packets = 16
rx_bytes = 16000
rx_service_gbps = 10
rx_target = 16

[[flow]]
flow_type = "RoCE"
priority = 1
graph = [[1, 5]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "dcqcn"
retransmit_timeout_ns = 100000
[flow.traffic.dcqcn]
max_rate_gbps = 10

[[flow]]
flow_type = "RoCE"
priority = 2
graph = [[2, 5]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "none"
retransmit_timeout_ns = 100000

[[flow]]
flow_type = "TCP"
priority = 3
graph = [[3, 5]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.tcp]
cc_algorithm = "TCPCubic"
"#;
    let image = compile_str("coexist", cfg).unwrap();
    let summary = assert_scalar_cpu_identical(&image, ObservationMode::Summary);
    let full = assert_scalar_cpu_identical(&image, ObservationMode::Full);
    assert_eq!(summary.host_states, full.host_states);
    for (host_idx, host) in summary.host_states.iter().enumerate().take(4) {
        assert_eq!(
            host.generators[0].next_emission.status,
            days_executor::GeneratorStatus::Finished,
            "host {host_idx} flow must complete"
        );
    }
}

/// Witness 7: Loss triggers RetransmissionTimeout (1st halves fcwnd & doubles RTO; repeated loss
/// reaches retransmit_count >= 5 and resets fcwnd to min_cwnd_q16).
#[test]
fn swift_timeout_halves_and_resets_after_five_consecutive_timeouts() {
    // Tiny switch capacity = 1 with two competing Swift flows causes tail drops and timeouts.
    let cfg = r#"
seed = 28
edges = [[0, 2], [1, 2], [2, 3]]
hosts = [0, 1, 3]
duration = 0.005

[switch]
port_rate = 10000000000
capacity = 1
discipline = "FIFO"
drop = "TailDrop"

[[flow]]
flow_type = "RoCE"
graph = [[0, 3]]
[flow.traffic]
initial_delay = 0.0
size = 8000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 20000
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

[[flow]]
flow_type = "RoCE"
graph = [[1, 3]]
[flow.traffic]
initial_delay = 0.0
size = 8000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 20000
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
    let image = compile_str("loss_rto", cfg).unwrap();
    let full = assert_scalar_cpu_identical(&image, ObservationMode::Full);
    let recs = swift_records(&full);
    assert!(
        recs.iter()
            .any(|r| r.kind == SwiftTransitionKind::Timeout || r.kind == SwiftTransitionKind::Nack),
        "tail drop must trigger NACK or Timeout recovery"
    );
    for (host_idx, host) in full.host_states.iter().enumerate().take(2) {
        assert_eq!(
            host.generators[0].next_emission.status,
            days_executor::GeneratorStatus::Finished,
            "host {host_idx} flow must recover and finish"
        );
    }

    // Direct unit check on consecutive timeouts 1..=5 against exact Falcon §10.3.2 rule.
    let mut sender = match image.host_states[0].generators[0].kind {
        FlowGeneratorKind::Swift(s) => s,
        _ => unreachable!(),
    };
    sender.fcwnd_q16 = 8 * SWIFT_Q16;
    sender.ncwnd_q16 = 8 * SWIFT_Q16;
    sender.next_psn = 4000;
    sender.snd_una = 0;
    sender.rto_ns = 20_000;
    sender.rto_deadline_ns = 20_000;
    sender.smoothed_rtt_ns = 15_000;
    sender.has_sample = true;
    // Timeout #1: cuts fcwnd by max_cut (leaving ncwnd untouched per Falcon §10.3.2),
    // updates rto_ns = max(min_rto_ns, 2 * smoothed_rtt_ns) = 30_000.
    days_executor::swift::on_timeout(&mut sender, 20_000).unwrap();
    assert_eq!(sender.retransmit_count, 1);
    assert_eq!(sender.fcwnd_q16, 4 * SWIFT_Q16);
    assert_eq!(sender.ncwnd_q16, 8 * SWIFT_Q16);
    assert_eq!(sender.rto_ns, 30_000);
    assert_eq!((sender.next_psn, sender.rto_deadline_ns), (0, 0));
    // Timeouts #2, #3, #4: keep fcwnd unchanged. The packet sent again starts the timer.
    let mut now = 50_000;
    let mut expire = |sender: &mut days_executor::SwiftGenerator| {
        let (_, timer) = days_executor::swift::emit(sender, &mut 4000, &mut 4, now).unwrap();
        assert_eq!(timer, Some(now + 30_000));
        now += 30_000;
        days_executor::swift::on_timeout(sender, now).unwrap();
        now += 1_000;
    };
    for expected_cnt in 2..=4 {
        expire(&mut sender);
        assert_eq!(sender.retransmit_count, expected_cnt);
        assert_eq!(sender.fcwnd_q16, 4 * SWIFT_Q16);
        assert_eq!(sender.rto_ns, 30_000);
    }
    // Timeout #5 (SWIFT_RETRANSMIT_LIMIT): resets fcwnd to min_cwnd_q16!
    expire(&mut sender);
    assert_eq!(sender.retransmit_count, 5);
    assert_eq!(sender.fcwnd_q16, sender.min_cwnd_q16);
}

/// Falcon §9: the retransmission timer starts when the packet leaves. With a window below one
/// packet, the gap before the packet is sent again is longer than the timeout. In that gap nothing is
/// on its way, so there is no second timeout.
#[test]
fn swift_has_no_timeout_while_nothing_is_on_its_way() {
    let mut cfg = String::from(
        r#"
seed = 28
edges = [[0, 3], [1, 3], [2, 3], [3, 4]]
hosts = [0, 1, 2, 4]
duration = 0.01
[switch]
port_rate = 10000000000
capacity = 1
discipline = "FIFO"
drop = "TailDrop"
"#,
    );
    for sender in 0..3 {
        cfg.push_str(&format!(
            r#"
[[flow]]
flow_type = "RoCE"
graph = [[{sender}, 4]]
[flow.traffic]
initial_delay = 0.0
size = 40000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 5000
[flow.traffic.swift]
base_target_ns = 100
hop_ns = 0
min_cwnd_packets = 0.125
max_cwnd_packets = 4
initial_cwnd_packets = 4
ai = 0.001
"#
        ));
    }
    let image = compile_str("gap_beyond_timeout", &cfg).unwrap();
    let full = assert_scalar_cpu_identical(&image, ObservationMode::Full);
    assert!(full.pending_events.is_empty());
    let mut on_its_way = [false; 3];
    let mut timeouts = 0;
    let mut waited = false;
    for record in swift_records(&full) {
        let flow = record.flow.0 as usize;
        match record.kind {
            SwiftTransitionKind::Frame => on_its_way[flow] = true,
            SwiftTransitionKind::Timeout => {
                timeouts += 1;
                waited |= record.inter_packet_gap_ns > 5000;
                assert!(
                    on_its_way[flow],
                    "flow {flow} times out at {} ns with nothing on its way",
                    record.key.time_ns
                );
                on_its_way[flow] = false;
            }
            _ => {}
        }
    }
    assert!(timeouts > 0, "the short queue must drop a packet");
    assert!(waited, "a gap must be longer than the timeout");
}

/// Kumar et al., Algorithm 1, lines 22-24, and Falcon §10.3.2: a loss that a NACK reports cuts the
/// window, at most once per RTT. In this incast the buffer drains in less than the target delay, so
/// the measured delay alone does not stop the losses (1,299 drops without the cut).
#[test]
fn swift_cuts_its_window_when_a_nack_reports_a_loss() {
    let mut cfg = String::from(
        r#"
seed = 41
edges = [[0, 9], [1, 9], [2, 9], [3, 9], [4, 9], [5, 9], [6, 9], [7, 9], [8, 9]]
hosts = [0, 1, 2, 3, 4, 5, 6, 7, 8]
duration = 0.5
[switch]
port_rate = 100000000000
capacity = 200
discipline = "FIFO"
drop = "TailDrop"
[link]
propagation_ns = 1000
"#,
    );
    for sender in 0..8 {
        cfg.push_str(&format!(
            r#"
[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[{sender}, 8]]
[flow.traffic]
initial_delay = {sender}e-6
size = 10000000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 1000000
[flow.traffic.swift]
"#
        ));
    }
    let image = compile_str("incast_nack", &cfg).unwrap();
    let run = assert_scalar_cpu_identical(&image, ObservationMode::Summary);
    assert!(run.pending_events.is_empty());
    let drops = run.summary.dropped_packets;
    assert!(
        (1..=400).contains(&drops),
        "a NACK must cut the window: {drops} packets dropped"
    );
}

/// The RTT that the NACK measured decides whether the last cut is an RTT ago. Here the RTT falls
/// (sample below the average) and the last cut is long ago, so the NACK cuts.
#[test]
fn swift_nack_cuts_while_the_rtt_is_falling() {
    use days_executor::{SwiftAckHeader, SwiftFeedbackKind, swift};
    let image = compile_config(repo_path("configs/roce/swift_example.toml")).unwrap();
    let FlowGeneratorKind::Swift(mut sender) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    let w_max = sender.max_cwnd_packets * SWIFT_Q16;
    let table = swift::build_scale_table(sender.min_cwnd_q16, w_max, sender.flow_scale_ns);
    sender.ema_q16 = SWIFT_Q16 as u32 / 2;
    sender.has_sample = true;
    sender.smoothed_rtt_ns = 2_600;
    sender.smoothed_delay_ns = 2_600;
    sender.fcwnd_q16 = 8 * SWIFT_Q16;
    sender.ncwnd_q16 = 16 * SWIFT_Q16;
    sender.next_psn = 4_000;
    sender.rto_deadline_ns = 120_000;
    let now = 100_000;
    // RTT 2,000 ns; a gap at the first byte that is not acknowledged.
    let nack = |sender: &mut _, now: u64| {
        let header = SwiftAckHeader {
            acknowledgment: 0,
            t1_ns: now - 2_000,
            meta: swift::pack_ack_meta(0, 0, true),
        };
        swift::on_feedback(sender, 4_000, &table, SwiftFeedbackKind::Nack, header, now).unwrap();
    };
    nack(&mut sender, now);
    assert!(
        sender.smoothed_rtt_ns > 2_000,
        "the sample is below the average"
    );
    assert_eq!(sender.fcwnd_q16, 4 * SWIFT_Q16);
    assert_eq!(sender.fabric_marker_ns, now);
    // A second NACK within the RTT does not cut again.
    nack(&mut sender, now + 1_999);
    assert_eq!(sender.fcwnd_q16, 4 * SWIFT_Q16);
}

/// Witness 8: Positive `flow_scale_ns` shifts the delay target according to the exact quantized
/// inverse-sqrt table across Scalar, CPU, Metal, and CUDA.
#[test]
fn swift_positive_flow_scale_shifts_target_and_matches_all_backends() {
    // Unloaded 4-hop delay is 3408 ns. Set base_target = 2608, hop_ns = 100 (400 ns) -> base+hop = 3008.
    // With flow_scale_ns = 1000, min_cwnd = 1, max_cwnd = 16:
    //   At initial_cwnd = 1 (w_min): flow_adder = 1000 -> target = 4008 >= 3408 -> INCREASES!
    //   At initial_cwnd = 16 (w_max): flow_adder = 0   -> target = 3008 <  3408 -> DECREASES!
    let make = |initial_cwnd: u64| {
        format!(
            r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.001
[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 50000
ack_every_packets = 1
ack_size_bytes = 64
[flow.traffic.swift]
base_target_ns = 2608
hop_ns = 100
flow_scale_ns = 1000
min_cwnd_packets = 1
max_cwnd_packets = 16
initial_cwnd_packets = {initial_cwnd}
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 1
rx_packets = 64
rx_bytes = 64000
rx_service_gbps = 100
rx_target = 31
"#
        )
    };
    let at_min = compile_str("scale_min", &make(1)).unwrap();
    let res_min = assert_scalar_cpu_identical(&at_min, ObservationMode::Full);
    let first_min = swift_records(&res_min)
        .into_iter()
        .find(|r| r.kind == SwiftTransitionKind::Ack)
        .expect("min scale ACK");
    assert!(
        first_min.fcwnd_after_q16 > first_min.fcwnd_before_q16,
        "at w_min, flow_adder = flow_scale_ns must raise target above 3408 ns: {first_min:?}"
    );

    let at_max = compile_str("scale_max", &make(16)).unwrap();
    let res_max = assert_scalar_cpu_identical(&at_max, ObservationMode::Full);
    let first_max = swift_records(&res_max)
        .into_iter()
        .find(|r| r.kind == SwiftTransitionKind::Ack)
        .expect("max scale ACK");
    assert!(
        first_max.fcwnd_after_q16 < first_max.fcwnd_before_q16,
        "at w_max, flow_adder = 0 leaves target below 3408 ns and cuts fcwnd: {first_max:?}"
    );
}

/// Witness 9: Swift under host-link PFC pause/resume and hop-by-hop credits matches all backends.
#[test]
fn swift_with_pfc_and_credit_matches_all_backends() {
    let pfc_cfg = r#"
seed = 28
edges = [[0, 2], [1, 2], [2, 3]]
hosts = [0, 1, 3]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"

[link.pfc]
xoff = [0, 0, 0, 2000, 0, 0, 0, 0]
xon = [0, 0, 0, 1000, 0, 0, 0, 0]
pause_quanta = [0, 0, 0, 1, 0, 0, 0, 0]
buffer_capacity = [0, 0, 0, 100000, 0, 0, 0, 0]

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 3]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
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

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 3]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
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
    let pfc_img = compile_str("swift_pfc", pfc_cfg).expect("Swift+PFC config must compile");
    let pfc_res = assert_scalar_cpu_identical(&pfc_img, ObservationMode::Summary);
    let pfc_full = assert_scalar_cpu_identical(&pfc_img, ObservationMode::Full);
    assert_eq!(pfc_res.host_states, pfc_full.host_states);

    let credit_cfg = r#"
seed = 28
edges = [[0, 2], [1, 2], [2, 3]]
hosts = [0, 1, 3]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"

[link.credit]
initial_credits = 2
unit_bytes = 1000
coalesce_units = 1

[[flow]]
flow_type = "RoCE"
graph = [[0, 3]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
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

[[flow]]
flow_type = "RoCE"
graph = [[1, 3]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
retransmit_timeout_ns = 100000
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
    let credit_img =
        compile_str("swift_credit", credit_cfg).expect("Swift+Credit config must compile");
    let credit_res = assert_scalar_cpu_identical(&credit_img, ObservationMode::Summary);
    let credit_full = assert_scalar_cpu_identical(&credit_img, ObservationMode::Full);
    assert_eq!(credit_res.host_states, credit_full.host_states);
}

#[test]
fn swift_split_priority_pfc_identity() {
    // Data travels on lossless PFC priority 3 while Swift ACK/NACK/ResourceNack travel on
    // separate feedback_priority = 0, exercising FlowDescriptor::packet_priority and
    // cross-backend PFC + Swift pause/resume + pool pressure byte-identity.
    let cfg = r#"
seed = 28
edges = [[0, 2], [1, 2], [2, 3]]
hosts = [0, 1, 3]
duration = 0.005

[switch]
port_rate = 10000000000
capacity = 64
discipline = "SP"
drop = "TailDrop"

[link]
mode = "Pfc"

[link.pfc]
host_links = true
xoff = [0, 0, 0, 2000, 0, 0, 0, 0]
xon = [0, 0, 0, 1000, 0, 0, 0, 0]
pause_quanta = [0, 0, 0, 1, 0, 0, 0, 0]
buffer_capacity = [0, 0, 0, 100000, 0, 0, 0, 0]

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 3]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
feedback_priority = 0
retransmit_timeout_ns = 100000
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
rx_packets = 3
rx_bytes = 3000
rx_service_gbps = 2
rx_target = 12

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 3]]
[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
feedback_priority = 0
retransmit_timeout_ns = 100000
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
rx_packets = 3
rx_bytes = 3000
rx_service_gbps = 2
rx_target = 12
"#;
    let img = compile_str("swift_split_pfc", cfg).expect("split-priority Swift+PFC must compile");
    let summary = assert_scalar_cpu_identical(&img, ObservationMode::Summary);
    let full = assert_scalar_cpu_identical(&img, ObservationMode::Full);
    assert_eq!(summary.host_states, full.host_states);
    assert_eq!(summary.switch_states, full.switch_states);
    assert_eq!(summary.host_states[0].generators[0].bytes_emitted, 16_000);
    assert_eq!(summary.host_states[1].generators[0].bytes_emitted, 16_000);
    // Also verify intermediate cut/restart under split-priority PFC.
    let prefix = run_scalar_with_observations(&img, Some(6_000), ObservationMode::Summary).unwrap();
    let cut = cut_image(&img, &prefix);
    let suffix = assert_scalar_cpu_identical(&cut, ObservationMode::Summary);
    assert_eq!(suffix.host_states, summary.host_states);
    assert_eq!(suffix.switch_states, summary.switch_states);
}

/// Witness 10: Swift and R25 selective recovery coexist in the same image and on the same host
/// (plain, PFC, and credit modes, exercising CUDA modules 10 and 11 and Metal `DAYS_SELECTIVE` +
/// `DAYS_SWIFT`), while combining both on the same flow is refused.
#[test]
fn swift_coexists_with_selective_roce_and_refuses_same_flow() {
    let bad_same_flow = r#"
seed = 28
edges = [[0, 2], [2, 1]]
hosts = [0, 1]
duration = 0.002

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 8000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.roce]
congestion_control = "swift"
recovery = "selective"
reorder_packets = 64
retry_limit = 5
retransmit_timeout_ns = 50000
ack_size_bytes = 64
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
    let err = compile_str("swift_selective_same_flow", bad_same_flow)
        .expect_err("combining Swift and selective recovery on one flow must be refused");
    assert!(
        err.to_string().contains("selective") && err.to_string().contains("swift"),
        "unexpected error: {err}"
    );

    let make_coexist = |link_section: &str, capacity: u64| {
        format!(
            r#"
seed = 28
edges = [[0, 2], [1, 2], [2, 3]]
hosts = [0, 1, 3]
duration = 0.005

[switch]
port_rate = 10000000000
capacity = {capacity}
discipline = "FIFO"
drop = "TailDrop"

{link_section}

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 3]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "swift"
feedback_priority = 0
retransmit_timeout_ns = 50000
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
rx_packets = 8
rx_bytes = 8000
rx_service_gbps = 10
rx_target = 16

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 3]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "none"
feedback_priority = 0
recovery = "selective"
reorder_packets = 64
retry_limit = 8
retransmit_timeout_ns = 50000
ack_size_bytes = 64

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 3]]
[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "dcqcn"
feedback_priority = 0
recovery = "selective"
reorder_packets = 64
retry_limit = 8
retransmit_timeout_ns = 50000
ack_size_bytes = 64
[flow.traffic.dcqcn]
max_rate_gbps = 10
"#
        )
    };

    // 1. Plain TailDrop with tight queue (capacity = 2) forcing drops & recoveries on both Swift and Selective.
    let drop_img = compile_str("swift_sel_drop", &make_coexist("", 2)).unwrap();
    let drop_sum = assert_scalar_cpu_identical(&drop_img, ObservationMode::Summary);
    let drop_full = assert_scalar_cpu_identical(&drop_img, ObservationMode::Full);
    assert_eq!(drop_sum.host_states, drop_full.host_states);
    for (i, host) in drop_sum.host_states.iter().enumerate().take(2) {
        for gen in &host.generators {
            assert_eq!(
                gen.next_emission.status,
                days_executor::GeneratorStatus::Finished,
                "host {i} flow {:?} must finish under lossy coexistence",
                gen.flow
            );
        }
    }

    // 2. Host-link PFC coexistence on the same host (exercises CUDA module 10 / Metal selective+swift).
    let pfc = r#"
[link]
mode = "Pfc"
[link.pfc]
host_links = true
xoff = [0, 0, 0, 2000, 0, 0, 0, 0]
xon = [0, 0, 0, 1000, 0, 0, 0, 0]
pause_quanta = [0, 0, 0, 1, 0, 0, 0, 0]
buffer_capacity = [0, 0, 0, 100000, 0, 0, 0, 0]
"#;
    let pfc_img = compile_str("swift_sel_pfc", &make_coexist(pfc, 64)).unwrap();
    let pfc_sum = assert_scalar_cpu_identical(&pfc_img, ObservationMode::Summary);
    let pfc_full = assert_scalar_cpu_identical(&pfc_img, ObservationMode::Full);
    assert_eq!(pfc_sum.host_states, pfc_full.host_states);
    let prefix =
        run_scalar_with_observations(&pfc_img, Some(5_000), ObservationMode::Summary).unwrap();
    let cut = cut_image(&pfc_img, &prefix);
    let suffix = assert_scalar_cpu_identical(&cut, ObservationMode::Summary);
    assert_eq!(suffix.host_states, pfc_sum.host_states);

    // 3. Hop-by-hop credit coexistence on the same host (exercises CUDA module 11 / Metal selective+swift+credit).
    let credit = r#"
[link]
mode = "Credit"
[link.credit]
initial_credits = 2
unit_bytes = 1000
coalesce_units = 1
"#;
    let credit_img = compile_str("swift_sel_credit", &make_coexist(credit, 64)).unwrap();
    let credit_sum = assert_scalar_cpu_identical(&credit_img, ObservationMode::Summary);
    let credit_full = assert_scalar_cpu_identical(&credit_img, ObservationMode::Full);
    assert_eq!(credit_sum.host_states, credit_full.host_states);
}

/// The compiler refuses a Swift collective. The validator refuses its image too.
#[test]
fn a_swift_sender_is_no_collective_stage() {
    let compile = |path: &str| compile_config(repo_path(path)).expect("the config lowers");
    let stage = compile("configs/roce/roce_ring_lossy.toml")
        .host_states
        .iter()
        .find_map(|host| host.stage(0))
        .expect("a collective has stages");
    let mut image = compile("configs/roce/swift_example.toml");
    let host = &mut image.host_states[0];
    host.stages = vec![None; host.generators.len()];
    host.stages[0] = Some(stage);
    let refusal = validate(&image, Backend::Scalar).expect_err("a Swift stage must be refused");
    assert!(
        refusal
            .to_string()
            .contains("collective stage record requires a TCP, RoCE or stage-notify generator"),
        "{refusal}"
    );
}

/// Six Swift pairs from two hosts to one, on a fabric whose links hold data back.
fn parking_config(link: &str, discipline: &str, priorities: [u8; 6]) -> String {
    let mut config = format!(
        r#"
seed = 28
edges = [[0, 2], [1, 2], [2, 3]]
hosts = [0, 1, 3]
duration = 0.02

[switch]
port_rate = 10000000000
capacity = 256
discipline = "{discipline}"
drop = "TailDrop"
{link}"#
    );
    for (pair, priority) in priorities.into_iter().enumerate() {
        let source = pair / 3;
        config.push_str(&format!(
            r#"
[[flow]]
flow_type = "RoCE"
priority = {priority}
graph = [[{source}, 3]]
[flow.traffic]
initial_delay = 0.0
size = 300000
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "swift"
feedback_priority = 0
retransmit_timeout_ns = 1000000
[flow.traffic.swift]
base_target_ns = 60000
hop_ns = 200
flow_scale_ns = 1000
min_cwnd_packets = 0.25
max_cwnd_packets = 16
initial_cwnd_packets = 12
ai = 1
beta = 0.8
max_cut = 0.5
ema_alpha = 0.5
rx_packets = 64
rx_bytes = 64000
rx_service_gbps = 10
rx_target = 16
"#
        ));
    }
    config
}

/// Senders wait at a card whose link stops them, and the state is the same on Scalar and on 1, 4
/// and 16 CPU workers.
fn assert_waiting_pairs(name: &str, config: &str) {
    let image = compile_str(name, config).expect("the parking config compiles");
    let full = assert_scalar_cpu_identical(&image, ObservationMode::Full);
    let cpu16 = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 16,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU-16 run succeeds");
    assert_eq!(full, cpu16.result, "Scalar vs CPU-16 mismatch");
    let held = (1..200)
        .map(|step| {
            run_scalar_with_observations(&image, Some(step * 1_000), ObservationMode::Summary)
        })
        .flat_map(|cut| cut.expect("the prefix runs").host_states)
        .filter(|host| host.in_service.is_none() && !host.tx_ready_pending)
        .filter_map(|host| host.pfc)
        .filter(|link| link.waiting.iter().any(|class| !class.is_empty()))
        .count();
    assert!(
        held > 10,
        "{name}: only {held} idle cards with waiting senders"
    );
}

#[test]
fn swift_pairs_held_by_pfc_run_identically() {
    let link = r#"
[link]
mode = "Pfc"
propagation_ns = 1000

[link.pfc]
host_links = true
xoff = [0, 0, 0, 6000, 6000, 0, 0, 0]
xon = [0, 0, 0, 3000, 3000, 0, 0, 0]
pause_quanta = [0, 0, 0, 1, 1, 0, 0, 0]
buffer_capacity = [0, 0, 0, 100000, 100000, 0, 0, 0]
"#;
    let config = parking_config(link, "SP", [3, 4, 3, 3, 4, 3]);
    assert_waiting_pairs("swift_park_pfc", &config);
}

#[test]
fn swift_pairs_held_by_credits_run_identically() {
    let link = r#"
[link]
mode = "Credit"
propagation_ns = 2000

[link.credit]
initial_credits = 4
unit_bytes = 1000
coalesce_units = 4
"#;
    let config = parking_config(link, "FIFO", [0; 6]);
    assert_waiting_pairs("swift_park_credit", &config);
}
