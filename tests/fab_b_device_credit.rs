//! FAB-B hop-by-hop credit flow control on the Metal and CUDA device backends.
//!
//! Runs through the test-only `allow_credit_for_testing` hook while the public device refusal in
//! `validate` remains active pending four-backend identity verification, and verifies:
//! - public validation, default device configs, and `RoundKernel::Plain` overrides still fail closed;
//! - byte-for-byte identity with the Scalar oracle (and CPU) across `ObservationMode::Summary` and
//!   `ObservationMode::Full`, `streams_enabled = true/false`, and threadgroup/block widths `32/256`;
//! - single-switch incast, coalescing `m > 1`, Rule Y adversarial fanout, exact first-blocked-
//!   departure timing, single-pool HOL blocking;
//! - multi-tier up/down SpectrumX and FatTree `k = 4`, plus mid-stall checkpoints;
//! - RoCE multi-QP + DCQCN + ECN + window + RTO + variable-MTU partial wakeup (`pause_parked`);
//! - TCP Reno and CUBIC over credited links;
//! - switch schedulers `FIFO`, `SP`, `DRR`, `WRR` with variable packet sizes (non-mutating DRR/WRR
//!   credit parking);
//! - Rubin NVL72-shaped 16-GPU 12 Tb/s 25 ns collective (`StageNotify` + credit NIC links).

#![cfg(any(
    feature = "cuda-test-hooks",
    all(feature = "metal-test-hooks", target_vendor = "apple")
))]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, FlowGeneratorKind, ObservationMode, RoundKernel, RunResult,
    SimulationImage, run_cpu, run_scalar, run_scalar_with_observations, validate,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn compile_str(name: &str, text: &str) -> SimulationImage {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path: PathBuf = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "fab_b_device_credit_{name}_{}_{seq}.toml",
        std::process::id()
    ));
    fs::write(&path, text).expect("write temp scenario config");
    let result = compile_config(&path);
    let _ = fs::remove_file(&path);
    result.unwrap_or_else(|error| panic!("{name} must lower: {error}"))
}

fn checkpoint(image: &SimulationImage, horizon_ns: u64) -> SimulationImage {
    let prefix = run_scalar(image, Some(horizon_ns)).expect("Scalar prefix run");
    SimulationImage {
        stop_time_ns: image.stop_time_ns,
        nodes: image.nodes.clone(),
        host_states: prefix.host_states,
        switch_states: prefix.switch_states,
        flows: image.flows.clone(),
        initial_packets: prefix.resident_packets,
        links: image.links.clone(),
        channels: image.channels.clone(),
        initial_events: prefix.pending_events,
        seed: image.seed,
        stage_joins: image.stage_joins.clone(),
        seeded_all_to_alls: image.seeded_all_to_alls.clone(),
        stage_streams: image.stage_streams.clone(),
    }
}

fn scalar_expected(
    image: &SimulationImage,
    horizon: Option<u64>,
    mode: ObservationMode,
) -> RunResult {
    let mut expected =
        run_scalar_with_observations(image, horizon, mode).expect("Scalar oracle must run");
    if mode == ObservationMode::Full {
        expected.diagnostics = None;
    }
    expected
}

fn assert_all_roce_complete(label: &str, result: &RunResult) {
    assert_eq!(
        result.summary.dropped_packets, 0,
        "{label}: credit flow control must be lossless"
    );
    assert!(
        result.pending_events.is_empty(),
        "{label}: all flows must drain ({} pending events left)",
        result.pending_events.len()
    );
    let mut qps = 0_usize;
    for host in &result.host_states {
        assert!(host.queue.is_empty(), "{label}: host queue must drain");
        assert!(
            host.in_service.is_none(),
            "{label}: host in_service must drain"
        );
        for generator in &host.generators {
            if let FlowGeneratorKind::Roce(roce) = generator.kind {
                qps += 1;
                assert_eq!(
                    roce.snd_una, roce.pacer.total_bytes,
                    "{label}: RoCE flow {:?} incomplete",
                    generator.flow
                );
            }
        }
    }
    assert!(qps > 0, "{label}: expected at least one RoCE queue pair");
}

fn single_switch_spectrum_x_header(
    gpus: usize,
    link_delay_ns: u64,
    switch_capacity: u64,
    initial_credits: u64,
    unit_bytes: u64,
    coalesce_units: u64,
) -> String {
    format!(
        r#"
seed = 7
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = {gpus}
gpus_per_server = 1
nics_per_asw = {gpus}
psws = 1
gpu_type = "Rubin"
nic_rate_bps = 12000000000000
uplink_rate_bps = 12000000000000
nvlink_rate_bps = 12000000000000
link_delay_ns = {link_delay_ns}
nvlink_delay_ns = {link_delay_ns}

[routing]
policy = "SimAiEcmp"

[switch]
capacity = {switch_capacity}
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"

[link.credit]
initial_credits = {initial_credits}
unit_bytes = {unit_bytes}
coalesce_units = {coalesce_units}
"#
    )
}

fn roce_nocc_flow(src: usize, dst: usize, bytes: u64, mtu: u64, initial_delay: &str) -> String {
    format!(
        r#"
[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[{src}, {dst}]]

[flow.traffic]
initial_delay = {initial_delay}
size = {bytes}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {mtu}, high = {mtu} }}

[flow.traffic.roce]
congestion_control = "none"
retransmit_timeout_ns = 0
feedback_priority = 3
ack_size_bytes = 60
window_bytes = 0
"#
    )
}

fn assert_device_matches_scalar(
    label: &str,
    image: &SimulationImage,
    horizon: Option<u64>,
    mode: ObservationMode,
    configs: &[(bool, usize)],
) {
    let expected = scalar_expected(image, horizon, mode);
    if mode == ObservationMode::Summary {
        let cpu = run_cpu(
            image,
            horizon,
            CpuConfig {
                workers: 4,
                ..CpuConfig::default()
            },
        )
        .unwrap_or_else(|error| panic!("{label}: CPU w=4 failed: {error}"));
        assert_eq!(cpu.result, expected, "{label}: CPU w=4 must match Scalar");
    }

    #[cfg(all(feature = "metal-test-hooks", target_vendor = "apple"))]
    {
        use days_executor::{MetalConfig, run_metal_with_observations};
        for &(streams_enabled, round_threads_per_threadgroup) in configs {
            let actual = run_metal_with_observations(
                image,
                horizon,
                MetalConfig {
                    streams_enabled,
                    round_threads_per_threadgroup,
                    allow_credit_for_testing: true,
                    ..MetalConfig::default()
                },
                mode,
            )
            .unwrap_or_else(|error| {
                panic!(
                    "{label}: Metal horizon={horizon:?} mode={mode:?} \
                     streams={streams_enabled} threads={round_threads_per_threadgroup} failed: {error}"
                )
            });
            assert_eq!(
                actual.result, expected,
                "{label}: Metal horizon={horizon:?} mode={mode:?} \
                 streams={streams_enabled} threads={round_threads_per_threadgroup} diverged from Scalar"
            );
        }
    }

    #[cfg(feature = "cuda-test-hooks")]
    {
        use days_executor::{CudaConfig, run_cuda_with_observations};
        for &(streams_enabled, round_threads_per_block) in configs {
            let actual = run_cuda_with_observations(
                image,
                horizon,
                CudaConfig {
                    streams_enabled,
                    round_threads_per_block,
                    allow_credit_for_testing: true,
                    ..CudaConfig::default()
                },
                mode,
            )
            .unwrap_or_else(|error| {
                panic!(
                    "{label}: CUDA horizon={horizon:?} mode={mode:?} \
                     streams={streams_enabled} threads={round_threads_per_block} failed: {error}"
                )
            });
            assert_eq!(
                actual.result, expected,
                "{label}: CUDA horizon={horizon:?} mode={mode:?} \
                 streams={streams_enabled} threads={round_threads_per_block} diverged from Scalar"
            );
        }
    }
}

#[test]
fn default_validation_and_plain_kernel_still_refuse_credited_images() {
    let mut cfg = single_switch_spectrum_x_header(4, 25, 128, 4, 9000, 1);
    cfg.push_str(&roce_nocc_flow(1, 0, 90_000, 9000, "0.0"));
    let image = compile_str("refusal_check", &cfg);
    validate(&image, Backend::Scalar).expect("Scalar accepts credit");

    #[cfg(all(feature = "metal-test-hooks", target_vendor = "apple"))]
    {
        use days_executor::{MetalConfig, run_metal};
        let err = validate(&image, Backend::Metal)
            .expect_err("public Metal validation must still refuse credited images");
        assert!(err.to_string().to_lowercase().contains("credit"), "{err}");

        let err = run_metal(&image, None, MetalConfig::default())
            .expect_err("default MetalConfig must still refuse credited images");
        assert!(err.to_string().to_lowercase().contains("credit"), "{err}");

        let err = run_metal(
            &image,
            None,
            MetalConfig {
                allow_credit_for_testing: true,
                round_kernel_override: Some(RoundKernel::Plain),
                ..MetalConfig::default()
            },
        )
        .expect_err("forced RoundKernel::Plain must fail closed on credited images");
        assert!(
            err.to_string().to_lowercase().contains("credit")
                || err.to_string().to_lowercase().contains("plain"),
            "{err}"
        );
    }

    #[cfg(feature = "cuda-test-hooks")]
    {
        use days_executor::{CudaConfig, run_cuda};
        let err = validate(&image, Backend::Cuda)
            .expect_err("public CUDA validation must still refuse credited images");
        assert!(err.to_string().to_lowercase().contains("credit"), "{err}");

        let err = run_cuda(&image, None, CudaConfig::default())
            .expect_err("default CudaConfig must still refuse credited images");
        assert!(err.to_string().to_lowercase().contains("credit"), "{err}");

        let err = run_cuda(
            &image,
            None,
            CudaConfig {
                allow_credit_for_testing: true,
                round_kernel_override: Some(RoundKernel::Plain),
                ..CudaConfig::default()
            },
        )
        .expect_err("forced RoundKernel::Plain must fail closed on credited images");
        assert!(
            err.to_string().to_lowercase().contains("credit")
                || err.to_string().to_lowercase().contains("plain"),
            "{err}"
        );
    }
}

#[test]
fn single_switch_incast_coalescing_timing_and_hol_match_scalar() {
    // 1) 7->1 incast with m=1 and m=4 (Rule Y adversarial fanout > credits with m > 1).
    for (label, credits, coalesce) in [
        ("incast_c4_m1", 4_u64, 1_u64),
        ("incast_c4_m4_rule_y", 4_u64, 4_u64),
    ] {
        let mut cfg = single_switch_spectrum_x_header(8, 25, 256, credits, 9000, coalesce);
        for src in 1..8 {
            cfg.push_str(&roce_nocc_flow(src, 0, 360_000, 9000, "0.0"));
        }
        let image = compile_str(label, &cfg);
        let expected = scalar_expected(&image, None, ObservationMode::Summary);
        assert_all_roce_complete(label, &expected);
        assert_device_matches_scalar(
            label,
            &image,
            None,
            ObservationMode::Summary,
            &[(true, 256), (true, 32), (false, 32)],
        );
        assert_device_matches_scalar(
            label,
            &image,
            None,
            ObservationMode::Full,
            &[(true, 256), (false, 32)],
        );
    }

    // 2) Exact first-blocked-departure timing: 2-credit 100 ns link delays packet 3 to t = 213 ns.
    let mut cfg = single_switch_spectrum_x_header(2, 100, 64, 2, 9000, 1);
    cfg.push_str(
        r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 36000
arr_dist = { type = "Uniform", low = 0.000000006, high = 0.000000006 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }
"#,
    );
    let timing = compile_str("first_blocked_timing", &cfg);
    let expected = scalar_expected(&timing, None, ObservationMode::Full);
    let mut first_departure_by_payload = std::collections::BTreeMap::<_, u64>::new();
    for d in &expected.departures {
        first_departure_by_payload
            .entry(d.payload)
            .or_insert(d.time_ns);
    }
    let mut host0_departures: Vec<u64> = first_departure_by_payload.into_values().collect();
    host0_departures.sort_unstable();
    assert_eq!(host0_departures, vec![6, 12, 213, 219]);
    assert_device_matches_scalar(
        "first_blocked_timing",
        &timing,
        None,
        ObservationMode::Full,
        &[(true, 256), (false, 32)],
    );

    // 3) Single-pool HOL blocking: congested flow to dst 1 blocks victim flow to dst 2 on host 0.
    let mut hol_cfg = single_switch_spectrum_x_header(4, 25, 128, 2, 9000, 1);
    hol_cfg.push_str(&roce_nocc_flow(0, 1, 90_000, 9000, "0.0"));
    hol_cfg.push_str(&roce_nocc_flow(3, 1, 90_000, 9000, "0.0"));
    hol_cfg.push_str(&roce_nocc_flow(0, 2, 45_000, 9000, "0.0"));
    let hol = compile_str("single_pool_hol", &hol_cfg);
    assert_device_matches_scalar(
        "single_pool_hol",
        &hol,
        None,
        ObservationMode::Full,
        &[(true, 256), (false, 32)],
    );
}

#[test]
fn multi_tier_spectrum_x_fattree_and_mid_stall_checkpoints_match_scalar() {
    // 1) Multi-tier up/down SpectrumX (16 GPUs, 2 ASWs, 2 PSWs).
    let mut sx_cfg = r#"
seed = 7
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 16
gpus_per_server = 2
nics_per_asw = 8
psws = 2
gpu_type = "Rubin"
nic_rate_bps = 12000000000000
uplink_rate_bps = 12000000000000
nvlink_rate_bps = 12000000000000
link_delay_ns = 25
nvlink_delay_ns = 25

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"

[link.credit]
initial_credits = 4
unit_bytes = 9000
coalesce_units = 2
"#
    .to_owned();
    for (src, dst) in [(0, 8), (2, 8), (4, 10), (6, 12), (9, 1), (11, 3)] {
        sx_cfg.push_str(&roce_nocc_flow(src, dst, 270_000, 9000, "0.0"));
    }
    let sx = compile_str("multi_tier_sx", &sx_cfg);
    let sx_expected = scalar_expected(&sx, None, ObservationMode::Summary);
    assert_all_roce_complete("multi_tier_sx", &sx_expected);
    assert_device_matches_scalar(
        "multi_tier_sx",
        &sx,
        None,
        ObservationMode::Full,
        &[(true, 256), (false, 32)],
    );

    // Mid-stall checkpoints on multi-tier SpectrumX (capturing depleted credits, queued packets,
    // in-flight CreditReturn frames, and parked RoCE QPs).
    let mut saw_zero_credit = false;
    let mut saw_parked_qp = false;
    for horizon_ns in [100_u64, 300, 800, 1_500] {
        let cp = checkpoint(&sx, horizon_ns);
        validate(&cp, Backend::Scalar).expect("mid-stall checkpoint validates");
        if cp
            .host_states
            .iter()
            .filter_map(|h| h.credit_state())
            .any(|c| c.available_credits == 0)
        {
            saw_zero_credit = true;
        }
        if cp
            .host_states
            .iter()
            .filter_map(|h| h.pfc.as_deref())
            .any(|p| p.pause_parked.iter().any(|set| !set.is_empty()))
        {
            saw_parked_qp = true;
        }
        assert_device_matches_scalar(
            &format!("multi_tier_sx@{horizon_ns}"),
            &cp,
            None,
            ObservationMode::Full,
            &[(true, 256), (false, 32)],
        );
    }
    assert!(
        saw_zero_credit,
        "at least one checkpoint must capture zero available_credits"
    );
    assert!(
        saw_parked_qp,
        "at least one checkpoint must capture credit-parked RoCE QPs"
    );

    // 2) Multi-tier FatTree k = 4.
    let mut ft_cfg = r#"
seed = 13
duration = 0.01

[topology]
category = "FatTree"

[topology.fat_tree]
k = 4
hosts_per_edge = 2

[routing]
policy = "FatTreeEcmp"

[switch]
port_rate = 100000000000
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 50

[link.credit]
initial_credits = 4
unit_bytes = 9000
coalesce_units = 2
"#
    .to_owned();
    for (src, dst) in [(0, 8), (1, 8), (4, 12), (5, 12), (9, 2), (13, 6)] {
        ft_cfg.push_str(&roce_nocc_flow(src, dst, 180_000, 9000, "0.0"));
    }
    let ft = compile_str("fattree_k4", &ft_cfg);
    let ft_expected = scalar_expected(&ft, None, ObservationMode::Summary);
    assert_all_roce_complete("fattree_k4", &ft_expected);
    assert_device_matches_scalar(
        "fattree_k4",
        &ft,
        None,
        ObservationMode::Full,
        &[(true, 256), (false, 32)],
    );
}

#[test]
fn roce_dcqcn_ecn_window_rto_and_variable_mtu_partial_wakeup_match_scalar() {
    // 1) Multi-QP RoCE + DCQCN + ECN ramp + window + RTO + ack_every_packets.
    let mut dcqcn_cfg = r#"
seed = 19
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 6
gpus_per_server = 1
nics_per_asw = 6
psws = 1
gpu_type = "Rubin"
nic_rate_bps = 100000000000
uplink_rate_bps = 100000000000
nvlink_rate_bps = 100000000000
link_delay_ns = 500
nvlink_delay_ns = 500

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 256
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 2_000_000
ecn_by_rate = [
    { rate_bps = 100000000000, kmin_bytes = 9000, kmax_bytes = 27000, pmax = 0.5 },
]

[link]
mode = "Credit"

[link.credit]
initial_credits = 4
unit_bytes = 9000
coalesce_units = 2
"#
    .to_owned();
    for (src, delay) in [(1, "0.0"), (2, "0.0"), (3, "0.0"), (4, "0.000001")] {
        dcqcn_cfg.push_str(&format!(
            r#"
[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[{src}, 0]]

[flow.traffic]
initial_delay = {delay}
size = 180000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 9000, high = 9000 }}

[flow.traffic.dcqcn]
max_rate_gbps = 100.0
pacing_interval_ns = 720

[flow.traffic.roce]
retransmit_timeout_ns = 50000
ack_every_packets = 2
feedback_priority = 0
ack_size_bytes = 60
window_bytes = 27000
"#
        ));
    }
    let dcqcn = compile_str("roce_dcqcn_ecn", &dcqcn_cfg);
    let dcqcn_expected = scalar_expected(&dcqcn, None, ObservationMode::Summary);
    assert_all_roce_complete("roce_dcqcn_ecn", &dcqcn_expected);
    assert_device_matches_scalar(
        "roce_dcqcn_ecn",
        &dcqcn,
        None,
        ObservationMode::Full,
        &[(true, 256), (false, 32)],
    );
    // Also check mid-flight checkpoint on DCQCN+window+credit.
    let dcqcn_cp = checkpoint(&dcqcn, 8_000);
    assert_device_matches_scalar(
        "roce_dcqcn_ecn@8000",
        &dcqcn_cp,
        None,
        ObservationMode::Full,
        &[(true, 256), (false, 32)],
    );

    // 2) Variable-MTU partial wakeup: host 0 runs TWO RoCE QPs with different packet sizes
    //    (9000 B = 6 units and 1500 B = 1 unit, with unit_bytes = 1500, initial_credits = 6, m = 1).
    //    When both QPs park and a 1-unit CreditReturn arrives (available = 1), ONLY the 1500 B QP
    //    wakes while the 9000 B QP stays parked in the host's parked bitset until 6 units accumulate!
    let partial_cfg = r#"
seed = 23
duration = 0.005
edges = [[0, 3], [1, 3], [2, 3]]
hosts = [0, 1, 2]

[switch]
port_rate = 10000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 200

[link.credit]
initial_credits = 6
unit_bytes = 1500
coalesce_units = 1

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 2]]
[flow.traffic]
initial_delay = 0.0
size = 90000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }
[flow.traffic.roce]
congestion_control = "none"
retransmit_timeout_ns = 0
feedback_priority = 0
ack_size_bytes = 60
window_bytes = 0

[[flow]]
flow_type = "RoCE"
priority = 5
graph = [[0, 2]]
[flow.traffic]
initial_delay = 0.0
size = 30000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1500, high = 1500 }
[flow.traffic.roce]
congestion_control = "none"
retransmit_timeout_ns = 0
feedback_priority = 0
ack_size_bytes = 60
window_bytes = 0

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 2]]
[flow.traffic]
initial_delay = 0.0
size = 60000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1500, high = 1500 }
[flow.traffic.roce]
congestion_control = "none"
retransmit_timeout_ns = 0
feedback_priority = 0
ack_size_bytes = 60
window_bytes = 0
"#;
    let partial = compile_str("partial_wakeup", partial_cfg);
    let partial_expected = scalar_expected(&partial, None, ObservationMode::Summary);
    assert_all_roce_complete("partial_wakeup", &partial_expected);
    assert_device_matches_scalar(
        "partial_wakeup",
        &partial,
        None,
        ObservationMode::Full,
        &[(true, 256), (false, 32)],
    );
    // Capture a mid-run checkpoint where the 6-unit QP is parked while available_credits > 0.
    let mut saw_partial_park = false;
    for horizon_ns in (2_000..=30_000).step_by(2_000) {
        let cp = checkpoint(&partial, horizon_ns);
        let host0 = &cp.host_states[0];
        let avail = host0
            .credit_state()
            .expect("host0 credit")
            .available_credits;
        let parked_count: usize = host0
            .pfc
            .as_deref()
            .expect("host0 pfc")
            .pause_parked
            .iter()
            .map(|s| s.len())
            .sum();
        if avail > 0 && avail < 6 && parked_count > 0 {
            saw_partial_park = true;
            assert_device_matches_scalar(
                &format!("partial_wakeup@{horizon_ns}"),
                &cp,
                None,
                ObservationMode::Full,
                &[(true, 256), (false, 32)],
            );
            break;
        }
    }
    assert!(
        saw_partial_park,
        "must capture a mid-run checkpoint with 0 < available_credits < 6 and a credit-parked QP"
    );
}

#[test]
fn tcp_reno_and_cubic_over_credit_links_match_scalar() {
    for cc in ["Reno", "CUBIC"] {
        let cfg = format!(
            r#"
seed = 31
duration = 0.01
edges = [[0, 3], [1, 3], [2, 3]]
hosts = [0, 1, 2]

[switch]
port_rate = 10000000000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 100

[link.credit]
initial_credits = 4
unit_bytes = 1500
coalesce_units = 2

[[flow]]
flow_type = "TCP"
graph = [[0, 2]]
[flow.traffic]
initial_delay = 0.0
size = 150000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1500, high = 1500 }}
[flow.traffic.tcp]
cc_algorithm = "{cc}"

[[flow]]
flow_type = "TCP"
graph = [[1, 2]]
[flow.traffic]
initial_delay = 0.000002
size = 150000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1500, high = 1500 }}
[flow.traffic.tcp]
cc_algorithm = "{cc}"
"#
        );
        let image = compile_str(&format!("tcp_{cc}"), &cfg);
        let expected = scalar_expected(&image, None, ObservationMode::Summary);
        assert_eq!(expected.summary.dropped_packets, 0, "{cc} must be lossless");
        assert!(expected.summary.received_packets > 0, "{cc} must deliver");
        assert_device_matches_scalar(
            &format!("tcp_{cc}"),
            &image,
            None,
            ObservationMode::Full,
            &[(true, 256), (false, 32)],
        );
    }
}

#[test]
fn switch_disciplines_fifo_sp_drr_wrr_with_variable_packet_sizes_match_scalar() {
    // 2-switch line `0,1 -> sw3 -> sw4 -> 2`: sw3 has BOTH credited ingresses AND a credited
    // switch-to-switch egress (`CR_HAS_EGRESS == 1`), while sw4 has a credited ingress and an
    // uncredited host-facing egress (`CR_HAS_EGRESS == 0`). Variable packet sizes (9000 / 1500 /
    // 64 B) with `unit_bytes = 1500` and `initial_credits = 6` exercise non-mutating DRR/WRR
    // credit parking when available_credits is in `1..6`!
    let specs = [
        ("FIFO", ""),
        ("SP", "priorities = [2, 1, 0]"),
        ("DRR", "weights = [3000, 1500, 1500]"),
        ("WRR", "weights = [2, 1, 1]"),
    ];
    for (discipline, extra) in specs {
        let cfg = format!(
            r#"
seed = 41
duration = 0.005
edges = [[0, 3], [1, 3], [3, 4], [4, 2]]
hosts = [0, 1, 2]

[switch]
port_rate = 10000000000
capacity = 128
discipline = "{discipline}"
{extra}
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 150

[link.credit]
initial_credits = 6
unit_bytes = 1500
coalesce_units = 2

[[flow]]
flow_type = "PacketDistribution"
priority = 1
graph = [[0, 2]]
[flow.traffic]
initial_delay = 0.0
size = 180000
arr_dist = {{ type = "Uniform", low = 0.0000002, high = 0.0000002 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 9000, high = 9000 }}

[[flow]]
flow_type = "PacketDistribution"
priority = 2
graph = [[1, 2]]
[flow.traffic]
initial_delay = 0.00000005
size = 45000
arr_dist = {{ type = "Uniform", low = 0.0000001, high = 0.0000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1500, high = 1500 }}

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[1, 2]]
[flow.traffic]
initial_delay = 0.00000008
size = 1920
arr_dist = {{ type = "Uniform", low = 0.0000001, high = 0.0000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 64, high = 64 }}
"#
        );
        let image = compile_str(&format!("sched_{discipline}"), &cfg);
        let expected = scalar_expected(&image, None, ObservationMode::Summary);
        assert_eq!(expected.summary.dropped_packets, 0, "{discipline} lossless");
        assert_eq!(
            expected.summary.received_packets,
            20 + 30 + 30,
            "{discipline} must deliver all 80 packets"
        );
        assert_device_matches_scalar(
            &format!("sched_{discipline}"),
            &image,
            None,
            ObservationMode::Full,
            &[(true, 256), (true, 32), (false, 32)],
        );
        // Checkpoint mid-flight on the switch-to-switch credited bottleneck.
        let cp = checkpoint(&image, 12_000);
        assert_device_matches_scalar(
            &format!("sched_{discipline}@12000"),
            &cp,
            None,
            ObservationMode::Full,
            &[(true, 256), (false, 32)],
        );
    }
}

#[test]
fn rubin_nvl72_shaped_credit_collective_with_stage_notify_matches_scalar() {
    let mut cfg = r#"
seed = 7
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 16
gpus_per_server = 2
nics_per_asw = 8
psws = 1
gpu_type = "Rubin"
nic_rate_bps = 12000000000000
uplink_rate_bps = 12000000000000
nvlink_rate_bps = 12000000000000
link_delay_ns = 25
nvlink_delay_ns = 25

[routing]
policy = "SimAiEcmp"

[switch]
capacity = 3729
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 33_554_432
ecn_by_rate = [
    { rate_bps = 12000000000000, kmin_bytes = 3_000_000, kmax_bytes = 12_000_000, pmax = 0.2 },
]

[link]
mode = "Credit"

[link.credit]
initial_credits = 64
unit_bytes = 9000
coalesce_units = 4

[[compute]]
name = "c0"
hosts = [0, 1, 2, 3, 8, 10]
duration_ns = 500

[[collective]]
name = "a2a"
after = "c0"
collective_type = "AllToAll"
flow_type = "RoCE"
priority = 3
flow_count = 4
sources = [0, 1, 2, 3]
[collective.traffic]
size = 36000
initial_delay = 0.0
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }
[collective.traffic.dcqcn]
max_rate_gbps = 12000.0
pacing_interval_ns = 6
[collective.traffic.roce]
retransmit_timeout_ns = 0
ack_size_bytes = 60

[[collective]]
name = "ring"
after = ["a2a", "c0"]
collective_type = "RingAllReduce"
flow_type = "RoCE"
priority = 3
flow_count = 4
sources = [0, 2, 8, 10]
sinks = [2, 8, 10, 0]
[collective.traffic]
size = 72000
initial_delay = 0.0
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }
[collective.traffic.dcqcn]
max_rate_gbps = 12000.0
pacing_interval_ns = 6
[collective.traffic.roce]
retransmit_timeout_ns = 0
ack_size_bytes = 60
"#
    .to_owned();
    // Plus background cross-ASW RoCE flows sharing the same credited fabric.
    for (src, dst) in [(4, 12), (6, 14), (12, 4), (14, 6)] {
        cfg.push_str(&roce_nocc_flow(src, dst, 180_000, 9000, "0.0"));
    }
    let image = compile_str("rubin_collective_credit", &cfg);
    let expected = scalar_expected(&image, None, ObservationMode::Summary);
    assert_eq!(expected.summary.dropped_packets, 0);
    assert!(expected.pending_events.is_empty());
    assert_device_matches_scalar(
        "rubin_collective_credit",
        &image,
        None,
        ObservationMode::Full,
        &[(true, 256), (false, 32)],
    );
}

#[cfg(all(feature = "metal-test-hooks", feature = "viz", target_vendor = "apple"))]
fn viz_credit_image() -> SimulationImage {
    // Reviewer's 2-host credited reproducer: params[PARAM_PFC_OFFSET] carries
    // CREDIT_REGION_FLAG (1 << 63), which coarse Metal viz must decode via
    // `device_credit::pfc_region_offset` rather than comparing directly to NONE.
    let mut cfg = single_switch_spectrum_x_header(2, 25, 64, 4, 9000, 1);
    cfg.push_str(
        r#"
[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = 36000
arr_dist = { type = "Uniform", low = 0.000000006, high = 0.000000006 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }
"#,
    );
    compile_str("viz_credit", &cfg)
}

#[cfg(all(feature = "metal-test-hooks", feature = "viz", target_vendor = "apple"))]
#[test]
fn exact_metal_viz_does_not_count_credit_returns_as_pfc_commands() {
    use days_executor::MetalConfig;
    use days_executor::viz::{self, Record, VizObserver};

    let image = viz_credit_image();
    let (tap, mut rx) = VizObserver::channel(vec![], 1);
    let mut tap = tap.with_host_headroom(1 << 20);
    let config = MetalConfig {
        allow_credit_for_testing: true,
        ..Default::default()
    };
    let run = viz::run_metal(&image, None, config, Some(&mut tap)).unwrap();
    assert_eq!(
        run.result,
        scalar_expected(&image, None, ObservationMode::Summary)
    );
    tap.confirm(&run.result);
    let mut saw_round = false;
    while let Some(record) = rx.try_recv() {
        if let Record::Round(round) = record {
            saw_round = true;
            for row in &round.rows {
                assert_eq!((row.xoff, row.xon, row.paused), (0, 0, 0));
            }
        }
    }
    assert!(saw_round);
}

#[cfg(all(feature = "metal-test-hooks", feature = "viz", target_vendor = "apple"))]
#[test]
fn coarse_window_metal_viz_runs_credited_image_without_pfc_tag_oob() {
    use days_executor::MetalConfig;
    use days_executor::viz::{self, Record, VizObserver};

    let image = viz_credit_image();
    let expected = scalar_expected(&image, None, ObservationMode::Summary);

    for streams_enabled in [true, false] {
        let (tap, mut rx) = VizObserver::channel(vec![], 1);
        let mut tap = tap.with_host_headroom(1 << 20).with_windows();
        let on = viz::run_metal(
            &image,
            None,
            MetalConfig {
                streams_enabled,
                rounds_per_command_buffer: 1,
                allow_credit_for_testing: true,
                ..MetalConfig::default()
            },
            Some(&mut tap),
        )
        .unwrap_or_else(|error| {
            panic!("coarse Metal viz credit run streams={streams_enabled} failed: {error}")
        });
        assert_eq!(
            on.result, expected,
            "coarse Metal viz credit result must match Scalar (streams={streams_enabled})"
        );
        tap.confirm(&on.result);
        let mut attempt = 0_u32;
        let mut saw_start = false;
        let mut saw_window = false;
        let mut saw_end = false;
        let mut completed_bytes = 0_u128;
        while let Some(record) = rx.try_recv() {
            match record {
                Record::Start { attempt: a } => {
                    attempt = *a;
                    saw_start = true;
                    saw_window = false;
                    saw_end = false;
                    completed_bytes = 0;
                }
                Record::Invalidate {
                    attempt: a,
                    reason: 1,
                } => {
                    assert_eq!(*a, attempt);
                }
                Record::Window(window) => {
                    assert_eq!(window.attempt, attempt);
                    saw_window = true;
                    for row in &window.rows {
                        assert_eq!(
                            row.paused, 0,
                            "credited image carries no PFC pause mask (streams={streams_enabled})"
                        );
                        completed_bytes += row.completed_bytes;
                    }
                }
                Record::End { attempt: a, .. } => {
                    assert_eq!(*a, attempt);
                    saw_end = true;
                }
                other => panic!("unexpected coarse-window viz record: {other:?}"),
            }
        }
        assert!(saw_start, "must emit viz Start record");
        assert!(saw_window, "must emit at least one coarse viz window");
        assert!(saw_end, "must emit terminal viz End record");
        assert_eq!(
            completed_bytes, expected.summary.departed_bytes,
            "coarse viz window completed bytes must match Scalar departed_bytes (streams={streams_enabled})"
        );
    }
}
