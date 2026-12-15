//! FAB-B (Option (b)) hop-by-hop credit flow control: Scalar oracle acceptance tests.
//!
//! Red-first contract covering:
//! - single-switch incast liveness and losslessness (zero drops, full delivery, exact conservation);
//! - fixed-`m` coalesced credit returns (including fanout > credits with `m > 1` without deadlock);
//! - credit admission stopping the first ungranted departure (observable distinction from PFC);
//! - single-pool input-buffer HOL blocking on a victim flow;
//! - multi-tier up/down credit domains (SpectrumX, FatTree, tree/line);
//! - admission refusals (initial credits below largest packet, non-up/down multi-tier domains,
//!   undersized switch queue capacity, bad config values);
//! - Metal and CUDA validation refusal for the Scalar-first milestone;
//! - mid-stall checkpoints revalidating and resuming byte-identically;
//! - Scalar == CPU == partitioned CPU (k=2) byte identity (exercising the partition codec);
//! - feature-off byte identity against `main` fingerprints.

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use days::scenario::{CompileError, compile_config};
use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
use days_executor::{
    Backend, CREDIT_RETURN_FRAME_BYTES, CpuConfig, DropMarkPolicy, FlowGeneratorKind,
    ObservationMode, PfcIngressState, PfcQueueState, RunResult, SimulationImage, SwitchLinkControl,
    run_cpu, run_scalar, run_scalar_with_observations, validate,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

fn write_temp_config(name: &str, text: &str) -> PathBuf {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "fab_b_credit_{name}_{}_{seq}.toml",
        std::process::id()
    ));
    fs::write(&path, text).expect("write temp scenario config");
    path
}

fn compile_str(name: &str, text: &str) -> Result<SimulationImage, CompileError> {
    let path = write_temp_config(name, text);
    let result = compile_config(&path);
    let _ = fs::remove_file(&path);
    result
}

struct FnvWriter {
    hash: u64,
    bytes: u64,
}

impl FnvWriter {
    fn new() -> Self {
        Self {
            hash: 0xcbf2_9ce4_8422_2325,
            bytes: 0,
        }
    }
}

impl std::fmt::Write for FnvWriter {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        for &b in s.as_bytes() {
            self.hash = (self.hash ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
        }
        self.bytes += s.len() as u64;
        Ok(())
    }
}

fn fingerprint<T: std::fmt::Debug>(value: &T) -> (u64, u64) {
    let mut w = FnvWriter::new();
    write!(&mut w, "{value:#?}").expect("debug write");
    (w.hash, w.bytes)
}

fn checkpoint(image: &SimulationImage, horizon_ns: u64) -> SimulationImage {
    let result = run_scalar(image, Some(horizon_ns)).expect("Scalar prefix run");
    SimulationImage {
        stop_time_ns: image.stop_time_ns,
        nodes: image.nodes.clone(),
        host_states: result.host_states,
        switch_states: result.switch_states,
        flows: image.flows.clone(),
        initial_packets: result.resident_packets,
        links: image.links.clone(),
        channels: image.channels.clone(),
        initial_events: result.pending_events,
        seed: image.seed,
        stage_joins: image.stage_joins.clone(),
        seeded_all_to_alls: image.seeded_all_to_alls.clone(),
        stage_streams: image.stage_streams.clone(),
    }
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

fn assert_all_roce_complete(result: &RunResult) {
    assert_eq!(
        result.summary.dropped_packets, 0,
        "credit flow control must be lossless"
    );
    assert!(
        result.pending_events.is_empty(),
        "all flows must drain before stop time ({} pending events left)",
        result.pending_events.len()
    );
    let mut qp_count = 0;
    for host in &result.host_states {
        assert!(host.queue.is_empty(), "host queue must drain");
        assert!(host.in_service.is_none(), "host in_service must drain");
        for generator in &host.generators {
            if let FlowGeneratorKind::Roce(roce) = generator.kind {
                qp_count += 1;
                assert_eq!(
                    roce.snd_una, roce.pacer.total_bytes,
                    "RoCE flow {:?} did not complete: snd_una={} total={}",
                    generator.flow, roce.snd_una, roce.pacer.total_bytes
                );
            }
        }
    }
    assert!(qp_count > 0, "expected at least one RoCE queue pair");
    for switch in &result.switch_states {
        for queue in &switch.queues {
            assert!(queue.queue.is_empty(), "switch queue must drain");
            assert!(queue.in_service.is_none(), "switch in_service must drain");
        }
    }
}

#[test]
fn single_switch_incast_is_live_and_lossless() {
    let mut cfg = single_switch_spectrum_x_header(8, 25, 256, 4, 9000, 1);
    for src in 1..8 {
        cfg.push_str(&roce_nocc_flow(src, 0, 1_800_000, 9000, "0.0"));
    }
    let image = compile_str("incast_single_switch", &cfg).expect("incast scenario lowers");
    let result = run_scalar(&image, None).expect("Scalar incast runs");
    assert_all_roce_complete(&result);
    assert_eq!(
        result.host_states[0].received_packets,
        7 * 200,
        "receiver must get all 1,400 data packets"
    );
    // Final drained state must revalidate cleanly (checks exact credit conservation).
    let final_image = SimulationImage {
        host_states: result.host_states,
        switch_states: result.switch_states,
        initial_packets: result.resident_packets,
        initial_events: result.pending_events,
        ..image
    };
    validate(&final_image, Backend::Scalar).expect("drained credit state revalidates");
}

#[test]
fn coalesced_returns_m_gt_1_is_live_lossless_and_reduces_control_traffic() {
    // 1) Incast with m=1 vs m=4: both complete losslessly, and m=4 sends fewer credit returns.
    let mut cfg_m1 = single_switch_spectrum_x_header(8, 25, 256, 8, 9000, 1);
    let mut cfg_m4 = single_switch_spectrum_x_header(8, 25, 256, 8, 9000, 4);
    for src in 1..8 {
        let f = roce_nocc_flow(src, 0, 900_000, 9000, "0.0");
        cfg_m1.push_str(&f);
        cfg_m4.push_str(&f);
    }
    let img_m1 = compile_str("coalesce_m1", &cfg_m1).expect("m=1 lowers");
    let img_m4 = compile_str("coalesce_m4", &cfg_m4).expect("m=4 lowers");
    let res_m1 = run_scalar(&img_m1, None).expect("m=1 runs");
    let res_m4 = run_scalar(&img_m4, None).expect("m=4 runs");
    assert_all_roce_complete(&res_m1);
    assert_all_roce_complete(&res_m4);
    let switch_seq_m1: u64 = res_m1.switch_states.iter().map(|s| s.next_origin_seq).sum();
    let switch_seq_m4: u64 = res_m4.switch_states.iter().map(|s| s.next_origin_seq).sum();
    assert!(
        switch_seq_m4 < switch_seq_m1,
        "coalesce m=4 must emit strictly fewer switch control events than m=1 ({switch_seq_m4} vs {switch_seq_m1})"
    );

    // 2) Adversarial fanout stress: initial_credits=4, m=4, sender 0 fans out to 7 different
    // destinations (1 packet each to 7 outputs, repeated 5 times). Without flush-on-ingress-empty,
    // each output would hold <4 pending returns and permanently deadlock.
    let mut cfg_fanout = single_switch_spectrum_x_header(8, 25, 256, 4, 9000, 4);
    for dst in 1..8 {
        cfg_fanout.push_str(&roce_nocc_flow(0, dst, 45_000, 9000, "0.0"));
    }
    let img_fanout = compile_str("coalesce_fanout", &cfg_fanout).expect("fanout lowers");
    let res_fanout = run_scalar(&img_fanout, None).expect("fanout runs without deadlock");
    assert_all_roce_complete(&res_fanout);
    let final_fanout = SimulationImage {
        host_states: res_fanout.host_states,
        switch_states: res_fanout.switch_states,
        initial_packets: res_fanout.resident_packets,
        initial_events: res_fanout.pending_events,
        ..img_fanout
    };
    validate(&final_fanout, Backend::Scalar).expect("fanout drained state conserves credits");
}

#[test]
fn credit_admission_blocks_first_ungranted_departure_at_exact_return_time() {
    // 2 GPUs on 1 switch: 12 Tb/s, 100 ns propagation, 9000 B packets (6 ns serialization),
    // 64 B credit return (1 ns serialization + 100 ns propagation = 101 ns return delay).
    // initial_credits = 2, coalesce = 1.
    // Constant flow sends 4 packets at t = 0, 6, 12, 18 ns.
    // Packet 0: starts t=0, departs t=6, arrives switch t=106, dequeues t=106 -> CreditReturn arrives host0 at 106+101 = 207 ns!
    // Packet 1: starts t=6, departs t=12 (credits hit 0!).
    // Packet 2: MUST NOT start at t=12 even though host0's link is idle; it must wait until t=207 ns,
    // so its departure (TxComplete) is at 207 + 6 = 213 ns!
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
    let image = compile_str("exact_credit_park", &cfg).expect("exact credit park lowers");
    let result =
        run_scalar_with_observations(&image, None, ObservationMode::Full).expect("Scalar runs");
    assert_eq!(result.summary.dropped_packets, 0);
    assert_eq!(result.host_states[1].received_packets, 4);
    let mut first_departure_by_payload = std::collections::BTreeMap::<_, u64>::new();
    for d in &result.departures {
        first_departure_by_payload
            .entry(d.payload)
            .or_insert(d.time_ns);
    }
    let mut host0_departures: Vec<u64> = first_departure_by_payload.into_values().collect();
    host0_departures.sort_unstable();
    assert_eq!(
        host0_departures,
        vec![6, 12, 213, 219],
        "packet 2 must park at t=12 and wait for the credit return at t=207 (departing at 213 ns)"
    );
}

fn victim_delivery_finish_ns(
    image: &SimulationImage,
    result: &RunResult,
    target_host: usize,
) -> u64 {
    let target_node = image.nodes[target_host].id;
    let victim_flows: std::collections::BTreeSet<_> = image
        .flows
        .iter()
        .filter(|f| f.target == target_node)
        .map(|f| f.id)
        .collect();
    let victim_payloads: std::collections::BTreeSet<_> = result
        .observed_packets
        .iter()
        .filter(|p| victim_flows.contains(&p.flow) && p.kind.is_data())
        .map(|p| p.id)
        .collect();
    result
        .arrivals
        .iter()
        .filter(|a| {
            victim_payloads.contains(&a.payload)
                && a.disposition == days_executor::ArrivalDisposition::Delivered
        })
        .map(|a| a.time_ns)
        .max()
        .expect("victim delivered arrivals")
}

#[test]
fn single_input_pool_causes_hol_blocking_for_victim_flow() {
    // Baseline: GPU 1 sends 10 packets to uncongested GPU 3 alone.
    let mut cfg_alone = single_switch_spectrum_x_header(4, 25, 128, 2, 9000, 1);
    cfg_alone.push_str(&roce_nocc_flow(1, 3, 90_000, 9000, "0.000000100"));
    let img_alone = compile_str("hol_alone", &cfg_alone).expect("alone lowers");
    let res_alone =
        run_scalar_with_observations(&img_alone, None, ObservationMode::Full).expect("alone runs");
    let alone_finish = victim_delivery_finish_ns(&img_alone, &res_alone, 3);

    // Incast: GPUs 1, 2, 3 flood hot GPU 0 starting at t=0, tying up GPU 1's input credit pool
    // (initial_credits=2) at the congested egress to GPU 0. Victim flow GPU 1 -> GPU 3 starts at
    // t=100 ns and must be delayed by HOL blocking on GPU 1's shared input credit pool.
    let mut cfg_hol = single_switch_spectrum_x_header(4, 25, 128, 2, 9000, 1);
    cfg_hol.push_str(&roce_nocc_flow(1, 0, 900_000, 9000, "0.0"));
    cfg_hol.push_str(&roce_nocc_flow(2, 0, 900_000, 9000, "0.0"));
    cfg_hol.push_str(&roce_nocc_flow(3, 0, 900_000, 9000, "0.0"));
    cfg_hol.push_str(&roce_nocc_flow(1, 3, 90_000, 9000, "0.000000100"));
    let img_hol = compile_str("hol_incast", &cfg_hol).expect("hol lowers");
    let res_hol =
        run_scalar_with_observations(&img_hol, None, ObservationMode::Full).expect("hol runs");
    assert_all_roce_complete(&res_hol);
    let hol_finish = victim_delivery_finish_ns(&img_hol, &res_hol, 3);
    assert!(
        hol_finish > alone_finish,
        "victim flow sharing a credited input pool with an incast sender must be HOL-delayed ({hol_finish} vs {alone_finish} ns)"
    );
}

#[test]
fn multi_tier_up_down_credit_domains_are_live_and_lossless() {
    // 1) SpectrumX 2-tier (2 ASWs + 1 PSW) with cross-ASW traffic (up -> PSW -> down).
    let mut sx = r#"
seed = 7
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 2
nics_per_asw = 4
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
    // Cross-rail flows (odd GPUs -> even GPU 0, crossing ASW1 -> PSW -> ASW0) + same-ASW flow.
    sx.push_str(&roce_nocc_flow(1, 0, 450_000, 9000, "0.0"));
    sx.push_str(&roce_nocc_flow(3, 0, 450_000, 9000, "0.0"));
    sx.push_str(&roce_nocc_flow(2, 0, 450_000, 9000, "0.0"));
    sx.push_str(&roce_nocc_flow(4, 5, 450_000, 9000, "0.0"));
    let sx_img = compile_str("multitier_sx", &sx).expect("SpectrumX multi-tier lowers");
    let sx_res = run_scalar(&sx_img, None).expect("SpectrumX multi-tier runs");
    assert_all_roce_complete(&sx_res);

    // 2) FatTree k=4 up/down credit domain.
    let mut ft = r#"
seed = 11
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
propagation_ns = 500

[link.credit]
initial_credits = 4
unit_bytes = 1000
coalesce_units = 2
"#
    .to_owned();
    ft.push_str(&roce_nocc_flow(0, 15, 100_000, 1000, "0.0"));
    ft.push_str(&roce_nocc_flow(1, 15, 100_000, 1000, "0.0"));
    ft.push_str(&roce_nocc_flow(8, 15, 100_000, 1000, "0.0"));
    ft.push_str(&roce_nocc_flow(15, 0, 100_000, 1000, "0.0"));
    let ft_img = compile_str("multitier_fattree", &ft).expect("FatTree multi-tier lowers");
    let ft_res = run_scalar(&ft_img, None).expect("FatTree multi-tier runs");
    assert_all_roce_complete(&ft_res);

    // 3) 4-switch custom line (acyclic tree) with 3->1 incast (hostpfc_incast_lossless shape).
    let line = r#"
seed = 42
edges = [[0, 1], [1, 2], [2, 3]]
hosts = [0, 1, 2, 3]
duration = 0.05

[switch]
port_rate = 1000000000
capacity = 300
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"

[link.credit]
initial_credits = 8
unit_bytes = 1000
coalesce_units = 2
"#
    .to_owned()
        + &roce_nocc_flow(1, 0, 100_000, 1000, "0.0")
        + &roce_nocc_flow(2, 0, 100_000, 1000, "0.0")
        + &roce_nocc_flow(3, 0, 100_000, 1000, "0.0");
    let line_img = compile_str("multitier_line", &line).expect("line tree lowers");
    let line_res = run_scalar(&line_img, None).expect("line tree runs");
    assert_all_roce_complete(&line_res);
}

#[test]
fn admission_refuses_initial_credits_below_largest_packet() {
    // 3000 B packet at unit_bytes=1000 requires 3 credit units; initial_credits=2 must be refused.
    let mut bad = single_switch_spectrum_x_header(2, 25, 64, 2, 1000, 1);
    bad.push_str(&roce_nocc_flow(0, 1, 9000, 3000, "0.0"));
    let err = compile_str("credits_too_small", &bad)
        .expect_err("initial_credits < max packet units must be refused");
    assert!(
        err.to_string().to_lowercase().contains("credit"),
        "unexpected error: {err}"
    );

    // initial_credits=3 is exact minimum and must be accepted and complete.
    let mut ok = single_switch_spectrum_x_header(2, 25, 64, 3, 1000, 1);
    ok.push_str(&roce_nocc_flow(0, 1, 9000, 3000, "0.0"));
    let img = compile_str("credits_exact_min", &ok).expect("initial_credits == max units accepted");
    let res = run_scalar(&img, None).expect("runs cleanly at exact minimum credits");
    assert_all_roce_complete(&res);

    // Zero initial_credits, zero unit_bytes, zero coalesce_units, and coalesce > initial refused.
    for (label, ic, ub, cu) in [
        ("zero_ic", 0, 1000, 1),
        ("zero_ub", 4, 0, 1),
        ("zero_cu", 4, 1000, 0),
        ("cu_gt_ic", 4, 1000, 5),
    ] {
        let mut cfg = single_switch_spectrum_x_header(2, 25, 64, ic, ub, cu);
        cfg.push_str(&roce_nocc_flow(0, 1, 1000, 1000, "0.0"));
        assert!(
            compile_str(label, &cfg).is_err(),
            "{label} must be refused at admission"
        );
    }

    // Undersized switch queue capacity (4 inputs * 8 credits = 32 > capacity 10) must be refused.
    let mut small_cap = single_switch_spectrum_x_header(5, 25, 10, 8, 9000, 1);
    for src in 1..5 {
        small_cap.push_str(&roce_nocc_flow(src, 0, 90_000, 9000, "0.0"));
    }
    assert!(
        compile_str("small_switch_cap", &small_cap).is_err(),
        "switch capacity below sum of credited input pools must be refused"
    );
}

#[test]
fn admission_refuses_multi_tier_non_up_down_credit_domains() {
    // 1) Torus is not up/down -> refused.
    let torus = r#"
seed = 1
duration = 0.01

[topology]
category = "Torus"

[topology.torus]
dim = 2
n = 3

[switch]
port_rate = 10000000000
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"

[link.credit]
initial_credits = 4
unit_bytes = 1000
"#
    .to_owned()
        + &roce_nocc_flow(0, 4, 10_000, 1000, "0.0");
    let err = compile_str("refuse_torus", &torus).expect_err("Torus credit domain must be refused");
    assert!(
        err.to_string().to_lowercase().contains("up/down"),
        "expected up/down refusal, got: {err}"
    );

    // 2) Dragonfly is not up/down -> refused.
    let dragonfly = r#"
seed = 1
duration = 0.01

[topology]
category = "Dragonfly"

[topology.dragonfly]
routers_per_group = 2
global_ports_per_router = 2
hosts_per_router = 1

[switch]
port_rate = 10000000000
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"

[link.credit]
initial_credits = 4
unit_bytes = 1000
"#
    .to_owned()
        + &roce_nocc_flow(0, 5, 10_000, 1000, "0.0");
    let err = compile_str("refuse_dragonfly", &dragonfly)
        .expect_err("Dragonfly credit domain must be refused");
    assert!(
        err.to_string().to_lowercase().contains("up/down"),
        "expected up/down refusal, got: {err}"
    );

    // 3) Custom ring is cyclic (not up/down) -> refused.
    let ring = r#"
seed = 1
edges = [[0, 1], [1, 2], [2, 3], [3, 0]]
hosts = [0, 1, 2, 3]
duration = 0.01

[switch]
port_rate = 10000000000
capacity = 256
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"

[link.credit]
initial_credits = 4
unit_bytes = 1000
"#
    .to_owned()
        + &roce_nocc_flow(0, 2, 10_000, 1000, "0.0");
    let err =
        compile_str("refuse_ring", &ring).expect_err("custom ring credit domain must be refused");
    assert!(
        err.to_string().to_lowercase().contains("up/down"),
        "expected up/down refusal, got: {err}"
    );
}

#[test]
fn metal_and_cuda_reject_credited_images_at_validation() {
    let mut cfg = single_switch_spectrum_x_header(4, 25, 128, 4, 9000, 1);
    cfg.push_str(&roce_nocc_flow(1, 0, 90_000, 9000, "0.0"));
    let image = compile_str("backend_refusal", &cfg).expect("lowers for Scalar");
    validate(&image, Backend::Scalar).expect("Scalar accepts credit");
    for backend in [Backend::Metal, Backend::Cuda] {
        let err = validate(&image, backend)
            .expect_err("Metal and CUDA must reject credit images in the Scalar-first milestone");
        assert!(
            err.to_string().to_lowercase().contains("credit"),
            "{backend}: unexpected error {err}"
        );
    }
}

#[test]
fn mid_stall_checkpoints_revalidate_and_resume_identically() {
    let mut cfg = single_switch_spectrum_x_header(6, 25, 256, 4, 9000, 2);
    for src in 1..6 {
        cfg.push_str(&roce_nocc_flow(src, 0, 360_000, 9000, "0.0"));
    }
    let image = compile_str("checkpoint_resume", &cfg).expect("checkpoint fixture lowers");
    let full = run_scalar(&image, None).expect("full Scalar run");
    assert_all_roce_complete(&full);
    let mut saw_mid_run_credit_state = false;
    for horizon_ns in [100_u64, 250, 500, 1_000, 2_000, 5_000] {
        let cp = checkpoint(&image, horizon_ns);
        validate(&cp, Backend::Scalar)
            .unwrap_or_else(|e| panic!("checkpoint at {horizon_ns} ns failed validation: {e}"));
        if cp
            .host_states
            .iter()
            .filter_map(|h| h.pfc.as_deref())
            .any(|p| format!("{p:?}").contains("available_credits: 0"))
        {
            saw_mid_run_credit_state = true;
        }
        let resumed = run_scalar(&cp, None).expect("resumed Scalar run");
        assert_eq!(
            resumed.host_states, full.host_states,
            "resumed host states must match full run from {horizon_ns} ns"
        );
        assert_eq!(
            resumed.switch_states, full.switch_states,
            "resumed switch states must match full run from {horizon_ns} ns"
        );
        assert_eq!(
            resumed.pending_events, full.pending_events,
            "resumed pending events must match full run from {horizon_ns} ns"
        );
    }
    assert!(
        saw_mid_run_credit_state,
        "at least one checkpoint must capture a zero-credit parked sender"
    );
}

#[test]
fn scalar_cpu_and_partitioned_cpu_are_byte_identical_with_credits() {
    let mut cfg = r#"
seed = 7
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 2
nics_per_asw = 4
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
    cfg.push_str(&roce_nocc_flow(1, 0, 270_000, 9000, "0.0"));
    cfg.push_str(&roce_nocc_flow(3, 0, 270_000, 9000, "0.0"));
    cfg.push_str(&roce_nocc_flow(2, 0, 270_000, 9000, "0.0"));
    cfg.push_str(&roce_nocc_flow(5, 4, 270_000, 9000, "0.0"));
    let image = compile_str("partition_identity", &cfg).expect("lowers");
    let scalar = run_scalar(&image, None).expect("Scalar runs");
    assert_all_roce_complete(&scalar);

    let cpu1 = run_cpu(
        &image,
        None,
        CpuConfig {
            workers: 1,
            ..CpuConfig::default()
        },
    )
    .expect("CPU w=1 runs");
    assert_eq!(cpu1.result, scalar, "CPU w=1 must match Scalar");

    let cpu4 = run_cpu(
        &image,
        None,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
    )
    .expect("CPU w=4 runs");
    assert_eq!(cpu4.result, scalar, "CPU w=4 must match Scalar");

    let part_cfg = PartitionedConfig::cpu(
        2,
        PartitionPolicy::Lpt,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
    );
    let part = run_partitioned(&image, None, &part_cfg, ObservationMode::Summary)
        .expect("partitioned CPU k=2 runs");
    assert!(
        part.totals.cross_records > 0,
        "LPT partition must exchange cross-partition records (including CreditReturn)"
    );
    assert_eq!(
        part.result.into_run_result(&image).expect("concat"),
        scalar,
        "partitioned CPU k=2 must match Scalar byte-for-byte"
    );
}

#[test]
fn feature_off_images_and_results_keep_exact_main_fingerprints() {
    let cases = [
        (
            "configs/p15/hostpfc_incast_lossless.toml",
            0x43e1_d043_9b76_f4d0_u64,
            85_265_u64,
            0x2974_fef5_6bb8_bae3_u64,
            67_898_u64,
        ),
        (
            "configs/p15/roce_lossless_pfc.toml",
            0xafcb_2179_fb97_dca5_u64,
            60_166_u64,
            0xaa03_bbd8_1cd7_b0c5_u64,
            46_261_u64,
        ),
    ];
    for (fixture, img_fnv, img_bytes, res_fnv, res_bytes) in cases {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture);
        let image = compile_config(&path).expect("fixture lowers");
        assert_eq!(
            fingerprint(&image),
            (img_fnv, img_bytes),
            "{fixture}: image bytes changed"
        );
        let result = run_scalar(&image, None).expect("fixture runs");
        assert_eq!(
            fingerprint(&result),
            (res_fnv, res_bytes),
            "{fixture}: result bytes changed"
        );
    }
}

#[test]
fn roce_multi_qp_ecn_dcqcn_parks_and_revalidates_mid_stall() {
    let mut cfg = r#"
seed = 11
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 8
gpus_per_server = 2
nics_per_asw = 4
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
capacity = 256
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 33_554_432
ecn_by_rate = [
    { rate_bps = 12000000000000, kmin_bytes = 9_000, kmax_bytes = 36_000, pmax = 0.5 },
]

[link]
mode = "Credit"

[link.credit]
initial_credits = 2
unit_bytes = 9000
coalesce_units = 2
"#
    .to_owned();
    // Two RoCE DCQCN queue pairs on the SAME host (host 1) plus incast contenders to host 0.
    for (src, dst, prio) in [
        (1, 0, 3),
        (1, 0, 4),
        (2, 0, 3),
        (3, 0, 3),
        (4, 0, 3),
        (5, 0, 3),
    ] {
        let _ = writeln!(
            cfg,
            r#"
[[flow]]
flow_type = "RoCE"
priority = {prio}
graph = [[{src}, {dst}]]

[flow.traffic]
initial_delay = 0.0
size = 180000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 9000, high = 9000 }}

[flow.traffic.dcqcn]
rate_gbps = 12000.0
min_rate_gbps = 120.0
max_rate_gbps = 12000.0
g = 0.00390625
ai_rate_gbps = 60.0
hai_rate_gbps = 600.0
rp_timer_ns = 50000
pacing_interval_ns = 10

[flow.traffic.roce]
congestion_control = "dcqcn"
retransmit_timeout_ns = 0
feedback_priority = 3
ack_size_bytes = 60
window_bytes = 0
"#
        );
    }

    let image = compile_str("roce_dcqcn_park", &cfg).expect("multi-QP RoCE DCQCN credit lowers");
    let full = run_scalar(&image, None).expect("full Scalar run");
    assert_all_roce_complete(&full);

    let mut saw_pause_parked = false;
    for horizon_ns in [40_u64, 80, 120, 200, 350, 600, 1_000, 2_000] {
        let cp = checkpoint(&image, horizon_ns);
        validate(&cp, Backend::Scalar)
            .unwrap_or_else(|e| panic!("RoCE DCQCN checkpoint at {horizon_ns} ns failed: {e}"));
        if cp.host_states.iter().any(|h| {
            h.pfc
                .as_deref()
                .is_some_and(|p| p.pause_parked.iter().any(|set| !set.is_empty()))
        }) {
            saw_pause_parked = true;
        }
        let resumed = run_scalar(&cp, None).expect("resumed Scalar run");
        assert_eq!(resumed.host_states, full.host_states);
        assert_eq!(resumed.switch_states, full.switch_states);
        assert_eq!(resumed.pending_events, full.pending_events);
    }
    assert!(
        saw_pause_parked,
        "at least one checkpoint must observe a RoCE pacer parked in HostPfcState::pause_parked"
    );

    let cpu4 = run_cpu(
        &image,
        None,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
    )
    .expect("CPU w=4 runs");
    assert_eq!(cpu4.result, full);

    let part_cfg = PartitionedConfig::cpu(
        2,
        PartitionPolicy::Lpt,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
    );
    let part = run_partitioned(&image, None, &part_cfg, ObservationMode::Summary)
        .expect("partitioned CPU k=2 runs");
    assert_eq!(
        part.result.into_run_result(&image).expect("concat"),
        full,
        "partitioned CPU must match Scalar on RoCE DCQCN credit"
    );
}

#[test]
fn non_fifo_schedulers_drr_wrr_sp_wfq_preserve_liveness_losslessness_and_identity() {
    let disciplines = [
        ("DRR", "weights = [1000, 2000]"),
        ("WRR", "weights = [1, 2]"),
        ("SP", "priorities = [0, 1]"),
        ("WFQ", "weights = [1, 2]"),
    ];
    for (discipline, extra) in disciplines {
        let mut cfg = format!(
            r#"
seed = 19
duration = 0.02

[topology]
category = "FatTree"

[topology.fat_tree]
k = 4
hosts_per_edge = 1

[routing]
policy = "FatTreeEcmp"

[switch]
port_rate = 100000000000
capacity = 256
discipline = "{discipline}"
{extra}
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 50

[link.credit]
initial_credits = 4
unit_bytes = 1000
coalesce_units = 2
"#
        );
        for (src, prio) in [(1, 0), (2, 1), (4, 0), (5, 1), (6, 0)] {
            let _ = writeln!(
                cfg,
                r#"
[[flow]]
flow_type = "PacketDistribution"
priority = {prio}
graph = [[{src}, 0]]

[flow.traffic]
initial_delay = 0.0
size = 12000
arr_dist = {{ type = "Uniform", low = 0.0000001, high = 0.0000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
"#
            );
        }
        let image = compile_str(&format!("sched_{discipline}"), &cfg)
            .unwrap_or_else(|e| panic!("{discipline}: failed to lower: {e}"));
        let full = run_scalar(&image, None)
            .unwrap_or_else(|e| panic!("{discipline}: Scalar run failed: {e}"));
        assert_eq!(full.summary.dropped_packets, 0, "{discipline}: zero drops");
        assert_eq!(
            full.summary.received_packets, 60,
            "{discipline}: all 5 * 12 packets delivered"
        );
        assert_eq!(
            full.summary.sourced_packets, 60,
            "{discipline}: all 60 packets sourced"
        );

        let cp = checkpoint(&image, 400);
        validate(&cp, Backend::Scalar)
            .unwrap_or_else(|e| panic!("{discipline}: checkpoint failed validation: {e}"));
        let resumed = run_scalar(&cp, None).expect("resumed Scalar run");
        assert_eq!(
            resumed.host_states, full.host_states,
            "{discipline}: resumed host states must match"
        );
        assert_eq!(
            resumed.switch_states, full.switch_states,
            "{discipline}: resumed switch states must match"
        );

        let cpu4 = run_cpu(
            &image,
            None,
            CpuConfig {
                workers: 4,
                ..CpuConfig::default()
            },
        )
        .expect("CPU w=4 runs");
        assert_eq!(
            cpu4.result, full,
            "{discipline}: CPU w=4 must match Scalar byte-for-byte"
        );
    }
}

#[test]
fn variable_packet_sizes_use_exact_ceil_units_and_hol_park() {
    // unit_bytes = 1000, initial_credits = 9, coalesce_units = 3:
    // flow A sends 9000 B (9 units); flow B sends 1500 B (ceil(1500/1000) = 2 units);
    // flow C sends 64 B (1 unit). All three share host 0 -> switch 0 -> host 1.
    let cfg = r#"
seed = 23
duration = 0.01
edges = [[0, 2], [1, 2]]
hosts = [0, 1]

[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 100

[link.credit]
initial_credits = 9
unit_bytes = 1000
coalesce_units = 3

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 90000
arr_dist = { type = "Uniform", low = 0.0000002, high = 0.0000002 }
pkt_size_dist = { type = "DiscreteUniform", low = 9000, high = 9000 }

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.00000005
size = 15000
arr_dist = { type = "Uniform", low = 0.0000001, high = 0.0000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 1500, high = 1500 }

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.00000008
size = 640
arr_dist = { type = "Uniform", low = 0.0000001, high = 0.0000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 64, high = 64 }
"#;
    let image = compile_str("variable_units", cfg).expect("lowers");
    let full = run_scalar(&image, None).expect("Scalar runs");
    assert_eq!(full.summary.dropped_packets, 0);
    assert_eq!(full.summary.received_packets, 30);

    for horizon_ns in [100_u64, 500, 1_500, 3_000] {
        let cp = checkpoint(&image, horizon_ns);
        validate(&cp, Backend::Scalar)
            .unwrap_or_else(|e| panic!("variable-unit checkpoint at {horizon_ns} ns failed: {e}"));
        let resumed = run_scalar(&cp, None).expect("resume");
        assert_eq!(resumed.host_states, full.host_states);
        assert_eq!(resumed.switch_states, full.switch_states);
    }

    let cpu4 = run_cpu(
        &image,
        None,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
    )
    .expect("CPU w=4");
    assert_eq!(cpu4.result, full);
}

#[test]
fn validator_rejects_corrupted_credit_state_and_cyclic_cdg() {
    let mut cfg = single_switch_spectrum_x_header(4, 25, 128, 4, 9000, 2);
    cfg.push_str(&roce_nocc_flow(1, 0, 180_000, 9000, "0.0"));
    cfg.push_str(&roce_nocc_flow(2, 0, 180_000, 9000, "0.0"));
    let base = compile_str("validator_negatives", &cfg).expect("base lowers");
    validate(&base, Backend::Scalar).expect("base valid");

    // 1. Tampered available_credits (too low -> conservation violated).
    let mut bad = base.clone();
    bad.host_states
        .iter_mut()
        .find_map(|h| h.pfc.as_deref_mut().and_then(|p| p.credit.as_deref_mut()))
        .expect("credited host")
        .available_credits -= 1;
    assert!(
        validate(&bad, Backend::Scalar).is_err(),
        "must reject missing credit unit (conservation)"
    );

    // 2. Tampered available_credits (exceeds initial_credits).
    let mut bad = base.clone();
    bad.host_states
        .iter_mut()
        .find_map(|h| h.pfc.as_deref_mut().and_then(|p| p.credit.as_deref_mut()))
        .expect("credited host")
        .available_credits += 1;
    assert!(
        validate(&bad, Backend::Scalar).is_err(),
        "must reject available_credits > initial_credits"
    );

    // 3. Tampered occupancy_units (disagrees with queued packets).
    let mut bad = base.clone();
    bad.switch_states
        .iter_mut()
        .flat_map(|s| s.queues.iter_mut())
        .find_map(|q| q.credit_state_mut().and_then(|c| c.ingresses.first_mut()))
        .expect("credit ingress")
        .occupancy_units = 1;
    assert!(
        validate(&bad, Backend::Scalar).is_err(),
        "must reject occupancy_units disagreeing with queued packets"
    );

    // 4. pending_return_units >= coalesce_units.
    let mut bad = base.clone();
    bad.switch_states
        .iter_mut()
        .flat_map(|s| s.queues.iter_mut())
        .find_map(|q| q.credit_state_mut().and_then(|c| c.ingresses.first_mut()))
        .expect("credit ingress")
        .pending_return_units = 2;
    assert!(
        validate(&bad, Backend::Scalar).is_err(),
        "must reject pending_return_units >= coalesce_units"
    );

    // 5. Rule Y: occupancy_units == 0 && pending_return_units > 0.
    let mut bad = base.clone();
    bad.switch_states
        .iter_mut()
        .flat_map(|s| s.queues.iter_mut())
        .find_map(|q| q.credit_state_mut().and_then(|c| c.ingresses.first_mut()))
        .expect("credit ingress")
        .pending_return_units = 1;
    assert!(
        validate(&bad, Backend::Scalar).is_err(),
        "must reject unreturned pending credits on empty queue (Rule Y)"
    );

    // 6. Missing downstream ingress tracker (route coverage leak).
    let mut bad = base.clone();
    bad.switch_states
        .iter_mut()
        .flat_map(|s| s.queues.iter_mut())
        .find_map(|q| q.credit_state_mut())
        .filter(|c| !c.ingresses.is_empty())
        .expect("credit ingress queue")
        .ingresses
        .pop();
    assert!(
        validate(&bad, Backend::Scalar).is_err(),
        "must reject missing downstream credit ingress tracker"
    );

    // 7. Mixed PFC and Credit on the same image (another switch queue carrying PFC).
    let mut bad = base.clone();
    bad.switch_states
        .iter_mut()
        .flat_map(|s| s.queues.iter_mut())
        .find(|q| q.pfc.is_none())
        .expect("uncontrolled switch queue")
        .pfc = Some(SwitchLinkControl::Pfc(PfcQueueState {
        paused_by_controller: Default::default(),
        ingresses: vec![PfcIngressState {
            controlled_link: bad.links[0].id,
            control_channel_index: 0,
            buffer_capacity_bytes: [0; 8],
            max_frame_bytes: [0; 8],
            xoff_threshold_bytes: [0; 8],
            xon_threshold_bytes: [0; 8],
            occupancy_bytes: [0; 8],
            pause_asserted: [false; 8],
        }],
    }));
    assert!(
        validate(&bad, Backend::Scalar).is_err(),
        "must reject mixed PFC and credit state"
    );

    // 8. ECN byte capacity below sum(initial_credits * unit_bytes).
    let mut bad = base.clone();
    let q = bad
        .switch_states
        .iter_mut()
        .flat_map(|s| s.queues.iter_mut())
        .find(|q| q.credit_state().is_some_and(|c| !c.ingresses.is_empty()))
        .expect("credited switch queue");
    q.drop_mark = DropMarkPolicy::EcnRamp(days_executor::EcnRampPolicy {
        kmin_bytes: 1_000,
        kmax_bytes: 2_000,
        pmax_numerator: 1,
        pmax_denominator: 2,
        capacity_bytes: 9_000, // below 2 * 4 * 9000 = 72_000
    });
    assert!(
        validate(&bad, Backend::Scalar).is_err(),
        "must reject ECN byte capacity below sum of credited input pools"
    );

    // 9. Cyclic CDG in a hand-built SimulationImage (two flows forming L1 -> L2 and L2 -> L1).
    let line_cfg = r#"
seed = 1
duration = 0.005
edges = [[0, 2], [2, 3], [3, 1]]
hosts = [0, 1]

[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 10

[link.credit]
initial_credits = 4
unit_bytes = 1000
coalesce_units = 1

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 1]]
[flow.traffic]
initial_delay = 0.0
size = 2000
arr_dist = { type = "Uniform", low = 100, high = 100 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[[flow]]
flow_type = "PacketDistribution"
graph = [[1, 0]]
[flow.traffic]
initial_delay = 0.0
size = 2000
arr_dist = { type = "Uniform", low = 100, high = 100 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let mut cyclic = compile_str("cyclic_cdg_base", line_cfg).expect("line lowers");
    validate(&cyclic, Backend::Scalar).expect("acyclic line validates");
    // Corrupt flow 1's reverse_route to introduce a synthetic CDG cycle between the two
    // switch-to-switch credited links (`l_ab` -> `l_ba` -> `l_ab`).
    let l_ab = cyclic.flows[0].route[1];
    let l_ba = cyclic.flows[1].route[1];
    cyclic.flows[0].reverse_route = vec![l_ab, l_ba];
    cyclic.flows[1].reverse_route = vec![l_ba, l_ab];
    let err = validate(&cyclic, Backend::Scalar)
        .expect_err("validator must reject cyclic credit dependency graph");
    assert!(
        err.to_string().to_lowercase().contains("cyclic")
            || err.to_string().to_lowercase().contains("route"),
        "unexpected cyclic error: {err}"
    );

    // 10. Invalid TOML parameters and unknown key in [link.credit].
    let bad_tomls = [
        (
            "unknown_key",
            r#"
seed = 1
duration = 0.001
edges = [[0, 2], [1, 2]]
hosts = [0, 1]
[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "Credit"
[link.credit]
initial_credits = 4
unit_bytes = 1000
unknown_credit_knob = 1
"#,
        ),
        (
            "missing_table",
            r#"
seed = 1
duration = 0.001
edges = [[0, 2], [1, 2]]
hosts = [0, 1]
[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "Credit"
"#,
        ),
        (
            "table_without_mode",
            r#"
seed = 1
duration = 0.001
edges = [[0, 2], [1, 2]]
hosts = [0, 1]
[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "None"
[link.credit]
initial_credits = 4
unit_bytes = 1000
"#,
        ),
        (
            "zero_credits",
            r#"
seed = 1
duration = 0.001
edges = [[0, 2], [1, 2]]
hosts = [0, 1]
[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "Credit"
[link.credit]
initial_credits = 0
unit_bytes = 1000
"#,
        ),
        (
            "zero_unit_bytes",
            r#"
seed = 1
duration = 0.001
edges = [[0, 2], [1, 2]]
hosts = [0, 1]
[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "Credit"
[link.credit]
initial_credits = 4
unit_bytes = 0
"#,
        ),
        (
            "coalesce_zero",
            r#"
seed = 1
duration = 0.001
edges = [[0, 2], [1, 2]]
hosts = [0, 1]
[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "Credit"
[link.credit]
initial_credits = 4
unit_bytes = 1000
coalesce_units = 0
"#,
        ),
        (
            "coalesce_gt_initial",
            r#"
seed = 1
duration = 0.001
edges = [[0, 2], [1, 2]]
hosts = [0, 1]
[switch]
port_rate = 100000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
mode = "Credit"
[link.credit]
initial_credits = 4
unit_bytes = 1000
coalesce_units = 5
"#,
        ),
    ];
    for (name, text) in bad_tomls {
        assert!(
            compile_str(name, text).is_err(),
            "{name}: invalid [link.credit] config must be refused"
        );
    }
}

#[test]
fn rubin_nvl72_shaped_credit_smoke_preserves_26ns_lookahead_and_losslessness() {
    // Rubin NVL72 1-rack parameters (12 Tb/s, 25 ns link & NVLink propagation, 32 MiB switch
    // buffer, 9000 B MTU, SimAiEcmp, RoCE + ECN ramp), scaled to 16 GPUs across 2 ASWs + 1 PSW
    // so the test exercises same-server NVLink notify lanes, same-ASW EP traffic, and cross-ASW
    // spine traffic in milliseconds.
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
"#
    .to_owned();
    // Mix of same-server TP2 (NVLink notify: 0->1), same-ASW EP (2->0, 4->0, 6->0),
    // and cross-ASW spine DP/gather (8->0, 10->2, 12->4, 14->6).
    for (src, dst) in [
        (0, 1),
        (2, 0),
        (4, 0),
        (6, 0),
        (8, 0),
        (10, 2),
        (12, 4),
        (14, 6),
    ] {
        cfg.push_str(&roce_nocc_flow(src, dst, 900_000, 9000, "0.0"));
    }

    let image = compile_str("rubin_credit_smoke", &cfg).expect("Rubin credit smoke lowers");
    validate(&image, Backend::Scalar).expect("Rubin credit smoke validates");

    // Every credit-return control channel crosses a 12 Tb/s, 25 ns link with a 64 B frame:
    // min_delay_ns = 25 + ceil(64 * 8 / 12e12) = 26 ns (p19/fabrics.md lookahead preserved).
    let mut control_channels = 0_usize;
    for sw in &image.switch_states {
        for q in &sw.queues {
            if let Some(credit) = q.credit_state() {
                for ingress in &credit.ingresses {
                    let ch = &image.channels[ingress.control_channel_index as usize];
                    let link = &image.links[ch.link.0 as usize];
                    assert_eq!(
                        ch.min_delay_ns,
                        link.delay_ns(CREDIT_RETURN_FRAME_BYTES).unwrap()
                    );
                    assert_eq!(
                        ch.min_delay_ns, 26,
                        "Rubin 12 Tb/s 25 ns reverse delay is 26 ns"
                    );
                    control_channels += 1;
                }
            }
        }
    }
    assert!(control_channels > 0, "must wire credit control channels");

    let scalar = run_scalar(&image, None).expect("Rubin credit Scalar runs");
    assert_all_roce_complete(&scalar);
    let cpu4 = run_cpu(
        &image,
        None,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
    )
    .expect("Rubin credit CPU w=4 runs");
    assert_eq!(cpu4.result, scalar);
}
