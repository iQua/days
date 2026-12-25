//! Lowering RoCE queue pairs with `congestion_control` set to `"dcqcn"` (default) or `"none"`.
//! A `"none"` pair omits the DCQCN table and uses an inert controller. It paces at its source
//! host's line rate, one MTU per `ceil(MTU * 8e9 / rate_bps)` ns.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use days::scenario::compile_config;
use days_executor::{FlowGeneratorKind, RoceGenerator, SimulationImage};

fn repository(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(path)
}

fn lower(path: &str) -> SimulationImage {
    compile_config(repository(path)).unwrap_or_else(|error| panic!("{path} must lower: {error}"))
}

fn lower_text(config: &str) -> Result<SimulationImage, String> {
    static ID: AtomicU64 = AtomicU64::new(0);
    let path = std::env::temp_dir().join(format!(
        "days-roce-fixed-rate-{}-{}.toml",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, config).expect("write scenario");
    let image = compile_config(&path).map_err(|error| error.to_string());
    std::fs::remove_file(&path).expect("remove scenario");
    image
}

fn read(path: &str) -> String {
    std::fs::read_to_string(repository(path)).expect("read scenario")
}

/// `text` with `line` inserted after every line that is exactly a `[*.traffic.roce]` header.
fn after_roce_headers(text: &str, line: &str) -> String {
    let mut out = String::new();
    let mut count = 0;
    for current in text.lines() {
        out.push_str(current);
        out.push('\n');
        let trimmed = current.trim();
        if trimmed.starts_with('[') && trimmed.ends_with(".traffic.roce]") {
            out.push_str(line);
            out.push('\n');
            count += 1;
        }
    }
    assert!(count > 0, "no [*.traffic.roce] header");
    out
}

/// `text` with every `[*.traffic.dcqcn]` table and variable window removed, and every queue pair
/// set to `"none"`.
fn to_nocc(text: &str) -> String {
    let mut out = String::new();
    let mut skipping = false;
    for current in text.lines() {
        let trimmed = current.trim();
        if trimmed.starts_with('[') {
            skipping = trimmed.ends_with(".traffic.dcqcn]") || trimmed == "[dcqcn]";
        }
        if !skipping && !trimmed.starts_with("variable_window") {
            out.push_str(current);
            out.push('\n');
        }
    }
    after_roce_headers(&out, "congestion_control = \"none\"")
}

fn queue_pairs(image: &SimulationImage) -> Vec<RoceGenerator> {
    image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter_map(|generator| match generator.kind {
            FlowGeneratorKind::Roce(roce) => Some(roce),
            _ => None,
        })
        .collect()
}

/// A fixed-rate controller starts disarmed at line rate with zero gains and all controller
/// intervals set to `u64::MAX`.
fn assert_fixed_rate(roce: &RoceGenerator, rate_bps: u64, interval_ns: u64) {
    let controller = roce.controller;
    let config = controller.config;
    assert_eq!(
        (
            config.initial_rate_bps,
            config.minimum_rate_bps,
            config.maximum_rate_bps
        ),
        (rate_bps, rate_bps, rate_bps)
    );
    assert_eq!(
        (
            config.additive_rate_bps,
            config.hyper_rate_bps,
            config.g_q63
        ),
        (0, 0, 0)
    );
    assert_eq!(
        (
            config.alpha_interval_ns,
            config.decrease_interval_ns,
            config.increase_interval_ns
        ),
        (u64::MAX, u64::MAX, u64::MAX)
    );
    assert_eq!(
        (config.fast_recovery_steps, config.clamp_target_rate),
        (0, false)
    );
    assert_eq!(
        (controller.current_rate_bps, controller.target_rate_bps),
        (rate_bps, rate_bps)
    );
    assert!(!controller.armed);
    assert_eq!(roce.pacer.pacing_interval_ns, interval_ns);
    assert!(
        format!("{roce:?}").contains("congestion_control: None"),
        "{roce:?}"
    );
}

#[test]
fn none_paces_at_the_host_line_rate_with_the_inert_controller() {
    let image = lower("configs/roce_fixed_rate/roce_fixed_rate_marked.toml");
    let pairs = queue_pairs(&image);
    assert_eq!(pairs.len(), 4);
    for roce in &pairs {
        // 1 Gbps ports, 1,000 B packets: ceil(1000 * 8e9 / 1e9) = 8,000 ns.
        assert_fixed_rate(roce, 1_000_000_000, 8_000);
    }
}

#[test]
fn none_on_the_rail_paces_at_the_nic_rate() {
    // 100 Gbps NICs and 400 Gbps uplinks; the pacer takes the host's NIC link.
    let text = to_nocc(&read("configs/rail/rail_mini_roce.toml"));
    let image = lower_text(&text).expect("rail none lowers");
    let pairs = queue_pairs(&image);
    assert!(!pairs.is_empty());
    for roce in &pairs {
        let mtu = roce.pacer.mtu_bytes;
        let rate = 100_000_000_000_u64;
        let interval = (mtu * 8 * 1_000_000_000).div_ceil(rate);
        assert_fixed_rate(roce, rate, interval);
    }
}

#[test]
fn explicit_dcqcn_lowers_to_the_default_image() {
    for path in [
        "configs/roce/roce_cnp_under_pfc.toml",
        "configs/roce/roce_ring_allreduce_lossless.toml",
    ] {
        let text = read(path);
        let explicit = lower_text(&after_roce_headers(&text, "congestion_control = \"dcqcn\""))
            .unwrap_or_else(|error| panic!("{path} with explicit dcqcn: {error}"));
        assert_eq!(
            format!("{explicit:#?}"),
            format!("{:#?}", lower(path)),
            "{path}"
        );
        assert!(!format!("{explicit:?}").contains("congestion_control"));
    }
}

#[test]
fn none_refuses_a_dcqcn_table() {
    let text = after_roce_headers(
        &read("configs/roce/roce_cnp_under_pfc.toml"),
        "congestion_control = \"none\"",
    );
    let error = lower_text(&text).expect_err("none with [dcqcn] must be refused");
    assert!(
        error.contains("congestion_control = \"none\"")
            && error.contains("traffic.roce")
            && error.contains("traffic.dcqcn"),
        "{error}"
    );
}

#[test]
fn none_refuses_a_variable_window() {
    let text = after_roce_headers(
        &to_nocc(&read("configs/roce/roce_cnp_under_pfc.toml")),
        "window_bytes = 8000\nvariable_window = true",
    );
    let error = lower_text(&text).expect_err("none with a variable window must be refused");
    assert!(
        error.contains("variable_window") && error.contains("congestion_control = \"none\""),
        "{error}"
    );
    // A fixed window is allowed.
    let fixed = after_roce_headers(
        &to_nocc(&read("configs/roce/roce_cnp_under_pfc.toml")),
        "window_bytes = 8000",
    );
    let image = lower_text(&fixed).expect("none with a fixed window lowers");
    assert!(
        queue_pairs(&image)
            .iter()
            .all(|roce| roce.window_bytes == 8_000)
    );
}

#[test]
fn unknown_congestion_control_values_are_refused() {
    for value in ["timely", "DCQCN", "None", ""] {
        let text = after_roce_headers(
            &read("configs/roce/roce_cnp_under_pfc.toml"),
            &format!("congestion_control = \"{value}\""),
        );
        let error = lower_text(&text).expect_err("unknown value must be refused");
        assert!(
            error.contains("congestion_control")
                && error.contains(&format!("\"{value}\""))
                && error.contains("traffic.roce"),
            "{value}: {error}"
        );
    }
}

#[test]
fn dcqcn_still_requires_its_table() {
    let text = to_nocc(&read("configs/roce/roce_cnp_under_pfc.toml")).replace(
        "congestion_control = \"none\"",
        "congestion_control = \"dcqcn\"",
    );
    let error = lower_text(&text).expect_err("dcqcn without [dcqcn] must be refused");
    assert!(error.contains("traffic.dcqcn"), "{error}");
}

/// Pin the size and FNV-1a hash of each rendered image to catch changes in flow IDs, seeds,
/// routes or debug formatting.
#[test]
fn every_roce_fixture_lowers_to_the_image_it_lowered_to_on_main() {
    const IMAGES: &[(&str, usize, u64)] = &[
        (
            "configs/host_pfc/host_pfc_bidir_drr.toml",
            121_553,
            0xade7_cf93_9093_6725,
        ),
        (
            "configs/host_pfc/host_pfc_bidir_wrr.toml",
            121_493,
            0xa964_5161_abc4_56d5,
        ),
        (
            "configs/host_pfc/host_pfc_incast_lossless.toml",
            84_972,
            0x8ac1_f3e6_c2be_01e3,
        ),
        (
            "configs/host_pfc/host_pfc_multi_qp_tcp.toml",
            98_874,
            0xeac8_c988_c9a4_cbde,
        ),
        (
            "configs/roce/roce_allgather_compute_lossy.toml",
            226_704,
            0x4653_ce81_207e_825b,
        ),
        (
            "configs/roce/roce_allgather_lossless.toml",
            146_499,
            0xfc77_f3b3_2070_e0ba,
        ),
        (
            "configs/roce/roce_cnp_under_pfc.toml",
            77_010,
            0x2517_e37e_70d8_d4cc,
        ),
        (
            "configs/roce/roce_compute_dag.toml",
            244_442,
            0x4184_7bb2_fac6_9b9e,
        ),
        (
            "configs/roce/roce_feedback_priority.toml",
            77_147,
            0x04f6_e28f_7c6a_a31f,
        ),
        (
            "configs/roce/roce_gbn_lossy.toml",
            60_830,
            0xd69d_dad0_728e_8215,
        ),
        (
            "configs/roce/roce_lossless_pfc.toml",
            61_054,
            0xa307_34fa_9648_638f,
        ),
        (
            "configs/roce/roce_mixed_tcp.toml",
            69_625,
            0xead4_6490_8b0e_096f,
        ),
        (
            "configs/roce/roce_nack_only.toml",
            44_983,
            0xd824_b646_87e5_8f0c,
        ),
        (
            "configs/roce/roce_ring_allreduce_lossless.toml",
            223_204,
            0xd284_d698_abf4_b40a,
        ),
        (
            "configs/roce/roce_ring_lossy.toml",
            208_439,
            0x5a2a_01ce_eb5f_f7fc,
        ),
        // The background pair starts at 100 us so a stage releases on a paused class.
        (
            "configs/roce/roce_ring_release_paused.toml",
            228_421,
            0x822f_dd07_a355_e9c6,
        ),
        (
            "configs/roce/roce_tcp_mixed_collectives.toml",
            178_360,
            0xd247_efec_f453_43cc,
        ),
        (
            "configs/roce/roce_timeout.toml",
            44_989,
            0xa78f_25a1_7562_071e,
        ),
        (
            "configs/dcqcn_controller/dcqcn_mlx_blocked.toml",
            63_608,
            0x28f7_ddcc_aa6e_f72d,
        ),
        (
            "configs/dcqcn_controller/dcqcn_mlx_coincident_grid_qp.toml",
            76_981,
            0xad70_2700_fca5_dbc2,
        ),
        (
            "configs/dcqcn_controller/dcqcn_mlx_coincident_pending.toml",
            63_619,
            0xafa4_e5af_33c1_76c9,
        ),
        (
            "configs/dcqcn_controller/dcqcn_mlx_coincident_qp.toml",
            77_003,
            0x1be7_a627_bd9c_cbaa,
        ),
        (
            "configs/dcqcn_controller/dcqcn_mlx_coincident.toml",
            63_614,
            0x0282_68fc_c7b0_d97e,
        ),
        (
            "configs/dcqcn_controller/dcqcn_mlx_window.toml",
            89_889,
            0x03e3_2ed9_7df3_0442,
        ),
        // Reverse rail links use the 60 B ACK size for `max_frame_bytes`.
        (
            "configs/rail/rail_mini_roce.toml",
            769_546,
            0xe666_49e8_a7ca_4018,
        ),
        (
            "configs/rail/rail_mini_tcp_allgather.toml",
            273_344,
            0x309c_0f8d_944e_e696,
        ),
        (
            "configs/roce_windows/roce_long_flow_cutoff.toml",
            234_254,
            0x4fd1_eabb_78d9_2eeb,
        ),
        // Frame bounds account for the different sizes of forward and reply packets.
        (
            "tests/fixtures/aicb/reduced-dense-megatron.toml",
            1_648_263,
            0xd8d5_beba_fd57_bd64,
        ),
    ];
    for &(path, bytes, fnv1a64) in IMAGES {
        let text = format!("{:#?}", lower(path));
        let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
        });
        assert_eq!(
            (text.len(), hash),
            (bytes, fnv1a64),
            "{path}: the lowered image moved (got bytes={} fnv1a64={hash:016x})",
            text.len()
        );
    }
}
