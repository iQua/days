//! PFC service must preserve packet order and full results across five switch disciplines.
//!
//! The three-source incast in `tests/pfc_device.rs` pauses lossless priorities 3 and 1.
//! Priority 0 stays eligible even behind a paused head. For each discipline, compare Scalar
//! with CPU at one and three workers on the full run and on resumptions from checkpoints
//! taken at eighths of the run while a switch queue is paused.
//!
//! Pin the byte length and FNV-1a64 hash of each pretty-printed full result, including the
//! scheduler certificate records. Removing just the FIFO records must recover every FIFO
//! fingerprint from before those records were included.
//!
//! Run `cargo test -p days-sh --test pfc_service_identity` in the default matrix.

use std::fs;

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, MechanismTransitionRecord, ObservationMode, RunResult, SimulationImage,
    run_cpu_with_observations, run_scalar_with_observations,
};

/// Full FIFO results with the scheduler certificate records removed.
const FIFO_BEFORE_CERTIFICATES: &[(u64, u64)] = &[
    (641_403, 0x9513_c6fc_ff79_fc5b),
    (545_896, 0x1d91_02e9_d0f7_e32d),
    (480_269, 0xc4bb_eb36_dc82_aa85),
    (396_215, 0xddd2_1aaa_5223_81cf),
    (335_027, 0xce80_75fa_3453_a2d0),
    (262_936, 0xf0ff_5826_e152_2f78),
    (193_194, 0xbcd4_e4af_0958_357a),
    (142_490, 0xc551_f76b_e48e_e0fd),
];

/// Per discipline: (bytes, FNV-1a64) of the full run, then of each paused-checkpoint resumption.
const ANCHORS: [(&str, &[(u64, u64)]); 5] = [
    (
        "FIFO",
        &[
            (1_898_551, 0x9674_b38d_dafb_10f1),
            (1_620_948, 0x5c98_461d_628b_e8d6),
            (1_392_719, 0x7935_abd7_46e9_266d),
            (1_128_154, 0x30aa_ba81_6ea2_99bf),
            (907_176, 0xd0d7_7335_0e28_d185),
            (683_503, 0x946e_d64c_1ef4_3add),
            (457_999, 0xad37_f9e8_7590_18a2),
            (276_824, 0xc88e_344a_cd0f_9144),
        ],
    ),
    (
        "SP",
        &[
            (1_766_707, 0x0aba_ffff_9d10_50a6),
            (1_515_258, 0x44e0_3e6b_dbf6_4b40),
            (1_293_846, 0xba87_5f40_1f43_a1a2),
            (1_066_944, 0x8a98_e4c8_022e_c3a4),
            (836_308, 0x6b70_c440_f8bc_5d3a),
            (635_847, 0xebd0_0480_c678_33e4),
            (431_987, 0x10c1_a6e1_cd51_591e),
            (267_721, 0x5035_b69e_d708_56fb),
        ],
    ),
    // WFQ uses exact fluid finish times. DRR resets credit when a queue drains.
    (
        "WFQ",
        &[
            (10_993_355, 0x344b_e0c1_6585_3bb8),
            (10_281_876, 0xa90f_ec43_2da9_f28c),
            (9_374_060, 0x37f8_522d_d01c_5a55),
            (8_142_812, 0x25ef_82cf_1468_487a),
            (6_603_974, 0x3f8a_d705_7c78_5550),
            (5_028_891, 0xd8c7_43c0_048a_6624),
            (3_416_172, 0x3edd_a8aa_e43a_b40f),
            (1_813_015, 0xc411_da2f_34ce_2d3c),
        ],
    ),
    (
        // After classes 0 and 1 drain, class 2 spends 3,000 bytes in
        // three packets. Class 0 then sends four and carries 500 bytes.
        "DRR",
        &[
            (4_576_200, 0x39f6_7c33_4d48_573a),
            (4_321_331, 0x6690_ebfc_a171_7906),
            (3_983_364, 0xab42_7ccd_e353_dd40),
            (3_483_395, 0xba3e_5b7e_d7e4_b05c),
            (2_839_331, 0xad25_8482_1694_31ec),
            (2_209_031, 0x4f95_8c03_09d6_5d59),
            (1_524_897, 0x8e0c_3949_7a6c_7b69),
            (845_225, 0x487b_ce18_64f1_7224),
        ],
    ),
    (
        "WRR",
        &[
            (4_561_125, 0x2f9a_c0ef_65eb_dd4d),
            (4_321_342, 0xb24f_e1dd_d850_e8ff),
            (3_977_703, 0x6d04_bdd3_8198_3ee8),
            (3_510_958, 0x9cab_87f0_3dd1_e5f1),
            (2_857_187, 0xd600_ad00_fcad_8bc2),
            (2_222_538, 0x126d_596d_74b7_ffc9),
            (1_536_258, 0xb6ba_73ae_1f6f_5a48),
            (835_627, 0xe788_087e_8c56_3624),
        ],
    ),
];

fn fingerprint(value: &impl std::fmt::Debug) -> (u64, u64) {
    let text = format!("{value:#?}");
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    (text.len() as u64, hash)
}

/// Switch 2's link to switch 3 is the bottleneck. Its queue must serve priority 0 while
/// the lossless classes are paused, just as in `tests/pfc_device.rs`.
fn incast(discipline: &str) -> SimulationImage {
    let directory = tempfile::TempDir::new().expect("temporary directory");
    let path = directory.path().join("pfc_incast.toml");
    let flow = |source: u32, priority: u8, size: u64, delay: &str| {
        format!(
            r#"
[[flow]]
flow_type = "PacketDistribution"
priority = {priority}
graph = [[{source}, 3]]

[flow.traffic]
initial_delay = {delay}
size = {size}
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
"#
        )
    };
    let config = format!(
        r#"
seed = 14
edges = [[0, 2], [1, 2], [2, 3]]
hosts = [0, 1, 2, 3]
duration = 0.001

[switch]
port_rate = 1_000_000_000
capacity = 1000
weights = [3, 1, 2]
priorities = [3, 2, 1]
discipline = "{discipline}"
drop = "TailDrop"

[link]
mode = "Pfc"

[link.pfc]
xoff = [0, 3000, 0, 3000, 0, 0, 0, 0]
xon = [0, 1500, 0, 1500, 0, 0, 0, 0]
pause_quanta = [1, 1, 1, 1, 1, 1, 1, 1]
buffer_capacity = [0, 8000, 0, 8000, 0, 0, 0, 0]
{}{}{}{}"#,
        flow(0, 3, 100_000, "0.0"),
        flow(1, 1, 100_000, "0.000002"),
        flow(0, 0, 60_000, "0.000001"),
        flow(2, 3, 60_000, "0.000003"),
    );
    fs::write(&path, config).expect("scenario must be written");
    compile_config(&path).unwrap_or_else(|error| panic!("{discipline} incast must lower: {error}"))
}

fn checkpoint_image(original: &SimulationImage, checkpoint: &RunResult) -> SimulationImage {
    let mut image = original.clone();
    image.host_states.clone_from(&checkpoint.host_states);
    image.switch_states.clone_from(&checkpoint.switch_states);
    image
        .initial_packets
        .clone_from(&checkpoint.resident_packets);
    image.initial_events.clone_from(&checkpoint.pending_events);
    image
}

fn switch_queue_paused(result: &RunResult) -> bool {
    result
        .switch_states
        .iter()
        .flat_map(|state| &state.queues)
        .filter_map(|queue| queue.pfc_state())
        .any(|pfc| pfc.paused_by_controller.iter().any(|set| !set.is_empty()))
}

/// The Scalar full-observation run of `image`, which the CPU executor at one and three workers
/// must equal.
fn scalar_equal_to_cpu(name: &str, image: &SimulationImage) -> RunResult {
    let scalar = run_scalar_with_observations(image, None, ObservationMode::Full)
        .unwrap_or_else(|error| panic!("{name}: Scalar run: {error}"));
    for workers in [1, 3] {
        let cpu = run_cpu_with_observations(
            image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("{name}: CPU {workers} run: {error}"));
        assert_eq!(cpu.result, scalar, "{name}: CPU {workers} diverged");
    }
    scalar
}

#[test]
fn incasts_and_paused_checkpoints_match_their_frozen_anchors() {
    for (discipline, anchor) in ANCHORS {
        let image = incast(discipline);
        let mut fingerprints = vec![fingerprint(&scalar_equal_to_cpu(discipline, &image))];
        for step in 1..8 {
            let horizon = image.stop_time_ns / 8 * step;
            let prefix = run_scalar_with_observations(&image, Some(horizon), ObservationMode::Full)
                .expect("the checkpoint prefix runs");
            if !switch_queue_paused(&prefix) {
                continue;
            }
            let name = format!("{discipline}@{horizon}");
            let resumed = checkpoint_image(&image, &prefix);
            fingerprints.push(fingerprint(&scalar_equal_to_cpu(&name, &resumed)));
        }
        println!(
            "record=pfc_service_identity discipline={discipline} fingerprints={fingerprints:x?}"
        );
        assert!(
            fingerprints.len() >= 2,
            "{discipline}: no checkpoint with a paused switch queue"
        );
        assert_eq!(fingerprints, anchor, "{discipline}");
    }
}

/// FIFO diagnostic records account for every changed byte at each frozen checkpoint.
#[test]
fn stripping_fifo_records_restores_each_pre_certificate_fingerprint() {
    let image = incast("FIFO");
    let run = |image: &SimulationImage| {
        let mut result = run_scalar_with_observations(image, None, ObservationMode::Full).unwrap();
        let records = &mut result.diagnostics.as_mut().unwrap().mechanism_transitions;
        let count = records.len();
        records.retain(|record| !matches!(record, MechanismTransitionRecord::Fifo(_)));
        assert!(records.len() < count, "expected FIFO records");
        fingerprint(&result)
    };
    let mut fingerprints = vec![run(&image)];
    for step in 1..8 {
        let horizon = image.stop_time_ns / 8 * step;
        let prefix = run_scalar_with_observations(&image, Some(horizon), ObservationMode::Full)
            .expect("checkpoint");
        assert!(switch_queue_paused(&prefix));
        fingerprints.push(run(&checkpoint_image(&image, &prefix)));
    }
    assert_eq!(fingerprints, FIFO_BEFORE_CERTIFICATES);
}

/// FIFO and WFQ must serve packets behind a paused head. FIFO uses the per-class order
/// and WFQ searches the queue. FIFO must meet the average read budget in
/// `tests/pfc_service_budget.rs` even when it rebuilds the order from a paused checkpoint.
#[cfg(feature = "test")]
#[test]
fn incasts_serve_past_paused_heads_without_reading_the_queue() {
    use days_executor::scalar::run_scalar_counting_pfc_service_for_testing;

    for discipline in ["FIFO", "SP", "WFQ"] {
        let image = incast(discipline);
        let mut images = vec![(discipline.to_owned(), image.clone())];
        for step in 1..8 {
            let horizon = image.stop_time_ns / 8 * step;
            let prefix = run_scalar_with_observations(&image, Some(horizon), ObservationMode::Full)
                .expect("the checkpoint prefix runs");
            if switch_queue_paused(&prefix) {
                images.push((
                    format!("{discipline}@{horizon}"),
                    checkpoint_image(&image, &prefix),
                ));
            }
        }
        for (name, image) in images {
            let (_, counts) =
                run_scalar_counting_pfc_service_for_testing(&image, ObservationMode::Full)
                    .unwrap_or_else(|error| panic!("{name}: {error}"));
            println!("record=pfc_service_coverage case={name} {counts:?}");
            // The static-priority incast never has an eligible packet behind a paused head.
            assert!(
                discipline == "SP" || counts.past_head > 0,
                "{name}: no decision served past a paused head"
            );
            if discipline == "FIFO" {
                assert!(
                    counts.reads <= 2 * counts.decisions,
                    "{name}: {} reads over {} decisions",
                    counts.reads,
                    counts.decisions
                );
            }
        }
    }
}
