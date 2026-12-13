//! P16 PFC service identity: the depth-independent PFC service paths serve exactly the packets the
//! whole-queue plan served, under every scheduling discipline, from the start of a run and from
//! checkpoints taken while a class is paused.
//!
//! The images are P14's three-source PFC incast (`tests/p14_device_pfc.rs`) under each of the five
//! disciplines: priorities 3 and 1 are lossless and pause, and priority 0 is not PFC-controlled, so
//! its packets are served past paused heads. For each discipline the anchor is the list of
//! fingerprints of the Scalar full-observation run and of the runs resumed from every
//! eighth-of-the-run checkpoint at which a switch queue has a paused class (a resumed run builds
//! its FIFO class orders from the paused state it starts in). The anchors were recorded at
//! `feat/p16` `6454583`, before the change, with this file; the fingerprint is the FNV-1a64 over
//! the pretty `Debug` rendering that `days` prints as `result_fnv1a64`. The CPU executor at one
//! and three workers must equal Scalar on every one of those runs.
//!
//! P16 L2 re-recorded the SP and WFQ anchors when their full-observation runs gained the Static
//! Priority and WFQ certificate records (`MechanismTransitionRecord::Sp` and `::Wfq`), and the WFQ
//! anchors again when its enqueue records gained the packet's PFC class (fix round 1). With those
//! records removed, every run still fingerprints to the `6454583` anchors (evidence:
//! `days-gpu/evidence/P16/lgci/tooling/zz_lgci_anchor_check.rs`).
//!
//! P19 adds the FIFO certificate. The stripping test below checks every original FIFO anchor.
//!
//! Run: `cargo test -p days --test p16_pfc_service_identity` (default matrix, any profile).

use std::fs;

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, MechanismTransitionRecord, ObservationMode, RunResult, SimulationImage,
    run_cpu_with_observations, run_scalar_with_observations,
};

/// Full results at the parent commit, before FIFO certificate records.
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
    // Updated at P21 L10 (RC-30 exact DKS fluid WFQ and RC-29 DRR credit reset on drain).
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
        "DRR",
        &[
            (4_583_637, 0x16f6_d23b_5d70_a22d),
            (4_333_454, 0xbfe0_3ddd_c781_223d),
            (3_991_097, 0xf557_bd72_8b51_ae2b),
            (3_486_550, 0x4ebb_6b4e_9028_0051),
            (2_843_832, 0x5be5_7261_61d7_9acb),
            (2_240_194, 0xcbba_cbe2_01aa_b821),
            (1_548_551, 0xc677_25d5_f44f_05d0),
            (842_154, 0xc164_6fd7_a9a0_5825),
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

/// Three sources converge on switch 2, whose egress to switch 3 is the bottleneck. Priorities 3
/// and 1 are lossless (nonzero XOFF); priority 0 is not PFC-controlled, so its packets stay
/// eligible while the others are paused. (`tests/p14_device_pfc.rs`, unchanged.)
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
        .filter_map(|queue| queue.pfc.as_ref())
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
            "record=p16_pfc_service_identity discipline={discipline} fingerprints={fingerprints:x?}"
        );
        assert!(
            fingerprints.len() >= 2,
            "{discipline}: no checkpoint with a paused switch queue"
        );
        assert_eq!(fingerprints, anchor, "{discipline}");
    }
}

/// The new diagnostic records account for every changed byte at each frozen checkpoint.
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

/// The incasts exercise the first-eligible plan where the anchors hold it: under FIFO and WFQ,
/// decisions serve packets behind a paused head (the FIFO ones through the class order, the WFQ
/// ones by search), and FIFO reads stay within the per-decision budget of
/// `tests/p16_pfc_service_budget.rs`, from the start and from paused checkpoints, where the FIFO
/// class order is built from the starting state.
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
            println!("record=p16_pfc_service_coverage case={name} {counts:?}");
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
