//! A single validation for Metal or CUDA must give the same verdict and error as validating
//! for Scalar first and then for the selected device.
//!
//! The device time bound uses a subset of the packet service times counted by Scalar, and
//! event validation already checks the lookups it needs. The combined path must still enforce
//! every device restriction. All 51 lowered scenarios pass on both devices, so also exercise
//! four inputs Scalar accepts and devices reject. They cover a zero-delay channel, a queue
//! above `u32::MAX` packets, a fresh WFQ queue and a noncanonical WFQ checkpoint.
//!
//! Run `cargo test -p days --test device_validation_equivalence` in the default matrix.

use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{
    Backend, ExactRational, SchedulerKind, SimulationImage, ValidatedImage, WfqSchedulerState,
    validate,
};
use num_bigint::BigUint;

/// Every scenario in these directories that lowers.
const CORPUS: &[&str] = &[
    "configs/ci",
    "configs/dcqcn",
    "configs/pfc",
    "configs/roce",
    "configs/host_pfc",
    "configs/dcqcn_controller",
    "configs/rail",
    "configs/roce_windows",
    "configs/roce_fixed_rate",
];
const AICB: &[&str] = &[
    "tests/fixtures/aicb/gpt13b-simai.toml",
    "tests/fixtures/aicb/gpt13b-megatron.toml",
    "tests/fixtures/aicb/reduced-dense-simai.toml",
    "tests/fixtures/aicb/reduced-dense-megatron.toml",
    "tests/fixtures/aicb/reduced-moe-simai.toml",
    "tests/fixtures/aicb/reduced-moe-imbalanced.toml",
];

fn scenarios() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut paths = CORPUS
        .iter()
        .flat_map(|directory| {
            std::fs::read_dir(root.join(directory))
                .unwrap_or_else(|error| panic!("{directory}: {error}"))
                .map(|entry| entry.expect("directory entry").path())
                .filter(|path| {
                    path.extension()
                        .is_some_and(|extension| extension == "toml")
                })
                .collect::<Vec<_>>()
        })
        .chain(AICB.iter().map(|relative| root.join(relative)))
        .collect::<Vec<_>>();
    paths.sort();
    paths
}

#[test]
fn validating_once_for_a_device_matches_scalar_then_device() {
    const EXPECTED_LEGACY_SKIPS: &[&str] = &[
        "leanguard_aqm.toml",
        "leanguard_cubic.toml",
        "leanguard_dcqcn.toml",
        "leanguard_drr.toml",
        "leanguard_pfc.toml",
        "leanguard_wfq.toml",
    ];
    let mut checked = 0;
    let mut skipped = Vec::new();
    for path in scenarios() {
        let Ok(image) = compile_config(&path) else {
            skipped.push(path.file_name().unwrap().to_string_lossy().into_owned());
            continue;
        };
        for device in [Backend::Cuda, Backend::Metal] {
            let before = validate(&image, Backend::Scalar).and_then(|()| validate(&image, device));
            let once = ValidatedImage::new(image.clone(), device).map(|_| ());
            assert_eq!(once, before, "{} {device}", path.display());
            checked += 1;
        }
    }
    println!("record=p18_validated_image_equivalence images_times_devices={checked}");
    assert_eq!(
        skipped, EXPECTED_LEGACY_SKIPS,
        "unexpected lowering skip in validation corpus"
    );
    assert_eq!(checked, 102, "all 51 current scenarios on both devices");
}

/// A lowered image mutated into each device-only refusal class, with the class's name.
fn device_only_invalid_images() -> Vec<(&'static str, SimulationImage)> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/ci/executor_smoke.toml");
    let image = compile_config(&path).expect("the CI smoke lowers");
    let mut zero_delay = image.clone();
    zero_delay.channels[0].min_delay_ns = 0;
    let mut wide_queue = image.clone();
    wide_queue.switch_states[0].queues[0].queue_capacity_packets = u64::from(u32::MAX) + 1;
    let mut wfq = image.clone();
    wfq.switch_states[0].queues[0].scheduler = SchedulerKind::weighted_fair_queue(vec![1]);
    let mut noncanonical = image;
    let mut state = WfqSchedulerState::new(vec![1]);
    state.finish_times[0] = ExactRational::new_raw(BigUint::from(2_u8), BigUint::from(2_u8));
    noncanonical.switch_states[0].queues[0].scheduler = SchedulerKind::WeightedFairQueue(state);
    vec![
        ("zero-delay channel", zero_delay),
        ("queue over u32::MAX", wide_queue),
        ("fresh WFQ queue", wfq),
        ("non-canonical WFQ checkpoint", noncanonical),
    ]
}

#[test]
fn validating_once_for_a_device_keeps_every_device_only_refusal() {
    let mut lost = Vec::new();
    for (class, image) in device_only_invalid_images() {
        validate(&image, Backend::Scalar)
            .unwrap_or_else(|error| panic!("{class}: Scalar accepts it ({error})"));
        for device in [Backend::Cuda, Backend::Metal] {
            let before = validate(&image, Backend::Scalar).and_then(|()| validate(&image, device));
            let once = ValidatedImage::new(image.clone(), device).map(|_| ());
            println!(
                "record=p18_device_only_refusal class={class:?} device={device} once={once:?}"
            );
            assert!(
                before.is_err(),
                "{class} {device}: the device validation refuses it"
            );
            if once != before {
                lost.push(format!("{class} {device}: {once:?} instead of {before:?}"));
            }
        }
    }
    assert!(
        lost.is_empty(),
        "validating once lost device-only refusals:\n{}",
        lost.join("\n")
    );
}
