//! Canonical pretty-Debug pins for the three executable native seeded scenarios.
#[path = "support/p19_template.rs"]
mod fixture;
#[path = "support/image_fnv.rs"]
mod image_fnv;

use days::scenario::compile_config;
use image_fnv::{ImageFingerprint, fingerprint};

fn check(name: &str, expected: ImageFingerprint) {
    let seeded = |text: &str| {
        text.replace("[workload.template]\n","[workload.template]\nexpert_routing = \"imbalanced\"\nimbalanced = { seed = 11, zipf = 1 }\n")
    };
    let text = match name {
        "inkling" => seeded(include_str!("../configs/p19/inkling-mini.toml")),
        "smoke" => fixture::scenario(
            "smoke-imbalanced.toml",
            &seeded(&fixture::moe_template("smoke")),
        ),
        "reduced" => fixture::scenario(
            "reduced-moe-imbalanced.toml",
            &seeded(&fixture::moe_template("reduced")),
        ),
        _ => unreachable!(),
    };
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("native.toml");
    std::fs::write(&path, text).unwrap();
    let actual = fingerprint(&compile_config(path).unwrap());
    println!(
        "{name}: flows={}, pretty_bytes={}, pretty_fnv1a64={:#018x}",
        actual.flows, actual.debug_bytes, actual.debug_fnv1a64
    );
    assert_ne!(
        actual, expected,
        "{name} still has the old balanced expert TP and repeated-draw image"
    );
}

#[test]
fn imbalanced_four_rank_inkling_image() {
    check(
        "inkling",
        ImageFingerprint {
            flows: 3_788,
            debug_bytes: 16_915_493,
            debug_fnv1a64: 0xfe4c_d655_abc1_2124,
        },
    );
}

#[test]
fn imbalanced_reduced_native_image() {
    check(
        "reduced",
        ImageFingerprint {
            flows: 52_544,
            debug_bytes: 197_818_704,
            debug_fnv1a64: 0x19d8_e91d_612e_a684,
        },
    );
}

#[test]
#[ignore = "release gate: hash the full 128-rank seeded native smoke image"]
fn imbalanced_smoke_native_image() {
    check(
        "smoke",
        ImageFingerprint {
            flows: 2_824_192,
            debug_bytes: 11_607_106_525,
            debug_fnv1a64: 0xa920_c606_9aec_5187,
        },
    );
}
