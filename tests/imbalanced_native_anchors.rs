//! Check flow counts, pretty-printed image sizes and hashes for three seeded native workloads.
#[path = "support/workload_template.rs"]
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
        "inkling" => seeded(include_str!("../configs/workloads/inkling-mini.toml")),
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
    assert_eq!(
        actual, expected,
        "{name} complete image with distinct expert draws and rank-local TP delays"
    );
}

#[test]
fn imbalanced_four_rank_inkling_image() {
    // Twelve cells cap the forward frame size at the actual 512 bytes.
    check(
        "inkling",
        ImageFingerprint {
            flows: 3_788,
            debug_bytes: 16_915_894,
            debug_fnv1a64: 0xd671_07b9_f990_ca2f,
        },
    );
}

#[test]
fn imbalanced_reduced_native_image() {
    check(
        "reduced",
        ImageFingerprint {
            flows: 52_544,
            debug_bytes: 197_819_000,
            debug_fnv1a64: 0xb95a_4c9e_8e61_f1f2,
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
            debug_bytes: 11_607_256_322,
            debug_fnv1a64: 0x2803_21d2_c64a_537b,
        },
    );
}
