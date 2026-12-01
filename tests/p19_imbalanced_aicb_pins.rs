//! Frozen full-image fingerprints for the two seeded AICB training fixtures.
#[path = "support/aicb.rs"]
mod aicb;
#[path = "support/image_fnv.rs"]
mod image_fnv;

use image_fnv::{ImageFingerprint, fingerprint};

fn check(name: &str, expected: ImageFingerprint) {
    let image = aicb::lower(name);
    let got = fingerprint(&image);
    println!(
        "image={name} flows={} pretty_bytes={} pretty_fnv1a64={:#018x}",
        got.flows, got.debug_bytes, got.debug_fnv1a64
    );
    assert_eq!(got, expected, "{name} full-image fingerprint");
}

#[test]
fn the_reduced_imbalanced_image_uses_distinct_experts_and_rank_local_tp_delays() {
    check(
        "reduced-moe-imbalanced.toml",
        ImageFingerprint {
            flows: 4_128,
            debug_bytes: 20_631_253,
            debug_fnv1a64: 0x80da_64dc_f336_b779,
        },
    );
}

#[test]
#[ignore = "release gate: hash the 128-rank imbalanced smoke image"]
fn the_imbalanced_smoke_image_uses_distinct_experts_and_rank_local_tp_delays() {
    check(
        "smoke-imbalanced.toml",
        ImageFingerprint {
            flows: 426_112,
            debug_bytes: 2_531_917_242,
            debug_fnv1a64: 0x9ebd_3847_f5f5_9a65,
        },
    );
}
