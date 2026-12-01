//! Enforce the intentional full-image change for the two AICB imbalanced fixtures.
#[path = "support/aicb.rs"]
mod aicb;
#[path = "support/image_fnv.rs"]
mod image_fnv;

use image_fnv::{ImageFingerprint, fingerprint};

fn check_changed(name: &str, before: ImageFingerprint) {
    let image = aicb::lower(name);
    let got = fingerprint(&image);
    println!(
        "image={name} flows={} pretty_bytes={} pretty_fnv1a64={:#018x}",
        got.flows, got.debug_bytes, got.debug_fnv1a64
    );
    assert_ne!(
        got, before,
        "{name} still has the pre-distinct-routing image"
    );
}

#[test]
fn the_reduced_imbalanced_image_uses_distinct_experts_and_rank_local_tp_delays() {
    check_changed(
        "reduced-moe-imbalanced.toml",
        ImageFingerprint {
            flows: 4_128,
            debug_bytes: 20_631_295,
            debug_fnv1a64: 0x0405_5d77_11f6_a7e5,
        },
    );
}

#[test]
#[ignore = "release gate: hash the 128-rank imbalanced smoke image"]
fn the_imbalanced_smoke_image_uses_distinct_experts_and_rank_local_tp_delays() {
    check_changed(
        "smoke-imbalanced.toml",
        ImageFingerprint {
            flows: 426_112,
            debug_bytes: 2_531_809_874,
            debug_fnv1a64: 0xfb95_8d7f_648e_32ae,
        },
    );
}
