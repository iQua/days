//! Check four lowered AICB images against frozen flow counts, byte lengths and FNV-1a-64
//! hashes of their `{image:#?}` output. This catches changes to the input shared by both
//! planners in `tests/planner_bit_equal.rs`.
//!
//! The dense GPT-13B fixture runs by default and produces 15 MB of debug text. The MoE
//! smoke fixture is also committed, but its rendering is 2.5 GB. The 1,024-GPU case needs
//! about 36 GB of host memory to lower and streams 84 GB of text through the hasher.
//!
//! For the two external traces, set `DAYS_AICB_MOE_128_GBS64` to
//! `days-gpu/evidence/P17/profile/tooling/scenarios/m2s_tp2ep32.txt` (SHA-256 `fee71765…`)
//! and `DAYS_AICB_FLAGSHIP` to the trace described in `tests/aicb_moe_1024.rs`.
//! Run the three larger cases serially with
//! `cargo test --release --test lowering_image_anchors -- --ignored --test-threads=1`.

#[path = "support/aicb.rs"]
mod aicb;
#[path = "support/image_fnv.rs"]
mod image_fnv;

use std::path::Path;

use days::scenario::compile_config;
use days_executor::SimulationImage;
use image_fnv::{ImageFingerprint, fingerprint};

fn check(name: &str, image: &SimulationImage, expected: ImageFingerprint) {
    let print = fingerprint(image);
    println!(
        "record=lowering_image_anchor image={name} flows={} debug_bytes={} debug_fnv1a64={:#018x}",
        print.flows, print.debug_bytes, print.debug_fnv1a64
    );
    assert_eq!(
        print, expected,
        "{name}: the lowered image must keep its frozen bytes"
    );
}

/// Lowers `scenario` (a fixture under `tests/fixtures/aicb`) from a directory that also holds
/// `SimAI.conf` and the trace named by the environment variable `trace_env`, copied as `trace`.
fn lower_with_trace(scenario: &str, trace_env: &str, trace: &str) -> SimulationImage {
    let source = std::env::var_os(trace_env)
        .unwrap_or_else(|| panic!("{trace_env} names the {trace} trace (not committed)"));
    let directory = tempfile::TempDir::new().expect("temp dir");
    for file in [scenario, "SimAI.conf"] {
        std::fs::copy(aicb::fixture(file), directory.path().join(file)).expect("copy the scenario");
    }
    std::fs::copy(Path::new(&source), directory.path().join(trace)).expect("copy the trace");
    compile_config(directory.path().join(scenario))
        .unwrap_or_else(|error| panic!("{scenario}: {error}"))
}

#[test]
fn gpt13b_lowers_to_its_frozen_image() {
    check(
        "b4",
        &aicb::lower("gpt13b-simai.toml"),
        ImageFingerprint {
            flows: 2_048,
            debug_bytes: 15_207_992,
            debug_fnv1a64: 0xe500_2742_d39e_7d17,
        },
    );
}

#[test]
#[ignore = "hash the full MoE smoke image in release mode"]
fn the_moe_smoke_lowers_to_its_frozen_image() {
    check(
        "smoke",
        &aicb::lower("smoke-simai.toml"),
        ImageFingerprint {
            flows: 426_112,
            debug_bytes: 2_534_287_452,
            debug_fnv1a64: 0x598b_0d35_986a_34dd,
        },
    );
}

#[test]
#[ignore = "requires DAYS_AICB_MOE_128_GBS64 in release mode"]
fn moe_128_gbs64_lowers_to_its_frozen_image() {
    check(
        "m2s",
        &lower_with_trace(
            "moe-w128-tp2-ep32-gbs64-simai.toml",
            "DAYS_AICB_MOE_128_GBS64",
            "m2s_tp2ep32.txt",
        ),
        ImageFingerprint {
            flows: 229_504,
            debug_bytes: 1_368_201_675,
            debug_fnv1a64: 0xc8ea_d6f6_f3fe_6815,
        },
    );
}

#[test]
#[ignore = "requires about 40 GB and DAYS_AICB_FLAGSHIP in release mode"]
fn the_flagship_lowers_to_its_frozen_image() {
    check(
        "flagship",
        &aicb::lower_flagship(),
        ImageFingerprint {
            flows: 14_709_760,
            debug_bytes: 84_041_270_569,
            debug_fnv1a64: 0x614c_ec4f_3889_ecb0,
        },
    );
}
