//! The named gradient synchronization profile is part of the public TOML format.

use std::fs;

use days::scenario::{CompileError, compile_config};
use days_executor::SimulationImage;

const MINI: &str = include_str!("../configs/workloads/inkling-mini.toml");
const PROFILE: &str = "megatron_distributed_optimizer";

fn compile_profile(name: Option<&str>) -> Result<SimulationImage, CompileError> {
    let original = MINI.replace(&format!("profile = \"{PROFILE}\", "), "");
    let text = match name {
        Some(name) => original.replacen(
            "optimizer = { ",
            &format!("optimizer = {{ profile = \"{name}\", "),
            1,
        ),
        None => original,
    };
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("profile.toml");
    fs::write(&path, text).unwrap();
    compile_config(path)
}

#[test]
fn named_distributed_optimizer_matches_the_default_image() {
    let named = compile_profile(Some(PROFILE)).unwrap();
    let default = compile_profile(None).unwrap();
    assert!(named == default, "profile selection changed the image");
}

#[test]
fn unsupported_gradient_profile_names_the_supported_value() {
    let error = compile_profile(Some("fsdp2")).unwrap_err().to_string();
    assert!(
        error.contains("fsdp2") && error.contains(PROFILE),
        "{error}"
    );
}
