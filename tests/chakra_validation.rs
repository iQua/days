//! Check Chakra trace validation and collective lowering with linear per-rank traces.

use std::fs;

use days::scenario::{CompileError, compile_config};
use days_executor::{SimulationImage, run_scalar};

const COMP: u8 = 4;
const COLL: u8 = 7;

// Every record in these small traces has a one-byte length prefix.
fn frame(bytes: &mut Vec<u8>, payload: &[u8]) {
    assert!(payload.len() < 128);
    bytes.push(payload.len() as u8);
    bytes.extend_from_slice(payload);
}

fn trace(chain: &[u8], size: u16, extra_attr: &[u8]) -> Vec<u8> {
    let mut wire = vec![0]; // GlobalMetadata
    for (id, &kind) in chain.iter().enumerate() {
        let mut node = vec![0x08, id as u8, 0x18, kind];
        if id > 0 {
            node.extend([0x28, id as u8 - 1]); // data_deps
        }
        if kind == COLL {
            node.push(0x52);
            frame(&mut node, b"\x0a\x09comm_type\x48\x00"); // AllReduce
            node.push(0x52);
            let mut attr = b"\x0a\x09comm_size\x48".to_vec();
            assert!(size < 16_384);
            if size >= 128 {
                attr.extend([size as u8 | 0x80, (size >> 7) as u8]);
            } else {
                attr.push(size as u8);
            }
            frame(&mut node, &attr);
            if !extra_attr.is_empty() {
                node.push(0x52);
                frame(&mut node, extra_attr);
            }
        }
        frame(&mut wire, &node);
    }

    wire
}

fn compile(
    traces: &[&[u8]],
    groups: &str,
    duration: &str,
) -> Result<SimulationImage, CompileError> {
    let dir = tempfile::tempdir().unwrap();
    for (rank, bytes) in traces.iter().enumerate() {
        fs::write(dir.path().join(format!("rank.{rank}.et")), bytes).unwrap();
    }
    fs::write(dir.path().join("groups.json"), groups).unwrap();
    let (topology, _) = include_str!("fixtures/aicb/gpt13b-simai.toml")
        .split_once("[workload.aicb]")
        .unwrap();
    let topology = topology
        .replace("duration = 0.4", &format!("duration = {duration}"))
        .replace("gpus = 128", &format!("gpus = {}", traces.len()))
        .replace("gpus_per_server = 8", "gpus_per_server = 1")
        .replace(
            "nics_per_asw = 64",
            &format!("nics_per_asw = {}", traces.len()),
        )
        .replace("psws = 64", "psws = 1");
    let path = dir.path().join("case.toml");
    fs::write(
        &path,
        format!(
            "{topology}[workload.chakra]\n\
             et_prefix = \"rank\"\n\
             comm_groups = \"groups.json\"\n\
             simai_conf = \"SimAI.conf\"\n\
             simai_conf_sha256 = \"1fe56bee9c2a0e0f27fdbe816c2c51c9254b5d5a6c5e05adaac347a758e77fcf\"\n"
        ),
    )
    .unwrap();
    fs::write(
        dir.path().join("SimAI.conf"),
        include_bytes!("fixtures/aicb/SimAI.conf"),
    )
    .unwrap();
    compile_config(path)
}

fn run(traces: &[&[u8]], groups: &str) -> Result<u128, CompileError> {
    let image = compile(traces, groups, "0.4")?;
    Ok(run_scalar(&image, None).unwrap().summary.received_bytes)
}

fn received_bytes(chain: &[u8], extra_attr: &[u8]) -> Result<u128, CompileError> {
    let bytes = trace(chain, 4096, extra_attr);
    run(&[&bytes, &bytes], "{}")
}

#[test]
fn chakra_rejects_a_fractional_nanosecond_in_the_scenario() {
    let bytes = trace(&[COMP, COLL, COMP], 4096, &[]);
    let ranks = [bytes.as_slice(), bytes.as_slice()];
    assert_eq!(
        compile(&ranks, "{}", "0.01").unwrap().stop_time_ns,
        10_000_000
    );
    assert!(
        compile(&ranks, "{}", "0.0100000000000000001").is_err(),
        "the scenario stop time cannot be represented in integer nanoseconds"
    );
}

#[test]
fn tiny_subgroup_all_reduce_uses_astra_minimum_chunk() {
    // ASTRA-sim Sys::determine_chunk_size with one split pads to world size
    // before Ring divides by communicator size. Each two-rank message is 2 B.
    let chain = [COMP, COLL, COMP];
    let a = trace(&chain, 2, b"\x0a\x07pg_name\xea\x01\x011");
    let b = trace(&chain, 2, b"\x0a\x07pg_name\xea\x01\x012");
    let bytes = run(&[&a, &b, &a, &b], r#"{"1":[0,2],"2":[1,3]}"#).unwrap();
    assert_eq!(bytes, 4 * 2 * 2, "four ranks, two steps, two bytes");
}

#[test]
fn refuses_cpu_collective() {
    assert_eq!(received_bytes(&[COMP, COLL, COMP], &[]).unwrap(), 8192);
    let bytes = received_bytes(&[COMP, COLL, COMP], b"\x0a\x09is_cpu_op\xd8\x01\x01");
    assert!(
        bytes.is_err(),
        "CPU communication must be rejected, got {bytes:?}"
    );
}

#[test]
fn disabled_dimension_cannot_send_on_the_world_ring() {
    assert_eq!(received_bytes(&[COMP, COLL, COMP], &[]).unwrap(), 8192);
    // AttributeProto.bool_list (field 28), packed values = [false].
    let bytes = received_bytes(
        &[COMP, COLL, COMP],
        b"\x0a\x0cinvolved_dim\xe2\x01\x03\x0a\x01\x00",
    );
    assert!(
        !matches!(bytes, Ok(n) if n > 0),
        "refuse a disabled ring or send no bytes, got {bytes:?}"
    );
}

#[test]
fn model_chain_can_start_with_cross_server_all_reduce() {
    let bytes = received_bytes(&[COLL, COMP], &[]).expect("an unambiguous root collective");
    assert_eq!(bytes, 2 * 2 * 2048);
}

#[test]
fn ordered_model_collectives_need_no_intervening_compute() {
    let bytes = received_bytes(&[COMP, COLL, COLL, COMP], &[])
        .expect("a single ordered model chain with a shared compute ancestor");
    assert_eq!(bytes, 2 * 2 * 2 * 2048);
}
