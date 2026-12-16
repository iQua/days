//! AICB regressions against the SimAI f5efb5a workload loop and Days' seeded routing contract.

#[path = "support/aicb.rs"]
mod aicb;

use days::scenario::{CompileError, compile_config};
use days::utils::sha256::sha256_hex;
use days_executor::{SimulationImage, StageRole, run_scalar};

const HEADER: &str = "HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 8 \
                      pp: 1 vpp: 1 ga: 1 all_gpus: 32 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 0";

fn compile(fixture: &str, records: &str) -> Result<SimulationImage, CompileError> {
    compile_on(fixture, 32, 8, "0.01", HEADER, records)
}

fn compile_on(
    fixture: &str,
    world: u32,
    gpus_per_server: u32,
    duration: &str,
    header: &str,
    records: &str,
) -> Result<SimulationImage, CompileError> {
    let trace = format!("{header}\n{}\n{records}\n", records.lines().count());
    let directory = tempfile::tempdir().unwrap();
    let mut scenario: toml::Table =
        toml::from_str(&std::fs::read_to_string(aicb::fixture(fixture)).unwrap()).unwrap();
    scenario["topology"]["spectrum_x"]["gpus"] = i64::from(world).into();
    scenario["topology"]["spectrum_x"]["gpus_per_server"] = i64::from(gpus_per_server).into();
    scenario.remove("duration");
    let input = &mut scenario["workload"]["aicb"];
    input["trace_sha256"] = sha256_hex(trace.as_bytes()).into();
    std::fs::write(
        directory.path().join(input["trace"].as_str().unwrap()),
        trace,
    )
    .unwrap();
    std::fs::copy(
        aicb::fixture("SimAI.conf"),
        directory.path().join("SimAI.conf"),
    )
    .unwrap();
    let path = directory.path().join("test.toml");
    // Keep the exact user literal through to the public compiler.
    let rest = toml::to_string(&scenario).unwrap();
    std::fs::write(&path, format!("duration = {duration}\n{rest}")).unwrap();
    compile_config(path)
}

#[test]
fn adapter_preserves_the_last_nanosecond_of_the_stop_time() {
    let header = HEADER
        .replace("all_gpus: 32", "all_gpus: 4")
        .replace("ep: 8", "ep: 2");
    let image = compile_on(
        "reduced-dense-megatron.toml",
        4,
        2,
        "10000000.000000001",
        &header,
        "layer -1 10000000000000002 ALLTOALL_EP 4096 1 NONE 0 1 NONE 0 100",
    )
    .unwrap();
    // Forward compute completes one nanosecond beyond the requested stop.
    let run = run_scalar(&image, None).unwrap();
    assert_eq!(
        (image.stop_time_ns, run.summary.sourced_packets),
        (10_000_000_000_000_001, 0)
    );
}

#[test]
fn backward_compute_after_last_network_op_must_finish() {
    // Workload.cc:828-862,880-900 runs the entire backward pass, including the last row.
    let image = compile(
        "reduced-moe-simai.toml",
        "layer -1 1 ALLTOALL_EP 4096 1 ALLGATHER 4096 1000000 NONE 0 100",
    )
    .unwrap();
    let partial = run_scalar(&image, Some(500_000)).unwrap();
    assert!(
        aicb::unfinished(&partial) >= 32,
        "each rank still owes at least half of its 1 ms weight-gradient compute, got {} unfinished stages",
        aicb::unfinished(&partial),
    );
}

#[test]
fn first_collective_can_start_at_zero() {
    // Workload.cc:800-816 issues forward communication immediately when counter == 0.
    let image = compile(
        "reduced-moe-simai.toml",
        "layer -1 0 ALLTOALL_EP 4096 1 NONE 0 1 NONE 0 100",
    )
    .expect("no compute predecessor is required at time zero");
    assert_eq!(aicb::ecmp_pairs(&image).len(), 32 * 4);
}

#[test]
fn simai_requires_at_least_one_record() {
    // Workload.cc:793-797 checks index < SIZE and immediately uses layers[index].
    assert!(
        compile("reduced-moe-simai.toml", "").is_err(),
        "a zero-record trace has no initial layer for SimAI"
    );
}

#[test]
fn ep_mesh_does_not_require_equal_ranks_per_server() {
    // MockNcclGroup.cc:364-379 emits every ordered pair, independent of ring channels.
    // Each of the eight EP6 groups spans two servers split 4+2 or 2+4.
    let image = compile_on(
        "reduced-moe-simai.toml",
        48,
        8,
        "0.01",
        &HEADER
            .replace("all_gpus: 32", "all_gpus: 48")
            .replace("ep: 8", "ep: 6"),
        "layer -1 1 ALLTOALL_EP 6144 1 NONE 0 1 NONE 0 100",
    )
    .expect("only rings require equal ranks per server");
    assert_eq!(aicb::ecmp_pairs(&image).len(), 8 * 2 * 4 * 2);
}

#[test]
fn simai_unit_scale_rounds_active_compute_and_bytes_before_issue() {
    // Workload.cc:1515-1528 multiplies both integers by binary32 scales.
    // At scale one these round to 16,777,216 ns and 16,777,224 bytes.
    let image = compile_on(
        "reduced-moe-simai.toml",
        32,
        8,
        "0.1",
        HEADER,
        "layer -1 16777217 ALLTOALL_EP 16777223 1 NONE 0 1 NONE 0 100",
    )
    .unwrap();
    let pair = image.host_states[0]
        .stages
        .iter()
        .flatten()
        .find_map(|stage| match stage.role {
            StageRole::Collective(id) => Some(id.chunk_bytes),
            _ => None,
        })
        .unwrap();
    assert_eq!(
        (image.initial_events[0].key.time_ns, pair),
        (16_777_216, 16_777_224 / 8)
    );
}

#[test]
fn simai_hang_check_uses_the_size_reaching_mock_nccl() {
    // Workload.cc:1518 and Sys.hh:133 multiply by a float even at scale 1.
    // 16,919,583 rounds to 16,919,584. The EP8 pair's last payload goes
    // from 8,947 to 8,948 bytes, exactly the unsignalled 9,000-byte wire size.
    assert!(
        compile(
            "reduced-moe-simai.toml",
            "layer -1 1 ALLTOALL_EP 16919583 1 NONE 0 1 NONE 0 100",
        )
        .is_err(),
        "a SimAI run with an unsignalled last packet must be refused"
    );
}

#[test]
fn expert_dispatch_and_combine_must_use_the_same_group() {
    // In this layout EP has eight members and DP_EP has two. A 2x2 matrix
    // cannot be the transpose of the original 8x8 dispatch matrix.
    assert!(
        compile(
            "reduced-moe-imbalanced.toml",
            "dispatch -1 1 ALLTOALL_EP 32768 1 NONE 0 1 NONE 0 100\n\
             combine -1 1 ALLTOALL_DP_EP 32768 1 NONE 0 1 NONE 0 100",
        )
        .is_err(),
        "incompatible dispatch and combine communicators must be rejected"
    );
}

#[test]
fn impossible_megatron_parallelism_is_an_error() {
    // TP * PP is 2^32 + 32. The real product cannot divide this 32-GPU world.
    let header = HEADER
        .replace("group: 2 ep: 8 pp: 1", "group: 1073741832 ep: 1 pp: 4")
        .replace("pp_comm: 0", "pp_comm: 1024");
    let records = "grad_norm -1 1 NONE 0 1 NONE 0 1 NONE 0 100\n\
                   layer -1 1 NONE 0 1 NONE 0 1 NONE 0 100\n\
                   optimizer1 -1 1 NONE 0 1 NONE 0 1 NONE 0 100";
    assert!(
        compile_on(
            "reduced-dense-megatron.toml",
            32,
            8,
            "0.01",
            &header,
            records
        )
        .is_err(),
        "TP x PP exceeds the GPU count"
    );
}
