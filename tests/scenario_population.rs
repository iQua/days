//! Check that device validation, stage widths and round records cover the expected inputs.

use std::fs;
use std::path::Path;

use days::scenario::compile_config;
use days_executor::{Backend, CpuConfig, CpuRoundRecords, run_cpu, run_scalar_rounds, validate};

// Only these six legacy CI scenarios should fail to lower in the validation corpus.
const LEGACY: [(&str, &str); 6] = [
    ("leanguard_aqm.toml", "unsupported explicit flow IDs"),
    ("leanguard_cubic.toml", "unsupported source routing"),
    ("leanguard_dcqcn.toml", "unknown field `ecn_threshold`"),
    ("leanguard_drr.toml", "unsupported explicit flow IDs"),
    ("leanguard_pfc.toml", "PFC refresh/drain timers"),
    ("leanguard_wfq.toml", "unsupported explicit flow IDs"),
];

#[test]
fn validation_corpus_refuses_each_legacy_input_for_its_known_reason() {
    let ci = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/ci");
    for (file, reason) in LEGACY {
        let error = compile_config(ci.join(file)).expect_err(file);
        assert!(error.to_string().contains(reason), "{file}: {error}");
    }
}

#[test]
fn validation_corpus_requires_every_current_scenario_on_both_devices() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let check = |path: &Path| {
        let image = compile_config(path).unwrap_or_else(|err| panic!("{}: {err}", path.display()));
        for device in [Backend::Metal, Backend::Cuda] {
            validate(&image, device)
                .unwrap_or_else(|err| panic!("{} {device}: {err}", path.display()));
        }
    };
    for (dir, count, required) in [
        ("ci", 1, "executor_smoke.toml"),
        ("dcqcn", 8, "dcqcn_single_flow_pfc.toml"),
        ("pfc", 1, "leanguard_pfc_executable.toml"),
        ("roce", 16, "roce_allgather_lossless.toml"),
        ("host_pfc", 4, "host_pfc_incast_lossless.toml"),
        ("dcqcn_controller", 6, "dcqcn_mlx_coincident.toml"),
        ("rail", 2, "rail_mini_roce.toml"),
        ("roce_windows", 1, "roce_long_flow_cutoff.toml"),
        ("roce_fixed_rate", 7, "roce_fixed_rate_mixed.toml"),
    ] {
        let directory = root.join("configs").join(dir);
        let mut checked = 0;
        for entry in fs::read_dir(&directory).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|ext| ext == "toml")
                && !(dir == "ci" && LEGACY.iter().any(|(file, _)| path.ends_with(file)))
            {
                check(&path);
                checked += 1;
            }
        }
        assert!(
            directory.join(required).is_file(),
            "missing {dir}/{required}"
        );
        assert_eq!(checked, count, "{dir} validation corpus");
    }
    for file in [
        "gpt13b-simai.toml",
        "gpt13b-megatron.toml",
        "reduced-dense-simai.toml",
        "reduced-dense-megatron.toml",
        "reduced-moe-simai.toml",
        "reduced-moe-imbalanced.toml",
    ] {
        check(&root.join("tests/fixtures/aicb").join(file));
    }
}

#[test]
fn smoke_records_every_safe_horizon_and_static_worker_exchange() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/ci/executor_smoke.toml");
    let image = compile_config(path).unwrap();
    let scalar = run_scalar_rounds(&image, None).unwrap();
    let config = CpuConfig {
        workers: 4,
        round_records: CpuRoundRecords::PerRound,
        ..CpuConfig::default()
    };
    let cpu = run_cpu(&image, None, config).unwrap();
    assert_eq!(cpu.result, scalar.result);
    assert_eq!(scalar.rounds.len(), 11);
    assert_eq!(cpu.rounds().len(), scalar.rounds.len());
    assert_eq!(cpu.rounds().len() as u64, cpu.totals.rounds);
    assert!(cpu.totals.owner_batch_messages > 0);
    let batches: u128 = cpu
        .rounds()
        .iter()
        .map(|r| u128::from(r.owner_batch_messages))
        .sum();
    assert_eq!(batches, cpu.totals.owner_batch_messages);
    for pair in scalar.rounds.windows(2) {
        assert!(u128::from(pair[1].frontier_ns) >= pair[0].exclusive_horizon_ns);
        assert!(pair[1].exclusive_horizon_ns > pair[0].exclusive_horizon_ns);
    }
    for (round, expected) in cpu.rounds().iter().zip(&scalar.rounds) {
        assert_eq!(round.semantic.frontier_ns, expected.frontier_ns);
        assert_eq!(
            round.semantic.exclusive_horizon_ns,
            expected.exclusive_horizon_ns
        );
        assert_eq!(round.worker_wake_messages, config.workers as u64);
        assert_eq!(round.worker_completion_messages, config.workers as u64);
        assert_eq!(round.chunk_request_messages, 0);
        assert_eq!(round.owner_delivery_messages, round.owner_batch_messages);
        assert_eq!(round.owner_batches_merged, round.owner_delivery_messages);
    }
}

#[cfg(feature = "test")]
#[test]
fn overlap_width_covers_all_eight_hosts_at_each_scale() {
    // Reuse the eight-host fabric and transport with the uniform TP2/EP2/DP4 workload.
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/template/seeded-local-group.toml");
    let seed = fs::read_to_string(fixture).unwrap();
    let (fabric, template) = seed.split_once("[workload.template]").unwrap();
    let (_, transport) = template
        .split_once("[workload.template.transport]")
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("overlap.toml");
    for (visits, ga) in [(2, 2), (8, 2), (2, 4)] {
        let text = format!(
            r#"{fabric}
[workload.template]
kind = "moe_training"
schedule = "overlap"
layers = [{{ first = 0, count = 1, kind = "dense" }}, {{ first = 1, count = {visits}, kind = "moe" }}]
distinct_parameters = 2_097_152
routed_expert_parameters = 1_048_576
tp_replicas = {{ sum = 4096, average = 0, other = 0 }}
hidden = 1024
vocab = 1024
experts = 4
top_k = 2
sequence_length = 128
micro_batch = 1
global_batch = {}
activation_bytes = 2
parameter_bytes = 2
gradient_bytes = 4
compute_ns = 20_000
optimizer = {{ profile = "megatron_distributed_optimizer", model_dtype = "bf16", loss_scaling = "none", clip_grad = 1.0, step = "steady", check_success = true, report_grad_norm = true, log_zeros = false }}
loss = {{ cross_entropy = "unfused", per_token_normalization = false }}
parallelism = {{ tp = 2, ep = 2, pp = 1, dp = 4 }}
[workload.template.transport]
{transport}"#,
            4 * ga
        );
        fs::write(&path, text).unwrap();
        let image = compile_config(&path).unwrap();
        // One compute chain, two joint-operation roots and two world-operation roots.
        let widths = days_executor::stage_widths_for_testing(&image);
        assert_eq!(widths, [1 + 2 + 2; 8], "visits={visits} ga={ga}");
    }
}
