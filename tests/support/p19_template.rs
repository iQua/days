//! P19 oracle fixtures. The native input borrows only the oracle's fabric and transport.
#![allow(dead_code)] // Each integration-test target uses a different subset of the fixture helpers.

use std::fs;
use std::path::PathBuf;

use days::workload::aicb::{self, PreparedScenario, Trace};

pub fn fixture_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/aicb")
        .join(name)
}

pub fn reference(name: &str) -> (Trace, PreparedScenario) {
    let path = fixture_path(name);
    let text = fs::read_to_string(&path)
        .unwrap()
        .replace("fidelity = \"simai\"", "fidelity = \"megatron\"");
    let table: toml::Table = toml::from_str(&text).unwrap();
    let filename = table["workload"]["aicb"]["trace"].as_str().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let (path, trace_path) = if name == "flagship-simai.toml" {
        let external = std::env::var_os("DAYS_AICB_FLAGSHIP")
            .expect("set DAYS_AICB_FLAGSHIP to the P16 1024-rank TP2 GA2 trace");
        let trace_path = dir.path().join(filename);
        fs::copy(external, &trace_path).unwrap();
        fs::copy(fixture_path("SimAI.conf"), dir.path().join("SimAI.conf")).unwrap();
        (dir.path().join(name), trace_path)
    } else {
        (path, fixture_path(filename))
    };
    // prepare verifies both pinned SHA-256 digests and optional topology name.
    let prepared = aicb::prepare(&path, &text).unwrap();
    assert_eq!(prepared.manifest.fidelity, aicb::Fidelity::Megatron);
    let trace = aicb::parse_trace(&fs::read_to_string(trace_path).unwrap()).unwrap();
    (trace, prepared)
}

pub fn scenario(name: &str, template: &str) -> String {
    let (_, oracle) = reference(name);
    let [transport] = &oracle.workload.transports[..] else {
        panic!("oracle needs exactly one collective transport")
    };
    // Keep arr_dist and pkt_size_dist inline. Exact-literal traffic validation reads the
    // original TOML declaration, and a generic TOML serializer expands these into subtables.
    let traffic = transport
        .traffic
        .replace("\n[", "\n[workload.template.transport.traffic.");
    format!(
        "{}\n{}\n[workload.template.transport]\nflow_type = {:?}\npriority = {}\n\n[workload.template.transport.traffic]\n{}",
        oracle.text, template, transport.flow_type, transport.priority, traffic,
    )
}

#[cfg(feature = "test")]
pub fn inspect(text: &str) -> days::workload::template::Inspection {
    days::workload::template::inspect(text).expect("native planning succeeds")
}

pub const FLAGS: &str = r#"
optimizer = { model_dtype = "bf16", loss_scaling = "none", clip_grad = 1.0, step = "steady", check_success = true, report_grad_norm = true, log_zeros = false }
loss = { cross_entropy = "unfused", per_token_normalization = false }
"#;

pub fn moe_template(case: &str) -> String {
    // Checkpoint ledger for the flagship. Reduced and smoke are independent mocked-model ledgers
    // obtained from layer/weight dimensions (asserted independently in the oracle target).
    let (layers, hidden, vocab, experts, top_k, seq, ep, dp, ga, distinct, routed, sum, other) =
        match case {
            "smoke" => (
                12,
                2048,
                151936,
                128,
                8,
                4096,
                32,
                64,
                2,
                6_598_737_920_u64,
                4_831_838_208_u64,
                49_152,
                8_388_608,
            ),
            "reduced" => (
                2, 128, 1024, 16, 2, 128, 8, 16, 1, 2_900_480, 2_097_152, 512, 16_384,
            ),
            "flagship" => (
                48,
                2048,
                151936,
                128,
                8,
                4096,
                32,
                512,
                2,
                30_532_122_624,
                28_991_029_248,
                12_793_856,
                0,
            ),
            _ => panic!("unknown MoE oracle {case}"),
        };
    format!(
        r#"[workload.template]
kind = "moe_training"
layers = [{{ first = 0, count = {layers}, kind = "moe" }}]
distinct_parameters = {distinct}
routed_expert_parameters = {routed}
tp_replicas = {{ sum = {sum}, average = 0, other = {other} }}
hidden = {hidden}
vocab = {vocab}
experts = {experts}
top_k = {top_k}
sequence_length = {seq}
micro_batch = 1
global_batch = {}
activation_bytes = 2
parameter_bytes = 2
gradient_bytes = 4
parallelism = {{ tp = 2, ep = {ep}, pp = 1, dp = {dp} }}
compute_ns = 1
{FLAGS}"#,
        ga * dp
    )
}

pub fn dense_template(case: &str) -> String {
    let (layers, hidden, vocab, seq, dp) = match case {
        "reduced" => (2, 256, 1024, 128, 4),
        "b4" => (20, 5120, 50257, 4096, 16),
        _ => panic!("unknown dense oracle {case}"),
    };
    // The PP1 body is one PP2 stage replicated across both stage rank sets. This comparison
    // concerns per-application operations; the synthetic optimizer ledger is independent.
    format!(
        r#"[workload.template]
kind = "moe_training"
layers = [{{ first = 0, count = {layers}, kind = "dense" }}]
distinct_parameters = 1048576
routed_expert_parameters = 0
tp_replicas = {{ sum = 0, average = 0, other = 0 }}
hidden = {hidden}
vocab = {vocab}
experts = 1
top_k = 1
sequence_length = {seq}
micro_batch = 1
global_batch = {dp}
activation_bytes = 2
parameter_bytes = 2
gradient_bytes = 4
parallelism = {{ tp = 8, ep = 1, pp = 1, dp = {dp} }}
compute_ns = 1
{FLAGS}"#
    )
}
