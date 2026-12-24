//! The host projection from `size_default_device_plan` must report the same `tcp_state` size as
//! the production planners. Count the per-flow rows, TCP receive ranges and ledger records,
//! collective stages and RoCE state.
#![cfg(all(
    feature = "test",
    any(
        feature = "cuda",
        feature = "cuda-planner-test",
        all(feature = "metal", target_vendor = "apple")
    )
))]

use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    DeviceSizingReport, ObservationMode, SimulationImage, size_default_device_plan,
};

/// One image of each `tcp_state` composition: queue pairs only (with and without a window, and
/// with checkpoint-free resident packets), TCP with queue pairs, DCQCN rows, stages over RoCE, over
/// RoCE and TCP, and with compute stages, and an open-loop image.
const FIXTURES: &[&str] = &[
    "configs/roce/roce_gbn_lossy.toml",
    "configs/roce/roce_lossless_pfc.toml",
    "configs/dcqcn_controller/dcqcn_mlx_window.toml",
    "configs/host_pfc/host_pfc_multi_qp_tcp.toml",
    "configs/dcqcn/dcqcn_1s_zero_xoff.toml",
    "configs/roce/roce_ring_allreduce_lossless.toml",
    "configs/roce/roce_tcp_mixed_collectives.toml",
    "tests/fixtures/tree_witness.toml",
    "tests/fixtures/tree_rail.toml",
    "tests/fixtures/recursive_witness.toml",
    "tests/fixtures/recursive_rail.toml",
    "tests/fixtures/broadcast_witness.toml",
    "tests/fixtures/hierarchy_rail.toml",
    "tests/fixtures/hierarchy_witness.toml",
    "tests/fixtures/hierarchy_witness_singleton.toml",
    "configs/roce/roce_compute_dag.toml",
    "configs/benchmarks/baseline/fattree_k4_f8_st.toml",
];

fn lower(relative: &str) -> SimulationImage {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(relative);
    compile_config(&path).unwrap_or_else(|error| panic!("{} must lower: {error}", path.display()))
}

fn tcp_state_words(report: &DeviceSizingReport) -> Option<usize> {
    report
        .planes
        .iter()
        .find(|plane| plane.name == "tcp_state")
        .map(|plane| plane.words)
}

// One entry per backend built into this test binary; each push is feature-gated.
#[allow(clippy::vec_init_then_push)]
fn exact_plans(image: &SimulationImage) -> Vec<(&'static str, DeviceSizingReport)> {
    #[allow(unused_mut)]
    let mut plans = Vec::new();
    #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
    plans.push((
        "CUDA",
        days_executor::size_cuda_plan_for_testing(
            image,
            None,
            days_executor::CudaConfig::default(),
            ObservationMode::Summary,
        )
        .expect("CUDA plan must size"),
    ));
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    plans.push((
        "Metal",
        days_executor::size_metal_plan_for_testing(
            image,
            None,
            days_executor::MetalConfig::default(),
            ObservationMode::Summary,
        )
        .expect("Metal plan must size"),
    ));
    plans
}

/// Use the heap exchange for staging checks. Stream producers write directly to channel rings, so
/// only the heap exchange stages remote events.
fn exact_legacy_plans(image: &SimulationImage) -> Vec<(&'static str, DeviceSizingReport)> {
    vec![
        #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
        (
            "CUDA legacy",
            days_executor::size_cuda_plan_for_testing(
                image,
                None,
                days_executor::CudaConfig {
                    streams_enabled: false,
                    ..days_executor::CudaConfig::default()
                },
                ObservationMode::Summary,
            )
            .expect("CUDA plan must size"),
        ),
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        (
            "Metal legacy",
            days_executor::size_metal_plan_for_testing(
                image,
                None,
                days_executor::MetalConfig {
                    streams_enabled: false,
                    ..days_executor::MetalConfig::default()
                },
                ObservationMode::Summary,
            )
            .expect("Metal plan must size"),
        ),
    ]
}

#[test]
fn only_tcp_senders_reserve_segment_records() {
    // Neither fixture has stages or RoCE. The CUBIC plan has 24 receive ranges
    // and 24 ledger records per flow. The open-loop plan needs neither.
    for (fixture, ranges, segments) in [
        (
            "configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml",
            24,
            24,
        ),
        ("configs/benchmarks/baseline/fattree_k4_f8_st.toml", 0, 0),
    ] {
        let image = lower(fixture);
        let metadata_and_ranges = image.flows.len() * (7 + 6 + 2 * ranges);
        for (backend, plan) in exact_plans(&image) {
            assert_eq!(
                plane_words(&plan, "tcp_state") - metadata_and_ranges,
                image.flows.len() * segments * 5,
                "{backend} {fixture} ledger words"
            );
        }
    }
}

#[test]
fn projected_tcp_state_is_the_planners_allocation() {
    for relative in FIXTURES {
        let image = lower(relative);
        let projected = size_default_device_plan(&image)
            .unwrap_or_else(|error| panic!("{relative} must project: {error}"));
        for (backend, exact) in exact_plans(&image) {
            let allocated = tcp_state_words(&exact)
                .unwrap_or_else(|| panic!("{backend} {relative}: the plan must carry tcp_state"));
            assert_eq!(
                tcp_state_words(&projected),
                Some(allocated),
                "{backend} {relative}: the projected tcp_state plane must be the planner's"
            );
        }
    }
}

/// Summary plan sizes for images without stages or windowed queue pairs. These fixtures need no
/// concurrency groups. The reference sizes include parked bitsets for host-link PFC and four
/// scheduler words per ECN switch. ECN queue capacity in packets depends on the smallest packet
/// that fits the byte budget.
///
/// The comparison below subtracts independent savings from omitting generator IDs, writing
/// directly to rings, sharing routes, compacting per-LP state and allocating ledgers only for TCP
/// senders. These FIFO fixtures have no scheduler class rows.
const STAGELESS_PLAN_BYTES: &[(&str, usize, usize)] = &[
    (
        "configs/benchmarks/baseline/fattree_k4_f8_st.toml",
        773_816,
        773_792,
    ),
    (
        "configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml",
        1_417_280,
        1_417_256,
    ),
    ("configs/dcqcn/dcqcn_1s_zero_xoff.toml", 261_120, 261_096),
    ("configs/roce/roce_lossless_pfc.toml", 854_720, 854_696),
    ("configs/roce/roce_gbn_lossy.toml", 668_352, 668_328),
    (
        "configs/host_pfc/host_pfc_multi_qp_tcp.toml",
        5_509_776,
        5_509_752,
    ),
];

/// Generator stream IDs omitted from the LP lists save one word per distinct generator flow.
fn generator_id_bytes(image: &SimulationImage) -> usize {
    image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .map(|generator| generator.flow)
        .collect::<std::collections::BTreeSet<_>>()
        .len()
        * std::mem::size_of::<u64>()
}

/// Stream producers skip the heap plan's staging slots. Account for each staging record and its
/// channel ID in `stream_state`, retaining one placeholder word for the empty staging plane.
fn staging_bytes(legacy: &DeviceSizingReport) -> usize {
    let words = plane_words(legacy, "remote_staging");
    assert_eq!(words % 14, 0, "legacy staging records are 14 words");
    let slots = words / 14;
    (slots * 12 - 1 + slots) * std::mem::size_of::<u64>()
}

/// Route sharing saves the forward and reverse route words beyond the first copy of each distinct
/// nonempty route.
fn shared_route_savings_bytes(image: &SimulationImage) -> usize {
    let every = image
        .flows
        .iter()
        .map(|flow| flow.route.len() + flow.reverse_route.len())
        .sum::<usize>();
    let distinct = image
        .flows
        .iter()
        .flat_map(|flow| [flow.route.as_slice(), flow.reverse_route.as_slice()])
        .filter(|route| !route.is_empty())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .map(<[_]>::len)
        .sum::<usize>();
    (every - distinct) * std::mem::size_of::<u64>()
}

#[test]
fn stageless_windowless_plans_keep_their_bytes() {
    for &(relative, metal, cuda) in STAGELESS_PLAN_BYTES {
        let image = lower(relative);
        let tcp_senders = image
            .host_states
            .iter()
            .flat_map(|host| &host.generators)
            .filter(|g| matches!(g.kind, days_executor::FlowGeneratorKind::Tcp(_)))
            .count();
        // Without a constant-rate or TCP sender, no flow has its former two 80-byte ring records.
        let paced_only = tcp_senders == 0
            && !image
                .host_states
                .iter()
                .flat_map(|host| &host.generators)
                .any(|g| matches!(g.kind, days_executor::FlowGeneratorKind::Constant(_)));
        let unused_ring_bytes = usize::from(paced_only) * image.flows.len() * 2 * 80;
        let unused_ledger_bytes = (image.flows.len() - tcp_senders) * 5 * size_of::<u64>();
        for ((backend, exact), (_, legacy)) in exact_plans(&image)
            .into_iter()
            .zip(exact_legacy_plans(&image))
        {
            let expected = if backend == "Metal" { metal } else { cuda }
                - generator_id_bytes(&image)
                - staging_bytes(&legacy)
                - shared_route_savings_bytes(&image)
                - image.nodes.len() * (29 - 8) * size_of::<u64>()
                - unused_ledger_bytes
                - unused_ring_bytes;
            assert_eq!(
                plane_words(&exact, "remote_staging"),
                1,
                "{backend} {relative}"
            );
            assert_eq!(exact.total_device_bytes, expected, "{backend} {relative}");
        }
    }
}

/// A RoCE AllGather ring of `ranks` hosts on one switch, `chained` times in a row: each
/// collective follows a compute group on the same hosts (compute -> AllGather -> compute ->
/// AllGather ...), so every host's stages form one chain of `chained * (ranks - 1)` RoCE stages.
/// Each AllGather sends the same chunk over the same routes. A fixed 300-packet TailDrop limit
/// isolates host queue growth from changes to the smallest packet on the switch.
fn chained_roce_rings(ranks: u64, chained: usize, window_bytes: u64) -> String {
    let switch = ranks;
    let edges = (0..ranks)
        .map(|host| format!("[{host}, {switch}]"))
        .collect::<Vec<_>>()
        .join(", ");
    let hosts = (0..ranks)
        .map(|host| host.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let sinks = (0..ranks)
        .map(|host| ((host + 1) % ranks).to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let window = if window_bytes == 0 {
        String::new()
    } else {
        format!("window_bytes = {window_bytes}\n")
    };
    let mut config = format!(
        r#"
seed = 26
edges = [{edges}]
hosts = [{hosts}]
duration = 0.05

[switch]
port_rate = 1000000000
capacity = 300
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"

[link.pfc]
host_links = true
buffer_capacity = [0, 0, 0, 100000, 0, 0, 0, 0]
xoff = [0, 0, 0, 20000, 0, 0, 0, 0]
xon = [0, 0, 0, 10000, 0, 0, 0, 0]
"#
    );
    for step in 0..chained {
        let after = if step == 0 {
            String::new()
        } else {
            format!("after = \"ring{}\"\n", step - 1)
        };
        config.push_str(&format!(
            r#"
[[compute]]
name = "compute{step}"
hosts = [{hosts}]
duration_ns = 1000
{after}
[[collective]]
name = "ring{step}"
after = "compute{step}"
collective_type = "AllGather"
flow_type = "RoCE"
priority = 3
flow_count = {ranks}
sources = [{hosts}]
sinks = [{sinks}]

[collective.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

[collective.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
pacing_interval_ns = 1000

[collective.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 0
{window}"#,
            size = 200_000 * ranks,
        ));
    }
    config
}

fn compile_text(config: &str) -> SimulationImage {
    let file = tempfile::NamedTempFile::new().expect("temporary fixture must open");
    std::fs::write(file.path(), config).expect("temporary fixture must be written");
    compile_config(file.path()).unwrap_or_else(|error| panic!("fixture must lower: {error}"))
}

fn plane_words(report: &DeviceSizingReport, name: &str) -> usize {
    report
        .planes
        .iter()
        .find(|plane| plane.name == name)
        .unwrap_or_else(|| panic!("{name} plane must exist"))
        .words
}

/// Each host runs one stage at a time, so tripling the chain length must leave remote staging
/// unchanged. Windowless pairs still contribute their summed host queue charge, so that arena
/// grows with the chain.
#[test]
fn a_longer_stage_chain_plans_no_more_staging_or_queue() {
    for window_bytes in [0, 20_000] {
        let one = compile_text(&chained_roce_rings(4, 1, window_bytes));
        let three = compile_text(&chained_roce_rings(4, 3, window_bytes));
        let mut plans = vec![(
            "projection",
            size_default_device_plan(&one).expect("projection"),
            size_default_device_plan(&three).expect("projection"),
        )];
        for ((backend, one), (_, three)) in exact_plans(&one).into_iter().zip(exact_plans(&three)) {
            plans.push((backend, one, three));
        }
        for ((backend, one), (_, three)) in exact_legacy_plans(&one)
            .into_iter()
            .zip(exact_legacy_plans(&three))
        {
            assert_eq!(
                plane_words(&three, "remote_staging"),
                plane_words(&one, "remote_staging"),
                "{backend} window {window_bytes}: three chained collectives must plan the \
                 remote staging of one"
            );
        }
        for (backend, one, three) in plans {
            let (queue_one, queue_three) = (
                plane_words(&one, "queue_records"),
                plane_words(&three, "queue_records"),
            );
            if window_bytes == 0 {
                assert!(
                    queue_three > queue_one,
                    "{backend}: paused windowless stage pairs keep their summed host queue \
                     ({queue_three} vs {queue_one} words)"
                );
            } else {
                assert_eq!(
                    queue_three, queue_one,
                    "{backend} window {window_bytes}: three chained collectives must plan the \
                     host queue of one"
                );
            }
        }
    }
}

/// An all-to-all follows a compute group. An optional compute group joins all sends. A zero
/// `window_bytes` disables the queue-pair window.
fn all_to_all(ranks: u64, joined: bool, window_bytes: u64) -> String {
    let base = chained_roce_rings(ranks, 1, window_bytes);
    let hosts = (0..ranks)
        .map(|host| host.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let sinks = (0..ranks)
        .map(|host| ((host + 1) % ranks).to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let mut config = base
        .replace(
            "collective_type = \"AllGather\"",
            "collective_type = \"AllToAll\"",
        )
        .replace(&format!("sinks = [{sinks}]\n"), "");
    if joined {
        config.push_str(&format!(
            "\n[[compute]]\nname = \"expert\"\nhosts = [{hosts}]\nduration_ns = 1000\nafter = \"ring0\"\n"
        ));
    }
    config
}

/// All sends at a host can run concurrently. A compute stage joining those sends waits for all of
/// them, so adding the join must leave the staging width unchanged.
#[test]
fn a_join_after_an_all_to_all_plans_the_all_to_alls_concurrency() {
    let alone = compile_text(&all_to_all(4, false, 0));
    let joined = compile_text(&all_to_all(4, true, 0));
    for ((backend, alone), (_, joined)) in exact_legacy_plans(&alone)
        .into_iter()
        .zip(exact_legacy_plans(&joined))
    {
        assert_eq!(
            plane_words(&joined, "remote_staging"),
            plane_words(&alone, "remote_staging"),
            "{backend}: the joined all-to-all must plan the staging of its three concurrent sends"
        );
    }
}

/// With retransmission timeouts off, a pair's window bounds its packets in flight and hence
/// remote staging. Each pair sends 200 one-kilobyte packets with a 20,000-byte window.
#[test]
fn a_windowed_pairs_staging_is_bounded_by_its_window() {
    let windowless = compile_text(&all_to_all(4, true, 0));
    let windowed = compile_text(&all_to_all(4, true, 20_000));
    for ((backend, windowless), (_, windowed)) in exact_legacy_plans(&windowless)
        .into_iter()
        .zip(exact_legacy_plans(&windowed))
    {
        let (without, with) = (
            plane_words(&windowless, "remote_staging"),
            plane_words(&windowed, "remote_staging"),
        );
        assert!(
            with * 4 < without,
            "{backend}: windowed staging {with} words must fall well below windowless {without}"
        );
    }
}

/// `configs/host_pfc/host_pfc_multi_qp_tcp.toml` with a window on every queue pair: three pairs on host
/// 1 (and one each on hosts 2 and 3, beside host 2's TCP flow) pace 1 Gb/s each into a 1 Gb/s host
/// link, so host 1's queue grows until the windows bind.
fn windowed_multi_qp(window_bytes: u64) -> SimulationImage {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs/host_pfc/host_pfc_multi_qp_tcp.toml");
    let config = std::fs::read_to_string(&path).expect("fixture must read");
    let windowed = config.replace(
        "feedback_priority = 0\n",
        &format!("feedback_priority = 0\nwindow_bytes = {window_bytes}\n"),
    );
    assert_eq!(
        windowed.matches("window_bytes").count(),
        5,
        "every queue pair has a window"
    );
    compile_text(&windowed)
}

/// Widen `configs/roce/roce_ring_release_paused.toml` to `ranks` hosts. The RingAllReduce visits
/// even hosts then odd ones. A background RoCE pair keeps class 3 paused at the last host while
/// its stages are released. Vary host-link PFC, stage transport and the retransmission timeout
/// for stage pairs with a 20,000-byte window.
#[derive(Clone, Copy)]
enum Variant {
    Paused,
    NoHostPfc,
    Tcp,
    StageWindow,
    StageWindowRto100us,
}

fn widened_release_paused(ranks: usize, variant: Variant) -> SimulationImage {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs/roce/roce_ring_release_paused.toml");
    let config = std::fs::read_to_string(&path).expect("fixture must read");
    let list = |values: &[usize]| {
        values
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    };
    let edges = (0..ranks - 1)
        .map(|switch| format!("[{switch}, {}]", switch + 1))
        .collect::<Vec<_>>()
        .join(", ");
    let sources = (0..ranks)
        .step_by(2)
        .chain((1..ranks).step_by(2))
        .collect::<Vec<_>>();
    let sinks = sources[1..]
        .iter()
        .copied()
        .chain([sources[0]])
        .collect::<Vec<_>>();
    let mut widened = config;
    for (from, to) in [
        (
            "edges = [[0, 1], [1, 2], [2, 3]]".to_owned(),
            format!("edges = [{edges}]"),
        ),
        (
            "hosts = [0, 1, 2, 3]".to_owned(),
            format!("hosts = [{}]", list(&(0..ranks).collect::<Vec<_>>())),
        ),
        ("duration = 0.05".to_owned(), "duration = 0.2".to_owned()),
        ("flow_count = 4".to_owned(), format!("flow_count = {ranks}")),
        (
            "sources = [0, 2, 1, 3]".to_owned(),
            format!("sources = [{}]", list(&sources)),
        ),
        (
            "sinks = [2, 1, 3, 0]".to_owned(),
            format!("sinks = [{}]", list(&sinks)),
        ),
        (
            "size = 400000".to_owned(),
            format!("size = {}", 100_000 * ranks),
        ),
        (
            "graph = [[3, 0]]".to_owned(),
            format!("graph = [[{}, 0]]", ranks - 1),
        ),
    ] {
        assert_eq!(widened.matches(&from).count(), 1, "{from}");
        widened = widened.replace(&from, &to);
    }
    let variant_replacements: &[(&str, &str)] = match variant {
        Variant::Paused => &[],
        Variant::NoHostPfc => &[("host_links = true", "host_links = false")],
        Variant::StageWindow => &[(
            "[collective.traffic.roce]\nretransmit_timeout_ns = 1000000\nfeedback_priority = 0\n",
            "[collective.traffic.roce]\nretransmit_timeout_ns = 1000000\nfeedback_priority = 0\n\
             window_bytes = 20000\n",
        )],
        Variant::StageWindowRto100us => &[(
            "[collective.traffic.roce]\nretransmit_timeout_ns = 1000000\nfeedback_priority = 0\n",
            "[collective.traffic.roce]\nretransmit_timeout_ns = 100000\nfeedback_priority = 0\n\
             window_bytes = 20000\n",
        )],
        Variant::Tcp => &[
            (
                "flow_type = \"RoCE\"\npriority = 3\nflow_count",
                "flow_type = \"TCP\"\npriority = 3\nflow_count",
            ),
            (
                "[collective.traffic.dcqcn]\nrate_gbps = 1.0\nmin_rate_gbps = 0.01\n\
                 max_rate_gbps = 1.0\ng = 0.00390625\nai_rate_gbps = 0.005\n\
                 hai_rate_gbps = 0.05\nrp_timer_ns = 50000\npacing_interval_ns = 1000\n\n\
                 [collective.traffic.roce]\nretransmit_timeout_ns = 1000000\n\
                 feedback_priority = 0\n",
                "[collective.traffic.tcp]\ncc_algorithm = \"TCPReno\"\n",
            ),
        ],
    };
    for (from, to) in variant_replacements {
        assert_eq!(widened.matches(from).count(), 1, "{from}");
        widened = widened.replace(from, to);
    }
    compile_text(&widened)
}

/// Expected capacity retries on Metal and CUDA. In the mixed windowed fixture the windows cover
/// host 1's queue, but the paused TCP flow on host 2 still triggers a retry. Windowless pairs and
/// TCP stages retain their summed host queue charges. A retransmission timeout can rewind a
/// windowed pair behind a backlog, so its window alone cannot bound its queue.
#[allow(dead_code)]
const PINNED_RETRIES: &[(&str, usize)] = &[
    ("hostpfc_multi_qp_window_50000", 1),
    ("hostpfc_multi_qp_tcp", 8),
    ("release_paused_ring16", 0),
    ("release_paused_ring16_no_host_pfc", 2),
    ("release_paused_ring16_tcp", 0),
    ("release_paused_ring16_stage_window", 0),
    ("release_paused_ring16_stage_window_rto100us", 0),
];

#[allow(dead_code)]
fn retry_images() -> Vec<(&'static str, SimulationImage)> {
    vec![
        ("hostpfc_multi_qp_window_50000", windowed_multi_qp(50_000)),
        (
            "hostpfc_multi_qp_tcp",
            lower("configs/host_pfc/host_pfc_multi_qp_tcp.toml"),
        ),
        (
            "release_paused_ring16",
            widened_release_paused(16, Variant::Paused),
        ),
        (
            "release_paused_ring16_no_host_pfc",
            widened_release_paused(16, Variant::NoHostPfc),
        ),
        (
            "release_paused_ring16_tcp",
            widened_release_paused(16, Variant::Tcp),
        ),
        (
            "release_paused_ring16_stage_window",
            widened_release_paused(16, Variant::StageWindow),
        ),
        (
            "release_paused_ring16_stage_window_rto100us",
            widened_release_paused(16, Variant::StageWindowRto100us),
        ),
    ]
}

/// With a two-record data ring, growing the observed faults together must take fewer than 33
/// attempts and still exercise a retry.
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn check_cap_two_allgather(
    backend: &str,
    run: impl FnOnce(
        &SimulationImage,
        days_executor::DeviceCapacityCaps,
    ) -> (days_executor::RunResult, usize),
) {
    let image = lower("configs/rail/rail_mini_tcp_allgather.toml");
    let caps = days_executor::DeviceCapacityCaps {
        channel_events_per_stream: Some(2),
        ..days::STOCK_CAPACITY_CAPS
    };
    let (result, retries) = run(&image, caps);
    let mut expected = days_executor::run_scalar(&image, None).unwrap();
    expected.diagnostics = None;
    assert_eq!(result, expected);
    let attempts = retries + 1;
    eprintln!("record=cap_two_allgather backend={backend} attempts={attempts}");
    assert!(
        (2..33).contains(&attempts),
        "cap-2 allgather took {attempts} attempts"
    );
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
mod metal {
    use days_executor::{MetalConfig, ObservationMode, run_metal_with_observations, run_scalar};

    #[test]
    fn ledger_retry_only_grows_tcp_senders() {
        let image = super::lower("configs/roce/roce_tcp_mixed_collectives.toml");
        let mut config = MetalConfig::default();
        config.capacity_caps.tcp_ledger_segments_per_flow = Some(0);
        let run = run_metal_with_observations(&image, None, config, ObservationMode::Summary)
            .expect("a zero-capped TCP ledger must grow on retry");
        let mut expected = run_scalar(&image, None).unwrap();
        expected.diagnostics = None;
        assert_eq!(run.result, expected);
        let floors = run.capacity_warm_start.tcp_ledger_segments_by_flow;
        assert!(!floors.is_empty());
        for generator in image.host_states.iter().flat_map(|host| &host.generators) {
            let grew = floors
                .iter()
                .any(|&(flow, _)| flow == generator.flow.0 as usize);
            assert_eq!(
                grew,
                matches!(generator.kind, days_executor::FlowGeneratorKind::Tcp(_))
            );
        }
    }

    #[test]
    fn metal_cap_two_allgather_grows_observed_faults_together() {
        super::check_cap_two_allgather("metal", |image, capacity_caps| {
            let run = run_metal_with_observations(
                image,
                None,
                MetalConfig {
                    capacity_caps,
                    max_capacity_retries: 256,
                    ..MetalConfig::default()
                },
                ObservationMode::Summary,
            )
            .expect("the cap-2 allgather must converge");
            (run.result, run.capacity_retry_trace.len())
        });
    }

    #[test]
    fn metal_queue_pair_images_pin_their_retries() {
        let mut retries = Vec::new();
        for (name, image) in super::retry_images() {
            let run = run_metal_with_observations(
                &image,
                None,
                MetalConfig::default(),
                ObservationMode::Summary,
            )
            .unwrap_or_else(|error| panic!("{name}: {error}"));
            let mut expected = run_scalar(&image, None).expect("scalar oracle must run");
            expected.diagnostics = None;
            assert_eq!(run.result, expected, "{name}: Metal must equal Scalar");
            retries.push((name, run.capacity_retry_trace.len()));
        }
        eprintln!("record=queue_pair_retries backend=metal {retries:?}");
        assert_eq!(retries, super::PINNED_RETRIES);
    }
}

#[cfg(feature = "cuda")]
mod cuda {
    use days_executor::{CudaConfig, ObservationMode, run_cuda_with_observations, run_scalar};

    #[test]
    fn cuda_cap_two_allgather_grows_observed_faults_together() {
        super::check_cap_two_allgather("cuda", |image, capacity_caps| {
            let run = run_cuda_with_observations(
                image,
                None,
                CudaConfig {
                    capacity_caps,
                    max_capacity_retries: 256,
                    ..CudaConfig::default()
                },
                ObservationMode::Summary,
            )
            .expect("the cap-2 allgather must converge");
            #[cfg(feature = "cuda-test-hooks")]
            assert_eq!(
                run.launched_kernels
                    .iter()
                    .copied()
                    .filter(|(_, name)| name.starts_with("days_exchange_merge"))
                    .collect::<Vec<_>>(),
                [(run.round_kernel, "days_exchange_merge_tracked")],
                "the successful cap-2 allgather plan still has clipped rings"
            );
            (run.result, run.capacity_retry_trace.len())
        });
    }

    #[test]
    fn cuda_queue_pair_images_pin_their_retries() {
        let mut retries = Vec::new();
        for (name, image) in super::retry_images() {
            let run = run_cuda_with_observations(
                &image,
                None,
                CudaConfig::default(),
                ObservationMode::Summary,
            )
            .unwrap_or_else(|error| panic!("{name}: {error}"));
            let mut expected = run_scalar(&image, None).expect("scalar oracle must run");
            expected.diagnostics = None;
            assert_eq!(run.result, expected, "{name}: CUDA must equal Scalar");
            retries.push((name, run.capacity_retry_trace.len()));
        }
        eprintln!("record=queue_pair_retries backend=cuda {retries:?}");
        assert_eq!(retries, super::PINNED_RETRIES);
    }
}
