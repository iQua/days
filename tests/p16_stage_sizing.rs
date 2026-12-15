//! P16 lane G2 (stagesize): the host projection's `tcp_state` plane against the production
//! planners' actual allocation (`days-gpu/evidence/P16/colldev-design.md` §0.2 item 3).
//!
//! `device-sizing-report` (`size_default_device_plan`) is the tool the design's fit argument rests
//! on. The production planners allocate `tcp_state` for every image: a receiver row and a ledger
//! row per flow, the TCP receive ranges and ledger records, then the stage region (P16 G1) and the
//! RoCE region (P15). The projection must report the same words.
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
    "configs/p15/roce_gbn_lossy.toml",
    "configs/p15/roce_lossless_pfc.toml",
    "configs/p16/dcqcn_mlx_window.toml",
    "configs/p15/hostpfc_multi_qp_tcp.toml",
    "configs/p14/dcqcn_1s_zero_xoff.toml",
    "configs/p15/roce_ring_allreduce_lossless.toml",
    "configs/p15/roce_tcp_mixed_collectives.toml",
    "configs/p15/roce_compute_dag.toml",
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

/// The production plans with the legacy heap exchange. Since P18 only that path stages remote
/// events (a streams plan's producers write the channel rings directly), so the staging rules
/// (rulings G7 and R11) are checked on these plans.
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

/// Exact default plan bytes (Summary) of images with no stage and no windowed queue pair, MEASURED
/// on p16/colldev `da555a9` before P16 G2 (Metal on the Mac, CUDA on sim): rulings G7 and G8 leave
/// them byte for byte, because such an image builds no concurrency groups. The E-corpus plans
/// (E1, E2, E4, E5, E6), too large to allocate here, are compared word for word in the lane's
/// evidence (`evidence/P16/stagesize/stageless-pin/`).
///
/// P16 H4 (ruling G9) adds the parked bitsets, `8 * ceil(Q/64)` words per host-link PFC row with
/// `Q` queue pairs: `hostpfc_multi_qp_tcp`'s three host rows (3, 1 and 1 pairs) take 8 words
/// each, +192 B on both backends. The other images have no host-link PFC queue pair and keep
/// their bytes.
///
/// P16 ecnramp re-pins the four ECN images (the TailDrop images keep their bytes). Each ECN
/// switch LP appends a 4-word ECN record to the scheduler plane (+32 B). An ECN queue now
/// tail-drops at a byte capacity, so its queue arena is bounded by `capacity_bytes / minimum
/// packet bytes`, not by a packet capacity: `roce_gbn_lossy` grows by 307,200 B and
/// `hostpfc_multi_qp_tcp` by 2,853,088 B (`days-gpu/evidence/P16/ecnramp/plan-bytes-*.log`).
///
/// P17 merge moves every image by a derived amount, applied in the test: the LP stream lists no
/// longer store the generator stream ids, one 8-byte word per distinct generator flow
/// ([`p17_generator_id_bytes`]).
///
/// P18 c9 likewise: the `routes` plane stores each distinct route once, so every image shrinks by
/// its repeated route words ([`p18_shared_route_bytes`]); complete state is unchanged
/// (`days-gpu/evidence/P18/diet-host/`). P18 ring writes, independently, drops the streams plan's
/// remote staging plane and its per-slot channel ids ([`p18_staging_bytes`]); the two touch
/// disjoint planes, so their derived amounts add.
///
/// P21 removes two rational tags and a tag offset per LP (29 to 8 words).
/// These FIFO fixtures have no scheduler class rows.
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
    ("configs/p14/dcqcn_1s_zero_xoff.toml", 261_120, 261_096),
    ("configs/p15/roce_lossless_pfc.toml", 854_720, 854_696),
    ("configs/p15/roce_gbn_lossy.toml", 668_352, 668_328),
    (
        "configs/p15/hostpfc_multi_qp_tcp.toml",
        5_509_776,
        5_509_752,
    ),
];

/// P17 merge: the bytes of the generator stream ids the LP stream lists no longer store, one word
/// per distinct generator flow.
fn p17_generator_id_bytes(image: &SimulationImage) -> usize {
    image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .map(|generator| generator.flow)
        .collect::<std::collections::BTreeSet<_>>()
        .len()
        * std::mem::size_of::<u64>()
}

/// P18 ring writes: a streams plan stages nothing. It drops the 12-word staging records (all but
/// the placeholder word of the logically empty plane) and the one channel id per staging slot in
/// `stream_state`. The slots are the legacy heap plan's: the same per-producer capacities, in
/// 14-word records.
fn p18_staging_bytes(legacy: &DeviceSizingReport) -> usize {
    let words = plane_words(legacy, "remote_staging");
    assert_eq!(words % 14, 0, "legacy staging records are 14 words");
    let slots = words / 14;
    (slots * 12 - 1 + slots) * std::mem::size_of::<u64>()
}

/// P18 c9: the bytes of the routes the `routes` plane no longer repeats: every flow's forward and
/// reverse route words, less the distinct non-empty routes' words.
fn p18_shared_route_bytes(image: &SimulationImage) -> usize {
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
        let unused_ledger_bytes = (image.flows.len() - tcp_senders) * 5 * size_of::<u64>();
        for ((backend, exact), (_, legacy)) in exact_plans(&image)
            .into_iter()
            .zip(exact_legacy_plans(&image))
        {
            let expected = if backend == "Metal" { metal } else { cuda }
                - p17_generator_id_bytes(&image)
                - p18_staging_bytes(&legacy)
                - p18_shared_route_bytes(&image)
                - image.nodes.len() * (29 - 8) * size_of::<u64>()
                - unused_ledger_bytes;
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
/// Every AllGather sends the same chunk over the same ring routes. The switch tail-drops at 300
/// packets (P16 ecnramp: the ECN step at capacity it had marked only full queues; a byte capacity
/// would bound the switch queues by bytes over the smallest packet, which grows with the chain and
/// hides the host-queue property these tests pin).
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

/// Ruling G7: a host's stages run one chain at a time, so lengthening the chain must not grow the
/// remote-staging arena. Three chained AllGathers plan exactly what one plans (`2 × leaves × max`
/// per host and slot, with one leaf per host and equal per-stage bounds); the summed bound grew
/// threefold. The host queue follows the same rule for windowed pairs (ruling G8). Windowless
/// pairs, as here, keep their summed host-queue charge (fix rounds 1 and 2, review F1 and R1-F1),
/// so that arena grows with the chain.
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

/// An all-to-all over `ranks` hosts after a compute group, optionally followed by a compute group
/// that joins its completion (P16 H1), with queue pairs of `window_bytes` (0: none).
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

/// Ruling R11 (a): a join does not hide its predecessors' concurrency. An all-to-all's sends at a
/// host all run at once, and the compute stage after it waits for all of them; G7's leaf count saw
/// one leaf there (the join) instead of the sends. The width rule plans the same remote staging
/// with the join as without it.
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

/// Ruling R11 (b): a windowed queue pair with its timeout off has at most its window's packets in
/// the network, so its remote staging is bounded by the window: 200 one-kilobyte packets per pair,
/// a 20,000-byte window (21 packets).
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

/// `configs/p15/hostpfc_multi_qp_tcp.toml` with a window on every queue pair: three pairs on host
/// 1 (and one each on hosts 2 and 3, beside host 2's TCP flow) pace 1 Gb/s each into a 1 Gb/s host
/// link, so host 1's queue grows until the windows bind (ruling G8).
fn windowed_multi_qp(window_bytes: u64) -> SimulationImage {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("configs/p15/hostpfc_multi_qp_tcp.toml");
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

/// `configs/p15/roce_ring_release_paused.toml` widened to `ranks` hosts on a switch line of the
/// same links (fix round 1, review F1): one RoCE RingAllReduce over the even hosts then the odd
/// ones, so every host sources a chain of `2 (ranks - 1)` windowless stage pairs of 100 packets,
/// and the background pair runs from the last host to host 0, keeping class 3 paused at its host
/// while stages there are released. Fix round 2 (re-review R1-F1) adds two variants of the same
/// ring: [`Variant::NoHostPfc`] turns host-link PFC off (switch-link PFC stays), and
/// [`Variant::Tcp`] carries the stages over TCP Reno on class 3 (the background pair stays RoCE).
/// Fix round 3 (re-review R2-F1) gives the stage pairs alone a 20,000 B window, with their 1 ms
/// retransmission timeout ([`Variant::StageWindow`]) or a 100 us one
/// ([`Variant::StageWindowRto100us`]).
#[derive(Clone, Copy)]
enum Variant {
    Paused,
    NoHostPfc,
    Tcp,
    StageWindow,
    StageWindowRto100us,
}

fn widened_release_paused(ranks: usize, variant: Variant) -> SimulationImage {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("configs/p15/roce_ring_release_paused.toml");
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

/// Capacity retries of the default device plan (design note §5.2), MEASURED on Metal (M5 Max) and
/// CUDA (sim, RTX A4500). Before ruling G8 the windowed image took four queue retries at host 1
/// (13 -> 28 -> 58 -> 118 -> 238 records); its three windowed pairs now plan their windows (154
/// records) and host 1 takes none. The one retry left is host 2's (56 -> 114 records): its TCP flow
/// on the paused class keeps today's horizon bound, which the ruling leaves to the typed retry.
/// The windowless P15 image keeps its eight queue retries (ruling G8 leaves it as it was).
///
/// Fix rounds 1 and 2 (review F1, re-review R1-F1): windowless stage pairs and TCP stages keep
/// their summed host-queue charge, as before ruling G7, so the 16-rank rings take their base
/// retries: the paused ring 0 (G7's one-chain charge had taken 3 at host 15), the ring without
/// host-link PFC 2 (had taken 5) and the TCP ring 1 (had taken 4). Fix round 3 (re-review
/// R2-F1): a windowed pair with a retransmission timeout rewinds behind a backlog, so its window
/// does not bound its queues either; the rings whose stage pairs have a window and a 1 ms or a
/// 100 us timeout keep their base 0 and 2 (the window grouping had taken 1 and 5).
///
/// P18 ackfix (decision D16b and the ACK-clocked restart, F2): the TCP ring and the windowed ring
/// with a 100 us timeout take no retry (1 and 2 before). MEASURED on CUDA: the same without the
/// re-tune of `roce_ring_release_paused` and without the F2 restart term of the event bounds, so
/// the new queue dynamics alone keep their queues within the default plan.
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
            lower("configs/p15/hostpfc_multi_qp_tcp.toml"),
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

/// Base 63fd55ab takes 33 attempts with the CLI's stock caps and a two-record data ring.
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn check_cap_two_allgather(
    backend: &str,
    run: impl FnOnce(
        &SimulationImage,
        days_executor::DeviceCapacityCaps,
    ) -> (days_executor::RunResult, usize),
) {
    let image = lower("configs/p16/rail_mini_tcp_allgather.toml");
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
        let image = super::lower("configs/p15/roce_tcp_mixed_collectives.toml");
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
