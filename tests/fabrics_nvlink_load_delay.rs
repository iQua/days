//! Opt-in load-aware NVLink delay (`nvlink_delay_model = "load"`).
//!
//! For seeded or uniform all-to-all exchanges inside a scale-up domain (same-server NVLink pairs),
//! lowering prices message `s -> d` of `b` bytes by the busier of sender `s`'s outgoing same-server
//! bytes `R_s` and receiver `d`'s incoming same-server bytes `C_d`:
//!
//! `d(s, d) = 2p + ceil(8 * max(R_s, C_d) * 1e9 / r) + ceil(8 * min(b, MTU) * 1e9 / r)`
//!
//! Rings and `SendRecv` use the port formula under both models. Omitting `nvlink_delay_model`
//! must produce the same image as selecting `"port"` explicitly.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use days::scenario::workload::Transport;
use days::scenario::{compile_config, compile_config_with_witnesses};
use days::topos::config::{NvlinkDelayModel, SpectrumXConfig};
use days::topos::rail::{RailTopology, ServerLocality};
use days::workload::aicb::{
    self, ExpertRouting, Fidelity, ImbalanceParams, PlanOptions, PropagationBounds,
};
use days_executor::{
    CollectiveAlgorithm, CpuConfig, EventKind, FlowGeneratorKind, GeneratorStatus, NodeKind,
    ObservationMode, RoutingSkew, SeededAllToAll, SimulationImage, StageRole,
    run_cpu_with_observations, run_scalar_with_observations,
};

const NANOS_PER_SECOND: u128 = 1_000_000_000;

/// Independent closed-form load-aware NVLink delay in exact integer nanoseconds.
fn expected_load_delay_ns(
    nvlink_delay_ns: u64,
    nvlink_rate_bps: u64,
    bytes: u64,
    row_bytes: u128,
    col_bytes: u128,
    mtu: u64,
) -> u64 {
    let rate = u128::from(nvlink_rate_bps);
    let serialize = |n: u128| (n * 8 * NANOS_PER_SECOND).div_ceil(rate);
    let load = row_bytes.max(col_bytes);
    let total =
        2 * u128::from(nvlink_delay_ns) + serialize(load) + serialize(u128::from(bytes.min(mtu)));
    u64::try_from(total).expect("delay fits u64")
}

/// Independent closed-form port-concurrency NVLink delay in exact integer nanoseconds.
fn expected_port_delay_ns(
    nvlink_delay_ns: u64,
    nvlink_rate_bps: u64,
    bytes: u64,
    concurrency: u64,
    mtu: u64,
) -> u64 {
    let load = u128::from(bytes) * u128::from(concurrency);
    expected_load_delay_ns(nvlink_delay_ns, nvlink_rate_bps, bytes, load, load, mtu)
}

fn compile_toml(name: &str, text: &str) -> Result<SimulationImage, String> {
    let dir = tempfile::tempdir().expect("temp dir");
    let path = dir.path().join(name);
    fs::write(&path, text).expect("write scenario");
    compile_config(&path).map_err(|err| err.to_string())
}

fn compile_ok(name: &str, text: &str) -> SimulationImage {
    compile_toml(name, text).unwrap_or_else(|err| panic!("{name}: {err}"))
}

fn single_domain_fabric(
    gpus: u64,
    nvlink_rate_bps: u64,
    nvlink_delay_ns: u64,
    model: Option<&str>,
) -> String {
    let model_line = model.map_or_else(String::new, |m| format!("nvlink_delay_model = \"{m}\"\n"));
    format!(
        r#"seed = 7
duration = 0.05

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = {gpus}
gpus_per_server = {gpus}
nics_per_asw = 1
psws = 1
gpu_type = "Rubin"
nic_rate_bps = 1_600_000_000_000
uplink_rate_bps = 1_600_000_000_000
nvlink_rate_bps = {nvlink_rate_bps}
link_delay_ns = 500
nvlink_delay_ns = {nvlink_delay_ns}
{model_line}
[routing]
policy = "SimAiEcmp"

[switch]
capacity = 400
discipline = "FIFO"
drop = "TailDrop"
"#
    )
}

fn multi_server_fabric(
    gpus: u64,
    gpus_per_server: u64,
    nvlink_rate_bps: u64,
    nvlink_delay_ns: u64,
    model: Option<&str>,
) -> String {
    let servers = gpus / gpus_per_server;
    let model_line = model.map_or_else(String::new, |m| format!("nvlink_delay_model = \"{m}\"\n"));
    format!(
        r#"seed = 7
duration = 0.05

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = {gpus}
gpus_per_server = {gpus_per_server}
nics_per_asw = {servers}
psws = 2
gpu_type = "H100"
nic_rate_bps = 400_000_000_000
uplink_rate_bps = 400_000_000_000
nvlink_rate_bps = {nvlink_rate_bps}
link_delay_ns = 500
nvlink_delay_ns = {nvlink_delay_ns}
{model_line}
[routing]
policy = "SimAiEcmp"

[switch]
capacity = 400
discipline = "FIFO"
drop = "TailDrop"
"#
    )
}

#[derive(Clone, Copy, Debug)]
struct NotifyRecord {
    collective_id: u64,
    algorithm: CollectiveAlgorithm,
    src: u64,
    dst: u64,
    chunk_bytes: u64,
    lane_ns: u64,
    lead_ns: u64,
}

impl NotifyRecord {
    fn total_delay_ns(self) -> u64 {
        self.lane_ns + self.lead_ns
    }
}

fn collect_notifies(image: &SimulationImage) -> Vec<NotifyRecord> {
    let mut out = Vec::new();
    for host in &image.host_states {
        for (generator, stage) in host.generators_with_stages() {
            let (FlowGeneratorKind::Constant(timer), Some(stage)) = (generator.kind, stage) else {
                continue;
            };
            let StageRole::Collective(id) = stage.role else {
                continue;
            };
            let flow = &image.flows[generator.flow.0 as usize];
            assert!(flow.route.is_empty() && flow.reverse_route.is_empty());
            assert_eq!(image.nodes[flow.source.0 as usize].kind, NodeKind::Host);
            assert_eq!(image.nodes[flow.target.0 as usize].kind, NodeKind::Host);
            out.push(NotifyRecord {
                collective_id: id.collective_id,
                algorithm: id.algorithm,
                src: flow.source.0,
                dst: flow.target.0,
                chunk_bytes: id.chunk_bytes,
                lane_ns: timer.first_departure_ns,
                lead_ns: timer.interval_ns,
            });
        }
    }
    out
}

fn host_notify_lanes(image: &SimulationImage) -> BTreeMap<(u64, u64), u64> {
    let mut lanes = BTreeMap::new();
    for channel in &image.channels {
        if channel.event_kind == EventKind::RemoteArrival
            && image.nodes[channel.source.0 as usize].kind == NodeKind::Host
            && image.nodes[channel.target.0 as usize].kind == NodeKind::Host
        {
            let prev = lanes.insert((channel.source.0, channel.target.0), channel.min_delay_ns);
            assert!(prev.is_none(), "duplicate host-to-host notify lane");
        }
    }
    lanes
}

fn seeded_dispatch_combine_scenario(
    model: Option<&str>,
    nvlink_rate_bps: u64,
    nvlink_delay_ns: u64,
    mtu: u64,
    params: SeededAllToAll,
    n: u64,
) -> String {
    let hosts: String = (0..n).map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
    let skew = match params.skew {
        RoutingSkew::Uniform => "Uniform",
        RoutingSkew::Zipf1 => "Zipf1",
    };
    let size = params.routed_bytes_per_source().expect("total size");
    format!(
        "{fabric}
[[compute]]
name = \"pre\"
hosts = [{hosts}]
duration_ns = 1000

[[collective]]
name = \"dispatch\"
collective_type = \"AllToAll\"
flow_type = \"RoCE\"
flow_count = {n}
sources = [{hosts}]
after = \"pre\"

[collective.alltoall]
seed = {seed}
matrix = {matrix}
group = {group}
experts = {experts}
topk = {topk}
tokens = {tokens}
bytes_per_copy = {bpc}
skew = \"{skew}\"

[collective.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = {mtu}, high = {mtu} }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = \"mid\"
hosts = [{hosts}]
duration_ns = 500
after = \"dispatch\"

[[collective]]
name = \"combine\"
collective_type = \"AllToAll\"
flow_type = \"RoCE\"
flow_count = {n}
sources = [{hosts}]
after = \"mid\"

[collective.alltoall]
seed = {seed}
matrix = {matrix}
group = {group}
transpose = true
experts = {experts}
topk = {topk}
tokens = {tokens}
bytes_per_copy = {bpc}
skew = \"{skew}\"

[collective.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = {mtu}, high = {mtu} }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = \"post\"
hosts = [{hosts}]
duration_ns = 250
after = \"combine\"
",
        fabric = single_domain_fabric(n, nvlink_rate_bps, nvlink_delay_ns, model),
        seed = params.seed,
        matrix = params.matrix,
        group = params.group,
        experts = params.experts,
        topk = params.topk,
        tokens = params.tokens,
        bpc = params.bytes_per_copy,
    )
}

fn assert_backends_match_scalar(label: &str, image: &SimulationImage) {
    let observation = ObservationMode::Summary;
    let scalar = run_scalar_with_observations(image, None, observation)
        .unwrap_or_else(|err| panic!("{label}: scalar failed: {err}"));
    assert!(scalar.pending_events.is_empty(), "{label}: pending events");
    assert_eq!(scalar.summary.dropped_packets, 0, "{label}: drops");
    assert!(
        scalar
            .host_states
            .iter()
            .flat_map(|h| &h.generators)
            .all(|g| g.next_emission.status == GeneratorStatus::Finished),
        "{label}: unfinished generators"
    );
    for workers in [1, 2, 4] {
        let cpu = run_cpu_with_observations(
            image,
            None,
            CpuConfig {
                workers,
                ..Default::default()
            },
            observation,
        )
        .unwrap_or_else(|err| panic!("{label}: CPU-{workers} failed: {err}"));
        assert!(
            cpu.result == scalar,
            "{label}: CPU-{workers} differs from Scalar"
        );
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let metal = days_executor::run_metal_with_observations(
            image,
            None,
            days_executor::MetalConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                ..Default::default()
            },
            observation,
        )
        .unwrap_or_else(|err| panic!("{label}: Metal failed: {err}"));
        assert!(metal.result == scalar, "{label}: Metal differs from Scalar");
    }
    #[cfg(feature = "cuda")]
    {
        let cuda = days_executor::run_cuda_with_observations(
            image,
            None,
            days_executor::CudaConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                ..Default::default()
            },
            observation,
        )
        .unwrap_or_else(|err| panic!("{label}: CUDA failed: {err}"));
        assert!(cuda.result == scalar, "{label}: CUDA differs from Scalar");
    }
}

#[test]
fn default_and_explicit_port_are_byte_identical_and_invalid_model_is_rejected() {
    let params = SeededAllToAll {
        seed: 7,
        matrix: 0,
        group: 0,
        transpose: false,
        experts: 16,
        topk: 2,
        tokens: 64,
        bytes_per_copy: 4_608,
        skew: RoutingSkew::Zipf1,
    };
    let omitted = compile_ok(
        "omitted.toml",
        &seeded_dispatch_combine_scenario(None, 12_000_000_000_000, 25, 9_000, params, 8),
    );
    let explicit_port = compile_ok(
        "explicit-port.toml",
        &seeded_dispatch_combine_scenario(Some("port"), 12_000_000_000_000, 25, 9_000, params, 8),
    );
    assert!(
        omitted == explicit_port,
        "omitted nvlink_delay_model must equal explicit port"
    );

    let err = compile_toml(
        "invalid.toml",
        &seeded_dispatch_combine_scenario(Some("bogus"), 12_000_000_000_000, 25, 9_000, params, 8),
    )
    .expect_err("unknown nvlink_delay_model must be refused");
    assert!(
        err.contains("nvlink_delay_model") || err.contains("bogus"),
        "unexpected error: {err}"
    );
}

#[test]
fn seeded_single_domain_all_to_all_row_and_column_sums_match_closed_form() {
    // Test both 12 Tb/s (exact 1500 B/ns) and 7 Tb/s (exercises ceil rounding).
    for (nvlink_rate_bps, nvlink_delay_ns, mtu) in [
        (12_000_000_000_000_u64, 25_u64, 9_000_u64),
        (7_000_000_000_000_u64, 17_u64, 4_096_u64),
    ] {
        let n = 8_u64;
        let dispatch_params = SeededAllToAll {
            seed: 19,
            matrix: 3,
            group: 0,
            transpose: false,
            experts: 16,
            topk: 2,
            tokens: 128,
            bytes_per_copy: 4_608,
            skew: RoutingSkew::Zipf1,
        };
        let combine_params = SeededAllToAll {
            transpose: true,
            ..dispatch_params
        };

        let load_image = compile_ok(
            "seeded-load.toml",
            &seeded_dispatch_combine_scenario(
                Some("load"),
                nvlink_rate_bps,
                nvlink_delay_ns,
                mtu,
                dispatch_params,
                n,
            ),
        );
        let port_image = compile_ok(
            "seeded-port.toml",
            &seeded_dispatch_combine_scenario(
                Some("port"),
                nvlink_rate_bps,
                nvlink_delay_ns,
                mtu,
                dispatch_params,
                n,
            ),
        );

        let notifies = collect_notifies(&load_image);
        assert!(!notifies.is_empty());

        struct MatrixSums {
            matrix: Vec<u64>,
            rows: Vec<u128>,
            cols: Vec<u128>,
            transpose: bool,
        }

        // Map collective_id -> (matrix bytes, row sums, col sums) using the image's own seeded table.
        assert_eq!(load_image.seeded_all_to_alls.len(), 2);
        let mut by_cid: BTreeMap<u64, MatrixSums> = BTreeMap::new();
        for entry in &load_image.seeded_all_to_alls {
            let expected_params = if entry.matrix.transpose {
                combine_params
            } else {
                dispatch_params
            };
            assert_eq!(entry.matrix, expected_params);
            let matrix = entry.matrix.bytes(n).expect("seeded matrix");
            let mut rows = vec![0_u128; n as usize];
            let mut cols = vec![0_u128; n as usize];
            for s in 0..n as usize {
                for d in 0..n as usize {
                    let b = u128::from(matrix[s * n as usize + d]);
                    rows[s] += b;
                    cols[d] += b;
                }
            }
            by_cid.insert(
                entry.collective_id,
                MatrixSums {
                    matrix,
                    rows,
                    cols,
                    transpose: entry.matrix.transpose,
                },
            );
        }

        // Verify dispatch/combine transpose symmetry on row and column sums.
        let dispatch_entry = by_cid.values().find(|e| !e.transpose).expect("dispatch");
        let combine_entry = by_cid.values().find(|e| e.transpose).expect("combine");
        assert_eq!(
            dispatch_entry.rows, combine_entry.cols,
            "dispatch row sums must equal combine column sums"
        );
        assert_eq!(
            dispatch_entry.cols, combine_entry.rows,
            "dispatch column sums must equal combine row sums"
        );

        let mut saw_receiver_bound = false;
        let mut saw_sender_bound = false;
        let mut min_delay_by_pair: BTreeMap<(u64, u64), u64> = BTreeMap::new();

        for rec in &notifies {
            assert_eq!(rec.algorithm, CollectiveAlgorithm::AllToAll);
            let sums = &by_cid[&rec.collective_id];
            let s = rec.src as usize;
            let d = rec.dst as usize;
            let b = sums.matrix[s * n as usize + d];
            assert_eq!(rec.chunk_bytes, b);
            if sums.cols[d] > sums.rows[s] {
                saw_receiver_bound = true;
            }
            if sums.rows[s] > sums.cols[d] {
                saw_sender_bound = true;
            }
            let expected = expected_load_delay_ns(
                nvlink_delay_ns,
                nvlink_rate_bps,
                b,
                sums.rows[s],
                sums.cols[d],
                mtu,
            );
            assert_eq!(
                rec.total_delay_ns(),
                expected,
                "pair ({s}->{d}) collective {} delay mismatch (R_s={}, C_d={}, b={b})",
                rec.collective_id,
                sums.rows[s],
                sums.cols[d]
            );
            assert!(rec.lead_ns >= 1, "lead must be at least 1 ns");
            min_delay_by_pair
                .entry((rec.src, rec.dst))
                .and_modify(|cur| *cur = (*cur).min(expected))
                .or_insert(expected);
        }

        assert!(saw_receiver_bound, "fixture must exercise C_d > R_s");
        assert!(saw_sender_bound, "fixture must exercise R_s > C_d");

        // Verify per-pair lane latencies equal min(delay) - 1 and leads match delay - lane.
        let lanes = host_notify_lanes(&load_image);
        assert_eq!(lanes.len(), min_delay_by_pair.len());
        for (&pair, &min_delay) in &min_delay_by_pair {
            assert_eq!(lanes[&pair], min_delay - 1, "lane for {pair:?}");
        }
        for rec in &notifies {
            let lane = lanes[&(rec.src, rec.dst)];
            assert_eq!(rec.lane_ns, lane);
            assert_eq!(rec.lead_ns, rec.total_delay_ns() - lane);
        }

        // Confirm load mode genuinely differs from port mode on this skewed fixture.
        assert!(
            load_image != port_image,
            "skewed seeded all-to-all must differ between load and port modes"
        );
        assert_backends_match_scalar("seeded-dispatch-combine-load", &load_image);
    }
}

#[test]
fn hot_receiver_incast_matches_closed_form_completion_time() {
    // Sparse k=1 incast: each of 8 ranks sends 1 token (topk = 1) of 100,000 B under zipf1.
    // Find a seed where at least 3 senders target the same hot receiver d* (so each sender has
    // k = 1 outgoing peer, R_s = b, while C_{d*} >= 3 * b!).
    let n = 8_u64;
    let bpc = 100_000_u64;
    let nvlink_rate_bps = 12_000_000_000_000_u64;
    let nvlink_delay_ns = 25_u64;
    let mtu = 9_000_u64;

    let (params, hot_dst, hot_col_bytes) = (0_u64..1000)
        .find_map(|seed| {
            let p = SeededAllToAll {
                seed,
                matrix: 0,
                group: 0,
                transpose: false,
                experts: n,
                topk: 1,
                tokens: 1,
                bytes_per_copy: bpc,
                skew: RoutingSkew::Zipf1,
            };
            let m = p.bytes(n)?;
            let mut cols = vec![0_u128; n as usize];
            for s in 0..n as usize {
                for d in 0..n as usize {
                    cols[d] += u128::from(m[s * n as usize + d]);
                }
            }
            let (dst, &max_col) = cols.iter().enumerate().max_by_key(|(_, c)| *c)?;
            (max_col >= 3 * u128::from(bpc)).then_some((p, dst as u64, max_col))
        })
        .expect("find a zipf1 k=1 incast seed");

    let hosts: String = (0..n).map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
    let make_scenario = |model: &str| {
        format!(
            "{fabric}
[[compute]]
name = \"pre\"
hosts = [{hosts}]
duration_ns = 1000

[[collective]]
name = \"incast\"
collective_type = \"AllToAll\"
flow_type = \"RoCE\"
flow_count = {n}
sources = [{hosts}]
after = \"pre\"

[collective.alltoall]
seed = {seed}
matrix = 0
group = 0
experts = {n}
topk = 1
tokens = 1
bytes_per_copy = {bpc}
skew = \"Zipf1\"

[collective.traffic]
initial_delay = 0.0
size = {bpc}
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = {mtu}, high = {mtu} }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = \"post\"
hosts = [{hosts}]
duration_ns = 500
after = \"incast\"
",
            fabric = single_domain_fabric(n, nvlink_rate_bps, nvlink_delay_ns, Some(model)),
            seed = params.seed,
        )
    };

    let load_image = compile_ok("incast-load.toml", &make_scenario("load"));
    let port_image = compile_ok("incast-port.toml", &make_scenario("port"));

    // Closed form for every sender targeting hot_dst (R_s = bpc < hot_col_bytes = C_{hot_dst}).
    let expected_hot_load = expected_load_delay_ns(
        nvlink_delay_ns,
        nvlink_rate_bps,
        bpc,
        u128::from(bpc),
        hot_col_bytes,
        mtu,
    );
    let expected_hot_port = expected_port_delay_ns(nvlink_delay_ns, nvlink_rate_bps, bpc, 1, mtu);
    assert!(
        expected_hot_load > expected_hot_port,
        "load model must charge the incast column ({expected_hot_load} > {expected_hot_port})"
    );

    let load_notifies = collect_notifies(&load_image);
    let port_notifies = collect_notifies(&port_image);
    let hot_load_notifies: Vec<_> = load_notifies.iter().filter(|r| r.dst == hot_dst).collect();
    let hot_port_notifies: Vec<_> = port_notifies.iter().filter(|r| r.dst == hot_dst).collect();
    assert!(hot_load_notifies.len() >= 3);
    for rec in &hot_load_notifies {
        assert_eq!(rec.total_delay_ns(), expected_hot_load);
    }
    for rec in &hot_port_notifies {
        assert_eq!(rec.total_delay_ns(), expected_hot_port);
    }

    // Run Scalar and verify the downstream compute stage on hot_dst finishes at the exact closed form.
    // pre (1000) + max(outgoing delay from hot_dst, incoming incast delay) + post (500).
    // Since hot_col_bytes is the unique maximum over all rows and columns (each row has <= 1 copy = bpc),
    // hot_dst's all-to-all completion time is strictly pre + expected_hot_load!
    let load_res =
        run_scalar_with_observations(&load_image, None, ObservationMode::Summary).unwrap();
    let port_res =
        run_scalar_with_observations(&port_image, None, ObservationMode::Summary).unwrap();
    let post_finish_ns = |res: &days_executor::RunResult, host: u64| {
        res.host_states[host as usize]
            .generators_with_stages()
            .find_map(|(gen, st)| match st?.role {
                StageRole::Compute(c) if c.duration_ns == 500 => {
                    assert_eq!(gen.next_emission.status, GeneratorStatus::Finished);
                    Some(gen.next_emission.departure_time_ns)
                }
                _ => None,
            })
            .expect("post compute stage")
    };
    assert_eq!(
        post_finish_ns(&load_res, hot_dst),
        1_000 + expected_hot_load + 500
    );
    assert_eq!(
        post_finish_ns(&port_res, hot_dst),
        1_000 + expected_hot_port + 500
    );
    assert_backends_match_scalar("hot-receiver-incast", &load_image);
}

#[test]
fn uniform_all_to_all_inside_one_domain_matches_port_formula() {
    let n = 8_u64;
    let hosts: String = (0..n).map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
    let make = |model: &str| {
        format!(
            "{fabric}
[[collective]]
name = \"uniform_a2a\"
collective_type = \"AllToAll\"
flow_type = \"RoCE\"
flow_count = {n}
sources = [{hosts}]

[collective.traffic]
initial_delay = 0.0
size = 131072
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = 9000, high = 9000 }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000
",
            fabric = single_domain_fabric(n, 12_000_000_000_000, 25, Some(model)),
        )
    };
    let port_image = compile_ok("uniform-port.toml", &make("port"));
    let load_image = compile_ok("uniform-load.toml", &make("load"));
    assert!(
        port_image == load_image,
        "uniform all-to-all inside one domain must agree identically between port and load"
    );
    let notifies = collect_notifies(&load_image);
    assert_eq!(notifies.len(), (n * (n - 1)) as usize);
    let b = 131_072 / n;
    let expected = expected_load_delay_ns(
        25,
        12_000_000_000_000,
        b,
        u128::from(n - 1) * u128::from(b),
        u128::from(n - 1) * u128::from(b),
        9_000,
    );
    for rec in notifies {
        assert_eq!(rec.total_delay_ns(), expected);
    }
}

#[test]
fn rings_and_send_recv_keep_existing_formula_under_load_model() {
    // 1. Single-server folded rings (AllGather, ReduceScatter, RingAllReduce) + same-server SendRecv.
    let single = |model: &str| {
        format!(
            "{fabric}
[[compute]]
name = \"pre\"
hosts = [0, 1, 2, 3]
duration_ns = 500

[[collective]]
name = \"ring_ar\"
collective_type = \"RingAllReduce\"
flow_type = \"RoCE\"
flow_count = 4
sources = [0, 1, 2, 3]
sinks = [1, 2, 3, 0]
after = \"pre\"

[collective.traffic]
initial_delay = 0.0
size = 65536
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = 9000, high = 9000 }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[collective]]
name = \"ring_ag\"
collective_type = \"AllGather\"
flow_type = \"RoCE\"
flow_count = 4
sources = [0, 1, 2, 3]
sinks = [1, 2, 3, 0]
after = \"pre\"

[collective.traffic]
initial_delay = 0.0
size = 32768
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = 9000, high = 9000 }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[collective]]
name = \"sr\"
collective_type = \"SendRecv\"
flow_type = \"RoCE\"
flow_count = 2
sources = [0, 1]
after = \"pre\"

[collective.traffic]
initial_delay = 0.0
size = 16384
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = 9000, high = 9000 }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000
",
            fabric = single_domain_fabric(4, 12_000_000_000_000, 25, Some(model)),
        )
    };
    assert!(
        compile_ok("ring-single-port.toml", &single("port"))
            == compile_ok("ring-single-load.toml", &single("load")),
        "single-server rings and send/recv must be identical under port and load"
    );

    // 2. Multi-server ring with same-server notify hops (configs/rail/rail_mini_roce.toml).
    let mini_port = include_str!("../configs/rail/rail_mini_roce.toml");
    let mini_load = mini_port.replace(
        "nvlink_delay_ns = 25",
        "nvlink_delay_ns = 25\nnvlink_delay_model = \"load\"",
    );
    assert_ne!(mini_port, mini_load);
    assert!(
        compile_ok("mini-ring-port.toml", mini_port)
            == compile_ok("mini-ring-load.toml", &mini_load),
        "multi-server ring with same-server notify hops must keep today's formula under load"
    );
}

#[test]
fn multi_server_seeded_all_to_all_sums_intra_domain_pairs_only() {
    let gpus = 8_u64;
    let gpus_per_server = 4_u64;
    let nvlink_rate_bps = 2_400_000_000_000_u64;
    let nvlink_delay_ns = 25_u64;
    let mtu = 9_000_u64;
    let params = SeededAllToAll {
        seed: 23,
        matrix: 1,
        group: 0,
        transpose: false,
        experts: 16,
        topk: 2,
        tokens: 64,
        bytes_per_copy: 4_096,
        skew: RoutingSkew::Zipf1,
    };
    let size = params.routed_bytes_per_source().unwrap();
    let toml = format!(
        "{fabric}
[[collective]]
name = \"ep8\"
collective_type = \"AllToAll\"
flow_type = \"RoCE\"
flow_count = 8
sources = [0, 1, 2, 3, 4, 5, 6, 7]

[collective.alltoall]
seed = 23
matrix = 1
group = 0
experts = 16
topk = 2
tokens = 64
bytes_per_copy = 4096
skew = \"Zipf1\"

[collective.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = {mtu}, high = {mtu} }}

[collective.traffic.dcqcn]
max_rate_gbps = 400.0
pacing_interval_ns = 180

[collective.traffic.roce]
retransmit_timeout_ns = 1000000
",
        fabric = multi_server_fabric(
            gpus,
            gpus_per_server,
            nvlink_rate_bps,
            nvlink_delay_ns,
            Some("load")
        ),
    );
    let image = compile_ok("multi-server-a2a-load.toml", &toml);
    let matrix = params.bytes(gpus).unwrap();

    // Sum ONLY same-server pairs (s / 4 == d / 4).
    let mut local_row = vec![0_u128; gpus as usize];
    let mut local_col = vec![0_u128; gpus as usize];
    let mut expected_notifies = 0_usize;
    let mut expected_routed = 0_usize;
    for s in 0..gpus as usize {
        for d in 0..gpus as usize {
            let b = matrix[s * gpus as usize + d];
            if b == 0 {
                continue;
            }
            if s / 4 == d / 4 {
                local_row[s] += u128::from(b);
                local_col[d] += u128::from(b);
                expected_notifies += 1;
            } else {
                expected_routed += 1;
            }
        }
    }

    let notifies = collect_notifies(&image);
    assert_eq!(notifies.len(), expected_notifies);
    let routed = image.flows.iter().filter(|f| !f.route.is_empty()).count();
    assert_eq!(routed, expected_routed);
    for rec in &notifies {
        let s = rec.src as usize;
        let d = rec.dst as usize;
        assert_eq!(s / 4, d / 4);
        let expected = expected_load_delay_ns(
            nvlink_delay_ns,
            nvlink_rate_bps,
            rec.chunk_bytes,
            local_row[s],
            local_col[d],
            mtu,
        );
        assert_eq!(rec.total_delay_ns(), expected);
    }
    assert_backends_match_scalar("multi-server-a2a-load", &image);
}

#[test]
fn two_all_to_alls_isolate_row_col_sums_and_share_min_lane() {
    let n = 4_u64;
    let nvlink_rate_bps = 2_400_000_000_000_u64;
    let nvlink_delay_ns = 25_u64;
    let mtu = 9_000_u64;
    let p0 = SeededAllToAll {
        seed: 7,
        matrix: 0,
        group: 0,
        transpose: false,
        experts: 8,
        topk: 2,
        tokens: 16,
        bytes_per_copy: 2_048,
        skew: RoutingSkew::Zipf1,
    };
    let p1 = SeededAllToAll {
        seed: 7,
        matrix: 1,
        group: 0,
        transpose: false,
        experts: 8,
        topk: 2,
        tokens: 64,
        bytes_per_copy: 4_096,
        skew: RoutingSkew::Zipf1,
    };
    let toml = format!(
        "{fabric}
[[compute]]
name = \"c0\"
hosts = [0, 1, 2, 3]
duration_ns = 500

[[collective]]
name = \"a0\"
collective_type = \"AllToAll\"
flow_type = \"RoCE\"
flow_count = 4
sources = [0, 1, 2, 3]
after = \"c0\"

[collective.alltoall]
seed = 7
matrix = 0
group = 0
experts = 8
topk = 2
tokens = 16
bytes_per_copy = 2048
skew = \"Zipf1\"

[collective.traffic]
initial_delay = 0.0
size = {s0}
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = {mtu}, high = {mtu} }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000

[[compute]]
name = \"c1\"
hosts = [0, 1, 2, 3]
duration_ns = 500
after = \"a0\"

[[collective]]
name = \"a1\"
collective_type = \"AllToAll\"
flow_type = \"RoCE\"
flow_count = 4
sources = [0, 1, 2, 3]
after = \"c1\"

[collective.alltoall]
seed = 7
matrix = 1
group = 0
experts = 8
topk = 2
tokens = 64
bytes_per_copy = 4096
skew = \"Zipf1\"

[collective.traffic]
initial_delay = 0.0
size = {s1}
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = {mtu}, high = {mtu} }}

[collective.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[collective.traffic.roce]
retransmit_timeout_ns = 1000000
",
        fabric = single_domain_fabric(n, nvlink_rate_bps, nvlink_delay_ns, Some("load")),
        s0 = p0.routed_bytes_per_source().unwrap(),
        s1 = p1.routed_bytes_per_source().unwrap(),
    );
    let image = compile_ok("two-a2a-load.toml", &toml);
    let notifies = collect_notifies(&image);
    assert_eq!(image.seeded_all_to_alls.len(), 2);

    let mut sums: BTreeMap<u64, (Vec<u128>, Vec<u128>)> = BTreeMap::new();
    for entry in &image.seeded_all_to_alls {
        let m = entry.matrix.bytes(n).unwrap();
        let mut r = vec![0_u128; n as usize];
        let mut c = vec![0_u128; n as usize];
        for s in 0..n as usize {
            for d in 0..n as usize {
                let b = u128::from(m[s * n as usize + d]);
                r[s] += b;
                c[d] += b;
            }
        }
        sums.insert(entry.collective_id, (r, c));
    }

    let lanes = host_notify_lanes(&image);
    let mut min_by_pair: BTreeMap<(u64, u64), u64> = BTreeMap::new();
    for rec in &notifies {
        let (rows, cols) = &sums[&rec.collective_id];
        let expected = expected_load_delay_ns(
            nvlink_delay_ns,
            nvlink_rate_bps,
            rec.chunk_bytes,
            rows[rec.src as usize],
            cols[rec.dst as usize],
            mtu,
        );
        assert_eq!(rec.total_delay_ns(), expected);
        assert_eq!(rec.lane_ns, lanes[&(rec.src, rec.dst)]);
        assert_eq!(rec.lead_ns, expected - rec.lane_ns);
        min_by_pair
            .entry((rec.src, rec.dst))
            .and_modify(|cur| *cur = (*cur).min(expected))
            .or_insert(expected);
    }
    for (pair, min_delay) in min_by_pair {
        assert_eq!(lanes[&pair], min_delay - 1);
    }
    assert_backends_match_scalar("two-a2a-load", &image);
}

#[test]
fn inference_and_aicb_imbalanced_workloads_apply_load_model() {
    // 1. Native MoE inference template (single 8-GPU server, zipf1).
    let inf_toml = |model: &str| {
        format!(
            "{fabric}
[workload.template]
kind = \"moe_inference\"
batch = 32
prompt_length = 8
decode_steps = 1
hidden = 128
experts = 16
top_k = 2
activation_bytes = 2
parallelism = {{ tp = 1, ep = 8 }}
expert_routing = \"imbalanced\"
imbalanced = {{ seed = 11, zipf = 1 }}
layers = [{{ first = 0, count = 1, kind = \"moe\" }}]

[workload.template.compute_ns.prefill]
attention_router = 1000
expert = 2000
combine = 500
final = 100

[workload.template.compute_ns.decode]
attention_router = 200
expert = 400
combine = 100
final = 50

[workload.template.transport]
flow_type = \"RoCE\"
priority = 3

[workload.template.transport.traffic]
initial_delay = 0.0
arr_dist = {{ type = \"Uniform\", low = 1, high = 1 }}
pkt_size_dist = {{ type = \"DiscreteUniform\", low = 9000, high = 9000 }}

[workload.template.transport.traffic.dcqcn]
max_rate_gbps = 1600.0
pacing_interval_ns = 45

[workload.template.transport.traffic.roce]
retransmit_timeout_ns = 1000000
",
            fabric = single_domain_fabric(8, 12_000_000_000_000, 25, Some(model)),
        )
    };
    let inf_port = compile_ok("inf-port.toml", &inf_toml("port"));
    let inf_load = compile_ok("inf-load.toml", &inf_toml("load"));
    assert!(inf_port != inf_load);
    verify_all_seeded_notifies(&inf_load, 8, 12_000_000_000_000, 25, 9_000);
    assert_backends_match_scalar("inference-load", &inf_load);

    // 2. AICB local seeded EP36 fixture with nvlink_delay_model = "load".
    let fixture_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/aicb");
    let orig = fs::read_to_string(fixture_dir.join("sparse-moe-w144-ep36-pp2.toml")).unwrap();
    let dir = tempfile::tempdir().unwrap();
    // Copy relative trace and SimAI.conf next to the temporary scenario.
    for file in ["SimAI.conf", "sparse-moe-w144-ep36-pp2.txt"] {
        fs::copy(fixture_dir.join(file), dir.path().join(file)).unwrap();
    }
    let load_text = orig.replace(
        "nvlink_delay_ns = 25",
        "nvlink_delay_ns = 25\nnvlink_delay_model = \"load\"",
    );
    let load_path = dir.path().join("sparse-load.toml");
    fs::write(&load_path, load_text).unwrap();
    let aicb_load = compile_config(&load_path).expect("compile AICB load");
    let aicb_port = compile_config(fixture_dir.join("sparse-moe-w144-ep36-pp2.toml"))
        .expect("compile AICB port");
    assert!(aicb_load != aicb_port);
    // Verify every AllToAll notify in aicb_load matches row/col sums.
    verify_all_same_server_a2a_notifies(&aicb_load, 2_400_000_000_000, 25, 9_000);
    assert_backends_match_scalar("aicb-ep36-load", &aicb_load);
}

#[test]
fn aicb_fused_matrix_bearing_local_dp_ep_is_refused_under_load_model() {
    let text = "\
HYBRID_TRANSFORMER_FWD_IN_BCKWD model_parallel_NPU_group: 2 ep: 1 pp: 1 vpp: 1 ga: 1 all_gpus: 8 checkpoints: 0 checkpoint_initiates: 0 pp_comm: 0
3
dp_fork\t-1\t1\tNONE\t0\t1\tNONE\t0\t1\tREDUCESCATTER\t262144\t100
dispatch\t-1\t1\tALLTOALL_DP_EP\t32768\t1\tNONE\t0\t1\tNONE\t0\t100
combine\t-1\t1\tALLTOALL_DP_EP\t32768\t1\tNONE\t0\t1\tNONE\t0\t100
";
    let trace = aicb::parse_trace(text).expect("parse DP_EP trace");
    let groups = aicb::form_groups(&trace.header, Fidelity::Megatron, 8).expect("groups");
    let routing = ExpertRouting::Imbalanced(ImbalanceParams {
        seed: 7,
        experts: 4,
        topk: 1,
        tokens_per_rank: 1,
        zipf: 0,
    });
    let options = PlanOptions {
        fidelity: Fidelity::Megatron,
        expert_routing: routing,
        mtu_bytes: 9_000,
        gpu_type: "A100".to_owned(),
        simai_env: None,
    };
    let bounds = PropagationBounds {
        link_delay_ns: 500,
        nic_rate_bps: 400_000_000_000,
        nvlink_delay_ns: 25,
    };
    let plan = aicb::plan_schedule(&trace, &groups, &options, &bounds).expect("plan");
    let rail = RailTopology::new(&SpectrumXConfig {
        gpus: 8,
        gpus_per_server: 8,
        nics_per_asw: 2,
        psws: 2,
        gpu_type: "A100".to_owned(),
        nic_rate_bps: 400_000_000_000,
        uplink_rate_bps: 400_000_000_000,
        nvlink_rate_bps: 2_400_000_000_000,
        link_delay_ns: 500,
        nvlink_delay_ns: 25,
        nvlink_delay_model: NvlinkDelayModel::Load,
    })
    .expect("8-GPU load rail");
    let err = aicb::lower_plan(
        &plan,
        &groups,
        routing,
        &ServerLocality::new(rail.profile()),
        9_000,
        Transport {
            flow_type: "RoCE".into(),
            priority: 3,
            traffic: String::new(),
        },
    )
    .expect_err("fused matrix-bearing local DP_EP must be refused under load model");
    assert!(
        err.message.contains("nvlink_delay_model") && err.message.contains("DP_EP"),
        "unexpected error: {err}"
    );
}

#[test]
fn lowering_witness_rail_csv_preserves_port_format_and_marks_load_model() {
    let params = SeededAllToAll {
        seed: 7,
        matrix: 0,
        group: 0,
        transpose: false,
        experts: 8,
        topk: 2,
        tokens: 16,
        bytes_per_copy: 2_048,
        skew: RoutingSkew::Zipf1,
    };
    let dir = tempfile::tempdir().unwrap();
    let port_path = dir.path().join("witness-port.toml");
    let load_path = dir.path().join("witness-load.toml");
    fs::write(
        &port_path,
        seeded_dispatch_combine_scenario(None, 12_000_000_000_000, 25, 9_000, params, 4),
    )
    .unwrap();
    fs::write(
        &load_path,
        seeded_dispatch_combine_scenario(Some("load"), 12_000_000_000_000, 25, 9_000, params, 4),
    )
    .unwrap();
    let (_, port_w) = compile_config_with_witnesses(&port_path).unwrap();
    let (_, load_w) = compile_config_with_witnesses(&load_path).unwrap();
    assert_eq!(
        port_w.rail_csv,
        "gpus_per_server,nvlink_rate_bps,nvlink_delay_ns\n4,12000000000000,25\n"
    );
    assert_eq!(
        load_w.rail_csv,
        "gpus_per_server,nvlink_rate_bps,nvlink_delay_ns,nvlink_delay_model\n4,12000000000000,25,load\n"
    );
}

#[cfg(feature = "test")]
#[test]
fn rubin_nvl72_zipf1_prefix_uses_load_model_and_matches_across_backends() {
    use days::scenario::{compile_config_with_workload, workload::OperationKind};
    use days::topos::route::RouteWorkers;
    use days::workload::template::inspect;

    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("configs/workloads/rubin-nvl72-1rack-inkling.toml");
    let text = fs::read_to_string(path)
        .unwrap()
        .replace("sequence_length = 4096", "sequence_length = 16")
        .replace("zipf = 0", "zipf = 1")
        .replace(
            "nvlink_delay_ns = 25",
            "nvlink_delay_ns = 25\nnvlink_delay_model = \"load\"",
        );
    let mut workload = inspect(&text).expect("inspect Rubin load").workload;
    let first_combine = workload
        .operations
        .iter()
        .find_map(|op| match &op.kind {
            OperationKind::Collective(c)
                if c.seeded
                    .is_some_and(|m| m.transpose && m.bytes_per_copy > 2) =>
            {
                c.issue_ordinal
            }
            _ => None,
        })
        .expect("first forward combine");
    let end = workload
        .operations
        .iter()
        .rposition(|op| {
            matches!(&op.kind, OperationKind::Collective(c) if c.issue_ordinal == Some(first_combine))
        })
        .unwrap();
    workload.operations.truncate(end + 1);
    let (fabric, _) = text.split_once("[workload.template]").unwrap();
    let dir = tempfile::tempdir().unwrap();
    let cfg_path = dir.path().join("rubin-load.toml");
    fs::write(&cfg_path, fabric).unwrap();
    let image = compile_config_with_workload(&cfg_path, &workload, RouteWorkers::serial())
        .expect("compile Rubin load prefix");
    verify_all_same_server_a2a_notifies(&image, 12_000_000_000_000, 25, 9_000);
    assert_backends_match_scalar("rubin-nvl72-zipf1-load", &image);
}

fn verify_all_seeded_notifies(
    image: &SimulationImage,
    n: u64,
    nvlink_rate_bps: u64,
    nvlink_delay_ns: u64,
    mtu: u64,
) {
    let mut by_cid: BTreeMap<u64, (Vec<u128>, Vec<u128>)> = BTreeMap::new();
    for entry in &image.seeded_all_to_alls {
        let m = entry.matrix.bytes(n).unwrap();
        let mut r = vec![0_u128; n as usize];
        let mut c = vec![0_u128; n as usize];
        for s in 0..n as usize {
            for d in 0..n as usize {
                let b = u128::from(m[s * n as usize + d]);
                r[s] += b;
                c[d] += b;
            }
        }
        by_cid.insert(entry.collective_id, (r, c));
    }
    let notifies = collect_notifies(image);
    assert!(!notifies.is_empty());
    for rec in notifies {
        if rec.algorithm == CollectiveAlgorithm::AllToAll {
            let (r, c) = &by_cid[&rec.collective_id];
            let expected = expected_load_delay_ns(
                nvlink_delay_ns,
                nvlink_rate_bps,
                rec.chunk_bytes,
                r[rec.src as usize],
                c[rec.dst as usize],
                mtu,
            );
            assert_eq!(rec.total_delay_ns(), expected);
        }
    }
}

fn verify_all_same_server_a2a_notifies(
    image: &SimulationImage,
    nvlink_rate_bps: u64,
    nvlink_delay_ns: u64,
    mtu: u64,
) {
    let notifies = collect_notifies(image);
    let mut rows: BTreeMap<(u64, u64), u128> = BTreeMap::new();
    let mut cols: BTreeMap<(u64, u64), u128> = BTreeMap::new();
    for rec in &notifies {
        if rec.algorithm == CollectiveAlgorithm::AllToAll {
            *rows.entry((rec.collective_id, rec.src)).or_default() += u128::from(rec.chunk_bytes);
            *cols.entry((rec.collective_id, rec.dst)).or_default() += u128::from(rec.chunk_bytes);
        }
    }
    assert!(!rows.is_empty());
    for rec in &notifies {
        if rec.algorithm == CollectiveAlgorithm::AllToAll {
            let expected = expected_load_delay_ns(
                nvlink_delay_ns,
                nvlink_rate_bps,
                rec.chunk_bytes,
                rows[&(rec.collective_id, rec.src)],
                cols[&(rec.collective_id, rec.dst)],
                mtu,
            );
            assert_eq!(
                rec.total_delay_ns(),
                expected,
                "collective {} ({} -> {})",
                rec.collective_id,
                rec.src,
                rec.dst
            );
        }
    }
}
