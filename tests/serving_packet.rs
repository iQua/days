//! Fixed-grid, closed-loop packet execution with the real serving driver.
#![cfg(feature = "serving")]

mod serving_helpers;

use days::serving::*;
use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
use days_executor::{
    Backend, CpuConfig, GeneratorStatus, ObservationMode::Full, RunResult, RunSummary,
    SimulationImage, run_cpu_with_observations, run_scalar_with_observations, validate,
};
use serving_helpers::{MINI, kv, transport};

fn pool(ranks: Vec<Vec<u64>>, ns: u64) -> Pool {
    Pool {
        ranks,
        max_num_seqs: 32,
        max_num_batched_tokens: 64,
        kv_blocks: 256,
        times: IterationTable::constant(ns).unwrap(),
    }
}

fn dense() -> Config {
    Config {
        decision_ns: 5_000,
        stop_ns: 50_000,
        prefill: pool(vec![vec![0, 1]], 100),
        decode: pool(vec![vec![4, 5]], 50),
        routing: PrefillRouting::RoundRobin,
        placement: Placement::RoundRobin,
        kv_bytes_per_token: 9_000,
        kv_transport: transport(),
        moe: None,
    }
}

fn request(id: u64, arrival_ns: u64, prompt_tokens: u64, output_tokens: u64) -> Request {
    Request {
        id,
        arrival_ns,
        prompt_tokens,
        output_tokens,
    }
}

// Full checkpoint validation and segment snapshots belong to reduced oracle runs.
struct Checked<R>(PacketFabric<R>);

impl<R: FnMut(&SimulationImage, u64) -> Result<RunResult, String>> Fabric for Checked<R> {
    fn advance(&mut self, stop: u64) -> Result<Vec<Observation>, String> {
        let observations = self.0.advance(stop)?;
        validate(self.0.image(), Backend::Scalar).unwrap();
        Ok(observations)
    }

    fn graft(&mut self, f: &Fragment) -> Result<(), String> {
        self.0.graft(f)?;
        validate(self.0.image(), Backend::Scalar).unwrap();
        Ok(())
    }
}

#[derive(Debug, PartialEq)]
struct Trace {
    log: Run,
    segments: Vec<RunResult>,
    summary: RunSummary,
    image: SimulationImage,
}

fn grid(
    path: &str,
    cfg: &Config,
    requests: &[Request],
    mut execute: impl FnMut(&SimulationImage, u64) -> RunResult,
) -> Trace {
    let mut segments = Vec::new();
    let mut fabric = Checked(
        PacketFabric::new(path, cfg, |image, stop| {
            let cell = segments.len() as u64 + 1;
            assert_eq!(stop, (cell * cfg.decision_ns).min(cfg.stop_ns));
            let result = execute(image, stop);
            segments.push(result.clone());
            Ok(result)
        })
        .unwrap(),
    );
    let log = run(cfg, requests, &mut fabric).unwrap();
    let summary = fabric.0.summary();
    let image = fabric.0.image().clone();
    assert_eq!(segments.len() as u64, cfg.stop_ns.div_ceil(cfg.decision_ns));
    assert_eq!(
        summary.received_bytes,
        segments
            .iter()
            .map(|s| s.summary.received_bytes)
            .sum::<u128>()
    );
    Trace {
        log,
        segments,
        summary,
        image,
    }
}

fn scalar(image: &SimulationImage, stop: u64) -> RunResult {
    run_scalar_with_observations(image, Some(stop), Full).unwrap()
}

fn fixed_grid_trace(path: &str, cfg: &Config, requests: &[Request]) -> Trace {
    let expected = grid(path, cfg, requests, scalar);
    let cpu = |workers| CpuConfig {
        workers,
        spin_before_park: 0,
        ..CpuConfig::default()
    };
    for workers in [1, 2, 16] {
        let actual = grid(path, cfg, requests, |image, end| {
            run_cpu_with_observations(image, Some(end), cpu(workers), Full)
                .unwrap()
                .result
        });
        assert_eq!(actual, expected, "CPU-{workers}");
    }
    for k in [1, 2, 3] {
        let config = PartitionedConfig::cpu(k, PartitionPolicy::Lpt, cpu(1));
        let actual = grid(path, cfg, requests, |image, end| {
            run_partitioned(image, Some(end), &config, Full)
                .unwrap()
                .result
                .into_run_result(image)
                .unwrap()
        });
        assert_eq!(actual, expected, "k = {k}");
    }

    // Devices omit the host-only diagnostic planes.
    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    let expected = {
        let mut trace = expected;
        for segment in &mut trace.segments {
            segment.diagnostics = None;
        }
        trace
    };
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_eq!(
        grid(path, cfg, requests, |image, end| {
            days_executor::run_metal_with_observations(image, Some(end), Default::default(), Full)
                .unwrap()
                .result
        }),
        expected,
        "Metal"
    );
    #[cfg(feature = "cuda")]
    assert_eq!(
        grid(path, cfg, requests, |image, end| {
            days_executor::run_cuda_with_observations(image, Some(end), Default::default(), Full)
                .unwrap()
                .result
        }),
        expected,
        "CUDA"
    );
    expected
}

#[test]
fn dense_handoff_uses_exact_receiver_time_across_stops_and_backends() {
    let requests = [
        request(6, 17, 1, 1),
        request(7, 17, 20, 3),
        request(8, 48_999, 1, 1),
    ];
    let trace = fixed_grid_trace(MINI, &dense(), &requests);
    assert!(!trace.segments[1].pending_events.is_empty());
    assert!(trace.summary.received_bytes >= 180_000);
    assert_eq!(trace.summary.dropped_packets, 0);
    // Prefill ends at 5,117. Each rail's ten 180 ns packets traverse four links
    // (500 ns propagation each) and the receiver marker takes another ns.
    let received = 5_117 + 10 * 180 + 3 * 180 + 4 * 500 + 1;
    assert_eq!(trace.log.fragments[0].kv_markers, [(7, 3)]);
    assert_eq!(trace.log.fragments[1].start_ns, received + 5_000);
    assert_eq!(trace.log.outcomes[0].token_times_ns, [5_117]);
    assert_eq!(
        trace.log.outcomes[1].token_times_ns,
        [5_117, 14_508, 19_558]
    );
    assert!(trace.log.outcomes[2].token_times_ns.is_empty());
    assert_eq!(trace.log.fragments.last().unwrap().start_ns, 53_999);
    assert!(trace.image.host_states[0].generators.iter().any(|g| {
        g.next_emission.status == GeneratorStatus::Stopped
            && g.next_emission.departure_time_ns == 54_099
    }));
}

#[test]
fn wrong_grid_invalid_marker_and_failed_backend_do_not_advance_the_checkpoint() {
    let mut cfg = dense();
    cfg.stop_ns -= 1;
    assert!(PacketFabric::new(MINI, &cfg, |_, _| unreachable!()).is_err());
    let mut fabric =
        PacketFabric::new(MINI, &dense(), |_, _| Err("backend refused".into())).unwrap();
    let before = fabric.image().clone();
    assert!(fabric.advance(4_999).is_err());
    let invalid = Fragment {
        id: 0,
        instance: 0,
        start_ns: 5_000,
        compute_ns: 100,
        batch: vec![],
        workload: kv(0, 4, 9_000, 1),
        step_marker: 1, // SendRecv, not a compute group
        kv_markers: vec![(3, 2)],
    };
    assert!(fabric.graft(&invalid).is_err());
    let duplicate = Fragment {
        step_marker: 2,
        ..invalid
    };
    assert!(fabric.graft(&duplicate).is_err());
    assert_eq!(fabric.advance(5_000).unwrap_err(), "backend refused");
    assert_eq!(fabric.image(), &before);
    assert_eq!(fabric.summary(), RunSummary::default());
}

#[test]
fn a_marker_on_the_grid_is_observed_once_in_the_next_cell() {
    let mut cfg = dense();
    cfg.decision_ns = 6_000;
    let mut fabric = PacketFabric::new(MINI, &cfg, |image, stop| Ok(scalar(image, stop))).unwrap();
    fabric
        .graft(&Fragment {
            id: 7,
            instance: 0,
            start_ns: 5_900,
            compute_ns: 100,
            batch: vec![],
            workload: kv(0, 4, 9000, 1),
            step_marker: 0,
            kv_markers: vec![(29, 2)],
        })
        .unwrap();
    assert!(fabric.advance(6_000).unwrap().is_empty());
    assert_eq!(
        fabric.advance(12_000).unwrap(),
        [
            Observation {
                time_ns: 6_000,
                marker: Marker::Step(7)
            },
            Observation {
                time_ns: 8_721,
                marker: Marker::Kv(29)
            }
        ]
    );
    for stop in (18_000..50_000).step_by(6_000).chain([50_000]) {
        assert!(fabric.advance(stop).unwrap().is_empty());
    }
    assert!(fabric.advance(54_000).is_err());
}

const RAIL: &str = "configs/serving/rail32.toml";

fn rail32() -> Config {
    Config {
        stop_ns: 100_000,
        prefill: pool(vec![(0..8).collect(), (16..24).collect()], 100),
        decode: pool(vec![(24..32).collect(), (8..16).collect()], 50),
        ..dense()
    }
}

#[test]
fn kv_shards_use_eight_rails_and_wait_for_the_last_receipt() {
    let mut cfg = rail32();
    // The extra byte costs one more ns per link on rail 0. Moving only
    // rank 7 to the next leaf makes a different rail the slowest.
    cfg.kv_bytes_per_token = 8 * 8_950 + 1;
    for last in [15, 31] {
        cfg.decode.ranks = vec![(8..15).chain([last]).collect()];
        let trace = grid(RAIL, &cfg, &[request(5, 17, 1, 2)], scalar);
        let image = &trace.image;
        let mut paths = Vec::new();
        for flow in image.flows.iter().filter(|f| f.source != f.target) {
            let asw = image.links[flow.route[0].0 as usize].target;
            let slot = image.nodes[asw.0 as usize].state_slot as usize;
            paths.push((
                flow.source.0,
                flow.target.0,
                image.switch_states[slot].physical_switch,
            ));
        }
        paths.sort_unstable();
        let expected: Vec<_> = (0..8)
            .map(|i| (i, if i == 7 { last } else { i + 8 }, i))
            .collect();
        assert_eq!(paths, expected);
        let mut receipts: Vec<_> = trace
            .segments
            .iter()
            .flat_map(|s| &s.arrivals)
            .filter(|a| a.disposition == days_executor::ArrivalDisposition::Delivered)
            .map(|a| a.time_ns)
            .collect();
        receipts.sort_unstable();
        assert_eq!(receipts.len(), 8);
        assert!(receipts[0] < receipts[7]);
        assert_eq!(
            trace.log.fragments[1].start_ns,
            receipts[7] + 1 + cfg.decision_ns
        );
    }
}

fn kv_flows(f: &Fragment, request: u64) -> Vec<(u64, u64, u64)> {
    use days::scenario::workload::{Algorithm, OperationKind};
    let &(_, marker) = f.kv_markers.iter().find(|&&(id, _)| id == request).unwrap();
    let w = &f.workload;
    w.operations[marker]
        .after
        .iter()
        .map(|&index| {
            let send = &w.operations[index];
            assert_eq!(send.after, [f.step_marker]);
            let OperationKind::Collective(c) = &send.kind else {
                panic!()
            };
            assert_eq!(c.algorithm, Algorithm::SendRecv);
            let pair = &w.groups[send.group];
            (pair[0], pair[1], c.bytes)
        })
        .collect()
}

#[test]
fn kv_shards_split_and_gather_at_unequal_tensor_widths() {
    let mut cfg = dense();
    cfg.decode.ranks = vec![vec![4, 5, 6, 7]];
    let trace = grid(MINI, &cfg, &[request(9, 0, 1, 2)], scalar);
    assert_eq!(
        kv_flows(&trace.log.fragments[0], 9),
        [(0, 4, 2250), (0, 5, 2250), (1, 6, 2250), (1, 7, 2250)]
    );
    std::mem::swap(&mut cfg.prefill.ranks, &mut cfg.decode.ranks);
    let trace = grid(MINI, &cfg, &[request(9, 0, 1, 2)], scalar);
    assert_eq!(
        kv_flows(&trace.log.fragments[0], 9),
        [(4, 0, 2250), (5, 0, 2250), (6, 1, 2250), (7, 1, 2250)]
    );
}

#[test]
fn kv_shards_give_extra_bytes_to_early_flows_and_omit_empty_ones() {
    let mut cfg = dense();
    cfg.prefill.ranks = vec![vec![0, 1, 2, 3]];
    let emit = |bytes| {
        let cfg = Config {
            kv_bytes_per_token: bytes,
            ..cfg.clone()
        };
        let log = run(&cfg, &[request(1, 0, 1, 2)], &mut StubFabric::default()).unwrap();
        kv_flows(&log.fragments[0], 1)
    };
    assert_eq!(emit(14), [(0, 4, 4), (1, 4, 4), (2, 5, 3), (3, 5, 3)]);
    assert_eq!(emit(3), [(0, 4, 1), (1, 4, 1), (2, 5, 1)]);
}

#[test]
fn kv_shards_follow_the_request_to_its_expert_parallel_rank() {
    let mut cfg = ep16(days_executor::RoutingSkew::Uniform);
    cfg.decode.ranks[0].rotate_left(3);
    let requests = [1, 18, 31].map(|id| request(id, 17, 1, 2));
    let trace = grid(RAIL, &cfg, &requests, scalar);
    for (id, dst) in [(1, 4), (18, 5), (31, 2)] {
        let expected: Vec<_> = (16..24).map(|src| (src, dst, 1125)).collect();
        assert_eq!(kv_flows(&trace.log.fragments[0], id), expected);
    }
}

#[test]
fn kv_single_gpu_preserves_the_original_workload_and_times() {
    let mut cfg = dense();
    cfg.prefill.ranks = vec![vec![0]];
    cfg.decode.ranks = vec![vec![4]];
    let trace = grid(MINI, &cfg, &[request(7, 17, 20, 3)], scalar);
    let first = &trace.log.fragments[0];
    assert_eq!(first.workload, kv(0, 4, 180_000, 1));
    assert_eq!(first.kv_markers, [(7, 2)]);
    assert_eq!(
        trace.log.outcomes[0].token_times_ns,
        [5_117, 16_308, 21_358]
    );
}

#[test]
fn placement_observes_inbound_bytes_until_the_exact_receiver_marker() {
    let mut cfg = rail32();
    cfg.placement = Placement::LeastInboundBytes;
    // Both replicas have one page assigned. The short KV arrives first.
    // Each P0 -> D0 rail sends 9,000 + 4,500 B. The last delivery plus
    // marker is at 5117 + 4*(500+180) + 90 + 1.
    for (arrival, target) in [(7_927, 3), (7_928, 2)] {
        let requests = [
            request(1, 17, 12, 2),
            request(2, 17, 3, 4),
            request(3, arrival, 1, 1),
        ];
        let trace = grid(RAIL, &cfg, &requests, scalar);
        assert_eq!(trace.log.outcomes[2].decode, target);
    }
}

#[test]
fn colocated_kv_uses_a_declared_lane_for_each_rank_pair() {
    let mut cfg = rail32();
    cfg.prefill.ranks = vec![vec![0, 1]];
    cfg.decode.ranks = vec![vec![2, 3]];
    cfg.placement = rail_placement(&cfg);
    assert!(matches!(&cfg.placement, Placement::FewestHops(m) if m == &[[0]]));
    let trace = grid(RAIL, &cfg, &[request(1, 17, 1, 2)], scalar);
    // On the same server each 4,500 B message takes 2*(25+13) ns.
    assert_eq!(trace.log.outcomes[0].token_times_ns, [5_117, 10_244]);
}

fn rail_placement(cfg: &Config) -> Placement {
    let scenario: toml::Table =
        toml::from_str(include_str!("../configs/serving/rail32.toml")).unwrap();
    let rail = days::topos::rail::RailTopology::new(
        &scenario["topology"]["spectrum_x"]
            .clone()
            .try_into()
            .unwrap(),
    )
    .unwrap();
    Placement::fewest_hops(&rail, &cfg.prefill, &cfg.decode).unwrap()
}

#[test]
fn rail_routes_and_placements_choose_the_actual_kv_packet_paths() {
    let requests = [
        request(1, 17, 12, 2),
        request(2, 17, 3, 4),
        request(3, 8_400, 17, 2),
        request(4, 8_400, 2, 3),
        request(5, 8_400, 1, 4),
    ];
    for (routing, sources) in [
        (PrefillRouting::RoundRobin, [0, 1, 0, 1, 0]),
        (PrefillRouting::LeastTokens, [0, 1, 0, 1, 1]),
    ] {
        let mut cfg = rail32();
        cfg.routing = routing;
        let hops = rail_placement(&cfg);
        assert!(matches!(&hops, Placement::FewestHops(m) if m == &[[4, 2], [2, 4]]));
        for (placement, targets) in [
            (Placement::RoundRobin, [2, 3, 2, 3, 2]),
            (Placement::LeastTokens, [2, 3, 2, 2, 3]),
            (Placement::LeastBlocks, [2, 3, 2, 3, 3]),
            // Both eight-rail transfers have finished by 8,400 ns.
            (Placement::LeastInboundBytes, [2, 3, 2, 3, 3]),
            (hops, sources.map(|p| 3 - p)),
        ] {
            cfg.placement = placement;
            let trace = fixed_grid_trace(RAIL, &cfg, &requests);
            let mut expected = Vec::new();
            for (i, outcome) in trace.log.outcomes.iter().enumerate() {
                assert_eq!((outcome.prefill, outcome.decode), (sources[i], targets[i]));
                assert_eq!(
                    outcome.token_times_ns.len() as u64,
                    requests[i].output_tokens
                );
                for rail in 0..8 {
                    let src = cfg.prefill.ranks[sources[i]][rail];
                    let dst = cfg.decode.ranks[targets[i] - 2][rail];
                    expected.push((src, dst, if src / 16 == dst / 16 { 2 } else { 4 }));
                }
            }
            let mut actual: Vec<_> = trace
                .image
                .flows
                .iter()
                .filter(|flow| flow.source != flow.target)
                .map(|flow| (flow.source.0, flow.target.0, flow.route.len()))
                .collect();
            expected.sort_unstable();
            actual.sort_unstable();
            assert_eq!(actual, expected);
            assert_eq!(trace.summary.dropped_packets, 0);
        }
    }
}

fn ep16(skew: days_executor::RoutingSkew) -> Config {
    Config {
        prefill: pool(vec![(16..24).collect()], 100),
        // Four 101 ns computes and a distinct 100 ns terminal marker.
        decode: pool(vec![(0..16).collect()], 504),
        moe: Some(Moe {
            layers: 2,
            seed: 7,
            experts: 32,
            top_k: 4,
            bytes_per_copy: 4_500,
            skew,
            transport: transport(),
        }),
        ..rail32()
    }
}

fn check_exchanges(image: &SimulationImage) {
    use days_executor::{FlowGeneratorKind, StageRole};
    let mut matrices = std::collections::BTreeMap::new();
    for host in &image.host_states[..16] {
        for (g, stage) in host.generators_with_stages() {
            let Some(StageRole::Collective(c)) = stage.map(|s| s.role) else {
                continue;
            };
            let flow = &image.flows[g.flow.0 as usize];
            let local = flow.source.0 / 8 == flow.target.0 / 8;
            assert_eq!(matches!(g.kind, FlowGeneratorKind::Roce(_)), !local);
            assert_eq!(flow.source.0, u64::from(c.rank));
            let bytes = matrices
                .entry(c.collective_id)
                .or_insert_with(|| vec![0; 16 * 16]);
            bytes[c.rank as usize * 16 + flow.target.0 as usize] += c.chunk_bytes;
        }
    }
    for exchange in &image.seeded_all_to_alls {
        assert_eq!(
            matrices[&exchange.collective_id],
            exchange.matrix.bytes(16).unwrap()
        );
    }
}

#[test]
fn ep16_dispatch_and_combine_follow_live_batches_and_the_last_rank() {
    use days_executor::{RoutingSkew, StageRole};
    // The first delivery starts a step while the other sixteen are in flight.
    let requests: Vec<_> = (0..17).map(|i| request(i, 17, 1, 3)).collect();
    for skew in [RoutingSkew::Uniform, RoutingSkew::Zipf1] {
        let cfg = ep16(skew);
        let trace = fixed_grid_trace(RAIL, &cfg, &requests);
        let steps = &trace.log.fragments[1..];
        assert_eq!(
            steps.iter().map(|s| s.batch.len()).collect::<Vec<_>>(),
            [1, 17, 16]
        );
        assert!(
            trace
                .log
                .outcomes
                .iter()
                .all(|o| o.token_times_ns.len() == 3)
        );
        let image = &trace.image;
        assert_eq!(image.seeded_all_to_alls.len(), 12);
        check_exchanges(image);
        for (layer, pair) in image
            .seeded_all_to_alls
            .as_chunks::<2>()
            .0
            .iter()
            .enumerate()
        {
            let dispatch = pair[0].matrix;
            assert_eq!(dispatch.matrix, layer as u64);
            assert_eq!(dispatch.tokens, [1, 2, 1][layer / 2]);
            assert_eq!(dispatch.skew, skew);
            assert!(!dispatch.transpose);
            assert_eq!(
                pair[1].matrix,
                days_executor::SeededAllToAll {
                    transpose: true,
                    ..dispatch
                }
            );
        }

        let mut finishes = [Vec::new(), Vec::new(), Vec::new()];
        for host in &image.host_states[..16] {
            let mut terminal = host.generators_with_stages().filter_map(|(g, stage)| {
                let StageRole::Compute(c) = stage?.role else {
                    return None;
                };
                (c.group_size == 16 && c.duration_ns == 100).then_some(g.next_emission)
            });
            for times in &mut finishes {
                let emission = terminal.next().unwrap();
                assert_eq!(emission.status, GeneratorStatus::Finished);
                times.push(emission.departure_time_ns);
            }
            assert!(terminal.next().is_none());
        }
        let last = finishes
            .each_ref()
            .map(|times| *times.iter().max().unwrap());
        assert!(
            finishes
                .iter()
                .any(|times| !times.iter().all(|t| *t == times[0]))
        );
        assert_eq!(steps[1].start_ns, last[0] + cfg.decision_ns);
        assert_eq!(steps[2].start_ns, last[1] + cfg.decision_ns);
        assert_eq!(
            trace.log.outcomes[0].token_times_ns,
            [5_117, last[0], last[1]]
        );
        assert_eq!(
            trace.log.outcomes[16].token_times_ns,
            [5_117, last[1], last[2]]
        );
    }
}

#[test]
fn ep16_and_kv_can_use_separate_lossless_priorities_and_frame_sizes() {
    let mut cfg = ep16(days_executor::RoutingSkew::Zipf1);
    cfg.kv_transport.priority = 4;
    let ep = &mut cfg.moe.as_mut().unwrap().transport;
    ep.traffic = ep.traffic.replace("9000", "1500");
    let trace = grid(RAIL, &cfg, &[request(0, 17, 1, 2)], scalar);
    let image = &trace.image;
    assert_eq!(trace.log.outcomes[0].token_times_ns.len(), 2);
    for priority in [3, 4] {
        assert!(image.switch_states.iter().all(|sw| {
            let pfc = sw.queues[0].pfc_state().unwrap();
            pfc.ingresses
                .iter()
                .all(|i| i.max_frame_bytes[priority] == 9_000)
        }));
    }
    let mut remote_ep = 0;
    let mut kv = 0;
    for flow in &image.flows {
        if flow.route.len() > 1 {
            if (16..24).contains(&flow.source.0) {
                assert_eq!(flow.priority, 4);
                kv += 1;
            } else {
                assert_eq!(flow.priority, 3);
                remote_ep += 1;
            }
        }
    }
    assert_eq!(kv, 8);
    assert!(remote_ep > 0);
}

/// Run with --release --features serving --test serving_packet -- --ignored --nocapture.
#[test]
#[ignore = "two simulated seconds of full-size KV traffic on 128 GPUs"]
fn dense_prefill_decode_scalar_window_on_128_gpus() {
    let servers = |first: u64| {
        (first..first + 8)
            .map(|i| (8 * i..8 * i + 8).collect())
            .collect()
    };
    let mut cfg = Config {
        decision_ns: DEFAULT_DECISION_NS,
        stop_ns: 2_000_000_000,
        prefill: pool(servers(0), 25_000_000),
        decode: pool(servers(8), 25_000_000),
        kv_bytes_per_token: 327_680,
        ..dense()
    };
    cfg.prefill.max_num_batched_tokens = 2_048;
    // Ten two-request bursts. All 16 TP8 replicas see work.
    let requests: Vec<_> = (0..20)
        .map(|i| request(i, 17 + (i / 2) * 200_000_000, 2_048, 4))
        .collect();
    let mut stops = 0;
    let start = std::time::Instant::now();
    let mut fabric = PacketFabric::new(
        "configs/serving/dense_prefill_decode_128.toml",
        &cfg,
        |image, stop| {
            stops += 1;
            assert_eq!(stop, stops * 1_000_000);
            days_executor::run_scalar(image, Some(stop)).map_err(|e| e.to_string())
        },
    )
    .unwrap();
    let log = run(&cfg, &requests, &mut fabric).unwrap();
    let elapsed = start.elapsed();
    let image = fabric.image();
    validate(image, Backend::Scalar).unwrap();
    assert_eq!(image.host_states.len(), 128);
    assert!(image.initial_events.is_empty());
    let kv_bytes: u64 = image
        .host_states
        .iter()
        .flat_map(|host| host.roce_receivers.as_deref().unwrap_or_default())
        .map(|rx| rx.expected_psn)
        .sum();
    assert_eq!(kv_bytes, 20 * 2_048 * cfg.kv_bytes_per_token);
    assert_eq!(log.outcomes.len(), 20);
    assert!(log.outcomes.iter().all(|o| o.token_times_ns.len() == 4));
    assert_eq!(log.fragments.len(), 80);
    let summary = fabric.summary();
    assert_eq!(summary.received_bytes, u128::from(kv_bytes));
    assert_eq!(summary.dropped_packets, 0);
    assert_eq!(stops, 2_000);
    println!(
        "record=dense_prefill_decode_128 gpus=128 stops={stops} requests=20 fragments={} kv_bytes={kv_bytes} wall_ns={} {summary:?}",
        log.fragments.len(),
        elapsed.as_nanos()
    );
}

#[test]
fn shared_prompt_sends_only_missing_packets_and_skips_a_warm_handoff() {
    let cfg = dense();
    let trace = [
        request(0, 0, 20, 2),
        request(1, 20_000, 20, 2),
        request(2, 36_000, 16, 2),
    ];
    let ids: std::collections::BTreeMap<_, _> = trace.iter().map(|r| (r.id, vec![7u64])).collect();
    let execute = |cpu| {
        let mut fabric = PacketFabric::new(MINI, &cfg, |image, stop| {
            if cpu {
                let config = CpuConfig {
                    workers: 2,
                    ..CpuConfig::default()
                };
                Ok(run_cpu_with_observations(image, Some(stop), config, Full)
                    .unwrap()
                    .result)
            } else {
                Ok(scalar(image, stop))
            }
        })
        .unwrap();
        let log = run_with_prefixes(&cfg, &trace, &ids, &mut fabric).unwrap();
        (log, fabric.summary(), fabric.image().clone())
    };
    let expected = execute(false);
    assert_eq!(execute(true), expected);
    let (log, summary, _) = expected;
    assert_eq!(summary.dropped_packets, 0);
    assert_eq!(log.outcomes[0].token_times_ns, [5100, 14491]);
    assert_eq!(log.outcomes[1].token_times_ns, [25100, 33051]);
    assert_eq!(log.outcomes[2].token_times_ns, [41100, 46150]);
    assert_eq!(log.fragments[2].kv_markers, [(1, 3)]);
    assert!(log.fragments[4].kv_markers.is_empty());
}
