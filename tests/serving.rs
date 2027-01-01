#![cfg(feature = "serving")]

use days::scenario::{
    compile_config_with_workload,
    workload::{Algorithm, OperationKind, Transport},
};
use days::serving::*;
use days::topos::route::RouteWorkers;
use days_executor::RoutingSkew;

fn request(id: u64, arrival_ns: u64, prompt_tokens: u64, output_tokens: u64) -> Request {
    Request {
        id,
        arrival_ns,
        prompt_tokens,
        output_tokens,
    }
}

fn pool(rank: u64, ns: u64) -> Pool {
    Pool {
        ranks: vec![vec![rank]],
        max_num_seqs: 8,
        max_num_batched_tokens: 32,
        kv_blocks: 32,
        times: IterationTable::constant(ns).unwrap(),
    }
}

const FIXTURE: &str = include_str!("../configs/workloads/inkling-inference-ep2.toml");

fn config() -> Config {
    Config {
        decision_ns: 10,
        stop_ns: 200,
        prefill: pool(0, 3),
        decode: pool(1, 5),
        routing: PrefillRouting::RoundRobin,
        placement: Placement::RoundRobin,
        kv_bytes_per_token: 1024,
        kv_transport: Transport {
            flow_type: "RoCE".into(),
            priority: 3,
            traffic: FIXTURE
                .split_once("[workload.template.transport.traffic]")
                .unwrap()
                .1
                .replace("workload.template.transport.traffic.", ""),
        },
        moe: None,
    }
}

#[derive(Default)]
struct Recording {
    stub: StubFabric,
    stops: Vec<u64>,
    reverse: bool,
}

impl Fabric for Recording {
    fn advance(&mut self, stop_ns: u64) -> Result<Vec<Observation>, String> {
        self.stops.push(stop_ns);
        let mut observations = self.stub.advance(stop_ns)?;
        if self.reverse {
            observations.reverse();
        }
        Ok(observations)
    }

    fn graft(&mut self, fragment: &Fragment) -> Result<(), String> {
        assert!(fragment.start_ns >= *self.stops.last().unwrap());
        self.stub.graft(fragment)
    }
}

#[test]
fn one_output_releases_the_prefill_page_and_decode_reservation() {
    let mut cfg = config();
    cfg.prefill.kv_blocks = 1;
    cfg.decode.ranks.push(vec![2]);
    let trace = [
        request(0, 0, 16, 1),
        request(1, 1, 1, 1),
        request(2, 13, 16, 1),
    ];
    for (placement, targets) in [
        (Placement::LeastTokens, [1, 1, 1]),
        (Placement::LeastBlocks, [1, 2, 1]),
    ] {
        cfg.placement = placement;
        let log = run(&cfg, &trace, &mut StubFabric::new(30, 0)).unwrap();
        // Each request uses the only page. No transfer or decode may delay reuse.
        assert_eq!(log.fragments.len(), 3);
        for f in &log.fragments {
            assert_eq!(f.instance, 0);
            assert_eq!(f.workload.operations.len(), 1);
            assert!(f.kv_markers.is_empty());
        }
        for (i, time) in [13, 26, 39].into_iter().enumerate() {
            assert_eq!(log.outcomes[i].token_times_ns, [time]);
            assert_eq!(log.outcomes[i].decode, targets[i]);
        }
    }
}

#[test]
fn three_outputs_start_at_the_final_prefill_chunk_before_kv_arrives() {
    let mut cfg = config();
    cfg.prefill.max_num_batched_tokens = 4;
    let trace = [request(0, 2, 6, 3)];
    // The chunks end at 15 and 28. KV arrives at 36. Each decode adds 10 + 5 ns.
    for (stop, times) in [(67, &[28, 51, 66][..]), (28, &[][..]), (29, &[28][..])] {
        cfg.stop_ns = stop;
        let log = run(&cfg, &trace, &mut StubFabric::new(7, 0)).unwrap();
        assert_eq!(log.outcomes[0].token_times_ns, times);
    }
}

#[test]
fn decode_caches_each_previous_output_without_recomputation() {
    let mut cfg = config();
    cfg.decode.ranks.push(vec![2]);
    cfg.placement = Placement::LeastTokens;
    let trace = [request(0, 0, 16, 3), request(1, 44, 1, 1)];
    let log = run(&cfg, &trace, &mut StubFabric::default()).unwrap();
    let work: Vec<_> = log
        .fragments
        .iter()
        .filter(|f| f.instance != 0)
        .flat_map(|f| &f.batch)
        .map(|w| (w.kind, w.context, w.tokens))
        .collect();
    assert_eq!(work, [(WorkKind::Decode, 16, 1), (WorkKind::Decode, 17, 1)]);
    // Both decoders are idle when the next request arrives at the last step marker.
    assert_eq!(log.outcomes[1].decode, 1);
}

#[test]
fn stops_are_exclusive_decisions_keep_their_phase_and_kv_has_no_extra_decision() {
    let mut cfg = config();
    cfg.stop_ns = 65;
    let mut fabric = Recording {
        stub: StubFabric::new(7, 0),
        ..Recording::default()
    };
    let trace = [request(4, 7, 12, 4), request(0, 65, 1, 1)];
    let run = run(&cfg, &trace, &mut fabric).unwrap();
    assert_eq!(fabric.stops, [10, 20, 30, 40, 50, 60, 65]);
    // Prefill [17,20], KV [20,27], 1 ns marker, then decode [38,43], [53,58].
    assert_eq!(
        run.fragments.iter().map(|f| f.start_ns).collect::<Vec<_>>(),
        [17, 38, 53, 68]
    );
    assert_eq!(run.outcomes.len(), 1);
    assert_eq!(run.outcomes[0].token_times_ns, [20, 43, 58]);
    let f = &run.fragments[0];
    assert_eq!(f.step_marker, 0);
    assert_eq!(f.kv_markers, [(4, 2)]);
    let ops = &f.workload.operations;
    assert_eq!(ops[1].after, [0]);
    assert_eq!(ops[2].after, [1]);
    assert_eq!(ops[2].stream, ops[1].stream);
    assert_eq!(ops[2].kind, OperationKind::Compute { duration_ns: 1 });
    let OperationKind::Collective(kv) = &ops[1].kind else {
        panic!()
    };
    assert_eq!(kv.algorithm, Algorithm::SendRecv);
    assert_eq!(kv.bytes, 12 * 1024);
    assert_eq!(f.workload.groups[ops[1].group], [0, 1]);
}

#[test]
fn simultaneous_incast_is_canonical_and_compiles_as_independent_streams() {
    let mut cfg = config();
    cfg.prefill.max_num_seqs = 2;
    let mut trace = [
        request(9, 0, 3, 2),
        request(7, 0, 2, 3),
        request(8, 0, 4, 2),
    ];
    let a = run(&cfg, &trace, &mut Recording::default()).unwrap();
    trace.reverse();
    let b = run(
        &cfg,
        &trace,
        &mut Recording {
            reverse: true,
            ..Recording::default()
        },
    )
    .unwrap();
    assert_eq!(a, b);
    let f = &a.fragments[0];
    assert_eq!(f.kv_markers, [(7, 2), (8, 4)]);
    assert_eq!(f.workload.operations[3].after, [0]);
    let streams: Vec<_> = a
        .fragments
        .iter()
        .flat_map(|f| {
            f.kv_markers
                .iter()
                .map(|&(_, op)| f.workload.operations[op].stream)
        })
        .collect();
    assert_eq!(streams, [1, 2, 3]);
    assert_eq!(a.outcomes[0].token_times_ns, [13, 29, 44]);
    assert_eq!(a.outcomes[1].token_times_ns, [13, 29]);
    assert_eq!(a.outcomes[2].token_times_ns, [26, 44]);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("fabric.toml");
    std::fs::write(&path, FIXTURE.split_once("[workload.template]").unwrap().0).unwrap();
    compile_config_with_workload(path, &f.workload, RouteWorkers::serial()).unwrap();
}

#[test]
fn chunked_prefill_consumes_the_token_budget_fcfs_and_uses_integer_tables() {
    let mut cfg = config();
    cfg.prefill.max_num_batched_tokens = 4;
    let table = IterationTable::new(vec![2, 6], vec![0, 8], vec![vec![2, 6], vec![6, 10]]).unwrap();
    assert_eq!(table.lookup(4, 4), 6);
    assert_eq!(table.lookup(0, 99), 6);
    cfg.prefill.times = table;
    let trace = [request(1, 0, 6, 2), request(2, 1, 3, 2)];
    let result = run(&cfg, &trace, &mut StubFabric::default()).unwrap();
    let prefill: Vec<_> = result
        .fragments
        .iter()
        .filter(|f| f.instance == 0)
        .collect();
    assert_eq!(
        prefill.iter().map(|f| f.start_ns).collect::<Vec<_>>(),
        [10, 24, 40]
    );
    assert!(prefill[0].kv_markers.is_empty());
    assert_eq!(
        prefill[1]
            .batch
            .iter()
            .map(|w| (w.request_id, w.tokens, w.context))
            .collect::<Vec<_>>(),
        [(1, 2, 4), (2, 2, 0)]
    );
    assert_eq!(prefill[1].kv_markers, [(1, 2)]);
    assert_eq!(prefill[2].kv_markers, [(2, 2)]);
    assert_eq!(result.outcomes[0].token_times_ns, [30, 46]);
    assert_eq!(result.outcomes[1].token_times_ns, [43, 61]);
}

#[test]
fn full_pages_preempt_the_newest_and_recompute_without_repeating_outputs() {
    let mut cfg = config();
    cfg.decode.kv_blocks = 2;
    cfg.decode.max_num_batched_tokens = 8;
    let trace = [request(1, 0, 15, 3), request(2, 0, 14, 3)];
    let result = run(&cfg, &trace, &mut StubFabric::default()).unwrap();
    assert_eq!(result.outcomes[0].token_times_ns, [13, 29, 44]);
    assert_eq!(result.outcomes[1].token_times_ns, [13, 29, 89]);
    let recompute: Vec<_> = result
        .fragments
        .iter()
        .flat_map(|f| &f.batch)
        .filter(|w| w.kind == WorkKind::Recompute)
        .map(|w| (w.request_id, w.tokens, w.context))
        .collect();
    // The evicted job has emitted two outputs. Only the first was cached.
    assert_eq!(recompute, [(2, 8, 0), (2, 7, 8)]);
}

#[test]
fn a_prefill_page_is_pinned_until_delivery_and_released_on_the_marker() {
    let mut cfg = config();
    cfg.prefill.kv_blocks = 1;
    let result = run(
        &cfg,
        &[request(0, 0, 16, 2), request(1, 0, 1, 1)],
        &mut StubFabric::new(30, 0),
    )
    .unwrap();
    let starts: Vec<_> = result
        .fragments
        .iter()
        .filter(|f| f.instance == 0)
        .map(|f| f.start_ns)
        .collect();
    assert_eq!(starts, [10, 54]);
}

#[test]
fn routing_sees_outstanding_work_and_only_observed_inbound_bytes() {
    let mut cfg = config();
    cfg.prefill.ranks = vec![vec![0], vec![2]];
    cfg.decode.ranks = vec![vec![1], vec![3]];
    cfg.routing = PrefillRouting::LeastTokens;
    let trace = [
        request(0, 0, 17, 2),
        request(1, 0, 2, 5),
        request(2, 0, 1, 1),
    ];
    let routes = |cfg: &Config, trace: &[Request]| {
        run(cfg, trace, &mut StubFabric::new(20, 0))
            .unwrap()
            .outcomes
            .iter()
            .map(|o| (o.prefill, o.decode))
            .collect::<Vec<_>>()
    };
    assert_eq!(routes(&cfg, &trace), [(0, 2), (1, 3), (1, 2)]);
    cfg.placement = Placement::LeastBlocks;
    assert_eq!(routes(&cfg, &trace), [(0, 2), (1, 3), (1, 3)]);
    cfg.placement = Placement::LeastTokens;
    assert_eq!(routes(&cfg, &trace), [(0, 2), (1, 3), (1, 2)]);
    cfg.placement = Placement::FewestHops(vec![vec![5, 3], vec![3, 5]]);
    assert_eq!(routes(&cfg, &trace), [(0, 3), (1, 2), (1, 2)]);
    // With equal network costs, the first request's two pages outweigh the second's one.
    cfg.placement = Placement::FewestHops(vec![vec![3, 3]; 2]);
    assert_eq!(routes(&cfg, &trace), [(0, 2), (1, 3), (1, 3)]);
    cfg.placement = Placement::LeastInboundBytes;
    assert_eq!(routes(&cfg, &trace), [(0, 2), (1, 3), (1, 3)]);
    let trace = [
        request(0, 0, 17, 2),
        request(1, 13, 2, 5),
        request(2, 34, 1, 1),
    ];
    assert_eq!(routes(&cfg, &trace), [(0, 2), (0, 3), (0, 2)]);
}

#[test]
fn network_ties_spread_arrivals_during_prefill_on_a_fresh_dense_prefill_decode_cluster() {
    // Four leaves, each with one prefill and three decode servers, all TP8.
    let ranks = |server: u64| (server * 8..server * 8 + 8).collect::<Vec<_>>();
    let mut cfg = config();
    cfg.decision_ns = 1_000_000;
    cfg.stop_ns = 2_000_000_000;
    cfg.kv_bytes_per_token = 327_680;
    cfg.routing = PrefillRouting::LeastTokens;
    cfg.prefill = Pool {
        ranks: (0..4).map(ranks).collect(),
        max_num_batched_tokens: 4096,
        kv_blocks: 256,
        ..pool(0, 40_000_000)
    };
    cfg.decode = Pool {
        ranks: (4..16).map(ranks).collect(),
        kv_blocks: 256,
        ..pool(0, 10_000_000)
    };
    // Both bursts arrive before the first transfer starts.
    let trace: Vec<_> = (0..24)
        .map(|id| request(id, id / 12 * 5_000_000, 512, 16))
        .collect();
    let hops = (0..4)
        .map(|p| (0..12).map(|d| if p == d / 3 { 3 } else { 5 }).collect())
        .collect();
    let mut distribution = |placement| {
        cfg.placement = placement;
        let result = run(&cfg, &trace, &mut StubFabric::new(5_000_000, 0)).unwrap();
        let mut counts = [0; 12];
        for o in result.outcomes {
            let replica = o.decode - 4;
            if matches!(cfg.placement, Placement::FewestHops(_)) {
                assert_eq!(replica / 3, o.prefill);
            }
            counts[replica] += 1;
        }
        counts
    };
    let local = distribution(Placement::FewestHops(hops));
    let inbound = distribution(Placement::LeastInboundBytes);
    assert_eq!([local, inbound], [[2; 12]; 2]);
}

#[test]
fn moe_steps_follow_live_batches_on_the_routed_replica() {
    let mut cfg = config();
    cfg.decode.ranks = vec![vec![1, 2], vec![3, 4]];
    cfg.moe = Some(Moe {
        layers: 2,
        seed: 7,
        experts: 8,
        top_k: 2,
        bytes_per_copy: 128,
        skew: RoutingSkew::Zipf1,
        transport: Transport {
            priority: 4,
            ..cfg.kv_transport.clone()
        },
    });
    let trace: Vec<_> = (0..8)
        .map(|id| request(id, 0, 2, if id < 2 { 3 } else { 2 }))
        .collect();
    let result = run(&cfg, &trace, &mut StubFabric::new(0, 2)).unwrap();
    assert_eq!(result.outcomes[0].token_times_ns, [13, 37, 60]);
    let decode: Vec<_> = result
        .fragments
        .iter()
        .filter(|f| f.instance != 0)
        .collect();
    assert_eq!(decode.len(), 4);
    for (i, f) in decode.iter().enumerate() {
        assert_eq!(f.workload.groups[0], cfg.decode.ranks[i % 2]);
        assert_eq!(f.workload.transports[0].priority, 4);
        assert_eq!(f.step_marker, 8);
        for layer in 0..2 {
            let matrix = |op: usize| {
                let OperationKind::Collective(c) = &f.workload.operations[op].kind else {
                    panic!()
                };
                assert_eq!(c.algorithm, Algorithm::AllToAll);
                assert_eq!(c.bytes, if i < 2 { 512 } else { 256 });
                c.seeded.unwrap()
            };
            let dispatch = matrix(layer * 4 + 1);
            let combine = matrix(layer * 4 + 3);
            assert_eq!(dispatch.skew, RoutingSkew::Zipf1);
            assert_eq!(dispatch.group, f.instance as u64);
            assert_eq!(dispatch.matrix, (i * 2 + layer) as u64);
            assert!(!dispatch.transpose);
            assert_eq!(
                combine,
                days_executor::SeededAllToAll {
                    transpose: true,
                    ..dispatch
                }
            );
        }
    }
}

#[test]
fn invalid_inputs_fail_before_the_fabric_runs() {
    let mut cfg = config();
    let mut fabric = Recording::default();
    let req = request(0, 0, 16, 1);
    assert!(run(&cfg, &[req, req], &mut fabric).is_err());
    cfg.decode.kv_blocks = 1;
    assert!(run(&cfg, &[req], &mut fabric).is_err());
    cfg.decode.kv_blocks = 2;
    cfg.kv_bytes_per_token = u64::MAX;
    assert!(run(&cfg, &[req], &mut fabric).is_err());
    cfg.kv_bytes_per_token = 1;
    cfg.decision_ns = 0;
    assert!(run(&cfg, &[req], &mut fabric).is_err());
    assert!(fabric.stops.is_empty());
    assert!(IterationTable::new(vec![2, 2], vec![0], vec![vec![1], vec![2]]).is_err());
    assert!(IterationTable::constant(0).is_err());
}

#[test]
fn queued_arrivals_use_linear_decision_storage() {
    let mut cfg = config();
    cfg.stop_ns = 30000;
    let measure = |n| {
        let trace: Vec<_> = (0..n).map(|id| request(id, 0, 1, 2)).collect();
        let result = run(&cfg, &trace, &mut StubFabric::default()).unwrap();
        assert!(result.outcomes.iter().all(|o| o.token_times_ns.len() == 2));
        let work = result
            .fragments
            .iter()
            .map(|f| f.batch.len())
            .sum::<usize>();
        let ops = result
            .fragments
            .iter()
            .map(|f| f.workload.operations.len())
            .sum::<usize>();
        assert_eq!(work, 2 * n as usize);
        (ops, result.fragments.len())
    };
    let (small, steps) = measure(64);
    let (large, more_steps) = measure(512);
    assert!(large <= 9 * small && more_steps <= 9 * steps);
}

#[test]
fn refuses_unlowerable_kv_and_ep_shapes_before_advancing() {
    let mut cfg = config();
    let mut fabric = Recording::default();
    let trace = [request(1, 0, 1, 2)];
    cfg.kv_bytes_per_token = 1;
    assert!(run(&cfg, &trace, &mut fabric).is_err());
    assert!(fabric.stops.is_empty());
    cfg.kv_bytes_per_token = 2;
    cfg.decode.ranks = vec![vec![1, 2]];
    cfg.decode.times = IterationTable::constant(u64::MAX).unwrap();
    cfg.moe = Some(Moe {
        layers: u32::MAX,
        seed: 7,
        experts: 8,
        top_k: 2,
        bytes_per_copy: 2,
        skew: RoutingSkew::Uniform,
        transport: cfg.kv_transport.clone(),
    });
    // Even an empty window must validate the collective ordinal limit.
    assert!(run(&cfg, &[], &mut fabric).is_err());
    assert!(fabric.stops.is_empty());
}

#[test]
fn the_driver_checks_fabric_timestamps_and_marker_identity() {
    struct Broken(Observation);
    impl Fabric for Broken {
        fn advance(&mut self, stop: u64) -> Result<Vec<Observation>, String> {
            Ok(if stop == 20 { vec![self.0] } else { vec![] })
        }
        fn graft(&mut self, _: &Fragment) -> Result<(), String> {
            Ok(())
        }
    }
    for (time_ns, marker) in [
        (9, Marker::Step(0)),
        (20, Marker::Step(0)),
        (13, Marker::Step(1)),
        (11, Marker::Kv(0)),
        (13, Marker::Kv(1)),
        // The prefill root starts at 10 and its compute stage takes 3 ns.
        (12, Marker::Step(0)),
    ] {
        let mut fabric = Broken(Observation { time_ns, marker });
        assert!(
            run(&config(), &[request(0, 0, 1, 1)], &mut fabric).is_err(),
            "{marker:?} {time_ns}"
        );
    }
}

fn ep_image() -> days_executor::SimulationImage {
    let mut cfg = config();
    cfg.prefill.ranks = vec![vec![2]];
    cfg.decode.ranks = vec![vec![0, 1]];
    cfg.moe = Some(Moe {
        layers: 2,
        seed: 19,
        experts: 8,
        top_k: 4,
        bytes_per_copy: 1024,
        skew: RoutingSkew::Uniform,
        transport: cfg.kv_transport.clone(),
    });
    let result = run(
        &cfg,
        &[request(1, 0, 2, 2), request(2, 0, 2, 2)],
        &mut StubFabric::default(),
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("fabric.toml");
    std::fs::write(&path, FIXTURE.split_once("[workload.template]").unwrap().0).unwrap();
    compile_config_with_workload(path, &result.fragments[1].workload, RouteWorkers::serial())
        .unwrap()
}

#[test]
fn emitted_ep_workload_lowers_and_agrees_on_scalar_and_cpu() {
    use days_executor::{CpuConfig, run_cpu, run_scalar};
    let image = ep_image();
    let scalar = run_scalar(&image, None).unwrap();
    assert!(scalar.pending_events.is_empty());
    assert!(scalar.summary.received_bytes > 0);
    for workers in [1, 2, 16] {
        let cpu = run_cpu(
            &image,
            None,
            CpuConfig {
                workers,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(cpu.result, scalar);
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
#[ignore = "requires a Metal device"]
fn emitted_ep_workload_agrees_on_metal() {
    use days_executor::{
        Backend, MetalConfig, ObservationMode, run_metal_with_observations, run_scalar, validate,
    };
    let image = ep_image();
    validate(&image, Backend::Metal).unwrap();
    let config = MetalConfig {
        capacity_caps: days::STOCK_CAPACITY_CAPS,
        ..Default::default()
    };
    let metal =
        run_metal_with_observations(&image, None, config, ObservationMode::Summary).unwrap();
    assert_eq!(metal.result, run_scalar(&image, None).unwrap());
}

#[cfg(feature = "cuda")]
#[test]
#[ignore = "requires a CUDA device"]
fn emitted_ep_workload_agrees_on_cuda() {
    use days_executor::{
        Backend, CudaConfig, ObservationMode, run_cuda_with_observations, run_scalar, validate,
    };
    let image = ep_image();
    validate(&image, Backend::Cuda).unwrap();
    let config = CudaConfig {
        capacity_caps: days::STOCK_CAPACITY_CAPS,
        ..Default::default()
    };
    let cuda = run_cuda_with_observations(&image, None, config, ObservationMode::Summary).unwrap();
    assert_eq!(cuda.result, run_scalar(&image, None).unwrap());
}

#[test]
fn rejects_invalid_roce_traffic_before_the_first_stop() {
    let mut cfg = config();
    cfg.kv_transport.traffic.clear();
    let mut fabric = Recording::default();
    assert!(run(&cfg, &[request(0, 0, 1, 1)], &mut fabric).is_err());
    assert!(fabric.stops.is_empty());
}

#[test]
fn chunk_size_also_uses_the_last_free_page_while_a_transfer_is_pending() {
    let mut cfg = config();
    cfg.prefill.kv_blocks = 2;
    let trace = [request(1, 0, 1, 2), request(2, 0, 17, 1)];
    let result = run(&cfg, &trace, &mut StubFabric::new(50, 0)).unwrap();
    let first = &result.fragments[0];
    assert_eq!(first.batch.len(), 2);
    assert_eq!(first.batch[1].tokens, 16);
    assert_eq!(first.kv_markers, [(1, 2)]);
    let second = &result.fragments[1];
    assert_eq!(second.instance, 0);
    assert_eq!(second.batch[0].context, 16);
    assert_eq!(second.batch[0].tokens, 1);
}

#[test]
fn seeded_ep32_replicas_reproduce_decisions_and_slos_under_page_pressure() {
    let mut cfg = config();
    cfg.stop_ns = 40_000;
    cfg.prefill.ranks = vec![vec![64, 65], vec![66, 67]];
    cfg.prefill.kv_blocks = 4;
    cfg.prefill.max_num_batched_tokens = 23;
    cfg.decode.ranks = vec![(0..32).collect(), (32..64).collect()];
    cfg.decode.max_num_batched_tokens = 6;
    cfg.decode.kv_blocks = 4;
    cfg.placement = Placement::LeastTokens;
    cfg.moe = Some(Moe {
        layers: 2,
        seed: 7,
        experts: 128,
        top_k: 8,
        bytes_per_copy: 4608,
        skew: RoutingSkew::Zipf1,
        transport: cfg.kv_transport.clone(),
    });
    let lengths = (0..80).map(|i| (14 + i % 6, 2 + i % 5));
    let mut trace = generate_trace(17, Arrivals::Gamma { shape: 2 }, 3, lengths).unwrap();
    let simulate = |trace: &[Request], reverse| {
        run(
            &cfg,
            trace,
            &mut Recording {
                stub: StubFabric::new(12, 2),
                reverse,
                ..Default::default()
            },
        )
        .unwrap()
    };
    let forward = simulate(&trace, false);
    trace.reverse();
    assert_eq!(forward, simulate(&trace, true));
    assert!(
        forward
            .fragments
            .iter()
            .flat_map(|f| &f.batch)
            .any(|w| w.kind == WorkKind::Recompute)
    );
    for instance in [2, 3] {
        let f = forward
            .fragments
            .iter()
            .find(|f| f.instance == instance)
            .unwrap();
        assert_eq!(f.workload.groups[0], cfg.decode.ranks[instance - 2]);
        let seeded = |index: usize| {
            let OperationKind::Collective(c) = &f.workload.operations[index].kind else {
                panic!()
            };
            c.seeded.unwrap().bytes(32).unwrap()
        };
        let (dispatch, combine) = (seeded(1), seeded(3));
        assert!(dispatch.iter().sum::<u64>() > 0);
        for i in 0..32 {
            for j in 0..32 {
                assert_eq!(dispatch[i * 32 + j], combine[j * 32 + i]);
            }
        }
    }
    let m = metrics(
        &forward.outcomes,
        Slo {
            ttft_ns: cfg.stop_ns,
            tpot_ns: cfg.stop_ns,
        },
    )
    .unwrap();
    assert_eq!((m.total, m.completed, m.met_slo), (80, 80, 80));
}

#[path = "serving_helpers/prefix.rs"]
mod prefix;
