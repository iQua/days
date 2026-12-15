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

fn o1(path: &str, cfg: &Config, requests: &[Request]) -> Trace {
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
    let requests = [request(7, 17, 20, 3), request(8, 48_999, 1, 1)];
    let trace = o1(MINI, &dense(), &requests);
    assert!(!trace.segments[1].pending_events.is_empty());
    assert!(trace.summary.received_bytes >= 180_000);
    assert_eq!(trace.summary.dropped_packets, 0);
    // Prefill ends at 5,117. Twenty 180 ns packets traverse four links
    // (500 ns propagation each) and the receiver marker takes another ns.
    let received = 5_117 + 20 * 180 + 3 * 180 + 4 * 500 + 1;
    assert_eq!(trace.log.fragments[1].start_ns, received + 5_000);
    assert_eq!(
        trace.log.outcomes[0].token_times_ns,
        [16_308, 21_358, 26_408]
    );
    assert!(trace.log.outcomes[1].token_times_ns.is_empty());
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
