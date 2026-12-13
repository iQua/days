//! P18 stage 2b: the CUDA planner's partition split (ruling R1(a),
//! `days-gpu/evidence/P17/partition/design.md` §2.2 and §2.3.1).
//!
//! Each partition keeps source-owned generator, stream and ledger rows, and destination-owned
//! receiver rows. Routing descriptors remain global. A cut channel has a producer shadow and
//! a receiver ring. Each LP seeds only its own events, queues and service state.
//!
//! The k = 1 gate: the plan of a one-partition map is the whole image's plan, word for word.
#![cfg(all(feature = "test", any(feature = "cuda", feature = "cuda-planner-test")))]

use std::path::Path;

use days::scenario::compile_config;
use days_executor::partition::{PartitionMap, PartitionPolicy};
use days_executor::{
    CudaConfig, CudaPartitionPlanReport, ObservationMode, RunResult, SimulationImage,
    cuda_partition_plan_report_for_testing, cuda_single_partition_plan_is_whole_for_testing,
    run_scalar_with_observations,
};

const FIXTURES: &[&str] = &[
    "configs/benchmarks/baseline/fattree_k4_f8_st.toml",
    "configs/leanguard/tcp_reno.toml",
    "configs/leanguard/pfc_switch.toml",
    "configs/p17/nocc_mixed.toml",
    "configs/p17/nocc_gbn_lossy.toml",
    "configs/p16/rail_mini_roce.toml",
    "configs/p16/rail_mini_tcp_allgather.toml",
    "configs/leanguard/sched_drr.toml",
];

const MAPS: &[PartitionPolicy] = &[
    PartitionPolicy::Lpt,
    PartitionPolicy::SeededRandom(0x5eed),
    PartitionPolicy::RailAligned,
];

fn lower(relative: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(relative);
    compile_config(&path).unwrap_or_else(|error| panic!("{relative} must lower: {error}"))
}

/// A mid-run checkpoint of `image`, at the first of 1/16, 1/64, 1/4 and 1/2 of its stop time
/// with a packet queued or in service at a switch (the last otherwise), so the planner has queues to seed.
fn checkpoint(image: &SimulationImage) -> SimulationImage {
    let busy = |result: &RunResult| {
        result.switch_states.iter().any(|switch| {
            switch
                .queues
                .iter()
                .any(|queue| !queue.queue.is_empty() || queue.in_service.is_some())
        })
    };
    let mut half = None;
    for divisor in [16, 64, 4, 2] {
        let result = run_scalar_with_observations(
            image,
            Some(image.stop_time_ns / divisor),
            ObservationMode::Summary,
        )
        .expect("Scalar runs to the checkpoint");
        let found = busy(&result);
        half = Some(result);
        if found {
            break;
        }
    }
    let half = half.expect("a checkpoint");
    let mut resumed = image.clone();
    resumed.host_states.clone_from(&half.host_states);
    resumed.switch_states.clone_from(&half.switch_states);
    resumed.initial_packets.clone_from(&half.resident_packets);
    resumed.initial_events.clone_from(&half.pending_events);
    resumed
}

fn report(
    image: &SimulationImage,
    mode: ObservationMode,
    partition: Option<(&PartitionMap, usize)>,
) -> CudaPartitionPlanReport {
    cuda_partition_plan_report_for_testing(image, None, CudaConfig::default(), mode, partition)
        .unwrap_or_else(|error| panic!("plan failed: {error}"))
}

/// Checks partition `me`'s plan against the whole plan, entity by entity.
fn check_partition(
    label: &str,
    image: &SimulationImage,
    map: &PartitionMap,
    me: usize,
    whole: &CudaPartitionPlanReport,
    part: &CudaPartitionPlanReport,
) {
    let owns = |slot: usize| map.owner(slot) == me;
    for lp in 0..image.nodes.len() {
        let expect = |value: u64| if owns(lp) { value } else { 0 };
        assert_eq!(
            part.fel_capacity[lp],
            expect(whole.fel_capacity[lp]),
            "{label}: LP {lp} FEL"
        );
        assert_eq!(
            part.fel_seeded[lp],
            expect(whole.fel_seeded[lp]),
            "{label}: LP {lp} seeded"
        );
        assert_eq!(
            part.queue_capacity[lp],
            expect(whole.queue_capacity[lp]),
            "{label}: LP {lp} queue"
        );
        assert_eq!(
            part.queue_seeded[lp],
            expect(whole.queue_seeded[lp]),
            "{label}: LP {lp} queue seeds"
        );
        assert_eq!(
            part.in_service_seeded[lp],
            owns(lp) && whole.in_service_seeded[lp],
            "{label}: LP {lp} in service"
        );
        assert_eq!(
            part.observation_capacity[lp],
            expect(whole.observation_capacity[lp]),
            "{label}: LP {lp} observations"
        );
        assert_eq!(
            part.lp_streams[lp],
            expect(whole.lp_streams[lp]),
            "{label}: LP {lp} streams"
        );
        assert_eq!(
            part.outbound_channels[lp],
            expect(whole.outbound_channels[lp]),
            "{label}: LP {lp} outbound"
        );
        let service = whole.service_stream_base + lp;
        assert_eq!(
            part.stream_capacity[service],
            expect(whole.stream_capacity[service]),
            "{label}: LP {lp} service stream"
        );
    }
    for (channel, descriptor) in image.channels.iter().enumerate() {
        let consumer = owns(descriptor.target.0 as usize);
        let producer = owns(descriptor.source.0 as usize);
        // The consumer's ring, or the producer's shadow ring of a cross channel.
        let expected = if consumer || producer {
            whole.stream_capacity[channel]
        } else {
            0
        };
        assert_eq!(
            part.stream_capacity[channel], expected,
            "{label}: channel {channel}"
        );
    }
    for plane in [0, 2, 3, 4] {
        assert_eq!(
            part.replicated[plane], whole.replicated[plane],
            "{label}: plane {plane}"
        );
    }
    let mut source = 0;
    let mut target = 0;
    for (flow, descriptor) in image.flows.iter().enumerate() {
        if owns(descriptor.source.0 as usize) {
            let rows = |report: &CudaPartitionPlanReport, row| {
                report.ledger_meta_offset + row * report.ledger_meta_words
            };
            let local = rows(part, source);
            let global = rows(whole, flow);
            assert_eq!(
                &part.replicated[1][source * 43..(source + 1) * 43],
                &whole.replicated[1][flow * 43..(flow + 1) * 43],
                "{label}: generator {flow}"
            );
            let local_meta = &part.tcp_state[local..local + part.ledger_meta_words];
            let global_meta = &whole.tcp_state[global..global + whole.ledger_meta_words];
            assert_eq!(
                local_meta[1..3],
                global_meta[1..3],
                "{label}: ledger capacity/count"
            );
            assert_eq!(
                local_meta[3] != 0,
                global_meta[3] != 0,
                "{label}: armed timer"
            );
            assert_eq!(
                local_meta[4..],
                global_meta[4..],
                "{label}: ledger head/peak"
            );
            let words = global_meta[1] as usize * 5;
            let local_start = local_meta[0] as usize;
            let global_start = global_meta[0] as usize;
            assert_eq!(
                part.tcp_state[local_start..local_start + words],
                whole.tcp_state[global_start..global_start + words]
            );
            source += 1;
        }
        if owns(descriptor.target.0 as usize) {
            assert_eq!(
                part.tcp_state[target * 7],
                whole.tcp_state[flow * 7],
                "{label}: receiver kind"
            );
            target += 1;
        }
    }
    assert_eq!(
        part.ledger_meta_offset,
        target * 7,
        "{label}: compact receiver rows"
    );
    assert_eq!(
        part.replicated[1].len(),
        (source * 43).max(1),
        "{label}: generator words"
    );
    assert_eq!(
        part.physical_stream_count,
        part.generator_stream_base + source
    );
    assert!(
        part.planned_bytes > part.device_bytes,
        "{label}: exchange storage"
    );
    for (flow, descriptor) in image.flows.iter().enumerate() {
        let stream = whole.generator_stream_base + flow;
        let expected = if owns(descriptor.source.0 as usize) {
            whole.stream_capacity[stream]
        } else {
            0
        };
        assert_eq!(
            part.stream_capacity[stream], expected,
            "{label}: flow {flow} generator"
        );
    }
}

#[test]
fn partition_planner_refuses_wfq_including_busy_checkpoints() {
    let fresh = lower("configs/leanguard/sched_wfq.toml");
    for image in [checkpoint(&fresh), fresh] {
        let map = PartitionMap::compute(&image, 2, MAPS[0], None).unwrap();
        let error = cuda_partition_plan_report_for_testing(
            &image,
            None,
            CudaConfig::default(),
            ObservationMode::Full,
            Some((&map, 0)),
        )
        .unwrap_err();
        assert!(
            error
                .to_string()
                .contains("WFQ requires exact unbounded arithmetic"),
            "{error}"
        );
    }
}

#[test]
fn partition_plans_size_arenas_for_owned_entities_only() {
    // The checkpoints seed queues and in-service packets, so the seeding filter is exercised.
    let (mut queued, mut in_service) = (0, 0);
    for fixture in FIXTURES {
        let image = lower(fixture);
        for image in [image.clone(), checkpoint(&image)] {
            for mode in [ObservationMode::Summary, ObservationMode::Full] {
                let whole = report(&image, mode, None);
                queued += whole.queue_seeded.iter().sum::<u64>();
                in_service += whole
                    .in_service_seeded
                    .iter()
                    .filter(|seeded| **seeded)
                    .count();
                for partitions in 2..=3 {
                    for policy in MAPS {
                        let map = PartitionMap::compute(&image, partitions, *policy, None)
                            .expect("the map computes");
                        let mut seeded = 0;
                        for me in 0..partitions {
                            let label =
                                format!("{fixture} {mode:?} k = {partitions} {policy:?} p{me}");
                            let part = report(&image, mode, Some((&map, me)));
                            check_partition(&label, &image, &map, me, &whole, &part);
                            assert!(
                                part.device_bytes < whole.device_bytes,
                                "{label}: the partition's plan is smaller than the whole plan"
                            );
                            seeded += part.fel_seeded.iter().sum::<u64>();
                        }
                        assert_eq!(
                            seeded,
                            image.initial_events.len() as u64,
                            "{fixture} k = {partitions} {policy:?}: every event seeded once"
                        );
                    }
                }
            }
        }
    }
    assert!(
        queued > 0 && in_service > 0,
        "{queued} queued, {in_service} in service"
    );
}

/// Zero cost when unused: a single partition owns every LP, and its plan is today's plan.
#[test]
fn a_single_partition_plan_is_the_whole_plan() {
    for fixture in FIXTURES {
        let image = lower(fixture);
        for image in [image.clone(), checkpoint(&image)] {
            for mode in [ObservationMode::Summary, ObservationMode::Full] {
                assert!(
                    cuda_single_partition_plan_is_whole_for_testing(
                        &image,
                        None,
                        CudaConfig::default(),
                        mode
                    )
                    .expect("plans"),
                    "{fixture} {mode:?}"
                );
            }
        }
    }
}

/// The legacy heap path stages remote events in a plane-wide outbox, not in channel rings, so it
/// has no shadow ring: a partition's plan needs the stream-decomposed FEL.
#[test]
fn a_partition_plan_refuses_the_legacy_heap_path() {
    let image = lower(FIXTURES[0]);
    let map = PartitionMap::compute(&image, 2, MAPS[0], None).expect("the map computes");
    let legacy = CudaConfig {
        streams_enabled: false,
        ..CudaConfig::default()
    };
    assert!(
        cuda_partition_plan_report_for_testing(
            &image,
            None,
            legacy,
            ObservationMode::Summary,
            None
        )
        .is_ok(),
        "the whole plan keeps the legacy path"
    );
    let refused = cuda_partition_plan_report_for_testing(
        &image,
        None,
        legacy,
        ObservationMode::Summary,
        Some((&map, 0)),
    );
    assert!(
        matches!(&refused, Err(days_executor::CudaError::Validation(message)) if message.contains("stream")),
        "a legacy partition plan was not refused: {:?}",
        refused.err()
    );
}
