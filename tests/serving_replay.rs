//! Compare full runs on a fixed grid and check causal replay under TailDrop.
#![cfg(feature = "serving")]

mod serving_helpers;

use std::collections::BTreeMap;
use std::ops::Range;
use std::path::Path;

use days::scenario::compile_config_with_workload;
use days::scenario::workload::{Algorithm, Collective, Operation, OperationKind, Workload};
use days::serving::graft::{Graft, Instance};
use days::topos::route::RouteWorkers;
use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
use days_executor::{
    AqmTransitionAction, Backend, CpuConfig, FlowGeneratorKind, GeneratorStatus,
    MechanismTransitionRecord, NodeKind, ObservationMode::Full, PacketKind, RoceTransitionRecord,
    RoutingSkew, RunResult, RunSummary, SeededAllToAll, SimulationImage, StageRole,
    run_cpu_with_observations, run_scalar_with_observations, run_scalar_with_witnesses, validate,
};
use serving_helpers::{MINI, kv, transport};

const D: u64 = 5_000;
const DECODER: [u64; 4] = [0, 1, 4, 5];

fn exchange(ranks: &[u64], root_ns: u64) -> Workload {
    let mut w = Workload {
        groups: vec![ranks.to_vec()],
        transports: vec![transport()],
        operations: Vec::new(),
    };
    for i in 0..5 {
        let kind = if i % 2 == 0 {
            OperationKind::Compute {
                duration_ns: if i == 0 { root_ns } else { 57 },
            }
        } else {
            let seeded = SeededAllToAll {
                seed: 7,
                matrix: 0,
                group: ranks[0],
                transpose: i == 3,
                experts: 8.max(ranks.len() as u64),
                topk: 4,
                tokens: 4.max(ranks.len() as u64),
                bytes_per_copy: 4_500,
                skew: RoutingSkew::Zipf1,
            };
            OperationKind::Collective(Collective {
                algorithm: Algorithm::AllToAll,
                bytes: seeded.routed_bytes_per_source().unwrap(),
                transport: 0,
                channels: None,
                uniform_floor: false,
                seeded: Some(seeded),
                issue_ordinal: Some(i as u64),
                rendezvous: None,
            })
        };
        w.operations.push(Operation {
            group: 0,
            after: w.operations.len().checked_sub(1).into_iter().collect(),
            stream: 0,
            kind,
        });
    }
    w
}

fn base(path: &Path, training: bool) -> Graft {
    let instances = [Instance {
        ranks: DECODER.to_vec(),
        min_ep_message_bytes: 4_500,
    }];
    // A base job on two other servers overlaps the first KV burst.
    Graft::new(
        path,
        training.then(|| exchange(&[3, 7], D + 100)).as_ref(),
        &instances,
        9_000,
        D,
    )
    .unwrap()
}

#[test]
fn seeded_exchange_matches_the_compiler_with_the_declared_lane_floor() {
    let run = base(Path::new(MINI), false);
    let base = run.image();
    let w = exchange(&DECODER, 113);
    let mut reference = compile_config_with_workload(MINI, &w, RouteWorkers::serial()).unwrap();
    assert_eq!(
        reference.links, base.links,
        "fixture must exercise all declared lanes"
    );
    // The standalone compiler emits data, notify, then controls. Keep its route
    // choices and total notify delays, normalizing only the serving declarations.
    let mut channels = base.channels.clone();
    // 4,500 B at 360 B/ns on each side of the NVLink switch, plus 2 x 25 ns.
    let floor = 2 * (13 + 25) - 1;
    for mut ch in reference.channels {
        let link = reference.links[ch.link.0 as usize];
        if ch.source != link.source {
            continue;
        } // reverse PFC control
        let host = |n: days_executor::NodeId| reference.nodes[n.0 as usize].kind == NodeKind::Host;
        ch.min_delay_ns = if host(link.source) && host(link.target) {
            floor
        } else {
            link.delay_ns(1).unwrap()
        };
        channels.push(ch);
    }
    reference.channels = channels;
    reference.switch_states.clone_from(&base.switch_states);
    for (h, b) in reference.host_states.iter_mut().zip(&base.host_states) {
        h.pfc.clone_from(&b.pfc);
        for g in &mut h.generators {
            if let FlowGeneratorKind::Constant(ref mut timer) = g.kind {
                if timer.packet_size_bytes != 0 {
                    timer.interval_ns += timer.first_departure_ns - floor;
                    timer.first_departure_ns = floor;
                }
            }
        }
    }
    assert!(!reference.stage_joins.is_empty());
    assert_eq!(reference.seeded_all_to_alls.len(), 2);
    validate(&reference, Backend::Scalar).unwrap();
    assert_eq!(run.lower_fragment(&w).unwrap(), reference);
}

fn stitch(total: &mut RunSummary, delta: RunSummary) {
    total.sourced_packets += delta.sourced_packets;
    total.sourced_bytes += delta.sourced_bytes;
    total.departed_packets += delta.departed_packets;
    total.departed_bytes += delta.departed_bytes;
    total.admitted_packets += delta.admitted_packets;
    total.admitted_bytes += delta.admitted_bytes;
    total.received_packets += delta.received_packets;
    total.received_bytes += delta.received_bytes;
    total.dropped_packets += delta.dropped_packets;
    total.dropped_bytes += delta.dropped_bytes;
    total.feedback_packets += delta.feedback_packets;
    total.feedback_bytes += delta.feedback_bytes;
}

#[derive(Debug, PartialEq)]
struct Trace {
    decisions: Vec<(u64, Workload, Range<usize>)>,
    segments: Vec<RunResult>,
    summary: RunSummary,
    image: SimulationImage,
}

fn run_grid(
    path: &Path,
    training: bool,
    mut run: impl FnMut(&SimulationImage, u64) -> RunResult,
) -> Trace {
    let mut graft = base(path, training);
    let mut summary = RunSummary::default();
    let mut segments = Vec::new();
    let mut decisions = Vec::new();
    let mut markers = Vec::new();
    while let Some(stop) = graft.next_stop_ns() {
        assert_eq!(stop, (segments.len() as u64 + 1) * D);
        let delta = graft
            .advance(|image, end| {
                assert_eq!(end, stop);
                let result = run(image, end);
                segments.push(result.clone());
                Ok(result)
            })
            .unwrap();
        let segment = segments.last().unwrap();
        assert_eq!(delta, segment.summary);
        stitch(&mut summary, delta);
        let checkpoint = graft.image();
        assert_eq!(checkpoint.host_states, segment.host_states);
        assert_eq!(checkpoint.switch_states, segment.switch_states);
        assert_eq!(checkpoint.initial_events, segment.pending_events);
        assert_eq!(checkpoint.initial_packets, segment.resident_packets);
        validate(checkpoint, Backend::Scalar).unwrap();

        // Two prefill instances feed one decoder. A third request at the next stop
        // uses a sender whose NIC has already emitted packets.
        let mut batch = Vec::new();
        if stop == D {
            batch.push((17 + D, kv(2, 0, 162_040, 1)));
            batch.push((17 + D, kv(6, 0, 162_040, 2)));
        } else if stop == 2 * D {
            batch.push((51 + 2 * D, kv(2, 0, 9_001, 3)));
        } else if markers.len() == 3 {
            // Release one EP decode step exactly D after the last receiver marker.
            let finished: Vec<_> = checkpoint.host_states[0]
                .generators_with_stages()
                .filter_map(|(g, stage)| {
                    let StageRole::Compute(compute) = stage?.role else {
                        return None;
                    };
                    (markers.contains(&compute.compute_id)
                        && g.next_emission.status == GeneratorStatus::Finished)
                        .then_some(g.next_emission.departure_time_ns)
                })
                .collect();
            if finished.len() == 3 {
                let observed = *finished.iter().max().unwrap();
                assert!((stop - D..stop).contains(&observed));
                batch.push((observed + D, exchange(&DECODER, 113)));
                markers.clear();
            }
        }
        for (start, workload) in batch {
            let fragment = graft.graft(start, &workload).unwrap();
            if stop <= 2 * D {
                markers.push(fragment.compute_id(2).unwrap());
            }
            decisions.push((start, workload, fragment.flows));
            validate(graft.image(), Backend::Scalar).unwrap();
        }
    }
    assert_eq!(decisions.len(), 4);
    assert!(segments[1].pending_events.len() > 1);
    assert!(summary.received_bytes > 2 * 162_040 + 9_001);
    assert_eq!(summary.dropped_packets, 0);
    Trace {
        decisions,
        segments,
        summary,
        image: graft.image().clone(),
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
fn metal_segment(image: &SimulationImage, end: u64, pfc_stress: bool) -> RunResult {
    let run =
        days_executor::run_metal_with_observations(image, Some(end), Default::default(), Full)
            .unwrap();
    if pfc_stress {
        // Only the low-threshold ramp case can overflow an actual PFC control inbox.
        for retry in &run.capacity_retry_trace {
            assert_eq!(retry.arena, days_executor::MetalArena::ChannelInbox);
            let channel = image.channels[retry.stream.unwrap()];
            assert_ne!(channel.source, image.links[channel.link.0 as usize].source);
            eprintln!("PFC stress stop={end} {retry:?}");
        }
    } else {
        assert!(
            run.capacity_retry_trace.is_empty(),
            "Metal stop {end} retried: {:?}",
            run.capacity_retry_trace
        );
    }
    run.result
}

#[cfg(any(
    all(feature = "metal", target_vendor = "apple"),
    feature = "cuda-planner-test"
))]
fn ep16_graft() -> Graft {
    let scenario = tempfile::NamedTempFile::new().unwrap();
    let text = std::fs::read_to_string(MINI)
        .unwrap()
        .replace("gpus = 8", "gpus = 16")
        .replace("gpus_per_server = 2", "gpus_per_server = 8");
    std::fs::write(scenario.path(), text).unwrap();
    let instance = Instance {
        ranks: (0..16).collect(),
        min_ep_message_bytes: 4_500,
    };
    let step = exchange(&instance.ranks, 113);
    let mut run = Graft::new(scenario.path(), None, &[instance], 9_000, D).unwrap();
    run.graft(D, &step).unwrap();
    run
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn ep16_host_pfc_graft_runs_on_metal_without_retries() {
    let run = ep16_graft();
    let image = run.image();
    let end = image.stop_time_ns;
    let mut expected = run_scalar_with_observations(image, Some(end), Full).unwrap();
    expected.diagnostics = None;
    assert_eq!(metal_segment(image, end, false), expected);
}

#[cfg(feature = "cuda-planner-test")]
#[test]
fn ep16_cuda_sizes_host_delivery_inboxes_separately_from_pfc() {
    let run = ep16_graft();
    let image = run.image();
    let plan = days_executor::cuda_partition_plan_report_for_testing(
        image,
        None,
        Default::default(),
        Full,
        None,
    )
    .unwrap();
    let mut deliveries = 0;
    for (i, channel) in image.channels.iter().enumerate() {
        let link = image.links[channel.link.0 as usize];
        if channel.source != link.source {
            assert_eq!(plan.stream_capacity[i], 2, "PFC control {i}");
        } else if image.nodes[link.source.0 as usize].kind == NodeKind::Switch
            && image.nodes[channel.target.0 as usize].kind == NodeKind::Host
        {
            assert!(
                plan.stream_capacity[i] > 2,
                "host delivery {i} has only slack"
            );
            deliveries += 1;
        }
    }
    assert_eq!(deliveries, 16);
}

/// Without PFC on host links a host has no record for its card until a graft brings its first RoCE
/// sender. A rail fabric does not validate the joined image, so the run itself has to show it.
#[test]
fn a_graft_brings_the_card_of_a_host_with_its_first_roce_sender() {
    let scenario = tempfile::NamedTempFile::new().unwrap();
    let text = std::fs::read_to_string(MINI)
        .unwrap()
        .replace("host_links = true", "host_links = false");
    std::fs::write(scenario.path(), text).unwrap();
    let start = base(scenario.path(), false);
    assert!(start.image().host_states.iter().all(|h| h.pfc.is_none()));

    let expected = run_grid(scenario.path(), false, |image, end| {
        run_scalar_with_observations(image, Some(end), Full).unwrap()
    });
    // Hosts 2 and 6 send the first transfers.
    for host in [2, 6] {
        assert!(expected.image.host_states[host].pfc.is_some());
    }
    let actual = run_grid(scenario.path(), false, |image, end| {
        let config = CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        };
        run_cpu_with_observations(image, Some(end), config, Full)
            .unwrap()
            .result
    });
    assert_eq!(actual, expected);
}

#[test]
fn fixed_grid_is_identical_across_workers_partitions_and_devices() {
    let ramp = tempfile::NamedTempFile::new().unwrap();
    // Lower the ASW thresholds so the third request lands on a paused NIC.
    let text = std::fs::read_to_string(MINI)
        .unwrap()
        .replace("2928768", "18000")
        .replace("2925696", "10000")
        .replace(
            "[switch]",
            "[switch]\necn_capacity_bytes = 33554432\necn = { kmin_bytes = 1, kmax_bytes = 36000, pmax = 0.5 }",
        );
    std::fs::write(ramp.path(), text).unwrap();
    for (path, training) in [(Path::new(MINI), false), (ramp.path(), true)] {
        let expected = run_grid(path, training, |image, end| {
            #[cfg(feature = "cuda-planner-test")]
            days_executor::size_cuda_plan_for_testing(image, Some(end), Default::default(), Full)
                .expect("CUDA must plan each stopped image");
            run_scalar_with_observations(image, Some(end), Full).unwrap()
        });
        assert_eq!(expected.segments[0].pending_events.is_empty(), !training);
        let ramp_mark = expected
            .segments
            .iter()
            .flat_map(|s| &s.diagnostics.as_ref().unwrap().aqm_transitions)
            .any(|r| {
                r.action == AqmTransitionAction::Mark
                    && r.queued_bytes_before + r.packet_size_bytes < r.policy.kmax_bytes
            });
        assert_eq!(ramp_mark, path == ramp.path());
        if path == ramp.path() {
            let cut = &expected.segments[1];
            assert!(cut.host_states[2].pfc.as_ref().unwrap().is_paused(3));
            assert!(
                cut.resident_packets
                    .iter()
                    .any(|p| matches!(p.kind, PacketKind::Pfc(_)))
            );
        }
        let cpu = |workers| CpuConfig {
            workers,
            spin_before_park: 0,
            ..CpuConfig::default()
        };
        for workers in [1, 2, 16] {
            let actual = run_grid(path, training, |image, end| {
                run_cpu_with_observations(image, Some(end), cpu(workers), Full)
                    .unwrap()
                    .result
            });
            assert_eq!(actual, expected, "CPU-{workers}");
        }
        for k in [1, 2, 3] {
            let config = PartitionedConfig::cpu(k, PartitionPolicy::Lpt, cpu(1));
            let actual = run_grid(path, training, |image, end| {
                run_partitioned(image, Some(end), &config, Full)
                    .unwrap()
                    .result
                    .into_run_result(image)
                    .unwrap()
            });
            assert_eq!(actual, expected, "k = {k}");
        }

        // Device runs include the full packet observations but omit host-only diagnostics.
        #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
        let expected = {
            let mut expected = expected;
            for segment in &mut expected.segments {
                segment.diagnostics = None;
            }
            expected
        };
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        assert_eq!(
            run_grid(path, training, |image, end| metal_segment(
                image,
                end,
                path == ramp.path()
            )),
            expected,
            "Metal"
        );
        #[cfg(feature = "cuda")]
        assert_eq!(
            run_grid(path, training, |image, end| {
                days_executor::run_cuda_with_observations(
                    image,
                    Some(end),
                    Default::default(),
                    Full,
                )
                .unwrap()
                .result
            }),
            expected,
            "CUDA"
        );
    }
}

// Count pairs of dispatches tied before origin_seq, including events born within a segment.
fn ties(image: &SimulationImage, events: &str) -> usize {
    #[derive(serde::Deserialize)]
    struct Row {
        action: String,
        time_ns: u64,
        event_phase: u16,
        event_origin_node: usize,
    }
    let mut groups = BTreeMap::new();
    let mut pairs = 0;
    for row in csv::Reader::from_reader(events.as_bytes()).deserialize::<Row>() {
        let row = row.unwrap();
        let origin = row.event_origin_node;
        if row.action == "dispatch" && image.nodes[origin].kind == NodeKind::Host {
            let count = groups
                .entry((row.time_ns, row.event_phase, origin))
                .or_insert(0);
            pairs += *count;
            *count += 1;
        }
    }
    pairs
}

// Fragment and stage position, independent of payload IDs and event sequences.
fn completions(trace: &Trace, segments: &[RunResult]) -> Vec<Vec<u64>> {
    // A RoCE generator finishes on its final ACK, after its last pacing tick.
    let mut finish = BTreeMap::new();
    for segment in segments {
        for record in &segment.diagnostics.as_ref().unwrap().mechanism_transitions {
            if let MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(r)) = record {
                if r.before.status != GeneratorStatus::Finished
                    && r.after.status == GeneratorStatus::Finished
                {
                    finish.insert(r.flow.0 as usize, r.key.time_ns);
                }
            }
        }
    }
    for host in &segments.last().unwrap().host_states {
        for g in &host.generators {
            assert_eq!(g.next_emission.status, GeneratorStatus::Finished);
            if matches!(g.kind, FlowGeneratorKind::Constant(_)) {
                finish.insert(g.flow.0 as usize, g.next_emission.departure_time_ns);
            }
        }
    }
    trace
        .decisions
        .iter()
        .map(|(_, _, stages)| stages.clone().map(|stage| finish[&stage]).collect())
        .collect()
}

#[test]
fn taildrop_replay_reports_stage_and_packet_differences() {
    let path = Path::new(MINI);
    let mut grid_ties = 0;
    let trace = run_grid(path, true, |image, end| {
        let (run, witnesses) = run_scalar_with_witnesses(image, Some(end)).unwrap();
        grid_ties += ties(image, &witnesses.events);
        run
    });
    let mut replay = base(path, true);
    for (start, workload, stages) in &trace.decisions {
        assert_eq!(replay.graft(*start, workload).unwrap().flows, *stages);
        validate(replay.image(), Backend::Scalar).unwrap();
    }
    let image = replay.image();
    let (single, witnesses) = run_scalar_with_witnesses(image, None).unwrap();
    let replay_ties = ties(image, &witnesses.events);
    let grid = completions(&trace, &trace.segments);
    let all_at_once = completions(&trace, std::slice::from_ref(&single));
    let stages = grid.iter().flatten().count();
    let mismatches = grid
        .iter()
        .flatten()
        .zip(all_at_once.iter().flatten())
        .filter(|(a, b)| a != b)
        .count();
    eprintln!(
        "taildrop_replay grid_ties={grid_ties} replay_ties={replay_ties} stages={stages} stage_differences={mismatches} counters_equal={}",
        trace.summary == single.summary
    );
    if mismatches != 0 || trace.summary != single.summary {
        eprintln!(
            "grid {grid:?} {:?}\nreplay {all_at_once:?} {:?}",
            trace.summary, single.summary
        );
    }
}
