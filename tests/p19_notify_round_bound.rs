//! The device round budget must cover a chain of stage timers and arrivals.
#![cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]

use days::scenario::compile_config;
use days_executor::{
    CollectiveStage, ComputeStage, ConstantGenerator, Event, EventKey, EventKind, FlowDescriptor,
    FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorFeedbackState, GeneratorStatus,
    GeneratorTermination, HostState, LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind,
    ObservationMode, PacketDescriptor, PacketKind, PayloadId, RemoteChannel, RunResult,
    ScheduledEmission, SimulationImage, StageDependencies, StagePredecessors, StageRole,
    event_phase, run_scalar_rounds_with_observations, run_scalar_with_observations,
    size_default_device_plan,
};

const FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/p19/notify_round_bound.toml"
);
const LOSSY_ROUTED_TCP_FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/p19/notify_routed_tcp_lossy.toml"
);

const BASE_HEADER: &str = r#"
seed = 11
duration = 0.01

[topology]
category = "SpectrumX"

[topology.spectrum_x]
gpus = 2
gpus_per_server = 2
nics_per_asw = 1
psws = 1
gpu_type = "H100"
nic_rate_bps = 100000000000
uplink_rate_bps = 400000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 500
nvlink_delay_ns = 25

[switch]
capacity = 300
discipline = "FIFO"
drop = "TailDrop"
"#;

fn compile_inline(name: &str, toml: &str) -> SimulationImage {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join(name);
    std::fs::write(&path, toml).unwrap();
    compile_config(&path).unwrap()
}

fn checkpoint_image(original: &SimulationImage, checkpoint: &RunResult) -> SimulationImage {
    let mut image = original.clone();
    image.host_states.clone_from(&checkpoint.host_states);
    image.switch_states.clone_from(&checkpoint.switch_states);
    image
        .initial_packets
        .clone_from(&checkpoint.resident_packets);
    image.initial_events.clone_from(&checkpoint.pending_events);
    image
}

fn without_diagnostics(mut result: RunResult) -> RunResult {
    result.diagnostics = None;
    result
}

/// Two-round-trip local chain so intermediate checkpoints still have blocked stages and need more
/// than four rounds to drain.
fn multi_hop_local_chain_image() -> SimulationImage {
    let body = r#"
[[collective]]
name = "req1"
collective_type = "SendRecv"
flow_type = "TCP"
flow_count = 2
sources = [0, 1]
[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[collective.traffic.tcp]
cc_algorithm = "TCPReno"

[[compute]]
name = "work1"
hosts = [1]
duration_ns = 1000
after = "req1"

[[collective]]
name = "rep1"
collective_type = "SendRecv"
flow_type = "TCP"
flow_count = 2
sources = [1, 0]
after = "work1"
[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[collective.traffic.tcp]
cc_algorithm = "TCPReno"

[[compute]]
name = "work2"
hosts = [0]
duration_ns = 1000
after = "rep1"

[[collective]]
name = "req2"
collective_type = "SendRecv"
flow_type = "TCP"
flow_count = 2
sources = [0, 1]
after = "work2"
[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[collective.traffic.tcp]
cc_algorithm = "TCPReno"

[[compute]]
name = "work3"
hosts = [1]
duration_ns = 1000
after = "req2"

[[collective]]
name = "rep2"
collective_type = "SendRecv"
flow_type = "TCP"
flow_count = 2
sources = [1, 0]
after = "work3"
[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#;
    compile_inline("multi_hop.toml", &format!("{BASE_HEADER}{body}"))
}

/// One local request, six 1-ns receiver compute stages within the 25-ns NVLink lookahead window,
/// and one local reply: with LP transition budget 1, host 1 needs continuations in one round.
fn same_round_continuation_image() -> SimulationImage {
    let mut toml = String::from(BASE_HEADER);
    toml.push_str(
        r#"
[[collective]]
name = "request"
collective_type = "SendRecv"
flow_type = "TCP"
flow_count = 2
sources = [0, 1]
[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#,
    );
    let mut prev = String::from("request");
    for step in 1..=6 {
        let name = format!("c{step}");
        toml.push_str(&format!(
            r#"
[[compute]]
name = "{name}"
hosts = [1]
duration_ns = 1
after = "{prev}"
"#
        ));
        prev = name;
    }
    toml.push_str(&format!(
        r#"
[[collective]]
name = "reply"
collective_type = "SendRecv"
flow_type = "TCP"
flow_count = 2
sources = [1, 0]
after = "{prev}"
[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[collective.traffic.tcp]
cc_algorithm = "TCPReno"
"#
    ));
    compile_inline("continuations.toml", &toml)
}

/// Valid single-host compute chain with zero channels (`channels.is_empty()`): round bound is 2,
/// so LP transition budget 1 relies on `dispatch_capacity` covering all continuations via `E + D`.
fn no_channel_compute_chain_image(blocked_count: usize) -> SimulationImage {
    let mut generators = Vec::with_capacity(blocked_count + 1);
    let mut stages = Vec::with_capacity(blocked_count + 1);
    let mut flows = Vec::with_capacity(blocked_count + 1);
    for index in 0..=blocked_count {
        let id = index as u64;
        let is_root = index == 0;
        generators.push(FlowGeneratorState {
            flow: FlowId(id),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: if is_root {
                    GeneratorStatus::Scheduled
                } else {
                    GeneratorStatus::Blocked
                },
                departure_time_ns: u64::from(is_root),
                payload: PayloadId(u64::from(is_root)),
            },
            rng_state: 0,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Constant(ConstantGenerator {
                first_departure_ns: 0,
                interval_ns: 1,
                packet_size_bytes: 0,
                termination: GeneratorTermination::Bytes(0),
            }),
        });
        stages.push(Some(CollectiveStage {
            role: StageRole::Compute(ComputeStage {
                compute_id: id,
                group_size: 1,
                rank: 0,
                duration_ns: 1,
            }),
            dependencies: StageDependencies {
                local: if is_root {
                    StagePredecessors::None
                } else {
                    StagePredecessors::One(FlowId(id - 1))
                },
                inbound: StagePredecessors::None,
                inbound_predecessor_bytes: 0,
                inbound_bytes_received: 0,
                local_completed: 0,
            },
            activated: is_root,
        }));
        flows.push(FlowDescriptor {
            id: FlowId(id),
            source: NodeId(0),
            target: NodeId(0),
            priority: 0,
            feedback_priority: 0,
            route: Vec::new(),
            reverse_route: Vec::new(),
        });
    }
    SimulationImage {
        stop_time_ns: 10_000,
        nodes: vec![NodeDescriptor {
            id: NodeId(0),
            kind: NodeKind::Host,
            state_slot: 0,
        }],
        host_states: vec![HostState {
            egress_link: LinkId(0),
            queue: Default::default(),
            in_service: None,
            tx_ready_pending: false,
            generators,
            stages,
            tcp_receivers: Vec::new(),
            dcqcn_receivers: Vec::new(),
            roce_receivers: None,
            pfc: None,
            next_origin_seq: 1,
            next_payload_seq: 2,
            sourced_packets: 0,
            departed_packets: 0,
            received_packets: 0,
        }],
        switch_states: Vec::new(),
        flows,
        initial_packets: vec![PacketDescriptor {
            id: PayloadId(1),
            flow: FlowId(0),
            size_bytes: 0,
            kind: PacketKind::Data,
            ecn_marked: false,
        }],
        links: vec![LinkDescriptor {
            id: LinkId(0),
            source: NodeId(0),
            target: NodeId(0),
            rate_bps: 100_000_000_000,
            propagation_ns: 10,
        }],
        channels: Vec::new(),
        initial_events: vec![Event {
            key: EventKey {
                time_ns: 1,
                phase: event_phase(EventKind::PacingTimer),
                origin_node: NodeId(0),
                origin_seq: 0,
            },
            target: NodeId(0),
            kind: EventKind::PacingTimer,
            payload: PayloadId(1),
        }],
        seed: 11,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Vec::new(),
    }
}

/// Steps Scalar one event time at a time across `image`, producing every intermediate checkpoint.
fn all_checkpoints(image: &SimulationImage) -> Vec<(u64, SimulationImage)> {
    let mut checkpoints = Vec::new();
    let mut current = image.clone();
    while let Some(next_ns) = current
        .initial_events
        .iter()
        .map(|event| event.key.time_ns)
        .min()
    {
        let horizon = next_ns + 1;
        let prefix =
            run_scalar_with_observations(&current, Some(horizon), ObservationMode::Summary)
                .unwrap();
        if prefix.pending_events.is_empty() {
            break;
        }
        let next = checkpoint_image(&current, &prefix);
        checkpoints.push((horizon, next.clone()));
        current = next;
    }
    checkpoints
}

fn check(run_device: impl FnOnce(&SimulationImage) -> RunResult) {
    let image = compile_config(FIXTURE).unwrap();
    assert_eq!(image.initial_events.len(), 1);
    assert_eq!(image.flows.len(), 3);

    let expected = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert!(expected.pending_events.is_empty());
    assert_eq!(run_device(&image), expected);
}

fn assert_matches_scalar(
    actual: &RunResult,
    expected: RunResult,
    mode: ObservationMode,
    label: &str,
) {
    let expected = match mode {
        ObservationMode::Summary => expected,
        ObservationMode::Full => without_diagnostics(expected),
    };
    assert_eq!(actual, &expected, "{label} {mode:?}");
}

fn check_full_and_summary(
    mut run_device: impl FnMut(&SimulationImage, ObservationMode) -> (RunResult, usize),
) {
    let image = compile_config(FIXTURE).unwrap();
    for mode in [ObservationMode::Summary, ObservationMode::Full] {
        let expected = run_scalar_with_observations(&image, None, mode).unwrap();
        assert!(expected.pending_events.is_empty());
        let (actual, retries) = run_device(&image, mode);
        assert_eq!(retries, 0, "{mode:?}");
        assert_matches_scalar(&actual, expected, mode, "fixture");
    }
}

fn check_checkpoints(
    mut run_device: impl FnMut(&SimulationImage, ObservationMode) -> (RunResult, usize),
) {
    let image = multi_hop_local_chain_image();
    let checkpoints = all_checkpoints(&image);
    assert!(
        checkpoints.len() >= 8,
        "expected checkpoints across every notify and compute transition"
    );

    let mut saw_scheduled_notify = false;
    let mut saw_scheduled_compute = false;
    let mut saw_in_flight_with_blocked = false;
    let mut saw_in_flight_only = false;

    for (horizon, checkpoint) in &checkpoints {
        let mut blocked_notifies = 0_usize;
        let mut scheduled_notifies = 0_usize;
        let mut blocked_computes = 0_usize;
        let mut scheduled_computes = 0_usize;
        for state in &checkpoint.host_states {
            for (position, generator) in state.generators.iter().enumerate() {
                let Some(stage) = state.stage(position) else {
                    continue;
                };
                match (stage.role, generator.kind, generator.next_emission.status) {
                    (
                        StageRole::Collective(_),
                        FlowGeneratorKind::Constant(_),
                        GeneratorStatus::Blocked,
                    ) => blocked_notifies += 1,
                    (
                        StageRole::Collective(_),
                        FlowGeneratorKind::Constant(_),
                        GeneratorStatus::Scheduled,
                    ) => scheduled_notifies += 1,
                    (StageRole::Compute(_), _, GeneratorStatus::Blocked) => blocked_computes += 1,
                    (StageRole::Compute(_), _, GeneratorStatus::Scheduled) => {
                        scheduled_computes += 1
                    }
                    _ => {}
                }
            }
        }
        let in_flight_notify = checkpoint.initial_events.iter().any(|event| {
            event.kind == EventKind::RemoteArrival
                && checkpoint.initial_packets.iter().any(|packet| {
                    packet.id == event.payload && packet.kind == PacketKind::StageNotify
                })
        });
        if scheduled_notifies > 0 && blocked_computes > 0 {
            saw_scheduled_notify = true;
        }
        if scheduled_computes > 0 && blocked_notifies > 0 {
            saw_scheduled_compute = true;
        }
        if in_flight_notify && (blocked_notifies > 0 || blocked_computes > 0) {
            saw_in_flight_with_blocked = true;
        }
        if in_flight_notify
            && blocked_notifies == 0
            && scheduled_notifies == 0
            && blocked_computes == 0
            && scheduled_computes == 0
        {
            saw_in_flight_only = true;
        }

        for mode in [ObservationMode::Summary, ObservationMode::Full] {
            let expected = run_scalar_with_observations(checkpoint, None, mode).unwrap();
            assert!(expected.pending_events.is_empty(), "horizon {horizon}");
            let (actual, retries) = run_device(checkpoint, mode);
            assert_eq!(retries, 0, "horizon {horizon}, {mode:?}");
            assert_matches_scalar(&actual, expected, mode, &format!("horizon {horizon}"));
        }
    }

    assert!(saw_scheduled_notify, "must cover a scheduled notify timer");
    assert!(
        saw_scheduled_compute,
        "must cover a scheduled compute timer"
    );
    assert!(
        saw_in_flight_with_blocked,
        "must cover an in-flight notify delivery with blocked downstream stages"
    );
    assert!(
        saw_in_flight_only,
        "must cover a terminal in-flight notify delivery"
    );
}

fn check_continuations(
    mut run_device: impl FnMut(&SimulationImage, ObservationMode) -> (RunResult, usize, u64),
) {
    let with_channels = same_round_continuation_image();
    assert!(!with_channels.channels.is_empty());
    for mode in [ObservationMode::Summary, ObservationMode::Full] {
        let expected = run_scalar_with_observations(&with_channels, None, mode).unwrap();
        assert!(expected.pending_events.is_empty());
        let (actual, retries, continuations) = run_device(&with_channels, mode);
        assert_eq!(retries, 0, "with_channels {mode:?}");
        assert!(
            continuations >= 6,
            "expected continuations under LP budget 1, got {continuations}"
        );
        assert_matches_scalar(&actual, expected, mode, "with_channels");
    }

    let no_channel = no_channel_compute_chain_image(5);
    assert!(no_channel.channels.is_empty());
    for mode in [ObservationMode::Summary, ObservationMode::Full] {
        let expected = run_scalar_with_observations(&no_channel, None, mode).unwrap();
        assert!(expected.pending_events.is_empty());
        let (actual, retries, continuations) = run_device(&no_channel, mode);
        assert_eq!(retries, 0, "no_channel {mode:?}");
        assert!(
            continuations >= 5,
            "expected no-channel continuations under LP budget 1, got {continuations}"
        );
        assert_matches_scalar(&actual, expected, mode, "no_channel");
    }
}

fn check_lossy_routed_tcp_stage(run_device: impl FnOnce(&SimulationImage) -> RunResult) {
    let image = compile_config(LOSSY_ROUTED_TCP_FIXTURE).unwrap();
    let expected = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    assert_eq!(expected.summary.dropped_packets, 172);
    assert_eq!(expected.pending_events.len(), 1);
    assert_eq!(
        expected.pending_events[0].kind,
        EventKind::RetransmissionTimeout
    );
    assert_eq!(run_device(&image), expected);
}

/// Periodic constant generator with `stop_time_ns = u64::MAX`, first departure 0, interval 1 ns,
/// and a finite 64-byte (32-packet) termination cap (`generator_image(Bytes(64))` from
/// `executor/tests/metal_production.rs`).
fn periodic_generator_u64_max_stop_image() -> SimulationImage {
    let source = NodeId(0);
    let sink = NodeId(1);
    let forward_id = LinkId(0);
    let reverse_id = LinkId(1);
    let flow_id = FlowId(0);
    let first_payload = PayloadId(0);
    let first_packet = PacketDescriptor {
        id: first_payload,
        flow: flow_id,
        size_bytes: 2,
        ecn_marked: false,
        kind: PacketKind::Data,
    };
    let forward = LinkDescriptor {
        id: forward_id,
        source,
        target: sink,
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    SimulationImage {
        stop_time_ns: u64::MAX,
        nodes: vec![
            NodeDescriptor {
                id: source,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: sink,
                kind: NodeKind::Host,
                state_slot: 1,
            },
        ],
        host_states: vec![
            HostState {
                egress_link: forward_id,
                queue: Default::default(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![FlowGeneratorState {
                    flow: flow_id,
                    packets_emitted: 0,
                    bytes_emitted: 0,
                    next_emission: ScheduledEmission {
                        status: GeneratorStatus::Scheduled,
                        departure_time_ns: 0,
                        payload: first_payload,
                    },
                    rng_state: 7,
                    feedback: GeneratorFeedbackState {
                        arrivals: 0,
                        outstanding_bytes: 0,
                        unacknowledged_bytes: 0,
                    },
                    kind: FlowGeneratorKind::Constant(ConstantGenerator {
                        first_departure_ns: 0,
                        interval_ns: 1,
                        packet_size_bytes: 2,
                        termination: GeneratorTermination::Bytes(64),
                    }),
                }],
                stages: Vec::new(),
                tcp_receivers: Vec::new(),
                dcqcn_receivers: Vec::new(),
                roce_receivers: None,
                pfc: None,
                next_origin_seq: 1,
                next_payload_seq: 1,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: reverse_id,
                queue: Default::default(),
                in_service: None,
                tx_ready_pending: false,
                generators: Vec::new(),
                stages: Vec::new(),
                tcp_receivers: Vec::new(),
                dcqcn_receivers: Vec::new(),
                roce_receivers: None,
                pfc: None,
                next_origin_seq: 0,
                next_payload_seq: 0,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
        ],
        switch_states: Vec::new(),
        flows: vec![FlowDescriptor {
            id: flow_id,
            source,
            target: sink,
            priority: 0,
            feedback_priority: 0,
            route: vec![forward_id],
            reverse_route: vec![reverse_id],
        }],
        initial_packets: vec![first_packet],
        links: vec![
            forward,
            LinkDescriptor {
                id: reverse_id,
                source: sink,
                target: source,
                rate_bps: 8_000_000_000,
                propagation_ns: 0,
            },
        ],
        channels: vec![
            RemoteChannel::for_packet_link(forward, first_packet.size_bytes)
                .expect("generator link delay must fit"),
        ],
        initial_events: vec![Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: source,
                origin_seq: 0,
            },
            target: source,
            kind: EventKind::PacketArrival,
            payload: first_payload,
        }],
        seed: 1,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Vec::new(),
    }
}

fn check_periodic_generator_u64_max_stop(
    mut run_device: impl FnMut(&SimulationImage, ObservationMode) -> (RunResult, u64, u64, usize),
) {
    let image = periodic_generator_u64_max_stop_image();
    for mode in [ObservationMode::Summary, ObservationMode::Full] {
        let expected = run_scalar_rounds_with_observations(&image, None, mode).unwrap();
        let expected_rounds = expected.rounds.len() as u64;
        let expected_transitions: u64 = expected
            .rounds
            .iter()
            .map(|round| round.events_processed)
            .sum();
        assert_eq!(expected_rounds, 33);
        assert_eq!(expected_transitions, 128);
        assert!(expected.result.pending_events.is_empty());
        assert_eq!(expected.result.summary.sourced_packets, 32);
        assert_eq!(expected.result.summary.received_packets, 32);

        let (actual, rounds, transitions, retries) = run_device(&image, mode);
        assert_eq!(retries, 0, "{mode:?}");
        assert_eq!(rounds, expected_rounds, "{mode:?}");
        assert_eq!(transitions, expected_transitions, "{mode:?}");
        assert_matches_scalar(&actual, expected.result, mode, "u64_max_stop");
    }

    let mut finite_stop_image = image.clone();
    finite_stop_image.stop_time_ns = 1_000;
    let plan = size_default_device_plan(&image)
        .expect("shared device sizing must not overflow at stop_time_ns = u64::MAX");
    let expected_plan = size_default_device_plan(&finite_stop_image).unwrap();
    assert_eq!(
        plan, expected_plan,
        "stop_time_ns = u64::MAX must match finite stop sizing for a 64-byte periodic generator"
    );
}

/// Periodic generator that completes round 1 cleanly (queue length 3) and overflows queue
/// capacity 3 during round 2, exercising error precedence against `max_rounds = Some(2)`.
fn round_two_queue_fault_image() -> SimulationImage {
    let mut image = periodic_generator_u64_max_stop_image();
    image.stop_time_ns = 1_000;
    image.links[0].rate_bps = 4_000_000_000;
    image.channels[0] = RemoteChannel::for_packet_link(image.links[0], 2).unwrap();
    image
}

/// Checks that an explicit `max_rounds = Some(2)` on the lossy routed TCP fixture stops
/// submitting waves once round capacity is reached, preserves continuations across a wave
/// boundary inside an unfinished round, and preserves capacity-error precedence.
fn check_explicit_round_limit_stops_waves(
    mut run_explicit_limit: impl FnMut(
        &SimulationImage,
        Option<u64>,
        usize,
        usize,
    ) -> (usize, Option<(u64, u64)>),
    mut run_continuation_drain: impl FnMut(&SimulationImage, Option<usize>) -> (RunResult, u64, u64),
    mut check_round_two_capacity_fault: impl FnMut(&SimulationImage),
) {
    let lossy = compile_config(LOSSY_ROUTED_TCP_FIXTURE).unwrap();

    // Reviewer's three finite horizons at default wave size (64): must return RoundLimitExceeded
    // and, when backend test hooks report wave counts, stop in 1 wave (<= 64 attempts) rather
    // than submitting 5 / 50 / 496 idle waves across the TCP horizon.
    let mut observed = Vec::new();
    for horizon_ns in [100_000_u64, 1_000_000, 10_000_000] {
        let (capacity, counts) = run_explicit_limit(&lossy, Some(horizon_ns), 2, 4_096);
        assert_eq!(capacity, 2, "horizon={horizon_ns}");
        if let Some((waves, attempts)) = counts {
            observed.push((horizon_ns, waves, attempts));
        }
    }
    for (horizon_ns, waves, attempts) in &observed {
        assert_eq!(
            *waves, 1,
            "explicit max_rounds=2 at horizon {horizon_ns} ns submitted {waves} waves \
             ({attempts} attempts); observed={observed:?}"
        );
        assert!(
            *attempts <= 64,
            "explicit max_rounds=2 at horizon {horizon_ns} ns encoded {attempts} attempts \
             in 1 wave; observed={observed:?}"
        );
    }

    // Full 10,000 s fixture with max_rounds=2 must also stop in 1 wave (not 495,910,647 waves).
    let (capacity, counts) = run_explicit_limit(&lossy, None, 2, 4_096);
    assert_eq!(capacity, 2);
    if let Some((waves, attempts)) = counts {
        assert_eq!(waves, 1, "full-horizon max_rounds=2 must stop in 1 wave");
        assert!(attempts <= 64);
    }

    // Continuations inside an unfinished round must cross a 64-attempt wave boundary without
    // being cut short: 71 single-host stages at LP budget 1 need 71 attempts in round 1.
    let cont = no_channel_compute_chain_image(70);
    let expected = run_scalar_with_observations(&cont, None, ObservationMode::Summary).unwrap();
    let (actual, mid_round_syncs, relaunches) = run_continuation_drain(&cont, Some(2));
    assert_eq!(actual, expected);
    assert_eq!(
        mid_round_syncs, 1,
        "expected 1 mid-round wave sync across the 64-attempt boundary, got {mid_round_syncs}"
    );
    assert!(relaunches >= 70);
    // With max_rounds = Some(1), wave 1 ends mid-round (CONTROL_ROUNDS == 0,
    // CONTROL_CONTINUATION == 1) and must continue into wave 2 to finish round 1, then stop at
    // wave 2 with RoundLimitExceeded { capacity: 1 }.
    let (capacity, counts) = run_explicit_limit(&cont, None, 1, 1);
    assert_eq!(capacity, 1);
    if let Some((waves, attempts)) = counts {
        assert_eq!(
            waves, 2,
            "unfinished round 1 must cross wave 1 and stop at wave 2 (got {waves} waves, {attempts} attempts)"
        );
        assert!(attempts <= 128);
    }

    // Capacity fault during round 2 must take precedence over RoundLimitExceeded { capacity: 2 }.
    let fault_image = round_two_queue_fault_image();
    check_round_two_capacity_fault(&fault_image);
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_drains_a_local_request_and_reply() {
    check(|image| {
        days_executor::run_metal_with_observations(
            image,
            None,
            Default::default(),
            ObservationMode::Summary,
        )
        .unwrap()
        .result
    });
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_matches_scalar_in_full_and_summary_modes() {
    check_full_and_summary(|image, mode| {
        let run = days_executor::run_metal_with_observations(image, None, Default::default(), mode)
            .unwrap();
        (run.result, run.capacity_retry_trace.len())
    });
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_resumes_blocked_scheduled_and_in_flight_stage_checkpoints() {
    check_checkpoints(|image, mode| {
        let run = days_executor::run_metal_with_observations(image, None, Default::default(), mode)
            .unwrap();
        (run.result, run.capacity_retry_trace.len())
    });
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_honors_explicit_small_max_rounds() {
    let image = compile_config(FIXTURE).unwrap();
    let error = days_executor::run_metal_with_observations(
        &image,
        None,
        days_executor::MetalConfig {
            max_rounds: Some(2),
            ..Default::default()
        },
        ObservationMode::Summary,
    )
    .expect_err("explicit max_rounds=2 must fail");
    assert_eq!(
        error,
        days_executor::MetalError::RoundLimitExceeded { capacity: 2 }
    );
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_covers_continuations_under_small_lp_transition_budget() {
    check_continuations(|image, mode| {
        let run = days_executor::run_metal_with_observations(
            image,
            None,
            days_executor::MetalConfig {
                max_transitions_per_lp_per_round: 1,
                ..Default::default()
            },
            mode,
        )
        .unwrap();
        (
            run.result,
            run.capacity_retry_trace.len(),
            run.continuation_relaunches,
        )
    });
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_drains_a_lossy_routed_tcp_stage_at_stock_caps() {
    check_lossy_routed_tcp_stage(|image| {
        days_executor::run_metal_with_observations(
            image,
            None,
            days_executor::MetalConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                max_capacity_retries: 16,
                ..Default::default()
            },
            ObservationMode::Summary,
        )
        .unwrap()
        .result
    });
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_drains_periodic_generator_at_u64_max_stop() {
    check_periodic_generator_u64_max_stop(|image, mode| {
        let run = days_executor::run_metal_with_observations(image, None, Default::default(), mode)
            .unwrap();
        (
            run.result,
            run.rounds,
            run.transitions,
            run.capacity_retry_trace.len(),
        )
    });
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_stops_submitting_waves_at_explicit_round_limit() {
    check_explicit_round_limit_stops_waves(
        |image, horizon_ns, max_rounds, lp_budget| {
            let error = days_executor::run_metal_with_observations(
                image,
                horizon_ns,
                days_executor::MetalConfig {
                    max_rounds: Some(max_rounds),
                    max_transitions_per_lp_per_round: lp_budget,
                    capacity_caps: days::STOCK_CAPACITY_CAPS,
                    max_capacity_retries: 16,
                    ..Default::default()
                },
                ObservationMode::Summary,
            )
            .expect_err("explicit max_rounds must fail");
            let days_executor::MetalError::RoundLimitExceeded { capacity } = error else {
                panic!("expected RoundLimitExceeded, got {error:?}");
            };
            #[cfg(feature = "metal-test-hooks")]
            let counts = Some(
                days_executor::metal::take_last_wave_counts_for_testing().expect("wave counts"),
            );
            #[cfg(not(feature = "metal-test-hooks"))]
            let counts = None;
            (capacity, counts)
        },
        |image, max_rounds| {
            let run = days_executor::run_metal_with_observations(
                image,
                None,
                days_executor::MetalConfig {
                    max_rounds,
                    max_transitions_per_lp_per_round: 1,
                    ..Default::default()
                },
                ObservationMode::Summary,
            )
            .unwrap();
            (
                run.result,
                run.mid_round_wave_boundary_syncs,
                run.continuation_relaunches,
            )
        },
        |image| {
            let error = days_executor::run_metal_with_observations(
                image,
                None,
                days_executor::MetalConfig {
                    max_rounds: Some(2),
                    max_capacity_retries: 0,
                    capacity_caps: days_executor::DeviceCapacityCaps {
                        queue_packets_per_lp: Some(3),
                        ..Default::default()
                    },
                    ..Default::default()
                },
                ObservationMode::Summary,
            )
            .expect_err("queue cap 3 must fault during round 2");
            assert!(
                matches!(
                    error,
                    days_executor::MetalError::CapacityExceeded {
                        arena: days_executor::MetalArena::Queue,
                        ..
                    }
                ),
                "capacity fault must take precedence over RoundLimitExceeded, got {error:?}"
            );
        },
    );
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_drains_a_local_request_and_reply() {
    check(|image| {
        days_executor::run_cuda_with_observations(
            image,
            None,
            Default::default(),
            ObservationMode::Summary,
        )
        .unwrap()
        .result
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_matches_scalar_in_full_and_summary_modes() {
    check_full_and_summary(|image, mode| {
        let run = days_executor::run_cuda_with_observations(image, None, Default::default(), mode)
            .unwrap();
        (run.result, run.capacity_retry_trace.len())
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_resumes_blocked_scheduled_and_in_flight_stage_checkpoints() {
    check_checkpoints(|image, mode| {
        let run = days_executor::run_cuda_with_observations(image, None, Default::default(), mode)
            .unwrap();
        (run.result, run.capacity_retry_trace.len())
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_honors_explicit_small_max_rounds() {
    let image = compile_config(FIXTURE).unwrap();
    let error = days_executor::run_cuda_with_observations(
        &image,
        None,
        days_executor::CudaConfig {
            max_rounds: Some(2),
            ..Default::default()
        },
        ObservationMode::Summary,
    )
    .expect_err("explicit max_rounds=2 must fail");
    assert_eq!(
        error,
        days_executor::CudaError::RoundLimitExceeded { capacity: 2 }
    );
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_covers_continuations_under_small_lp_transition_budget() {
    check_continuations(|image, mode| {
        let run = days_executor::run_cuda_with_observations(
            image,
            None,
            days_executor::CudaConfig {
                max_transitions_per_lp_per_round: 1,
                ..Default::default()
            },
            mode,
        )
        .unwrap();
        (
            run.result,
            run.capacity_retry_trace.len(),
            run.continuation_relaunches,
        )
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_drains_a_lossy_routed_tcp_stage_at_stock_caps() {
    check_lossy_routed_tcp_stage(|image| {
        days_executor::run_cuda_with_observations(
            image,
            None,
            days_executor::CudaConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                max_capacity_retries: 16,
                ..Default::default()
            },
            ObservationMode::Summary,
        )
        .unwrap()
        .result
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_drains_periodic_generator_at_u64_max_stop() {
    check_periodic_generator_u64_max_stop(|image, mode| {
        let run = days_executor::run_cuda_with_observations(image, None, Default::default(), mode)
            .unwrap();
        (
            run.result,
            run.rounds,
            run.transitions,
            run.capacity_retry_trace.len(),
        )
    });
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_stops_submitting_waves_at_explicit_round_limit() {
    check_explicit_round_limit_stops_waves(
        |image, horizon_ns, max_rounds, lp_budget| {
            let error = days_executor::run_cuda_with_observations(
                image,
                horizon_ns,
                days_executor::CudaConfig {
                    max_rounds: Some(max_rounds),
                    max_transitions_per_lp_per_round: lp_budget,
                    capacity_caps: days::STOCK_CAPACITY_CAPS,
                    max_capacity_retries: 16,
                    ..Default::default()
                },
                ObservationMode::Summary,
            )
            .expect_err("explicit max_rounds must fail");
            let days_executor::CudaError::RoundLimitExceeded { capacity } = error else {
                panic!("expected RoundLimitExceeded, got {error:?}");
            };
            #[cfg(feature = "cuda-test-hooks")]
            let counts = Some(
                days_executor::cuda::take_last_wave_counts_for_testing().expect("wave counts"),
            );
            #[cfg(not(feature = "cuda-test-hooks"))]
            let counts = None;
            (capacity, counts)
        },
        |image, max_rounds| {
            let run = days_executor::run_cuda_with_observations(
                image,
                None,
                days_executor::CudaConfig {
                    max_rounds,
                    max_transitions_per_lp_per_round: 1,
                    ..Default::default()
                },
                ObservationMode::Summary,
            )
            .unwrap();
            (
                run.result,
                run.mid_round_wave_boundary_syncs,
                run.continuation_relaunches,
            )
        },
        |image| {
            let error = days_executor::run_cuda_with_observations(
                image,
                None,
                days_executor::CudaConfig {
                    max_rounds: Some(2),
                    max_capacity_retries: 0,
                    capacity_caps: days_executor::DeviceCapacityCaps {
                        queue_packets_per_lp: Some(3),
                        ..Default::default()
                    },
                    ..Default::default()
                },
                ObservationMode::Summary,
            )
            .expect_err("queue cap 3 must fault during round 2");
            assert!(
                matches!(
                    error,
                    days_executor::CudaError::CapacityExceeded {
                        arena: days_executor::CudaArena::Queue,
                        ..
                    }
                ),
                "capacity fault must take precedence over RoundLimitExceeded, got {error:?}"
            );
        },
    );
}
