#[path = "pfc_semantics/control_order.rs"]
mod control_order;
#[path = "pfc_semantics/feedback.rs"]
mod feedback;
#[path = "pfc_semantics/tcp_cuts.rs"]
mod tcp_cuts;
#[path = "support/wfq.rs"]
mod wfq;

use std::collections::{BTreeSet, VecDeque};

use days_executor::{
    Backend, CpuConfig, Event, EventKey, EventKind, FlowDescriptor, FlowGeneratorKind,
    FlowGeneratorState, FlowId, GeneratorFeedbackState, GeneratorStatus, HostState, LinkDescriptor,
    LinkId, NodeDescriptor, NodeId, NodeKind, ObservationMode, PacketDescriptor, PacketKind,
    PayloadId, PfcHeader, PfcIngressState, PfcQueueState, RateGenerator, RemoteChannel, RunResult,
    ScheduledEmission, SchedulerKind, SimulationImage, SwitchQueueState, SwitchState,
    TcpCongestionControl, TcpDataHeader, TcpGenerator, TcpReceiverState, event_phase,
    pfc_transitions_csv, run_cpu_with_observations, run_scalar_with_observations, validate,
};

const SOURCE: NodeId = NodeId(0);
const UPSTREAM: NodeId = NodeId(1);
const DOWNSTREAM: NodeId = NodeId(2);
const SINK: NodeId = NodeId(3);
const DOWNSTREAM_B: NodeId = NodeId(4);

const SOURCE_LINK: LinkId = LinkId(0);
const CONTROLLED_LINK: LinkId = LinkId(1);
const EGRESS_LINK: LinkId = LinkId(2);
const CONTROL_LINK: LinkId = LinkId(3);
const SINK_EGRESS: LinkId = LinkId(4);
const EGRESS_LINK_B: LinkId = LinkId(5);
const CONTROL_LINK_B: LinkId = LinkId(6);

const FLOW: FlowId = FlowId(0);
const PRIORITY: u8 = 3;
const DATA_0: PayloadId = PayloadId(0);
const DATA_1: PayloadId = PayloadId(4);

fn thresholds(xoff: u64, xon: u64) -> ([u64; 8], [u64; 8]) {
    let mut xoff_threshold_bytes = [0; 8];
    let mut xon_threshold_bytes = [0; 8];
    xoff_threshold_bytes[usize::from(PRIORITY)] = xoff;
    xon_threshold_bytes[usize::from(PRIORITY)] = xon;
    (xoff_threshold_bytes, xon_threshold_bytes)
}

fn frame_bounds(maximum: u64) -> [u64; 8] {
    let mut bounds = [0; 8];
    bounds[usize::from(PRIORITY)] = maximum;
    bounds
}

fn host_state(egress_link: LinkId) -> HostState {
    HostState {
        egress_link,
        queue: VecDeque::new(),
        in_service: None,
        tx_ready_pending: false,
        generators: vec![],
        stages: vec![],
        tcp_receivers: days_executor::TcpReceivers::new(),
        dcqcn_receivers: None,
        roce_receivers: None,
        roce_selective: None,
        swift_receivers: None,
        pfc: None,
        next_origin_seq: 0,
        next_payload_seq: 0,
        sourced_packets: 0,
        departed_packets: 0,
        received_packets: 0,
    }
}

fn pfc_queue(ingress: Option<PfcIngressState>) -> PfcQueueState {
    PfcQueueState {
        paused_by_controller: Default::default(),
        ingresses: ingress.into_iter().collect(),
    }
}

fn switch_state(
    physical_switch: u64,
    egress_link: LinkId,
    pfc: Option<PfcQueueState>,
) -> SwitchState {
    SwitchState {
        physical_switch,
        queues: vec![SwitchQueueState {
            egress_link: Some(egress_link),
            scheduler: SchedulerKind::Fifo,
            queue_capacity_packets: 0,
            drop_mark: Default::default(),
            pfc: pfc.map(Into::into),
            queue: VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
        }],
        next_origin_seq: 0,
        arrived_packets: 0,
        dropped_packets: 0,
        departed_packets: 0,
    }
}

fn data_packet(id: PayloadId, size_bytes: u64) -> PacketDescriptor {
    PacketDescriptor {
        id,
        flow: FLOW,
        size_bytes,
        ecn_marked: false,
        kind: PacketKind::Data,
    }
}

fn control_packet(id: PayloadId, pause: bool) -> PacketDescriptor {
    PacketDescriptor {
        id,
        flow: FLOW,
        size_bytes: 64,
        ecn_marked: false,
        kind: PacketKind::Pfc(PfcHeader {
            controlled_link: CONTROLLED_LINK,
            priority: PRIORITY,
            pause,
        }),
    }
}

fn path_image() -> SimulationImage {
    let source_link = LinkDescriptor {
        id: SOURCE_LINK,
        source: SOURCE,
        target: UPSTREAM,
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let controlled_link = LinkDescriptor {
        id: CONTROLLED_LINK,
        source: UPSTREAM,
        target: DOWNSTREAM,
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let egress_link = LinkDescriptor {
        id: EGRESS_LINK,
        source: DOWNSTREAM,
        target: SINK,
        rate_bps: 100_000_000_000,
        propagation_ns: 0,
    };
    let control_link = LinkDescriptor {
        id: CONTROL_LINK,
        source: DOWNSTREAM,
        target: UPSTREAM,
        rate_bps: 100_000_000_000,
        propagation_ns: 0,
    };
    let sink_egress = LinkDescriptor {
        id: SINK_EGRESS,
        source: SINK,
        target: DOWNSTREAM,
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let (xoff_threshold_bytes, xon_threshold_bytes) = thresholds(1_000, 500);

    SimulationImage {
        stop_time_ns: 100,
        nodes: vec![
            NodeDescriptor {
                id: SOURCE,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: UPSTREAM,
                kind: NodeKind::Switch,
                state_slot: 0,
            },
            NodeDescriptor {
                id: DOWNSTREAM,
                kind: NodeKind::Switch,
                state_slot: 1,
            },
            NodeDescriptor {
                id: SINK,
                kind: NodeKind::Host,
                state_slot: 1,
            },
        ],
        host_states: vec![
            HostState {
                next_payload_seq: 1,
                ..host_state(SOURCE_LINK)
            },
            host_state(SINK_EGRESS),
        ],
        switch_states: vec![
            switch_state(10, CONTROLLED_LINK, Some(pfc_queue(None))),
            switch_state(
                20,
                EGRESS_LINK,
                Some(pfc_queue(Some(PfcIngressState {
                    controlled_link: CONTROLLED_LINK,
                    control_channel_index: 3,
                    buffer_capacity_bytes: {
                        let mut capacity = [0; 8];
                        capacity[usize::from(PRIORITY)] = 20_000;
                        capacity
                    },
                    max_frame_bytes: frame_bounds(1_000),
                    xoff_threshold_bytes,
                    xon_threshold_bytes,
                    occupancy_bytes: [0; 8],
                    pause_asserted: [false; 8],
                }))),
            ),
        ],
        flows: vec![FlowDescriptor {
            id: FLOW,
            source: SOURCE,
            target: SINK,
            priority: PRIORITY,
            feedback_priority: PRIORITY,
            dctcp: false,
            route: vec![SOURCE_LINK, CONTROLLED_LINK, EGRESS_LINK],
            reverse_route: vec![],
        }],
        initial_packets: vec![data_packet(DATA_0, 1)],
        links: vec![
            source_link,
            controlled_link,
            egress_link,
            control_link,
            sink_egress,
        ],
        channels: vec![
            RemoteChannel::for_packet_link(source_link, 1).expect("source delay must fit"),
            RemoteChannel::for_packet_link(controlled_link, 1)
                .expect("controlled-link delay must fit"),
            RemoteChannel::for_packet_link(egress_link, 1).expect("egress delay must fit"),
            RemoteChannel {
                source: DOWNSTREAM,
                target: UPSTREAM,
                link: CONTROL_LINK,
                event_kind: EventKind::RemoteArrival,
                min_delay_ns: control_link.delay_ns(64).expect("PFC delay must fit"),
            },
        ],
        initial_events: vec![],
        seed: 25,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Box::default(),
        spray: None,
    }
}

fn monitor(image: &mut SimulationImage) -> &mut PfcIngressState {
    &mut image.switch_states[1].queues[0]
        .pfc_state_mut()
        .unwrap()
        .ingresses[0]
}

fn assert_admission(image: &SimulationImage, error: Option<&str>) {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 16 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        let result = validate(image, backend);
        if let Some(expected) = error {
            let message = result.expect_err("invalid PFC import").to_string();
            assert!(message.contains(expected), "{backend:?}: {message}");
        } else {
            result.unwrap_or_else(|e| panic!("{backend:?}: {e}"));
        }
    }
}

fn checkpoint(mut image: SimulationImage, cutoff: u64) -> SimulationImage {
    assert_admission(&image, None);
    let state = days_executor::run_scalar(&image, Some(cutoff)).unwrap();
    image.host_states = state.host_states;
    image.switch_states = state.switch_states;
    image.initial_events = state.pending_events;
    image.initial_packets = state.resident_packets;
    assert_admission(&image, None);
    image
}

fn add_control(image: &mut SimulationImage, time_ns: u64, origin_seq: u64, pause: bool) {
    add_control_from(image, DOWNSTREAM, time_ns, origin_seq, pause);
}

fn add_control_from(
    image: &mut SimulationImage,
    controller: NodeId,
    time_ns: u64,
    origin_seq: u64,
    pause: bool,
) {
    let payload = PayloadId::from_node_sequence(controller, image.nodes.len() as u64, origin_seq)
        .expect("small PFC fixture identity must fit");
    image.initial_packets.push(control_packet(payload, pause));
    image
        .initial_packets
        .sort_unstable_by_key(|packet| packet.id);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: controller,
            origin_seq,
        },
        target: UPSTREAM,
        kind: EventKind::RemoteArrival,
        payload,
    });
    let controller_state_slot = image.nodes[controller.0 as usize].state_slot as usize;
    image.switch_states[controller_state_slot].next_origin_seq = origin_seq + 1;
    image.initial_events.sort_unstable_by_key(|event| event.key);
}

fn branched_path_image() -> SimulationImage {
    let mut image = path_image();
    let egress_b = LinkDescriptor {
        id: EGRESS_LINK_B,
        source: DOWNSTREAM_B,
        target: SINK,
        rate_bps: 100_000_000_000,
        propagation_ns: 0,
    };
    let control_b = LinkDescriptor {
        id: CONTROL_LINK_B,
        source: DOWNSTREAM_B,
        target: UPSTREAM,
        rate_bps: 100_000_000_000,
        propagation_ns: 0,
    };
    image.nodes.push(NodeDescriptor {
        id: DOWNSTREAM_B,
        kind: NodeKind::Switch,
        state_slot: 2,
    });
    image.links.extend([egress_b, control_b]);
    image.channels.push(
        RemoteChannel::for_packet_link_to(image.links[CONTROLLED_LINK.0 as usize], DOWNSTREAM_B, 1)
            .expect("branched controlled-link delay must fit"),
    );
    image
        .channels
        .push(RemoteChannel::for_packet_link(egress_b, 1).expect("branch egress delay must fit"));
    let control_channel_index = image.channels.len() as u32;
    image.channels.push(RemoteChannel {
        source: DOWNSTREAM_B,
        target: UPSTREAM,
        link: CONTROL_LINK_B,
        event_kind: EventKind::RemoteArrival,
        min_delay_ns: control_b.delay_ns(64).expect("branch PFC delay must fit"),
    });
    let (xoff_threshold_bytes, xon_threshold_bytes) = thresholds(1_000, 500);
    image.switch_states.push(switch_state(
        20,
        EGRESS_LINK_B,
        Some(pfc_queue(Some(PfcIngressState {
            controlled_link: CONTROLLED_LINK,
            control_channel_index,
            buffer_capacity_bytes: {
                let mut capacity = [0; 8];
                capacity[usize::from(PRIORITY)] = 20_000;
                capacity
            },
            max_frame_bytes: frame_bounds(1_000),
            xoff_threshold_bytes,
            xon_threshold_bytes,
            occupancy_bytes: [0; 8],
            pause_asserted: [false; 8],
        }))),
    ));
    image.flows.push(FlowDescriptor {
        id: FlowId(1),
        source: SOURCE,
        target: SINK,
        priority: PRIORITY,
        feedback_priority: PRIORITY,
        dctcp: false,
        route: vec![SOURCE_LINK, CONTROLLED_LINK, EGRESS_LINK_B],
        reverse_route: vec![],
    });
    let branch_payload = PayloadId(5);
    image.host_states[0].next_payload_seq = 2;
    image.initial_packets.push(PacketDescriptor {
        id: branch_payload,
        flow: FlowId(1),
        size_bytes: 1,
        ecn_marked: false,
        kind: PacketKind::Data,
    });
    image
        .initial_packets
        .sort_unstable_by_key(|packet| packet.id);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 100,
            phase: event_phase(EventKind::PacketArrival),
            origin_node: SOURCE,
            origin_seq: 0,
        },
        target: SOURCE,
        kind: EventKind::PacketArrival,
        payload: branch_payload,
    });
    image.initial_events.sort_unstable_by_key(|event| event.key);
    image.host_states[0].next_origin_seq = 1;
    image
}

fn run_scalar_cpu(image: &SimulationImage) -> RunResult {
    run_scalar_cpu_inner(image, true)
}

// Receiver assignment/idempotency tests inject external control frames without modeling the
// downstream occupancy transition that emitted them. They exercise runtime delivery, not the
// checkpoint-admissibility contract enforced by `validate`.
fn run_scalar_cpu_with_external_controls(image: &SimulationImage) -> RunResult {
    run_scalar_cpu_inner(image, false)
}

fn run_scalar_cpu_inner(image: &SimulationImage, validate_input: bool) -> RunResult {
    if validate_input {
        validate(image, Backend::Scalar).expect("scalar PFC fixture must validate");
    }
    let scalar = run_scalar_with_observations(image, None, ObservationMode::Full)
        .expect("scalar PFC fixture must execute");
    for workers in [1, 2, 4] {
        if validate_input {
            validate(image, Backend::Cpu { workers }).expect("CPU PFC fixture must validate");
        }
        let cpu = run_cpu_with_observations(
            image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("CPU PFC fixture failed with {workers} workers: {error}"));
        assert_eq!(cpu.result, scalar, "PFC worker count {workers}");
    }
    if validate_input {
        assert_devices_match(image, &scalar);
    }
    scalar
}

/// Compare every validated PFC scenario on each built device backend with Scalar's
/// full-observation result byte for byte. Devices omit the diagnostic planes.
#[allow(unused_variables)]
fn assert_devices_match(image: &SimulationImage, scalar: &RunResult) {
    let mut expected = scalar.clone();
    expected.diagnostics = None;
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    for streams_enabled in [true, false] {
        let metal = days_executor::run_metal_with_observations(
            image,
            None,
            days_executor::MetalConfig {
                streams_enabled,
                ..days_executor::MetalConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("Metal PFC run (streams={streams_enabled}): {error}"));
        assert_eq!(metal.result, expected, "Metal streams={streams_enabled}");
    }
    #[cfg(feature = "cuda")]
    for streams_enabled in [true, false] {
        let cuda = days_executor::run_cuda_with_observations(
            image,
            None,
            days_executor::CudaConfig {
                streams_enabled,
                ..days_executor::CudaConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("CUDA PFC run (streams={streams_enabled}): {error}"));
        assert_eq!(cuda.result, expected, "CUDA streams={streams_enabled}");
    }
}

#[test]
fn devices_accept_pfc_state() {
    let image = path_image();
    for backend in [Backend::Metal, Backend::Cuda] {
        validate(&image, backend)
            .unwrap_or_else(|error| panic!("{backend} must accept PFC state: {error}"));
    }
}

fn upstream_pfc(result: &RunResult) -> &PfcQueueState {
    result.switch_states[0].queues[0]
        .pfc_state()
        .expect("upstream queue must retain PFC state")
}

#[test]
fn validator_rejects_orphaned_controller_pause_checkpoint() {
    let mut image = path_image();
    image.initial_packets[0] = data_packet(DATA_0, 100);
    let queue = &mut image.switch_states[0].queues[0];
    queue.queue.push_back(DATA_0);
    queue
        .pfc_state_mut()
        .expect("fixture has upstream PFC state")
        .paused_by_controller[usize::from(PRIORITY)]
    .insert(DOWNSTREAM);

    let error = validate(&image, Backend::Scalar)
        .expect_err("orphaned pause has no asserted monitor or in-flight control frame")
        .to_string();
    assert!(
        error.contains("PFC") && error.contains("NodeId(2)") && error.contains("priority 3"),
        "expected a controller-specific causal-state diagnostic, got: {error}"
    );
}

#[test]
fn validator_rejects_orphaned_downstream_assertion_checkpoint() {
    let mut image = path_image();
    image.initial_packets[0] = data_packet(DATA_0, 600);
    let queue = &mut image.switch_states[1].queues[0];
    queue.queue.push_back(DATA_0);
    queue.tx_ready_pending = true;
    let ingress = queue
        .pfc_state_mut()
        .expect("fixture has downstream PFC state")
        .ingresses
        .first_mut()
        .expect("fixture has a controller monitor");
    ingress.occupancy_bytes[usize::from(PRIORITY)] = 600;
    ingress.pause_asserted[usize::from(PRIORITY)] = true;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::TxReady),
            origin_node: DOWNSTREAM,
            origin_seq: 0,
        },
        target: DOWNSTREAM,
        kind: EventKind::TxReady,
        payload: DATA_0,
    });
    image.switch_states[1].next_origin_seq = 1;

    let error = validate(&image, Backend::Scalar)
        .expect_err("asserted monitor has neither a delivered nor in-flight pause")
        .to_string();
    assert!(
        error.contains("PFC") && error.contains("NodeId(2)") && error.contains("priority 3"),
        "expected a controller-specific causal-state diagnostic, got: {error}"
    );
}

#[test]
fn validator_accepts_rapid_pause_resume_in_flight() {
    let mut image = path_image();
    add_control(&mut image, 1, 0, true);
    add_control(&mut image, 2, 1, false);

    validate(&image, Backend::Scalar)
        .expect("ordered in-flight pause then resume reconciles two unasserted endpoints");
    validate(&image, Backend::Cpu { workers: 4 })
        .expect("ordered in-flight pause then resume is backend-neutral");
}

#[test]
fn causal_mismatch_lists_only_the_first_controllers_actions_in_event_key_order() {
    let mut image = branched_path_image();
    // Both controllers disagree with their unasserted monitors. The first controller's
    // descriptors store PAUSE before RESUME, but their arrival times put RESUME first.
    add_control_from(&mut image, DOWNSTREAM, 3, 0, true);
    add_control_from(&mut image, DOWNSTREAM_B, 2, 0, true);
    add_control_from(&mut image, DOWNSTREAM, 1, 1, false);
    assert_eq!(
        validate(&image, Backend::Scalar).unwrap_err().to_string(),
        "switch node NodeId(1) queue 0 PFC causal pause-state mismatch for controlled link LinkId(1) priority 3 and controller NodeId(2) queue 0: upstream paused=false, controller asserted=false, in-flight actions=[\"resume\", \"pause\"]"
    );
}

#[test]
fn multiple_controller_interleavings_preserve_each_assertion() {
    let mut image = branched_path_image();
    image.stop_time_ns = 5;
    add_control_from(&mut image, DOWNSTREAM, 1, 0, true);
    add_control_from(&mut image, DOWNSTREAM_B, 2, 0, true);
    add_control_from(&mut image, DOWNSTREAM, 3, 1, false);
    add_control_from(&mut image, DOWNSTREAM, 4, 2, true);
    add_control_from(&mut image, DOWNSTREAM_B, 5, 1, false);

    let result = run_scalar_cpu_with_external_controls(&image);
    let controllers = &upstream_pfc(&result).paused_by_controller[usize::from(PRIORITY)];
    assert_eq!(controllers, &BTreeSet::from([DOWNSTREAM]));
}

#[cfg(feature = "viz")]
#[test]
fn viz_pause_survives_the_first_controllers_resume() {
    use days_executor::viz::{self, Record, Sample, VizObserver};

    let mut image = branched_path_image();
    image.stop_time_ns = 4;
    add_control_from(&mut image, DOWNSTREAM, 1, 0, true);
    add_control_from(&mut image, DOWNSTREAM_B, 2, 0, true);
    add_control_from(&mut image, DOWNSTREAM, 3, 1, false);
    add_control_from(&mut image, DOWNSTREAM_B, 4, 1, false);
    validate(&image, Backend::Scalar).unwrap();
    validate(&image, Backend::Cpu { workers: 2 }).unwrap();

    let (tap, mut rx) = VizObserver::channel(vec![], 1);
    let mut tap = tap.with_host_headroom(1 << 20);
    let config = CpuConfig {
        workers: 2,
        ..Default::default()
    };
    let run = viz::run_cpu(&image, None, config, Some(&mut tap)).unwrap();
    assert_eq!(run.result, days_executor::run_scalar(&image, None).unwrap());
    tap.confirm(&run.result);
    assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
    // Both controllers pause priority 3. A's resume leaves B asserted.
    // These are preloaded receptions, so none of the rounds emits a command.
    for (f, paused) in [(1, 8), (2, 8), (3, 8), (4, 0)] {
        let Some(Record::Round(round)) = rx.try_recv() else {
            panic!("missing control reception at {f}")
        };
        let prefix = days_executor::run_scalar(&image, Some(f + 1)).unwrap();
        assert_eq!(
            upstream_pfc(&prefix).is_paused(usize::from(PRIORITY)),
            paused != 0
        );
        assert_eq!(
            (round.f, round.h, round.messages),
            (f, u128::from(f + 1), 0)
        );
        let mut rows = [Sample::default(); 5]; // Packet links 0, 1, 2, 4, 5.
        rows[1].paused = paused;
        assert_eq!(round.rows, rows);
    }
    assert!(matches!(rx.try_recv(), Some(Record::End { rounds: 4, .. })));
}

fn packet_already_past_controller(enabled: bool) -> SimulationImage {
    let mut image = path_image();
    if !enabled {
        image.flows[0].priority = 2;
        image.flows[0].feedback_priority = 2;
    }
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: DOWNSTREAM,
            origin_seq: 0,
        },
        target: SINK,
        kind: EventKind::RemoteArrival,
        payload: DATA_0,
    });
    image.switch_states[1].next_origin_seq = u64::MAX - 3;
    image
}

#[test]
fn pfc_reservation_ignores_packet_past_controller() {
    validate(&packet_already_past_controller(false), Backend::Scalar)
        .expect("disabled priority establishes the non-PFC boundary baseline");

    validate(&packet_already_past_controller(true), Backend::Scalar)
        .expect("a terminal arrival cannot return to a PFC controller already crossed");
}

#[test]
fn pfc_maximum_frame_ignores_packet_past_controller() {
    let mut image = packet_already_past_controller(true);
    image.initial_packets[0] = data_packet(DATA_0, 1_001);
    image.switch_states[1].queues[0]
        .pfc_state_mut()
        .and_then(|pfc| pfc.ingresses.first_mut())
        .expect("fixture has a controller monitor")
        .max_frame_bytes[usize::from(PRIORITY)] = 1_000;

    validate(&image, Backend::Scalar)
        .expect("a terminal arrival cannot inflate an already-crossed controller frame bound");
}

fn live_pfc_checkpoint_image(stop_time_ns: u64) -> SimulationImage {
    let mut image = path_image();
    image.stop_time_ns = stop_time_ns;
    image.initial_packets = vec![data_packet(DATA_0, 1_000), data_packet(DATA_1, 1_000)];
    image.host_states[0].next_payload_seq = 2;
    image.switch_states[1].queues[0].in_service = Some(DATA_0);
    image.initial_events = vec![
        Event {
            key: EventKey {
                time_ns: 1,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: UPSTREAM,
                origin_seq: 0,
            },
            target: DOWNSTREAM,
            kind: EventKind::RemoteArrival,
            payload: DATA_1,
        },
        Event {
            key: EventKey {
                time_ns: 8,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: DOWNSTREAM,
                origin_seq: 1,
            },
            target: SINK,
            kind: EventKind::RemoteArrival,
            payload: DATA_0,
        },
        Event {
            key: EventKey {
                time_ns: 8,
                phase: event_phase(EventKind::TxComplete),
                origin_node: DOWNSTREAM,
                origin_seq: 0,
            },
            target: DOWNSTREAM,
            kind: EventKind::TxComplete,
            payload: DATA_0,
        },
    ];
    image.initial_events.sort_unstable_by_key(|event| event.key);
    image.switch_states[0].next_origin_seq = 1;
    image.switch_states[1].next_origin_seq = 2;
    image
}

#[test]
fn wfq_checkpoint_survives_a_pfc_bypass() {
    let mut image = path_image();
    image.switch_states[0].queues[0].scheduler = SchedulerKind::weighted_fair_queue(vec![1]);
    // One WFQ class, two PFC priorities. Only the first packet is paused.
    image.flows.push(FlowDescriptor {
        id: FlowId(1),
        priority: 0,
        feedback_priority: 0,
        ..image.flows[0].clone()
    });
    image.initial_packets.push(PacketDescriptor {
        flow: FlowId(1),
        ..data_packet(DATA_1, 1)
    });
    image.host_states[0].next_origin_seq = 2;
    image.host_states[0].next_payload_seq = 2;
    for (origin_seq, payload) in [(0, DATA_0), (1, DATA_1)] {
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: 2 + origin_seq,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SOURCE,
                origin_seq,
            },
            target: UPSTREAM,
            kind: EventKind::RemoteArrival,
            payload,
        });
    }
    add_control(&mut image, 1, 0, true);
    add_control(&mut image, 6, 1, false);
    validate(&image, Backend::Scalar).unwrap();
    let result = run_scalar_with_observations(&image, Some(5), ObservationMode::Full).unwrap();
    assert_eq!(result.switch_states[0].queues[0].queue, [DATA_0]);
    assert_eq!(result.switch_states[0].departed_packets, 1);
    image.host_states = result.host_states;
    image.switch_states = result.switch_states;
    image.initial_packets = result.resident_packets;
    image.initial_events = result.pending_events;
    validate(&image, Backend::Scalar).expect("a Scalar prefix must be resumable after bypass");
}

#[test]
fn wfq_checkpoint_keeps_same_priority_service_order_after_bypass() {
    use days_executor::{ExactRational, RunImage, ValidatedImage};

    let mut image = path_image();
    image.switch_states[0].queues[0].scheduler = SchedulerKind::weighted_fair_queue(vec![1]);
    image.flows.push(FlowDescriptor {
        id: FlowId(1),
        priority: 0,
        feedback_priority: 0,
        ..image.flows[0].clone()
    });
    // Two priority-3 packets wait together while priority 0 bypasses both.
    let bypasser = PayloadId(8);
    image.initial_packets.push(data_packet(DATA_1, 1));
    image.initial_packets.push(PacketDescriptor {
        flow: FlowId(1),
        ..data_packet(bypasser, 1)
    });
    image.host_states[0].next_origin_seq = 3;
    image.host_states[0].next_payload_seq = 3;
    for (origin_seq, payload) in [(0, DATA_0), (1, DATA_1), (2, bypasser)] {
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: 2 + origin_seq,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SOURCE,
                origin_seq,
            },
            target: UPSTREAM,
            kind: EventKind::RemoteArrival,
            payload,
        });
    }
    add_control(&mut image, 1, 0, true);
    add_control(&mut image, 6, 1, false);
    let result = run_scalar_with_observations(&image, Some(7), ObservationMode::Full).unwrap();
    image.host_states = result.host_states;
    image.switch_states = result.switch_states;
    image.initial_packets = result.resident_packets;
    image.initial_events = result.pending_events;

    wfq::assert_host_only(&image);
    let backends = [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 2 },
    ];
    for backend in backends {
        validate(&image, backend).unwrap();
        let cached = RunImage::from(ValidatedImage::new(image.clone(), backend).unwrap());
        cached.validate_for(backend).unwrap();
    }

    let queue = &mut image.switch_states[0].queues[0];
    assert_eq!(queue.in_service, Some(DATA_0));
    assert_eq!(queue.queue, [DATA_1]);
    let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler else {
        unreachable!()
    };
    let tag = |n: u8| ExactRational::from_integer(n.into());
    assert_eq!(wfq.finish_times[0], tag(24));
    let tags = &mut wfq.packet_finish_times;
    assert_eq!(tags[&DATA_0], tag(8));
    assert_eq!(tags[&DATA_1], tag(16));
    // Swap only the surviving tags. The departed maximum cannot explain this order.
    let first = tags.insert(DATA_0, tags[&DATA_1].clone()).unwrap();
    tags.insert(DATA_1, first);
    for backend in backends {
        let error = validate(&image, backend).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("cannot bypass its own PFC priority"),
            "{backend:?}: {error}"
        );
        assert_eq!(
            ValidatedImage::new(image.clone(), backend).unwrap_err(),
            error
        );
    }
}

#[test]
fn live_pfc_checkpoints_revalidate_across_pause_and_resume_delivery() {
    for (stop_time_ns, expected_upstream, expected_asserted) in [
        (1, false, true),
        (7, true, true),
        (8, true, false),
        (14, false, false),
    ] {
        let image = live_pfc_checkpoint_image(stop_time_ns);
        validate(&image, Backend::Scalar).expect("live PFC input must validate");
        let result = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .expect("live PFC prefix must execute");
        assert_eq!(
            result.switch_states[0].queues[0]
                .pfc_state()
                .expect("upstream PFC state")
                .paused_by_controller[usize::from(PRIORITY)]
            .contains(&DOWNSTREAM),
            expected_upstream,
            "stop {stop_time_ns} upstream membership"
        );
        assert_eq!(
            result.switch_states[1].queues[0]
                .pfc_state()
                .and_then(|pfc| pfc.ingresses.first())
                .expect("controller monitor")
                .pause_asserted[usize::from(PRIORITY)],
            expected_asserted,
            "stop {stop_time_ns} controller assertion"
        );
        let mut checkpoint = image;
        checkpoint.host_states = result.host_states;
        checkpoint.switch_states = result.switch_states;
        checkpoint.initial_packets = result.resident_packets;
        checkpoint.initial_events = result.pending_events;

        validate(&checkpoint, Backend::Scalar)
            .unwrap_or_else(|error| panic!("stop {stop_time_ns} scalar checkpoint: {error}"));
        validate(&checkpoint, Backend::Cpu { workers: 4 })
            .unwrap_or_else(|error| panic!("stop {stop_time_ns} CPU checkpoint: {error}"));
    }
}

/// The device kernels read the monitor of a queued packet from its queue record. Here no arrival
/// wrote it: the packet lies in the queue when the run starts.
#[test]
fn a_packet_queued_at_the_start_leaves_its_monitor() {
    let mut cut = checkpoint(live_pfc_checkpoint_image(100), 5);
    assert_eq!(cut.switch_states[1].queues[0].queue, [DATA_1]);
    let occupancy = monitor(&mut cut).occupancy_bytes;
    assert_eq!(occupancy[usize::from(PRIORITY)], 1_000);

    let result = run_scalar_cpu(&cut);
    let pfc = result.switch_states[1].queues[0].pfc_state().unwrap();
    assert_eq!(pfc.ingresses[0].occupancy_bytes, [0; 8]);
}

#[test]
fn asserted_monitor_reserves_its_future_resume_frame() {
    let mut image = path_image();
    image.initial_packets[0] = data_packet(DATA_0, 600);
    image.switch_states[0].queues[0]
        .pfc_state_mut()
        .expect("fixture has upstream PFC state")
        .paused_by_controller[usize::from(PRIORITY)]
    .insert(DOWNSTREAM);
    let queue = &mut image.switch_states[1].queues[0];
    queue.queue.push_back(DATA_0);
    queue.tx_ready_pending = true;
    let ingress = queue
        .pfc_state_mut()
        .expect("fixture has downstream PFC state")
        .ingresses
        .first_mut()
        .expect("fixture has a controller monitor");
    ingress.occupancy_bytes[usize::from(PRIORITY)] = 600;
    ingress.pause_asserted[usize::from(PRIORITY)] = true;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::TxReady),
            origin_node: DOWNSTREAM,
            origin_seq: 0,
        },
        target: DOWNSTREAM,
        kind: EventKind::TxReady,
        payload: DATA_0,
    });
    image.switch_states[1].next_origin_seq = u64::MAX - 3;

    let error = validate(&image, Backend::Scalar)
        .expect_err("draining asserted occupancy can still emit one resume frame")
        .to_string();
    assert!(
        error.contains("PFC payload") && error.contains("NodeId(2)"),
        "expected an asserted-monitor resume reservation diagnostic, got: {error}"
    );
}

#[test]
fn pause_during_service_completes_in_service_and_blocks_the_next_priority() {
    let mut image = path_image();
    image.stop_time_ns = 10;
    image.initial_packets = vec![data_packet(DATA_0, 100), data_packet(DATA_1, 100)];
    image.host_states[0].next_payload_seq = 2;
    image.switch_states[0].queues[0].in_service = Some(DATA_0);
    image.switch_states[0].queues[0].queue.push_back(DATA_1);
    image.switch_states[0].next_origin_seq = 1;
    add_control(&mut image, 5, 0, true);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 10,
            phase: event_phase(EventKind::TxComplete),
            origin_node: UPSTREAM,
            origin_seq: 0,
        },
        target: UPSTREAM,
        kind: EventKind::TxComplete,
        payload: DATA_0,
    });
    image.initial_events.sort_unstable_by_key(|event| event.key);

    let result = run_scalar_cpu_with_external_controls(&image);
    let queue = &result.switch_states[0].queues[0];

    assert_eq!(queue.in_service, None, "the committed packet must complete");
    assert_eq!(queue.queue, VecDeque::from([DATA_1]));
    assert!(!queue.tx_ready_pending);
    assert!(upstream_pfc(&result).is_paused(usize::from(PRIORITY)));
    assert_eq!(result.departures.len(), 1);
    assert_eq!(result.departures[0].payload, DATA_0);
    assert!(
        result
            .pending_events
            .iter()
            .all(|event| event.kind != EventKind::TxReady),
        "a paused waiting packet must not own TxReady"
    );
}

#[test]
fn duplicate_pause_is_an_idempotent_state_assignment() {
    let mut one = path_image();
    one.stop_time_ns = 1;
    add_control(&mut one, 1, 0, true);

    let mut duplicate = path_image();
    duplicate.stop_time_ns = 2;
    add_control(&mut duplicate, 1, 0, true);
    add_control(&mut duplicate, 2, 1, true);

    let one_result = run_scalar_cpu_with_external_controls(&one);
    let duplicate_result = run_scalar_cpu_with_external_controls(&duplicate);

    assert_eq!(upstream_pfc(&one_result), upstream_pfc(&duplicate_result));
    assert!(
        duplicate_result.pending_events.is_empty(),
        "duplicate pause must not schedule service or a timer"
    );
}

#[test]
fn resume_before_pause_is_an_idempotent_no_op() {
    let mut pause_only = path_image();
    pause_only.stop_time_ns = 2;
    add_control(&mut pause_only, 2, 0, true);

    let mut early_resume = path_image();
    early_resume.stop_time_ns = 2;
    add_control(&mut early_resume, 1, 0, false);
    add_control(&mut early_resume, 2, 1, true);

    let pause_result = run_scalar_cpu_with_external_controls(&pause_only);
    let early_result = run_scalar_cpu_with_external_controls(&early_resume);

    assert_eq!(upstream_pfc(&pause_result), upstream_pfc(&early_result));
    assert!(upstream_pfc(&early_result).is_paused(usize::from(PRIORITY)));
    assert!(early_result.pending_events.is_empty());
}

#[test]
fn one_controller_resume_does_not_clear_another_controllers_pause() {
    let mut image = branched_path_image();
    image.stop_time_ns = 3;
    add_control_from(&mut image, DOWNSTREAM, 1, 0, true);
    add_control_from(&mut image, DOWNSTREAM_B, 2, 0, true);
    add_control_from(&mut image, DOWNSTREAM, 3, 1, false);

    let result = run_scalar_cpu_with_external_controls(&image);

    assert!(
        upstream_pfc(&result).is_paused(usize::from(PRIORITY)),
        "controller B remains asserted after controller A resumes"
    );
}

#[test]
fn resume_emits_one_same_time_ready_and_enables_service() {
    let mut image = path_image();
    image.stop_time_ns = 5;
    image.initial_packets[0] = data_packet(DATA_0, 100);
    let queue = &mut image.switch_states[0].queues[0];
    queue.queue.push_back(DATA_0);
    queue
        .pfc_state_mut()
        .expect("fixture has PFC")
        .paused_by_controller[usize::from(PRIORITY)]
    .insert(DOWNSTREAM);
    add_control(&mut image, 5, 0, false);

    let result = run_scalar_cpu(&image);
    let queue = &result.switch_states[0].queues[0];

    assert!(!upstream_pfc(&result).is_paused(usize::from(PRIORITY)));
    assert_eq!(queue.queue, VecDeque::new());
    assert_eq!(queue.in_service, Some(DATA_0));
    assert!(!queue.tx_ready_pending);
    assert_eq!(
        result.switch_states[0].next_origin_seq, 3,
        "resume emits one TxReady, whose service start emits completion and arrival"
    );
    assert_eq!(result.pending_events.len(), 2);
    assert!(result.pending_events.iter().all(|event| {
        event.payload == DATA_0
            && event.key.time_ns == 105
            && matches!(event.kind, EventKind::TxComplete | EventKind::RemoteArrival)
    }));
    assert!(
        result
            .pending_events
            .iter()
            .all(|event| event.kind != EventKind::TxReady),
        "the single same-time TxReady must be consumed"
    );
}

#[test]
fn xoff_boundary_emits_a_64_byte_pause_on_the_referenced_control_channel() {
    let mut image = path_image();
    image.stop_time_ns = 1;
    image.initial_packets[0] = data_packet(DATA_0, 1_000);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: UPSTREAM,
            origin_seq: 0,
        },
        target: DOWNSTREAM,
        kind: EventKind::RemoteArrival,
        payload: DATA_0,
    });
    image.switch_states[0].next_origin_seq = 1;
    let control_channel_index = image.switch_states[1].queues[0]
        .pfc_state()
        .and_then(|pfc| pfc.ingresses.first())
        .expect("fixture has an ingress monitor")
        .control_channel_index as usize;
    let control_channel = image.channels[control_channel_index];

    let result = run_scalar_cpu(&image);
    let pauses = result
        .pending_events
        .iter()
        .filter_map(|event| {
            let packet = result
                .resident_packets
                .iter()
                .find(|packet| packet.id == event.payload)?;
            let PacketKind::Pfc(header) = packet.kind else {
                return None;
            };
            header.pause.then_some((event, packet, header))
        })
        .collect::<Vec<_>>();

    assert_eq!(pauses.len(), 1, "XOFF equality must emit one pause edge");
    let (event, packet, header) = pauses[0];
    assert_eq!(packet.size_bytes, 64);
    assert_eq!(header.controlled_link, CONTROLLED_LINK);
    assert_eq!(header.priority, PRIORITY);
    assert_eq!(event.kind, EventKind::RemoteArrival);
    assert_eq!(event.key.phase, event_phase(EventKind::RemoteArrival));
    assert_eq!(event.key.origin_node, control_channel.source);
    assert_eq!(event.target, control_channel.target);
    assert_eq!(event.key.time_ns, 1 + control_channel.min_delay_ns);

    let mut checkpoint = image.clone();
    checkpoint.host_states = result.host_states.clone();
    checkpoint.switch_states = result.switch_states.clone();
    checkpoint.initial_packets = result.resident_packets.clone();
    checkpoint
        .initial_packets
        .sort_unstable_by_key(|packet| packet.id);
    checkpoint.initial_events = result.pending_events.clone();
    checkpoint
        .initial_events
        .sort_unstable_by_key(|event| event.key);
    validate(&checkpoint, Backend::Scalar).expect("PFC output checkpoint must validate");
    validate(&checkpoint, Backend::Cpu { workers: 4 })
        .expect("PFC output checkpoint must validate for CPU");
}

#[test]
fn pfc_certificate_is_generated_byte_for_byte_by_the_scalar_oracle() {
    let mut threshold_image = path_image();
    threshold_image.stop_time_ns = 1;
    add_xoff_arrival(&mut threshold_image, 1);
    let mut records = run_scalar_cpu(&threshold_image)
        .diagnostics
        .expect("full reference observation retains diagnostics")
        .mechanism_transitions;

    let mut controller_image = branched_path_image();
    controller_image.stop_time_ns = 3;
    add_control_from(&mut controller_image, DOWNSTREAM, 1, 0, true);
    add_control_from(&mut controller_image, DOWNSTREAM_B, 2, 0, true);
    add_control_from(&mut controller_image, DOWNSTREAM, 3, 1, false);
    records.extend(
        run_scalar_cpu_with_external_controls(&controller_image)
            .diagnostics
            .expect("full reference observation retains diagnostics")
            .mechanism_transitions,
    );

    assert_eq!(
        pfc_transitions_csv(&records).unwrap(),
        include_str!("../../lean/fixtures/days/protocols/pfc_executor_accept.csv")
    );
}

fn add_xoff_arrival(image: &mut SimulationImage, time_ns: u64) {
    image.initial_packets[0] = data_packet(DATA_0, 1_000);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: UPSTREAM,
            origin_seq: 0,
        },
        target: DOWNSTREAM,
        kind: EventKind::RemoteArrival,
        payload: DATA_0,
    });
    image.switch_states[0].next_origin_seq = 1;
    image.initial_events.sort_unstable_by_key(|event| event.key);
}

#[test]
fn validator_reserves_pfc_payload_identity_space() {
    let mut image = path_image();
    image.stop_time_ns = 1;
    add_xoff_arrival(&mut image, 1);
    image.switch_states[1].next_origin_seq = 4_611_686_018_427_387_904;

    let error = validate(&image, Backend::Scalar)
        .expect_err("an XOFF frame whose node-strided payload identity cannot fit must be rejected")
        .to_string();
    assert!(
        error.contains("PFC payload") && error.contains("NodeId(2)"),
        "expected a PFC payload-space diagnostic, got: {error}"
    );
}

#[test]
fn validator_reserves_pfc_reverse_lane_time() {
    let mut image = path_image();
    let xoff_time = u64::MAX - 3_000;
    image.stop_time_ns = xoff_time;
    image.links[CONTROL_LINK.0 as usize].rate_bps = 1_000_000;
    image.channels[3].min_delay_ns = image.links[CONTROL_LINK.0 as usize]
        .delay_ns(64)
        .expect("slow PFC control delay must fit");
    image.switch_states[1].queues[0]
        .pfc_state_mut()
        .and_then(|pfc| pfc.ingresses.first_mut())
        .expect("fixture has an ingress monitor")
        .buffer_capacity_bytes[usize::from(PRIORITY)] = 1_000_000;
    add_xoff_arrival(&mut image, xoff_time);

    let error = validate(&image, Backend::Scalar)
        .expect_err("a reachable XOFF arrival beyond the u64 horizon must be rejected")
        .to_string();
    assert!(
        error.contains("PFC") && error.contains("time"),
        "expected a PFC reverse-lane time diagnostic, got: {error}"
    );
}

#[test]
fn validator_requires_pfc_state_on_the_controlled_upstream_queue() {
    let mut image = path_image();
    image.switch_states[0].queues[0].pfc = None;

    let error = validate(&image, Backend::Scalar)
        .expect_err("a controlled upstream queue must own controller-scoped PFC state")
        .to_string();
    assert!(
        error.contains("controlled upstream queue") && error.contains("LinkId(1)"),
        "expected an upstream PFC-state diagnostic, got: {error}"
    );
}

#[test]
fn validator_reports_the_first_misallocated_pfc_payload_and_its_actual_origin() {
    let mut image = path_image();
    add_control(&mut image, 6, 0, false);
    add_control(&mut image, 5, 1, false);
    // Keep event order opposite to packet order. Both payloads encode the sink as their owner,
    // while the declared control lane originates at the downstream switch.
    for packet in &mut image.initial_packets[1..] {
        packet.id.0 += 1;
    }
    for event in &mut image.initial_events {
        event.payload.0 += 1;
    }
    let error = validate(&image, Backend::Scalar).expect_err("wrong control payload owners");
    assert_eq!(
        error.to_string(),
        "PFC packet PayloadId(3) is not allocated by its control-lane origin Some(NodeId(2))"
    );
}

#[test]
fn validator_rejects_control_for_a_disabled_priority() {
    let mut image = path_image();
    add_control(&mut image, 1, 0, true);
    let control = image
        .initial_packets
        .iter_mut()
        .find(|packet| matches!(packet.kind, PacketKind::Pfc(_)))
        .expect("fixture must contain the in-flight control frame");
    let PacketKind::Pfc(mut header) = control.kind else {
        unreachable!("packet selection requires PFC")
    };
    header.priority = 2;
    control.kind = PacketKind::Pfc(header);

    let error = validate(&image, Backend::Scalar)
        .expect_err("an in-flight control frame for a disabled priority must be rejected")
        .to_string();
    assert!(
        error.contains("disabled") && error.contains("priority 2"),
        "expected a disabled-priority control-lane diagnostic, got: {error}"
    );
}

#[test]
fn validator_rejects_duplicate_controller_identity_for_one_link() {
    let mut image = path_image();
    let duplicate_channel_index = image.channels.len() as u32;
    image.channels.push(image.channels[3]);
    let pfc = image.switch_states[1].queues[0]
        .pfc_state_mut()
        .expect("fixture must contain PFC state");
    let mut duplicate = pfc.ingresses[0].clone();
    duplicate.control_channel_index = duplicate_channel_index;
    pfc.ingresses.push(duplicate);

    let error = validate(&image, Backend::Scalar)
        .expect_err("one controller LP must not own two monitors for one controlled link")
        .to_string();
    assert!(
        error.contains("duplicate PFC controller")
            && error.contains("NodeId(2)")
            && error.contains("LinkId(1)"),
        "expected a duplicate-controller diagnostic, got: {error}"
    );
}

#[test]
fn validator_rejects_equal_xon_xoff_thresholds() {
    let mut image = path_image();
    let ingress = image.switch_states[1].queues[0]
        .pfc_state_mut()
        .and_then(|pfc| pfc.ingresses.first_mut())
        .expect("fixture must contain an ingress monitor");
    ingress.xon_threshold_bytes[usize::from(PRIORITY)] =
        ingress.xoff_threshold_bytes[usize::from(PRIORITY)];

    let error = validate(&image, Backend::Scalar)
        .expect_err("equal XON/XOFF cannot produce checkpoint-closed edge transitions")
        .to_string();
    assert!(
        error.contains("XON < XOFF") && error.contains("priority 3"),
        "expected a strict hysteresis diagnostic, got: {error}"
    );
}

#[test]
fn host_sourced_controlled_link_is_rejected_without_panicking() {
    let mut image = path_image();
    image.nodes[UPSTREAM.0 as usize].kind = NodeKind::Host;
    image.nodes[UPSTREAM.0 as usize].state_slot = 2;
    image.host_states.push(host_state(CONTROLLED_LINK));
    image.nodes[DOWNSTREAM.0 as usize].state_slot = 0;
    image.switch_states.remove(0);
    image.flows[0].source = UPSTREAM;
    image.flows[0].route = vec![CONTROLLED_LINK, EGRESS_LINK];

    let result = std::panic::catch_unwind(|| validate(&image, Backend::Scalar));
    assert!(
        result.is_ok(),
        "validation must capability-reject a host-owned controlled link instead of panicking"
    );
    let error = result
        .expect("panic was checked above")
        .expect_err("a host-owned controlled link needs the host's egress PFC state")
        .to_string();
    assert!(
        error.contains("controlled upstream host") && error.contains("host egress PFC state"),
        "expected a controlled-upstream host diagnostic, got: {error}"
    );
}

fn tcp_ack_image() -> SimulationImage {
    let mut image = path_image();
    let reverse_egress = NodeId(4);
    image.nodes.push(NodeDescriptor {
        id: reverse_egress,
        kind: NodeKind::Switch,
        state_slot: 2,
    });
    image
        .switch_states
        .push(switch_state(20, CONTROL_LINK, None));
    image.links[CONTROL_LINK.0 as usize].source = reverse_egress;
    let reverse_terminal = NodeId(5);
    image.nodes.push(NodeDescriptor {
        id: reverse_terminal,
        kind: NodeKind::Switch,
        state_slot: 3,
    });
    let upstream_to_source = LinkDescriptor {
        id: LinkId(5),
        source: reverse_terminal,
        target: SOURCE,
        rate_bps: 100_000_000_000,
        propagation_ns: 0,
    };
    image
        .switch_states
        .push(switch_state(10, upstream_to_source.id, None));
    image.links.push(upstream_to_source);
    image.channels.extend([
        RemoteChannel::for_packet_link_to(image.links[SINK_EGRESS.0 as usize], reverse_egress, 1)
            .expect("TCP data ingress delay must fit"),
        RemoteChannel::for_packet_link_to(
            image.links[CONTROL_LINK.0 as usize],
            reverse_terminal,
            1,
        )
        .expect("TCP data reverse-switch delay must fit"),
        RemoteChannel::for_packet_link(upstream_to_source, 1)
            .expect("TCP data terminal delay must fit"),
    ]);

    let tcp_flow = FlowId(1);
    image.flows.push(FlowDescriptor {
        id: tcp_flow,
        source: SINK,
        target: SOURCE,
        priority: PRIORITY,
        feedback_priority: PRIORITY,
        dctcp: false,
        route: vec![SINK_EGRESS, CONTROL_LINK, upstream_to_source.id],
        reverse_route: vec![SOURCE_LINK, CONTROLLED_LINK, EGRESS_LINK],
    });
    let tcp_payload = PayloadId::from_node_sequence(SINK, image.nodes.len() as u64, 0)
        .expect("small TCP fixture identity must fit");
    image.initial_packets.push(PacketDescriptor {
        id: tcp_payload,
        flow: tcp_flow,
        size_bytes: 100,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: 0,
            sent_time_ns: 0,
            retransmission: false,
        }),
    });
    image
        .initial_packets
        .sort_unstable_by_key(|packet| packet.id);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::PacketArrival),
            origin_node: SINK,
            origin_seq: 0,
        },
        target: SINK,
        kind: EventKind::PacketArrival,
        payload: tcp_payload,
    });
    image.initial_events.sort_unstable_by_key(|event| event.key);
    image.host_states[1].generators.push(FlowGeneratorState {
        flow: tcp_flow,
        packets_emitted: 0,
        bytes_emitted: 0,
        next_emission: ScheduledEmission {
            status: GeneratorStatus::Scheduled,
            departure_time_ns: 0,
            payload: tcp_payload,
        },
        rng_state: 25,
        feedback: GeneratorFeedbackState {
            arrivals: 0,
            outstanding_bytes: 0,
            unacknowledged_bytes: 0,
        },
        kind: FlowGeneratorKind::Tcp(TcpGenerator::new(
            100,
            100,
            128,
            TcpCongestionControl::reno(100),
        )),
    });
    image.host_states[1].next_origin_seq = 1;
    image.host_states[1].next_payload_seq = 1;
    image.host_states[0]
        .tcp_receivers
        .push(TcpReceiverState::new(tcp_flow, 128));
    image.host_states[0].next_payload_seq = 1;
    image.switch_states[1].queues[0]
        .pfc_state_mut()
        .and_then(|pfc| pfc.ingresses.first_mut())
        .expect("fixture must contain an ingress monitor")
        .max_frame_bytes[usize::from(PRIORITY)] = 100;

    image
}

#[test]
fn validator_uses_configured_tcp_ack_size_for_pfc_frame_bounds() {
    let image = tcp_ack_image();
    let error = validate(&image, Backend::Scalar)
        .expect_err("the declared PFC frame bound must cover the configured 128-byte TCP ACK")
        .to_string();
    assert!(
        error.contains("maximum frame bound 100") && error.contains("frame size 128"),
        "expected the configured TCP ACK size in the frame-bound diagnostic, got: {error}"
    );
}

#[test]
fn validator_reserves_only_control_frames_that_can_be_emitted() {
    let mut disabled = path_image();
    disabled.flows[0].priority = 2;
    disabled.flows[0].feedback_priority = 2;
    disabled.switch_states[1].next_origin_seq = u64::MAX - 3;
    validate(&disabled, Backend::Scalar)
        .expect("a disabled priority emits no PFC frames and must reserve zero frame identities");

    let mut branched = branched_path_image();
    branched.switch_states[1].next_origin_seq = (u64::MAX - DOWNSTREAM.0) / 5 - 4;
    branched.switch_states[2].next_origin_seq = (u64::MAX - DOWNSTREAM_B.0) / 5 - 4;
    validate(&branched, Backend::Scalar).expect(
        "each branch controller must reserve frames only for traffic selecting its monitored LP",
    );
}

#[test]
fn disabled_priority_waiting_bytes_remain_zero_in_a_checkpoint() {
    let mut image = path_image();
    image.stop_time_ns = 1;
    image.flows[0].priority = 2;
    image.flows[0].feedback_priority = 2;
    image.initial_packets = vec![data_packet(DATA_0, 100), data_packet(DATA_1, 100)];
    image.host_states[0].next_payload_seq = 2;
    image.switch_states[1].queues[0].in_service = Some(DATA_0);
    image.initial_events.extend([
        Event {
            key: EventKey {
                time_ns: 1,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: UPSTREAM,
                origin_seq: 0,
            },
            target: DOWNSTREAM,
            kind: EventKind::RemoteArrival,
            payload: DATA_1,
        },
        Event {
            key: EventKey {
                time_ns: 100,
                phase: event_phase(EventKind::TxComplete),
                origin_node: DOWNSTREAM,
                origin_seq: 0,
            },
            target: DOWNSTREAM,
            kind: EventKind::TxComplete,
            payload: DATA_0,
        },
        Event {
            key: EventKey {
                time_ns: 100,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: DOWNSTREAM,
                origin_seq: 1,
            },
            target: SINK,
            kind: EventKind::RemoteArrival,
            payload: DATA_0,
        },
    ]);
    image.initial_events.sort_unstable_by_key(|event| event.key);
    image.switch_states[0].next_origin_seq = 1;
    image.switch_states[1].next_origin_seq = 2;

    validate(&image, Backend::Scalar).expect("pre-checkpoint image must validate");
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("disabled-priority arrival must execute");
    let mut checkpoint = image;
    checkpoint.host_states = result.host_states;
    checkpoint.switch_states = result.switch_states;
    checkpoint.initial_packets = result.resident_packets;
    checkpoint.initial_events = result.pending_events;

    validate(&checkpoint, Backend::Scalar)
        .expect("runtime-produced disabled-priority occupancy must revalidate");
}

#[test]
fn disabled_pfc_priority_uses_the_ordinary_queue_capacity_path() {
    let mut image = path_image();
    image.stop_time_ns = 1;
    image.flows[0].priority = 2;
    image.flows[0].feedback_priority = 2;
    image.initial_packets[0] = data_packet(DATA_0, 1_000);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: UPSTREAM,
            origin_seq: 0,
        },
        target: DOWNSTREAM,
        kind: EventKind::RemoteArrival,
        payload: DATA_0,
    });
    image.switch_states[0].next_origin_seq = 1;

    let result = run_scalar_cpu(&image);
    assert_eq!(result.summary.dropped_packets, 0);
    assert_eq!(result.summary.admitted_packets, 1);
    assert!(
        result
            .resident_packets
            .iter()
            .any(|packet| packet.id == DATA_0),
        "a priority with XOFF=0 is not governed by the zero PFC capacity slot"
    );
    let mut checkpoint = image;
    checkpoint.host_states = result.host_states;
    checkpoint.switch_states = result.switch_states;
    checkpoint.initial_packets = result.resident_packets;
    checkpoint.initial_events = result.pending_events;
    validate(&checkpoint, Backend::Scalar)
        .expect("a disabled-priority output checkpoint must remain valid");
}

#[test]
fn validator_rejects_one_byte_less_than_required_pfc_headroom() {
    let mut image = path_image();
    image.stop_time_ns = 1;
    image.initial_packets[0] = data_packet(DATA_0, 1_000);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: UPSTREAM,
            origin_seq: 0,
        },
        target: DOWNSTREAM,
        kind: EventKind::RemoteArrival,
        payload: DATA_0,
    });
    image.switch_states[0].next_origin_seq = 1;
    let ingress = image.switch_states[1].queues[0]
        .pfc_state_mut()
        .and_then(|pfc| pfc.ingresses.first_mut())
        .expect("fixture has an ingress monitor");
    // M=1,000, reverse control delay=6 ns, and R_fwd=8 Gb/s derive 2,005 bytes.
    ingress.buffer_capacity_bytes[usize::from(PRIORITY)] =
        ingress.xoff_threshold_bytes[usize::from(PRIORITY)] + 2_004;

    let error = validate(&image, Backend::Scalar)
        .expect_err("zero headroom must not admit a 1,000-byte controlled frame")
        .to_string();
    assert!(
        error.contains("PFC priority 3 has 2004 bytes of headroom")
            && error.contains("derived requirement 2005"),
        "expected a PFC headroom diagnostic, got: {error}"
    );
}

#[test]
fn validator_rejects_a_configured_frame_bound_below_reachable_traffic() {
    let mut image = path_image();
    image.switch_states[1].queues[0]
        .pfc_state_mut()
        .and_then(|pfc| pfc.ingresses.first_mut())
        .expect("fixture has an ingress monitor")
        .max_frame_bytes[usize::from(PRIORITY)] = 999;
    image.initial_packets[0] = data_packet(DATA_0, 1_000);

    let error = validate(&image, Backend::Scalar)
        .expect_err("the configured PFC frame bound must cover reachable traffic")
        .to_string();
    assert!(
        error.contains("maximum frame bound 999") && error.contains("reachable frame size 1000"),
        "expected a derived frame-bound diagnostic, got: {error}"
    );
}

fn final_partial_rate_pfc_image(max_frame_bytes: u64) -> SimulationImage {
    let mut image = path_image();
    image.stop_time_ns = 0;
    image.switch_states[1].queues[0]
        .pfc_state_mut()
        .and_then(|pfc| pfc.ingresses.first_mut())
        .expect("fixture has a PFC monitor")
        .max_frame_bytes[usize::from(PRIORITY)] = max_frame_bytes;
    image.host_states[0].generators.push(FlowGeneratorState {
        flow: FLOW,
        packets_emitted: 0,
        bytes_emitted: 0,
        next_emission: ScheduledEmission {
            status: GeneratorStatus::Scheduled,
            departure_time_ns: 0,
            payload: DATA_0,
        },
        rng_state: 25,
        feedback: GeneratorFeedbackState {
            arrivals: 0,
            outstanding_bytes: 0,
            unacknowledged_bytes: 0,
        },
        kind: FlowGeneratorKind::Rate(RateGenerator {
            first_pacing_time_ns: 0,
            pacing_interval_ns: 1,
            packet_size_bytes: 1_000,
            total_bytes: 1,
            rate_numerator_bits_per_second: 8_000_000_000,
            rate_denominator: 1,
            credit_quanta: 0,
        }),
    });
    image.host_states[0].next_origin_seq = 1;
    image.host_states[0].next_payload_seq = 1;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::PacingTimer),
            origin_node: SOURCE,
            origin_seq: 0,
        },
        target: SOURCE,
        kind: EventKind::PacingTimer,
        payload: DATA_0,
    });
    image.initial_events.sort_unstable_by_key(|event| event.key);
    image
}

#[test]
fn pfc_max_frame_uses_exact_final_partial_rate_packet() {
    let image = final_partial_rate_pfc_image(1);
    validate(&image, Backend::Scalar)
        .expect("the one-byte final partial packet fits the exact PFC frame bound");
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("the one-byte final packet executes");
    assert_eq!(result.summary.sourced_packets, 1);
    assert_eq!(result.summary.sourced_bytes, 1);
}

#[test]
fn validator_rejects_unasserted_pfc_state_at_or_above_xoff() {
    let mut image = path_image();
    image.stop_time_ns = 1;
    image.initial_packets[0] = data_packet(DATA_0, 1_000);
    image.switch_states[1].queues[0].queue.push_back(DATA_0);
    image.switch_states[1].queues[0].tx_ready_pending = true;
    let ingress = image.switch_states[1].queues[0]
        .pfc_state_mut()
        .and_then(|pfc| pfc.ingresses.first_mut())
        .expect("fixture has an ingress monitor");
    ingress.occupancy_bytes[usize::from(PRIORITY)] = 1_000;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::TxReady),
            origin_node: DOWNSTREAM,
            origin_seq: 0,
        },
        target: DOWNSTREAM,
        kind: EventKind::TxReady,
        payload: DATA_0,
    });
    image.switch_states[1].next_origin_seq = 1;

    let error = validate(&image, Backend::Scalar)
        .expect_err("an XOFF crossing must already have asserted local state")
        .to_string();
    assert!(
        error.contains("is unasserted at occupancy 1000, at or above XOFF 1000"),
        "expected an XOFF state-consistency diagnostic, got: {error}"
    );
}

fn ring_pfc_ingress(controlled_link: LinkId, control_channel_index: u32) -> PfcIngressState {
    let (xoff_threshold_bytes, xon_threshold_bytes) = thresholds(1_000, 500);
    PfcIngressState {
        controlled_link,
        control_channel_index,
        buffer_capacity_bytes: {
            let mut capacity = [0; 8];
            capacity[usize::from(PRIORITY)] = 10_000;
            capacity
        },
        max_frame_bytes: frame_bounds(1),
        xoff_threshold_bytes,
        xon_threshold_bytes,
        occupancy_bytes: [0; 8],
        pause_asserted: [false; 8],
    }
}

fn circular_dependency_image() -> SimulationImage {
    const HOST_A: NodeId = NodeId(0);
    const HOST_B: NodeId = NodeId(1);
    const HOST_C: NodeId = NodeId(2);
    const A_AB: NodeId = NodeId(3);
    const A_OUT: NodeId = NodeId(4);
    const B_BC: NodeId = NodeId(5);
    const B_OUT: NodeId = NodeId(6);
    const C_CA: NodeId = NodeId(7);
    const C_OUT: NodeId = NodeId(8);

    const HOST_A_LINK: LinkId = LinkId(0);
    const HOST_B_LINK: LinkId = LinkId(1);
    const HOST_C_LINK: LinkId = LinkId(2);
    const AB: LinkId = LinkId(3);
    const BC: LinkId = LinkId(4);
    const CA: LinkId = LinkId(5);
    const A_TERMINAL: LinkId = LinkId(6);
    const B_TERMINAL: LinkId = LinkId(7);
    const C_TERMINAL: LinkId = LinkId(8);
    const BA_CONTROL: LinkId = LinkId(9);
    const CB_CONTROL: LinkId = LinkId(10);
    const AC_CONTROL: LinkId = LinkId(11);

    let nodes = vec![
        NodeDescriptor {
            id: HOST_A,
            kind: NodeKind::Host,
            state_slot: 0,
        },
        NodeDescriptor {
            id: HOST_B,
            kind: NodeKind::Host,
            state_slot: 1,
        },
        NodeDescriptor {
            id: HOST_C,
            kind: NodeKind::Host,
            state_slot: 2,
        },
        NodeDescriptor {
            id: A_AB,
            kind: NodeKind::Switch,
            state_slot: 0,
        },
        NodeDescriptor {
            id: A_OUT,
            kind: NodeKind::Switch,
            state_slot: 1,
        },
        NodeDescriptor {
            id: B_BC,
            kind: NodeKind::Switch,
            state_slot: 2,
        },
        NodeDescriptor {
            id: B_OUT,
            kind: NodeKind::Switch,
            state_slot: 3,
        },
        NodeDescriptor {
            id: C_CA,
            kind: NodeKind::Switch,
            state_slot: 4,
        },
        NodeDescriptor {
            id: C_OUT,
            kind: NodeKind::Switch,
            state_slot: 5,
        },
    ];
    let links = vec![
        LinkDescriptor {
            id: HOST_A_LINK,
            source: HOST_A,
            target: A_AB,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: HOST_B_LINK,
            source: HOST_B,
            target: B_BC,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: HOST_C_LINK,
            source: HOST_C,
            target: C_CA,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: AB,
            source: A_AB,
            target: B_BC,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: BC,
            source: B_BC,
            target: C_CA,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: CA,
            source: C_CA,
            target: A_AB,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: A_TERMINAL,
            source: A_OUT,
            target: HOST_A,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: B_TERMINAL,
            source: B_OUT,
            target: HOST_B,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: C_TERMINAL,
            source: C_OUT,
            target: HOST_C,
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: BA_CONTROL,
            source: B_BC,
            target: A_AB,
            rate_bps: 512_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: CB_CONTROL,
            source: C_CA,
            target: B_BC,
            rate_bps: 512_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: AC_CONTROL,
            source: A_AB,
            target: C_CA,
            rate_bps: 512_000_000_000,
            propagation_ns: 0,
        },
    ];
    let flows = vec![
        FlowDescriptor {
            id: FlowId(0),
            source: HOST_A,
            target: HOST_C,
            priority: PRIORITY,
            feedback_priority: PRIORITY,
            dctcp: false,
            route: vec![HOST_A_LINK, AB, BC, C_TERMINAL],
            reverse_route: vec![],
        },
        FlowDescriptor {
            id: FlowId(1),
            source: HOST_B,
            target: HOST_A,
            priority: PRIORITY,
            feedback_priority: PRIORITY,
            dctcp: false,
            route: vec![HOST_B_LINK, BC, CA, A_TERMINAL],
            reverse_route: vec![],
        },
        FlowDescriptor {
            id: FlowId(2),
            source: HOST_C,
            target: HOST_B,
            priority: PRIORITY,
            feedback_priority: PRIORITY,
            dctcp: false,
            route: vec![HOST_C_LINK, CA, AB, B_TERMINAL],
            reverse_route: vec![],
        },
    ];
    let initial_packets = flows
        .iter()
        .map(|flow| PacketDescriptor {
            id: PayloadId(flow.id.0),
            flow: flow.id,
            size_bytes: 1,
            ecn_marked: false,
            kind: PacketKind::Data,
        })
        .collect::<Vec<_>>();
    let initial_events = flows
        .iter()
        .map(|flow| Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: flow.source,
                origin_seq: 0,
            },
            target: flow.source,
            kind: EventKind::PacketArrival,
            payload: PayloadId(flow.id.0),
        })
        .collect::<Vec<_>>();

    let mut channels = Vec::new();
    let mut seen = BTreeSet::new();
    for flow in &flows {
        for (index, link_id) in flow.route.iter().copied().enumerate() {
            let target = flow
                .route
                .get(index + 1)
                .map(|next| links[next.0 as usize].source)
                .unwrap_or(flow.target);
            if seen.insert((link_id, target)) {
                channels.push(
                    RemoteChannel::for_packet_link_to(links[link_id.0 as usize], target, 1)
                        .expect("ring data-channel delay must fit"),
                );
            }
        }
    }
    let control_base = channels.len() as u32;
    for (link_id, source, target) in [
        (BA_CONTROL, B_BC, A_AB),
        (CB_CONTROL, C_CA, B_BC),
        (AC_CONTROL, A_AB, C_CA),
    ] {
        let link = links[link_id.0 as usize];
        channels.push(RemoteChannel {
            source,
            target,
            link: link_id,
            event_kind: EventKind::RemoteArrival,
            min_delay_ns: link.delay_ns(64).expect("ring PFC delay must fit"),
        });
    }

    SimulationImage {
        stop_time_ns: 100,
        nodes,
        host_states: vec![
            HostState {
                next_origin_seq: 1,
                ..host_state(HOST_A_LINK)
            },
            HostState {
                next_origin_seq: 1,
                ..host_state(HOST_B_LINK)
            },
            HostState {
                next_origin_seq: 1,
                ..host_state(HOST_C_LINK)
            },
        ],
        switch_states: vec![
            switch_state(
                100,
                AB,
                Some(pfc_queue(Some(ring_pfc_ingress(CA, control_base + 2)))),
            ),
            switch_state(100, A_TERMINAL, None),
            switch_state(
                200,
                BC,
                Some(pfc_queue(Some(ring_pfc_ingress(AB, control_base)))),
            ),
            switch_state(200, B_TERMINAL, None),
            switch_state(
                300,
                CA,
                Some(pfc_queue(Some(ring_pfc_ingress(BC, control_base + 1)))),
            ),
            switch_state(300, C_TERMINAL, None),
        ],
        flows,
        initial_packets,
        links,
        channels,
        initial_events,
        seed: 25,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Box::default(),
        spray: None,
    }
}

#[test]
fn validator_rejects_a_circular_controlled_link_dependency() {
    let image = circular_dependency_image();
    let error = validate(&image, Backend::Scalar)
        .expect_err("AB -> BC -> CA -> AB must be rejected")
        .to_string();

    for _ in 0..100 {
        assert_eq!(
            validate(&image, Backend::Scalar)
                .expect_err("the forward ring must always be rejected")
                .to_string(),
            error
        );
    }

    assert!(
        error.contains("PFC circular pause dependency")
            && error.contains("(LinkId(3), 3)")
            && error.contains("(LinkId(4), 3)")
            && error.contains("(LinkId(5), 3)"),
        "expected the canonical PFC cycle diagnostic, got: {error}"
    );
}

fn reverse_route_cycle_image() -> SimulationImage {
    const HOST_A: NodeId = NodeId(0);
    const HOST_B: NodeId = NodeId(1);
    const HOST_C: NodeId = NodeId(2);
    const A_AB: NodeId = NodeId(3);
    const B_BC: NodeId = NodeId(5);
    const C_CA: NodeId = NodeId(7);

    const HOST_A_LINK: LinkId = LinkId(0);
    const HOST_B_LINK: LinkId = LinkId(1);
    const HOST_C_LINK: LinkId = LinkId(2);
    const AB: LinkId = LinkId(3);
    const BC: LinkId = LinkId(4);
    const CA: LinkId = LinkId(5);
    const A_TERMINAL: LinkId = LinkId(6);
    const B_TERMINAL: LinkId = LinkId(7);
    const C_TERMINAL: LinkId = LinkId(8);
    const BA_CONTROL: LinkId = LinkId(9);
    const CB_CONTROL: LinkId = LinkId(10);
    const AC_CONTROL: LinkId = LinkId(11);

    let mut image = circular_dependency_image();
    image.flows = vec![
        FlowDescriptor {
            id: FlowId(0),
            source: HOST_C,
            target: HOST_A,
            priority: PRIORITY,
            feedback_priority: PRIORITY,
            dctcp: false,
            route: vec![HOST_C_LINK, CA, A_TERMINAL],
            reverse_route: vec![HOST_A_LINK, AB, BC, C_TERMINAL],
        },
        FlowDescriptor {
            id: FlowId(1),
            source: HOST_A,
            target: HOST_B,
            priority: PRIORITY,
            feedback_priority: PRIORITY,
            dctcp: false,
            route: vec![HOST_A_LINK, AB, B_TERMINAL],
            reverse_route: vec![HOST_B_LINK, BC, CA, A_TERMINAL],
        },
        FlowDescriptor {
            id: FlowId(2),
            source: HOST_B,
            target: HOST_C,
            priority: PRIORITY,
            feedback_priority: PRIORITY,
            dctcp: false,
            route: vec![HOST_B_LINK, BC, C_TERMINAL],
            reverse_route: vec![HOST_C_LINK, CA, AB, B_TERMINAL],
        },
    ];

    image.initial_packets = image
        .flows
        .iter()
        .map(|flow| PacketDescriptor {
            id: PayloadId(flow.source.0),
            flow: flow.id,
            size_bytes: 1,
            ecn_marked: false,
            kind: PacketKind::TcpData(TcpDataHeader {
                sequence: 0,
                sent_time_ns: 0,
                retransmission: false,
            }),
        })
        .collect();
    image
        .initial_packets
        .sort_unstable_by_key(|packet| packet.id);
    image.initial_events = image
        .flows
        .iter()
        .map(|flow| Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: flow.source,
                origin_seq: 0,
            },
            target: flow.source,
            kind: EventKind::PacketArrival,
            payload: PayloadId(flow.source.0),
        })
        .collect();
    image.initial_events.sort_unstable_by_key(|event| event.key);

    for host in &mut image.host_states {
        host.generators.clear();
        host.tcp_receivers.clear();
        host.next_origin_seq = 1;
        host.next_payload_seq = 1;
    }
    for flow in &image.flows {
        let generator = FlowGeneratorState {
            flow: flow.id,
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: GeneratorStatus::Scheduled,
                departure_time_ns: 0,
                payload: PayloadId(flow.source.0),
            },
            rng_state: 25,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Tcp(TcpGenerator::new(1, 1, 1, TcpCongestionControl::reno(1))),
        };
        let source_slot = image.nodes[flow.source.0 as usize].state_slot as usize;
        image.host_states[source_slot].generators.push(generator);
        let target_slot = image.nodes[flow.target.0 as usize].state_slot as usize;
        image.host_states[target_slot]
            .tcp_receivers
            .push(TcpReceiverState::new(flow.id, 1));
    }
    for host in &mut image.host_states {
        host.generators
            .sort_unstable_by_key(|generator| generator.flow);
        host.tcp_receivers
            .sort_unstable_by_key(|receiver| receiver.flow);
    }

    image.channels.clear();
    let mut seen = BTreeSet::new();
    for flow in &image.flows {
        for (route, terminal) in [
            (&flow.route, flow.target),
            (&flow.reverse_route, flow.source),
        ] {
            for (index, link_id) in route.iter().copied().enumerate() {
                let target = route
                    .get(index + 1)
                    .map(|next| image.links[next.0 as usize].source)
                    .unwrap_or(terminal);
                if seen.insert((link_id, target)) {
                    image.channels.push(
                        RemoteChannel::for_packet_link_to(
                            image.links[link_id.0 as usize],
                            target,
                            1,
                        )
                        .expect("ring packet-channel delay must fit"),
                    );
                }
            }
        }
    }
    let control_base = image.channels.len() as u32;
    for (link_id, source, target) in [
        (BA_CONTROL, B_BC, A_AB),
        (CB_CONTROL, C_CA, B_BC),
        (AC_CONTROL, A_AB, C_CA),
    ] {
        let link = image.links[link_id.0 as usize];
        image.channels.push(RemoteChannel {
            source,
            target,
            link: link_id,
            event_kind: EventKind::RemoteArrival,
            min_delay_ns: link.delay_ns(64).expect("ring PFC delay must fit"),
        });
    }
    image.switch_states[0].queues[0]
        .pfc_state_mut()
        .unwrap()
        .ingresses[0]
        .control_channel_index = control_base + 2;
    image.switch_states[2].queues[0]
        .pfc_state_mut()
        .unwrap()
        .ingresses[0]
        .control_channel_index = control_base;
    image.switch_states[4].queues[0]
        .pfc_state_mut()
        .unwrap()
        .ingresses[0]
        .control_channel_index = control_base + 1;
    image
}

#[test]
fn validator_rejects_a_pfc_cycle_carried_only_by_tcp_ack_routes() {
    validate(&reverse_route_cycle_image(), Backend::Scalar)
        .expect_err("AB -> BC -> CA -> AB on executable ACK routes must be rejected");
}

/// A DCQCN CNP or RoCE ACK or NACK uses the flow's feedback priority. A CNP can pass a
/// paused data class when its own class is running. It waits with the data when both
/// priorities name the same class.
fn cnp_behind_paused_data(feedback_priority: u8) -> RunResult {
    const FLOW_B: FlowId = FlowId(1);
    const CNP: PayloadId = PayloadId(8);
    let mut image = pause_behind_service_image();
    // Flow B runs from the sink back to the source; its receiver feedback crosses the upstream
    // queue on the controlled link, the path flow A's data takes.
    image.flows.push(FlowDescriptor {
        id: FLOW_B,
        source: SINK,
        target: SOURCE,
        priority: PRIORITY,
        feedback_priority,
        dctcp: false,
        route: vec![SINK_EGRESS],
        reverse_route: vec![SOURCE_LINK, CONTROLLED_LINK, EGRESS_LINK],
    });
    image.initial_packets.push(PacketDescriptor {
        id: CNP,
        flow: FLOW_B,
        size_bytes: 64,
        ecn_marked: false,
        kind: PacketKind::DcqcnCnp(days_executor::DcqcnCnpHeader {
            trigger_payload: PayloadId(12),
        }),
    });
    image.switch_states[0].queues[0].queue = VecDeque::from([CNP]);
    run_scalar_cpu_with_external_controls(&image)
}

/// The upstream queue serves `DATA_0` until 10 ns while a pause of `PRIORITY` arrives at 5 ns.
fn pause_behind_service_image() -> SimulationImage {
    let mut image = path_image();
    image.stop_time_ns = 10;
    image.initial_packets = vec![data_packet(DATA_0, 100)];
    image.switch_states[0].queues[0].in_service = Some(DATA_0);
    image.switch_states[0].next_origin_seq = 1;
    add_control(&mut image, 5, 0, true);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 10,
            phase: event_phase(EventKind::TxComplete),
            origin_node: UPSTREAM,
            origin_seq: 0,
        },
        target: UPSTREAM,
        kind: EventKind::TxComplete,
        payload: DATA_0,
    });
    image.initial_events.sort_unstable_by_key(|event| event.key);
    image
}

#[test]
fn a_cnp_rides_its_flows_feedback_priority_past_a_paused_data_class() {
    let shared = cnp_behind_paused_data(PRIORITY);
    let queue = &shared.switch_states[0].queues[0];
    assert!(upstream_pfc(&shared).is_paused(usize::from(PRIORITY)));
    assert_eq!(
        queue.queue,
        VecDeque::from([PayloadId(8)]),
        "same class: the CNP waits"
    );
    assert_eq!(queue.in_service, None);

    let separate = cnp_behind_paused_data(1);
    let queue = &separate.switch_states[0].queues[0];
    assert!(
        queue.queue.is_empty(),
        "feedback class 1 is not paused: the CNP is served"
    );
    assert_eq!(queue.in_service, Some(PayloadId(8)));
}

/// Feedback priority must be an IEEE 802.1Q class. Only DCQCN and RoCE flows send receiver
/// feedback and may select a different class for it.
#[test]
fn validator_confines_a_separate_feedback_priority_to_dcqcn_and_roce_flows() {
    let mut image = packet_already_past_controller(true);
    validate(&image, Backend::Scalar).expect("the base image validates");

    image.flows[0].feedback_priority = 8;
    let error = validate(&image, Backend::Scalar).unwrap_err().to_string();
    assert!(error.contains("feedback priority 8"), "{error}");

    image.flows[0].feedback_priority = 1;
    let error = validate(&image, Backend::Scalar).unwrap_err().to_string();
    assert!(error.contains("DCQCN or RoCE"), "{error}");
}

#[test]
fn drr_paused_backlog_keeps_its_grant_without_banking_more() {
    // Priority 3 pauses after the first debit. Flow 2 can bypass a paused
    // waiter of its own DRR class. Class 1 then causes a wrap during pause.
    for bypass in [false, true] {
        let mut image = path_image();
        image.switch_states[0].queues[0].scheduler =
            SchedulerKind::deficit_round_robin(vec![u64::MAX, 1]);
        for id in [1, 2] {
            image.flows.push(FlowDescriptor {
                id: FlowId(id),
                priority: 0,
                feedback_priority: 0,
                ..image.flows[0].clone()
            });
        }
        image.initial_packets.clear();
        for flow in [0, 0, 1, 1, 1].into_iter().chain(bypass.then_some(2)) {
            let origin_seq = image.host_states[0].next_origin_seq;
            let payload = PayloadId(4 * origin_seq);
            image.initial_packets.push(PacketDescriptor {
                flow: FlowId(flow),
                ..data_packet(payload, 1)
            });
            image.initial_events.push(Event {
                key: EventKey {
                    time_ns: 0,
                    phase: event_phase(EventKind::RemoteArrival),
                    origin_node: SOURCE,
                    origin_seq,
                },
                target: UPSTREAM,
                kind: EventKind::RemoteArrival,
                payload,
            });
            image.host_states[0].next_origin_seq += 1;
            image.host_states[0].next_payload_seq += 1;
        }
        add_control(&mut image, 1, 0, true);
        let resume = 3 + u64::from(bypass);
        add_control(&mut image, resume, 1, false);
        image.stop_time_ns = resume - 1;
        let prefix = run_scalar_cpu(&image);
        let SchedulerKind::DeficitRoundRobin(state) = &prefix.switch_states[0].queues[0].scheduler
        else {
            unreachable!()
        };
        assert_eq!(state.current_class, 1);
        assert_eq!(state.deficits_bytes, [u64::MAX - 1 - u64::from(bypass), 0]);
        image.stop_time_ns = 100;
        let full = run_scalar_cpu(&image);
        image.host_states = prefix.host_states;
        image.switch_states = prefix.switch_states;
        image.initial_packets = prefix.resident_packets;
        image.initial_events = prefix.pending_events;
        let drained = run_scalar_cpu(&image);
        assert_eq!(drained.switch_states, full.switch_states);
        assert_eq!(drained.host_states, full.host_states);
        assert!(drained.pending_events.is_empty());
        assert!(drained.resident_packets.is_empty());
    }
}
