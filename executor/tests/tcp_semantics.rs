#[path = "support/wfq.rs"]
mod wfq;

#[path = "support/checkpoint_admission.rs"]
mod admission;

use std::collections::{BTreeMap, VecDeque};

use days_executor::{
    Backend, CUBIC_WINDOW_SCALE, ConstantGenerator, CpuConfig, DcqcnCnpHeader, DcqcnReceiverState,
    DiagnosticPlanes, EcnCodepoint, Event, EventFelClass, EventKey, EventKind, FlowDescriptor,
    FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorFeedbackState, GeneratorStatus,
    GeneratorTermination, HostState, LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind,
    ObservationMode, PacketDescriptor, PacketKind, PayloadId, PfcHeader, RemoteChannel,
    ScheduledEmission, SchedulerKind, SimulationImage, StaticPartitionPolicy, SwitchQueueState,
    SwitchState, TcpAckHeader, TcpCongestionControl, TcpDataHeader, TcpGenerator, TcpPhase,
    TcpReceiverState, TcpTimerState, TcpTransitionInput, event_fel_class, event_phase,
    run_cpu_with_observations, run_scalar_rounds_with_observations, run_scalar_with_observations,
    size_default_device_plan, validate,
};
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
use days_executor::{
    CapacityWarmStart, DeviceCapacityCaps, DropMarkPolicy, EcnRampPolicy,
    MechanismTransitionRecord, RunResult,
};
#[cfg(feature = "cuda")]
use days_executor::{CudaArena, CudaConfig, CudaError, CudaExecutor, run_cuda_with_observations};
#[cfg(all(feature = "metal", target_vendor = "apple"))]
use days_executor::{
    MetalArena, MetalConfig, MetalError, MetalExecutor, run_metal_with_observations,
};

const SOURCE: NodeId = NodeId(0);
const SINK: NodeId = NodeId(1);
const FORWARD: LinkId = LinkId(0);
const REVERSE: LinkId = LinkId(1);
const FLOW: FlowId = FlowId(0);
const FIRST: PayloadId = PayloadId(0);
const MSS: u64 = 512;
const ACK_BYTES: u64 = 40;

/// [`tcp_image`] with a second, identically shaped TCP flow between the same host pair.
///
/// Two flows are the smallest fixture that can distinguish first-offender growth from
/// vector-informed growth: both flows overflow the same under-capped arena, so a policy that
/// repairs only the flow named by the fault needs one retry per flow.
fn tcp_two_flow_image(control: TcpCongestionControl, total_bytes: u64) -> SimulationImage {
    let mut image = tcp_image(control, total_bytes);
    let second_flow = FlowId(1);
    let second_payload = PayloadId(2);

    let mut flow = image.flows[0].clone();
    flow.id = second_flow;
    image.flows.push(flow);

    let mut generator = image.host_states[0].generators[0];
    generator.flow = second_flow;
    generator.next_emission.payload = second_payload;
    image.host_states[0].generators.push(generator);
    image.host_states[0].next_payload_seq = 2;
    image.host_states[0].next_origin_seq = 2;

    let mut receiver = image.host_states[1].tcp_receivers[0].clone();
    receiver.flow = second_flow;
    image.host_states[1].tcp_receivers.push(receiver);

    let first = image.initial_packets[0];
    image.initial_packets.push(PacketDescriptor {
        id: second_payload,
        flow: second_flow,
        ..first
    });
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::PacketArrival),
            origin_node: SOURCE,
            origin_seq: 1,
        },
        target: SOURCE,
        kind: EventKind::PacketArrival,
        payload: second_payload,
    });
    image
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn assert_device_full_result_eq(actual: &RunResult, scalar: &RunResult, context: &str) {
    assert!(
        scalar.diagnostics.is_some(),
        "{context}: scalar Full diagnostics must be present"
    );
    assert!(
        actual.diagnostics.is_none(),
        "{context}: device Full diagnostics must be absent"
    );
    let mut expected = scalar.clone();
    expected.diagnostics = None;
    assert_eq!(actual, &expected, "{context}");
}

fn tcp_image(control: TcpCongestionControl, total_bytes: u64) -> SimulationImage {
    let first_size = MSS.min(total_bytes);
    let forward = LinkDescriptor {
        id: FORWARD,
        source: SOURCE,
        target: SINK,
        rate_bps: 100_000_000_000,
        propagation_ns: 0,
    };
    let reverse = LinkDescriptor {
        id: REVERSE,
        source: SINK,
        target: SOURCE,
        rate_bps: 100_000_000_000,
        propagation_ns: 0,
    };
    let first = PacketDescriptor {
        id: FIRST,
        flow: FLOW,
        size_bytes: first_size,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: 0,
            sent_time_ns: 0,
            retransmission: false,
        }),
    };
    SimulationImage {
        stop_time_ns: 1_000_000_001,
        nodes: vec![
            NodeDescriptor {
                id: SOURCE,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: SINK,
                kind: NodeKind::Host,
                state_slot: 1,
            },
        ],
        host_states: vec![
            HostState {
                egress_link: FORWARD,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![FlowGeneratorState {
                    flow: FLOW,
                    packets_emitted: 0,
                    bytes_emitted: 0,
                    next_emission: ScheduledEmission {
                        status: GeneratorStatus::Scheduled,
                        departure_time_ns: 0,
                        payload: FIRST,
                    },
                    rng_state: 7,
                    feedback: GeneratorFeedbackState {
                        arrivals: 0,
                        outstanding_bytes: 0,
                        unacknowledged_bytes: 0,
                    },
                    kind: FlowGeneratorKind::Tcp(TcpGenerator::new(
                        total_bytes,
                        MSS,
                        ACK_BYTES,
                        control,
                    )),
                }],
                stages: Vec::new(),
                tcp_receivers: days_executor::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_origin_seq: 1,
                next_payload_seq: 1,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: REVERSE,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: days_executor::TcpReceivers::from_vec(vec![TcpReceiverState::new(
                    FLOW, ACK_BYTES,
                )]),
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
            },
        ],
        switch_states: vec![],
        flows: vec![FlowDescriptor {
            id: FLOW,
            source: SOURCE,
            target: SINK,
            priority: 0,
            feedback_priority: 0,
            dctcp: false,
            route: vec![FORWARD],
            reverse_route: vec![REVERSE],
        }],
        initial_packets: vec![first],
        links: vec![forward, reverse],
        channels: vec![
            RemoteChannel::for_packet_link(forward, 1).unwrap(),
            RemoteChannel::for_packet_link(reverse, ACK_BYTES).unwrap(),
        ],
        initial_events: vec![Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: SOURCE,
                origin_seq: 0,
            },
            target: SOURCE,
            kind: EventKind::PacketArrival,
            payload: FIRST,
        }],
        seed: 1,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Box::default(),
        spray: None,
    }
}

fn switched_tcp_image(
    control: TcpCongestionControl,
    scheduler: SchedulerKind,
    queue_capacity_packets: u64,
) -> SimulationImage {
    let source = NodeId(0);
    let forward_switch = NodeId(1);
    let sink = NodeId(2);
    let reverse_switch = NodeId(3);
    let links = [
        LinkDescriptor {
            id: LinkId(0),
            source,
            target: forward_switch,
            rate_bps: 100_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: LinkId(1),
            source: forward_switch,
            target: sink,
            rate_bps: 10_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: LinkId(2),
            source: sink,
            target: reverse_switch,
            rate_bps: 100_000_000_000,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: LinkId(3),
            source: reverse_switch,
            target: source,
            rate_bps: 100_000_000_000,
            propagation_ns: 0,
        },
    ];
    let first = PacketDescriptor {
        id: FIRST,
        flow: FLOW,
        size_bytes: MSS,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: 0,
            sent_time_ns: 0,
            retransmission: false,
        }),
    };
    SimulationImage {
        stop_time_ns: 5_000_000_000,
        nodes: vec![
            NodeDescriptor {
                id: source,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: forward_switch,
                kind: NodeKind::Switch,
                state_slot: 0,
            },
            NodeDescriptor {
                id: sink,
                kind: NodeKind::Host,
                state_slot: 1,
            },
            NodeDescriptor {
                id: reverse_switch,
                kind: NodeKind::Switch,
                state_slot: 1,
            },
        ],
        host_states: vec![
            HostState {
                egress_link: LinkId(0),
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![FlowGeneratorState {
                    flow: FLOW,
                    packets_emitted: 0,
                    bytes_emitted: 0,
                    next_emission: ScheduledEmission {
                        status: GeneratorStatus::Scheduled,
                        departure_time_ns: 0,
                        payload: FIRST,
                    },
                    rng_state: 11,
                    feedback: GeneratorFeedbackState {
                        arrivals: 0,
                        outstanding_bytes: 0,
                        unacknowledged_bytes: 0,
                    },
                    kind: FlowGeneratorKind::Tcp(TcpGenerator::new(
                        160 * MSS,
                        MSS,
                        ACK_BYTES,
                        control,
                    )),
                }],
                stages: Vec::new(),
                tcp_receivers: days_executor::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_origin_seq: 1,
                next_payload_seq: 1,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: LinkId(2),
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: days_executor::TcpReceivers::from_vec(vec![TcpReceiverState::new(
                    FLOW, ACK_BYTES,
                )]),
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
            },
        ],
        switch_states: vec![
            SwitchState {
                physical_switch: 0,
                queues: vec![SwitchQueueState {
                    egress_link: Some(LinkId(1)),
                    scheduler,
                    queue_capacity_packets,
                    drop_mark: Default::default(),
                    pfc: None,
                    queue: VecDeque::new(),
                    in_service: None,
                    tx_ready_pending: false,
                }],
                next_origin_seq: 0,
                arrived_packets: 0,
                dropped_packets: 0,
                departed_packets: 0,
            },
            SwitchState {
                physical_switch: 1,
                queues: vec![SwitchQueueState {
                    egress_link: Some(LinkId(3)),
                    scheduler: SchedulerKind::Fifo,
                    queue_capacity_packets: 0,
                    drop_mark: Default::default(),
                    pfc: None,
                    queue: VecDeque::new(),
                    in_service: None,
                    tx_ready_pending: false,
                }],
                next_origin_seq: 0,
                arrived_packets: 0,
                dropped_packets: 0,
                departed_packets: 0,
            },
        ],
        flows: vec![FlowDescriptor {
            id: FLOW,
            source,
            target: sink,
            priority: 0,
            feedback_priority: 0,
            dctcp: false,
            route: vec![LinkId(0), LinkId(1)],
            reverse_route: vec![LinkId(2), LinkId(3)],
        }],
        initial_packets: vec![first],
        links: links.to_vec(),
        channels: vec![
            RemoteChannel::for_packet_link(links[0], 1).unwrap(),
            RemoteChannel::for_packet_link(links[1], 1).unwrap(),
            RemoteChannel::for_packet_link(links[2], ACK_BYTES).unwrap(),
            RemoteChannel::for_packet_link(links[3], ACK_BYTES).unwrap(),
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
            payload: FIRST,
        }],
        seed: 11,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Box::default(),
        spray: None,
    }
}

fn recovery_campaign_image(control: TcpCongestionControl) -> SimulationImage {
    let mut image = switched_tcp_image(control, SchedulerKind::Fifo, 1);
    let acknowledgments = [MSS, MSS, MSS, MSS, MSS, 2 * MSS, 4 * MSS];
    let node_count = image.nodes.len() as u64;
    let target = image.flows[0].target;
    for (sequence, acknowledgment) in acknowledgments.into_iter().enumerate() {
        let payload = PayloadId(target.0 + node_count * sequence as u64);
        image.initial_packets.push(PacketDescriptor {
            id: payload,
            flow: FLOW,
            size_bytes: ACK_BYTES,
            ecn_marked: false,
            kind: PacketKind::TcpAck(TcpAckHeader {
                acknowledgment,
                acknowledged_bytes: 0,
                echoed_sent_time_ns: 0,
            }),
        });
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: sequence as u64 + 1,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: NodeId(3),
                origin_seq: sequence as u64,
            },
            target: SOURCE,
            kind: EventKind::RemoteArrival,
            payload,
        });
    }
    image.host_states[1].next_payload_seq = acknowledgments.len() as u64;
    image.switch_states[1].next_origin_seq = acknowledgments.len() as u64;
    image.initial_events.sort_by_key(|event| event.key);
    image
}

fn tcp_ack_burst_image(
    control: TcpCongestionControl,
    total_bytes: u64,
    acknowledgments: &[u64],
) -> SimulationImage {
    let mut image = tcp_image(control, total_bytes);
    image.stop_time_ns = 0;
    let node_count = image.nodes.len() as u64;
    for (origin_seq, acknowledgment) in acknowledgments.iter().copied().enumerate() {
        let origin_seq = origin_seq as u64;
        let payload = PayloadId(SINK.0 + node_count * origin_seq);
        image.initial_packets.push(PacketDescriptor {
            id: payload,
            flow: FLOW,
            size_bytes: ACK_BYTES,
            ecn_marked: false,
            kind: PacketKind::TcpAck(TcpAckHeader {
                acknowledgment,
                acknowledged_bytes: acknowledgment,
                echoed_sent_time_ns: 0,
            }),
        });
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SINK,
                origin_seq,
            },
            target: SOURCE,
            kind: EventKind::RemoteArrival,
            payload,
        });
    }
    image.host_states[1].next_origin_seq = acknowledgments.len() as u64;
    image.host_states[1].next_payload_seq = acknowledgments.len() as u64;
    image.initial_packets.sort_by_key(|packet| packet.id);
    image.initial_events.sort_by_key(|event| event.key);
    image
}

fn cubic_wide_magnitude_checkpoint_image() -> SimulationImage {
    const ACK_TIME_NS: u64 = 82_858;
    const ECHOED_TIME_NS: u64 = 68_164;
    const TIMER_DEADLINE_NS: u64 = 1_000_000_000;

    let mut control = TcpCongestionControl::cubic(MSS);
    let TcpCongestionControl::Cubic(ref mut cubic) = control else {
        unreachable!()
    };
    cubic.cwnd_scaled = 5_600_000_000;
    cubic.ssthresh_scaled = 5_600_000_000;
    cubic.phase = TcpPhase::CongestionAvoidance;
    cubic.w_max_scaled = 8_000_000_000;
    cubic.w_last_max_scaled = 8_000_000_000;
    cubic.w_est_scaled = 5_600_000_000;
    cubic.epoch_start_ns = 68_140;
    cubic.srtt_ns = 15_898;
    cubic.k_ns = 1_817_120_592;
    let mut image = tcp_image(control, MSS);
    image.stop_time_ns = ACK_TIME_NS;

    let generator = &mut image.host_states[0].generators[0];
    generator.packets_emitted = 1;
    generator.bytes_emitted = MSS;
    generator.next_emission.status = GeneratorStatus::Blocked;
    generator.feedback.outstanding_bytes = MSS;
    generator.feedback.unacknowledged_bytes = MSS;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.next_sequence = MSS;
    tcp.bytes_in_flight = MSS;
    tcp.last_attempt = FIRST;
    tcp.timer_generation = 1;
    tcp.active_timer = Some(TcpTimerState {
        attempt: FIRST,
        sequence: 0,
        deadline_ns: TIMER_DEADLINE_NS,
        generation: 1,
        rto_ns: TIMER_DEADLINE_NS,
    });
    tcp.srtt_ns = 15_898;
    tcp.rtt_var_ns = 1;
    tcp.rto_ns = TIMER_DEADLINE_NS;

    image.host_states[0].next_origin_seq = 2;
    image.host_states[0].sourced_packets = 1;
    image.host_states[0].departed_packets = 1;
    image.host_states[1].next_origin_seq = 1;
    image.host_states[1].next_payload_seq = 1;

    let ack = PacketDescriptor {
        id: PayloadId(1),
        flow: FLOW,
        size_bytes: ACK_BYTES,
        ecn_marked: false,
        kind: PacketKind::TcpAck(TcpAckHeader {
            acknowledgment: MSS,
            acknowledged_bytes: MSS,
            echoed_sent_time_ns: ECHOED_TIME_NS,
        }),
    };
    image.initial_packets.push(ack);
    image.initial_packets.sort_by_key(|packet| packet.id);
    image.initial_events = vec![
        Event {
            key: EventKey {
                time_ns: ACK_TIME_NS,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SINK,
                origin_seq: 0,
            },
            target: SOURCE,
            kind: EventKind::RemoteArrival,
            payload: ack.id,
        },
        Event {
            key: EventKey {
                time_ns: TIMER_DEADLINE_NS,
                phase: event_phase(EventKind::RetransmissionTimeout),
                origin_node: SOURCE,
                origin_seq: 1,
            },
            target: SOURCE,
            kind: EventKind::RetransmissionTimeout,
            payload: FIRST,
        },
    ];
    image
}

fn scheduled_tcp_checkpoint_image(in_flight_segments: u64, total_segments: u64) -> SimulationImage {
    assert!(0 < in_flight_segments && in_flight_segments < total_segments);
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), total_segments * MSS);
    image.stop_time_ns = 0;
    image.initial_packets.clear();
    image.initial_events.clear();

    let node_count = image.nodes.len() as u64;
    for sequence in 0..in_flight_segments {
        let payload = PayloadId(SOURCE.0 + node_count * sequence);
        image.initial_packets.push(PacketDescriptor {
            id: payload,
            flow: FLOW,
            size_bytes: MSS,
            ecn_marked: false,
            kind: PacketKind::TcpData(TcpDataHeader {
                sequence: sequence * MSS,
                sent_time_ns: 0,
                retransmission: false,
            }),
        });
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SOURCE,
                origin_seq: sequence + 1,
            },
            target: SINK,
            kind: EventKind::RemoteArrival,
            payload,
        });
    }

    let scheduled_payload = PayloadId(SOURCE.0 + node_count * in_flight_segments);
    image.initial_packets.push(PacketDescriptor {
        id: scheduled_payload,
        flow: FLOW,
        size_bytes: MSS,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: in_flight_segments * MSS,
            sent_time_ns: 0,
            retransmission: false,
        }),
    });
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::PacketArrival),
            origin_node: SOURCE,
            origin_seq: 0,
        },
        target: SOURCE,
        kind: EventKind::PacketArrival,
        payload: scheduled_payload,
    });

    let generator = &mut image.host_states[0].generators[0];
    generator.packets_emitted = in_flight_segments;
    generator.bytes_emitted = in_flight_segments * MSS;
    generator.next_emission.payload = scheduled_payload;
    generator.feedback.outstanding_bytes = in_flight_segments * MSS;
    generator.feedback.unacknowledged_bytes = in_flight_segments * MSS;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.next_sequence = in_flight_segments * MSS;
    tcp.bytes_in_flight = in_flight_segments * MSS;
    tcp.last_attempt = PayloadId(SOURCE.0 + node_count * (in_flight_segments - 1));
    image.host_states[0].next_origin_seq = in_flight_segments + 1;
    image.host_states[0].next_payload_seq = in_flight_segments + 1;
    image.initial_packets.sort_by_key(|packet| packet.id);
    image.initial_events.sort_by_key(|event| event.key);
    image
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn accepted_receive_ranges_agree_on_metal() {
    let mut image = scheduled_tcp_checkpoint_image(4, 5);
    image
        .initial_events
        .retain(|event| event.kind == EventKind::PacketArrival || event.payload == FIRST);
    // Segment 2 was lost. Segments 3 and 1 have arrived. Filling the first hole
    // must acknowledge segments 0 and 1, regardless of the stored range order.
    image.host_states[1].tcp_receivers[0].out_of_order = vec![
        days_executor::TcpReceiveRange {
            start: MSS,
            end: 2 * MSS,
        },
        days_executor::TcpReceiveRange {
            start: 3 * MSS,
            end: 4 * MSS,
        },
    ];
    // First check that the same checkpoint with sorted ranges is supported.
    validate(&image, Backend::Metal).unwrap();
    image.host_states[1].tcp_receivers[0].out_of_order.reverse();
    // Rejecting a noncanonical checkpoint before execution is also sound.
    if validate(&image, Backend::Metal).is_err() {
        return;
    }
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let metal =
        run_metal_with_observations(&image, None, MetalConfig::default(), ObservationMode::Full)
            .unwrap();
    let receiver = &scalar.host_states[1].tcp_receivers[0];
    assert_eq!(receiver.next_expected_sequence, 2 * MSS);
    assert_eq!(&metal.result.host_states[1].tcp_receivers[0], receiver);
}

#[test]
fn marking_in_transit_does_not_change_the_sender_after_restart() {
    let mut image = switched_tcp_image(TcpCongestionControl::cubic(MSS), SchedulerKind::Fifo, 64);
    image.switch_states[0].queues[0].drop_mark =
        days_executor::DropMarkPolicy::EcnRamp(days_executor::EcnRampPolicy {
            capacity_bytes: u64::MAX,
            kmin_bytes: 1,
            kmax_bytes: 1,
            pmax_numerator: 1,
            pmax_denominator: 1,
        });
    // At 42 ns only the live copy has seen the mark. At 456 ns the
    // receiver has consumed it and only the sender's ledger copy remains.
    let prefix = days_executor::run_scalar(&image, Some(42)).unwrap();
    assert!(
        prefix
            .resident_packets
            .iter()
            .any(|packet| packet.ecn_marked)
    );
    let checkpoint = checkpoint_image(&image, &prefix);
    let whole = days_executor::run_scalar(&image, Some(456)).unwrap();
    let resumed = days_executor::run_scalar(&checkpoint, Some(456)).unwrap();
    assert_eq!(resumed.resident_packets, whole.resident_packets);
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn marked_tcp_checkpoint_keeps_the_same_ledger_on_metal() {
    let image = data_descendant_chain_forward_ecn_checkpoint();
    // The switch marked the data before the checkpoint. After delivery the
    // sender still holds the segment until its ACK reaches it at 459 ns.
    assert!(image.initial_packets.iter().any(|packet| packet.ecn_marked));
    let horizon = Some(456);
    let scalar = run_scalar_with_observations(&image, horizon, ObservationMode::Summary).unwrap();
    let metal = run_metal_with_observations(
        &image,
        horizon,
        MetalConfig::default(),
        ObservationMode::Summary,
    )
    .unwrap();
    assert_eq!(metal.result.resident_packets, scalar.resident_packets);
}

#[test]
fn cubic_slow_start_caps_growth_per_ack() {
    let mut cc = TcpCongestionControl::cubic(MSS);
    cc.on_new_ack(MSS, 100, 100, MSS, MSS);
    assert_eq!(cc.cwnd_bytes(MSS), 2 * MSS);
    // ACK for the second segment was lost. One cumulative ACK still
    // grows the window by at most one SMSS (RFC 5681 section 3.1).
    cc.on_new_ack(2 * MSS, 200, 100, 2 * MSS, 3 * MSS);
    assert!(
        cc.cwnd_bytes(MSS) <= 3 * MSS,
        "cwnd = {}",
        cc.cwnd_bytes(MSS)
    );
}

#[test]
fn tcp_rejects_a_wrapping_duplicate_segment() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), u64::MAX);
    image.stop_time_ns = 0;
    let sender = &mut image.host_states[0];
    let generator = &mut sender.generators[0];
    generator.packets_emitted = u64::MAX.div_ceil(MSS);
    sender.next_payload_seq = generator.packets_emitted;
    generator.bytes_emitted = u64::MAX;
    generator.next_emission.status = GeneratorStatus::Finished;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.next_sequence = u64::MAX;
    tcp.highest_ack = u64::MAX;
    image.host_states[1].tcp_receivers[0].next_expected_sequence = u64::MAX;
    let PacketKind::TcpData(ref mut header) = image.initial_packets[0].kind else {
        unreachable!()
    };
    // This segment starts below highest_ack but extends beyond the entire byte space.
    header.sequence = u64::MAX - 1;
    let event = &mut image.initial_events[0];
    event.kind = EventKind::RemoteArrival;
    event.key.phase = event_phase(event.kind);
    event.target = SINK;
    assert!(
        validate(&image, Backend::Scalar).is_err(),
        "wrapping segment accepted"
    );
}

#[test]
fn reno_above_threshold_does_not_shrink_on_a_clean_ack() {
    let mss = 40_000;
    let mut cc = TcpCongestionControl::reno(mss);
    let initial = cc.cwnd_bytes(mss);
    cc.on_new_ack(mss, 100, 100, initial, mss);
    assert!(
        cc.cwnd_bytes(mss) >= initial,
        "cwnd = {}",
        cc.cwnd_bytes(mss)
    );
}

#[test]
fn cubic_limits_the_congestion_avoidance_target() {
    let mut cc = TcpCongestionControl::cubic(MSS);
    let rtt = 5_000_000_000;
    for packet in 1..128 {
        cc.on_new_ack(MSS, packet * rtt, rtt, packet * MSS, packet * MSS);
    }
    assert_eq!(cc.phase(), TcpPhase::CongestionAvoidance);
    let before = cc.cwnd_bytes(MSS);
    cc.on_new_ack(MSS, 128 * rtt, rtt, before, 128 * MSS);
    // RFC 9438 Figure 2 caps target at 1.5 cwnd, so the cubic increment
    // (target - cwnd) / cwnd cannot exceed half a segment on a single ACK.
    assert!(
        cc.cwnd_bytes(MSS) <= before + MSS / 2,
        "{before} -> {}",
        cc.cwnd_bytes(MSS)
    );
}

#[test]
fn partial_ack_does_not_start_a_second_recovery() {
    let mut cc = TcpCongestionControl::reno(MSS);
    for packet in 1..=6 {
        cc.on_new_ack(MSS, packet * 100, 100, packet * MSS, packet * MSS);
    }
    assert_eq!(cc.cwnd_bytes(MSS), 8 * MSS);
    for time in 701..=703 {
        assert_eq!(cc.on_duplicate_ack(8 * MSS, time), time == 703);
    }
    cc.set_recovery_high_sequence(14 * MSS);
    let threshold = cc.ssthresh_bytes();
    cc.on_new_ack(MSS, 800, 100, 8 * MSS, 7 * MSS);
    assert_eq!(cc.phase(), TcpPhase::FastRecovery);
    // RFC 6582 section 3.2 keeps this flight in the same recovery episode.
    for time in 801..=803 {
        assert!(
            !cc.on_duplicate_ack(7 * MSS, time),
            "reentered at {time} ns"
        );
        assert_eq!(cc.ssthresh_bytes(), threshold);
    }
}

fn checkpoint_image(
    source: &SimulationImage,
    result: &days_executor::RunResult,
) -> SimulationImage {
    let mut checkpoint = source.clone();
    checkpoint.host_states = result.host_states.clone();
    checkpoint.switch_states = result.switch_states.clone();
    checkpoint.initial_packets = result.resident_packets.clone();
    checkpoint.initial_events = result.pending_events.clone();
    checkpoint
}

fn diagnostics(result: &days_executor::RunResult) -> &DiagnosticPlanes {
    result
        .diagnostics
        .as_ref()
        .expect("full reference observation retains diagnostics")
}

fn stitch_checkpoint_run(
    prefix: &days_executor::RunResult,
    suffix: &days_executor::RunResult,
) -> days_executor::RunResult {
    let mut summary = prefix.summary;
    macro_rules! add_summary {
        ($field:ident) => {
            summary.$field += suffix.summary.$field;
        };
    }
    add_summary!(sourced_packets);
    add_summary!(sourced_bytes);
    add_summary!(departed_packets);
    add_summary!(departed_bytes);
    add_summary!(admitted_packets);
    add_summary!(admitted_bytes);
    add_summary!(received_packets);
    add_summary!(received_bytes);
    add_summary!(dropped_packets);
    add_summary!(dropped_bytes);
    add_summary!(feedback_packets);
    add_summary!(feedback_bytes);

    let mut observed_packets = prefix
        .observed_packets
        .iter()
        .chain(&suffix.observed_packets)
        .map(|packet| (packet.id, *packet))
        .collect::<BTreeMap<_, _>>()
        .into_values()
        .collect::<Vec<_>>();
    observed_packets.sort_by_key(|packet| packet.id);
    let mut departures = prefix.departures.clone();
    departures.extend_from_slice(&suffix.departures);
    let mut arrivals = prefix.arrivals.clone();
    arrivals.extend_from_slice(&suffix.arrivals);
    let mut tcp_transitions = diagnostics(prefix).tcp_transitions.clone();
    tcp_transitions.extend_from_slice(&diagnostics(suffix).tcp_transitions);
    let mut aqm_transitions = diagnostics(prefix).aqm_transitions.clone();
    aqm_transitions.extend_from_slice(&diagnostics(suffix).aqm_transitions);
    let mut mechanism_transitions = diagnostics(prefix).mechanism_transitions.clone();
    mechanism_transitions.extend_from_slice(&diagnostics(suffix).mechanism_transitions);

    days_executor::RunResult {
        host_states: suffix.host_states.clone(),
        switch_states: suffix.switch_states.clone(),
        summary,
        resident_packets: suffix.resident_packets.clone(),
        observed_packets: observed_packets.into_boxed_slice(),
        departures,
        arrivals,
        diagnostics: Some(DiagnosticPlanes {
            tcp_transitions,
            aqm_transitions,
            mechanism_transitions,
        }),
        pending_events: suffix.pending_events.clone(),
        spray: suffix.spray.clone(),
    }
}

#[test]
fn reno_slow_start_doubles_exactly_over_one_window_of_acks() {
    let mut reno = TcpCongestionControl::reno(MSS);
    assert_eq!(reno.cwnd_bytes(MSS), 2 * MSS);

    reno.on_new_ack(MSS, 100, 100, 2 * MSS, 2 * MSS);
    reno.on_new_ack(MSS, 100, 100, MSS, 2 * MSS);

    assert_eq!(reno.phase(), TcpPhase::SlowStart);
    assert_eq!(reno.cwnd_bytes(MSS), 4 * MSS);
}

#[test]
fn reno_single_flow_known_buffer_sawtooth_matches_closed_form() {
    // One saturated flow with a 24-segment BDP and an 8-segment TailDrop buffer has the
    // deterministic loss threshold W = BDP + B = 32 segments. Reno beta=1/2 gives W/2 after
    // recovery, additive increase gives W/2 RTTs per cycle, and the linear time mean is 3W/4.
    const BDP_SEGMENTS: u64 = 24;
    const BUFFER_SEGMENTS: u64 = 8;
    const PEAK_SEGMENTS: u64 = BDP_SEGMENTS + BUFFER_SEGMENTS;
    const LOW_SEGMENTS: u64 = PEAK_SEGMENTS / 2;
    const PERIOD_RTTS: u64 = PEAK_SEGMENTS - LOW_SEGMENTS;
    const MEAN_SEGMENTS: u64 = (PEAK_SEGMENTS + LOW_SEGMENTS) / 2;

    let mut reno = TcpCongestionControl::reno(MSS);
    let TcpCongestionControl::Reno(ref mut state) = reno else {
        unreachable!()
    };
    state.phase = TcpPhase::CongestionAvoidance;
    state.cwnd_bytes = LOW_SEGMENTS * MSS;
    state.ssthresh_bytes = LOW_SEGMENTS * MSS;
    state.ca_credit = 0;

    let mut twice_trapezoid_area = 0_u64;
    let mut acknowledgment = 0_u64;
    for rtt in 0..PERIOD_RTTS {
        let before = reno.cwnd_bytes(MSS);
        for _ in 0..before / MSS {
            acknowledgment += MSS;
            reno.on_new_ack(MSS, rtt, 1, before, acknowledgment);
        }
        let after = reno.cwnd_bytes(MSS);
        assert_eq!(after, before + MSS, "Reno additive increase at RTT {rtt}");
        twice_trapezoid_area += before / MSS + after / MSS;
    }

    assert_eq!(reno.cwnd_bytes(MSS) / MSS, PEAK_SEGMENTS);
    assert_eq!(PERIOD_RTTS, PEAK_SEGMENTS / 2);
    assert_eq!(twice_trapezoid_area / (2 * PERIOD_RTTS), MEAN_SEGMENTS);
    reno.on_fast_retransmit(PEAK_SEGMENTS * MSS, PERIOD_RTTS);
    reno.on_recovery_exit();
    assert_eq!(reno.cwnd_bytes(MSS) / MSS, LOW_SEGMENTS);
    println!(
        "reno_sawtooth bdp={BDP_SEGMENTS} buffer={BUFFER_SEGMENTS} peak={PEAK_SEGMENTS} period_rtts={PERIOD_RTTS} mean={MEAN_SEGMENTS}"
    );
}

#[test]
fn cubic_window_uses_the_documented_integer_lattice() {
    let mut cubic = TcpCongestionControl::cubic(MSS);
    cubic.force_cubic_epoch_for_test(100 * CUBIC_WINDOW_SCALE, 0);

    let first = cubic.cubic_target_for_test(1_000_000_000, 100_000_000);
    let second = cubic.cubic_target_for_test(2_000_000_000, 100_000_000);

    assert!(first > 0);
    assert!(second > first);
    assert!(second < 100 * CUBIC_WINDOW_SCALE);
}

#[test]
fn cubic_wide_magnitude_transition_is_byte_identical_on_all_available_backends() {
    // At the original offset W_est wins. Move the same ACK and echo
    // forward by 100 ms to also exercise the wide cubic target with the
    // same RTT sample, K and peak (target = 5_974_933_616).
    for (offset, expected) in [(0, 5_694_537_815), (100_000_000, 5_666_952_431)] {
        let mut image = cubic_wide_magnitude_checkpoint_image();
        image.stop_time_ns += offset;
        image.initial_events[0].key.time_ns += offset;
        let PacketKind::TcpAck(ref mut header) = image.initial_packets[1].kind else {
            unreachable!()
        };
        header.echoed_sent_time_ns += offset;
        validate(&image, Backend::Scalar).expect("wide CUBIC checkpoint should validate");
        let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .expect("wide CUBIC scalar checkpoint should run");
        let TcpCongestionControl::Cubic(after) = diagnostics(&scalar).tcp_transitions[0].after
        else {
            unreachable!()
        };
        assert_eq!(after.cwnd_scaled, expected);
        assert_eq!(after.w_est_scaled, 5_694_537_815);

        let cpu =
            run_cpu_with_observations(&image, None, CpuConfig::default(), ObservationMode::Full)
                .expect("wide CUBIC CPU checkpoint should run");
        assert_eq!(cpu.result, scalar);

        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let metal = run_metal_with_observations(
                &image,
                None,
                MetalConfig::default(),
                ObservationMode::Full,
            )
            .expect("wide CUBIC Metal checkpoint should run");
            assert_device_full_result_eq(&metal.result, &scalar, "wide CUBIC Metal checkpoint");
        }

        #[cfg(feature = "cuda")]
        {
            let cuda = run_cuda_with_observations(
                &image,
                None,
                CudaConfig::default(),
                ObservationMode::Full,
            )
            .expect("wide CUBIC CUDA checkpoint should run");
            assert_device_full_result_eq(&cuda.result, &scalar, "wide CUBIC CUDA checkpoint");
        }
    }
}

#[test]
fn retransmission_timeout_is_a_phase_one_fallback_event() {
    assert_eq!(event_phase(EventKind::RetransmissionTimeout), 1);
    assert_eq!(
        event_fel_class(EventKind::RetransmissionTimeout),
        EventFelClass::FallbackHeap
    );
}

#[test]
fn closed_loop_reno_emits_acks_blocks_and_finishes_with_fresh_payloads() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 4 * MSS);
    validate(&image, Backend::Scalar).expect("TCP scalar image should validate");
    validate(&image, Backend::Cpu { workers: 2 }).expect("TCP CPU image should validate");

    let blocked = run_scalar_with_observations(&image, Some(1), ObservationMode::Full)
        .expect("the source should reach its congestion-window gate");
    assert_eq!(
        blocked.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Blocked
    );

    let run = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("closed-loop Reno should run");
    let generator = run.host_states[0].generators[0];

    assert_eq!(run.summary.received_bytes, 4 * u128::from(MSS));
    assert_eq!(run.summary.feedback_packets, 4);
    assert_eq!(generator.next_emission.status, GeneratorStatus::Finished);
    assert_eq!(generator.feedback.outstanding_bytes, 0);
    assert_eq!(generator.feedback.unacknowledged_bytes, 0);
    assert_eq!(generator.feedback.arrivals, 4);
    assert_eq!(
        run.observed_packets
            .iter()
            .filter(|packet| matches!(packet.kind, PacketKind::TcpData(_)))
            .map(|packet| packet.id)
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        4,
        "every transmission attempt consumes a distinct PayloadId"
    );
}

#[test]
fn scalar_rounds_and_cpu_are_byte_identical_for_reno_and_cubic() {
    for control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
    ] {
        let image = tcp_image(control, 8 * MSS);
        let scalar = run_scalar_rounds_with_observations(&image, None, ObservationMode::Full)
            .expect("scalar rounds should run");
        let cpu = run_cpu_with_observations(
            &image,
            None,
            days_executor::CpuConfig {
                workers: 2,
                ..days_executor::CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .expect("CPU should run");
        assert_eq!(cpu.result, scalar.result);
    }
}

#[test]
fn tcp_cartesian_matrix_is_byte_identical_across_all_available_backends() {
    let disciplines = [
        ("FIFO", SchedulerKind::Fifo, 0),
        ("TailDrop", SchedulerKind::Fifo, 1),
        ("SP", SchedulerKind::static_priority(vec![1]), 0),
        ("WFQ", SchedulerKind::weighted_fair_queue(vec![1]), 0),
    ];
    let mut comparisons = 0;
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    let mut metal_comparisons = 0;
    #[cfg(feature = "cuda")]
    let mut cuda_comparisons = 0;
    for control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
    ] {
        for (discipline, scheduler, capacity) in &disciplines {
            let image = switched_tcp_image(control, scheduler.clone(), *capacity);
            let partial_horizon = Some(2_000);
            let full = run_scalar_with_observations(&image, None, ObservationMode::Full)
                .unwrap_or_else(|error| panic!("{discipline} scalar full failed: {error}"));
            if matches!(control, TcpCongestionControl::Cubic(_)) {
                assert!(
                    diagnostics(&full).tcp_transitions.iter().any(|record| {
                        matches!(record.after, TcpCongestionControl::Cubic(_))
                            && record.after.phase() == TcpPhase::CongestionAvoidance
                    }),
                    "the shared CUBIC fixture must exercise congestion avoidance"
                );
            }
            let partial =
                run_scalar_with_observations(&image, partial_horizon, ObservationMode::Full)
                    .unwrap_or_else(|error| panic!("{discipline} scalar partial failed: {error}"));
            for partition in [
                StaticPartitionPolicy::Modulo,
                StaticPartitionPolicy::RouteLoad,
            ] {
                for workers in [1, 2, 4] {
                    for (horizon, expected) in [(None, &full), (partial_horizon, &partial)] {
                        let actual = run_cpu_with_observations(
                            &image,
                            horizon,
                            CpuConfig {
                                workers,
                                static_partition: partition,
                                ..CpuConfig::default()
                            },
                            ObservationMode::Full,
                        )
                        .unwrap_or_else(|error| {
                            panic!(
                                "{} {discipline} {partition:?}/{workers}/{horizon:?} failed: {error}",
                                control.label()
                            )
                        });
                        assert_eq!(
                            &actual.result,
                            expected,
                            "{} {discipline} {partition:?}/{workers}/{horizon:?}",
                            control.label()
                        );
                        comparisons += 1;
                    }
                }
            }
            if matches!(scheduler, SchedulerKind::WeightedFairQueue(_)) {
                wfq::assert_host_only(&image);
                continue;
            }
            #[cfg(all(feature = "metal", target_vendor = "apple"))]
            for streams_enabled in [false, true] {
                for round_threads_per_threadgroup in [32, 256] {
                    for (horizon, expected) in [(None, &full), (partial_horizon, &partial)] {
                        validate(&image, Backend::Metal).unwrap_or_else(|error| {
                            panic!(
                                "{} {discipline} Metal validation failed: {error}",
                                control.label()
                            )
                        });
                        let actual = run_metal_with_observations(
                            &image,
                            horizon,
                            MetalConfig {
                                streams_enabled,
                                round_threads_per_threadgroup,
                                ..MetalConfig::default()
                            },
                            ObservationMode::Full,
                        )
                        .unwrap_or_else(|error| {
                            panic!(
                                "{} {discipline} Metal streams={streams_enabled}/geometry={round_threads_per_threadgroup}/{horizon:?} failed: {error}",
                                control.label()
                            )
                        });
                        assert_device_full_result_eq(
                            &actual.result,
                            expected,
                            &format!(
                                "{} {discipline} Metal streams={streams_enabled}/geometry={round_threads_per_threadgroup}/{horizon:?}",
                                control.label()
                            ),
                        );
                        metal_comparisons += 1;
                    }
                }
            }
            #[cfg(feature = "cuda")]
            for streams_enabled in [false, true] {
                for round_threads_per_block in [32, 256] {
                    for (horizon, expected) in [(None, &full), (partial_horizon, &partial)] {
                        validate(&image, Backend::Cuda).unwrap_or_else(|error| {
                            panic!(
                                "{} {discipline} CUDA validation failed: {error}",
                                control.label()
                            )
                        });
                        let actual = run_cuda_with_observations(
                            &image,
                            horizon,
                            CudaConfig {
                                streams_enabled,
                                round_threads_per_block,
                                ..CudaConfig::default()
                            },
                            ObservationMode::Full,
                        )
                        .unwrap_or_else(|error| {
                            panic!(
                                "{} {discipline} CUDA streams={streams_enabled}/geometry={round_threads_per_block}/{horizon:?} failed: {error}",
                                control.label()
                            )
                        });
                        assert_device_full_result_eq(
                            &actual.result,
                            expected,
                            &format!(
                                "{} {discipline} CUDA streams={streams_enabled}/geometry={round_threads_per_block}/{horizon:?}",
                                control.label()
                            ),
                        );
                        cuda_comparisons += 1;
                    }
                }
            }
        }
    }
    assert_eq!(comparisons, 2 * 4 * 2 * 3 * 2);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_eq!(metal_comparisons, 2 * 3 * 2 * 2 * 2);
    #[cfg(feature = "cuda")]
    assert_eq!(cuda_comparisons, 2 * 3 * 2 * 2 * 2);
}

#[test]
fn tcp_device_semantic_gap_probes_are_byte_identical() {
    const PROBE_COMPARISONS_PER_BACKEND: usize = 3;

    let partial_ack = tcp_ack_burst_image(TcpCongestionControl::reno(MSS), 4 * MSS, &[1; 7]);

    let mut maximum_timer_generation = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    maximum_timer_generation.stop_time_ns = 0;
    let FlowGeneratorKind::Tcp(ref mut tcp) =
        maximum_timer_generation.host_states[0].generators[0].kind
    else {
        unreachable!()
    };
    tcp.timer_generation = u64::MAX - 1;

    let mut maximum_rto = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    maximum_rto.stop_time_ns = 1;
    let generator = &mut maximum_rto.host_states[0].generators[0];
    generator.next_emission.departure_time_ns = 1;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.rto_ns = u64::MAX - maximum_rto.stop_time_ns - maximum_rto.links[0].delay_ns(MSS).unwrap();
    let PacketKind::TcpData(ref mut header) = maximum_rto.initial_packets[0].kind else {
        unreachable!()
    };
    header.sent_time_ns = 1;
    maximum_rto.initial_events[0].key.time_ns = 1;

    let probes = [
        ("partial cumulative ACK remainder", partial_ack),
        ("maximum timer generation", maximum_timer_generation),
        ("maximum accepted RTO", maximum_rto),
    ];
    let mut cpu_comparisons = 0;
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    let mut metal_comparisons = 0;
    #[cfg(feature = "cuda")]
    let mut cuda_comparisons = 0;

    for (name, image) in probes {
        validate(&image, Backend::Scalar)
            .unwrap_or_else(|error| panic!("{name} Scalar validation failed: {error}"));
        validate(&image, Backend::Cpu { workers: 2 })
            .unwrap_or_else(|error| panic!("{name} CPU validation failed: {error}"));
        let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .unwrap_or_else(|error| panic!("{name} Scalar execution failed: {error}"));
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers: 2,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("{name} CPU execution failed: {error}"));
        assert_eq!(cpu.result, scalar, "{name} Scalar/CPU byte identity");
        cpu_comparisons += 1;

        if name == "partial cumulative ACK remainder" {
            let retransmission = scalar
                .observed_packets
                .iter()
                .find(|packet| {
                    matches!(
                        packet.kind,
                        PacketKind::TcpData(header)
                            if header.retransmission && header.sequence == 1
                    )
                })
                .expect("partial cumulative ACK must retransmit the unacknowledged remainder");
            assert_eq!(retransmission.size_bytes, MSS - 1);
        }

        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            validate(&image, Backend::Metal)
                .unwrap_or_else(|error| panic!("{name} Metal validation failed: {error}"));
            let metal = run_metal_with_observations(
                &image,
                None,
                MetalConfig::default(),
                ObservationMode::Full,
            )
            .unwrap_or_else(|error| panic!("{name} Metal execution failed: {error}"));
            assert_device_full_result_eq(
                &metal.result,
                &scalar,
                &format!("{name} Scalar/Metal byte identity"),
            );
            metal_comparisons += 1;
        }

        #[cfg(feature = "cuda")]
        {
            validate(&image, Backend::Cuda)
                .unwrap_or_else(|error| panic!("{name} CUDA validation failed: {error}"));
            let cuda = run_cuda_with_observations(
                &image,
                None,
                CudaConfig::default(),
                ObservationMode::Full,
            )
            .unwrap_or_else(|error| panic!("{name} CUDA execution failed: {error}"));
            assert_device_full_result_eq(
                &cuda.result,
                &scalar,
                &format!("{name} Scalar/CUDA byte identity"),
            );
            cuda_comparisons += 1;
        }
    }

    assert_eq!(cpu_comparisons, PROBE_COMPARISONS_PER_BACKEND);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_eq!(metal_comparisons, PROBE_COMPARISONS_PER_BACKEND);
    #[cfg(feature = "cuda")]
    assert_eq!(cuda_comparisons, PROBE_COMPARISONS_PER_BACKEND);
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_tcp_reno_and_cubic_literal_smoke_is_byte_identical() {
    for control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
    ] {
        let image = tcp_image(control, 2 * MSS);
        let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .expect("scalar TCP smoke must run");
        let metal = run_metal_with_observations(
            &image,
            None,
            MetalConfig::default(),
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("Metal {} TCP smoke failed: {error}", control.label()));
        assert_device_full_result_eq(
            &metal.result,
            &scalar,
            &format!("Metal {} TCP smoke", control.label()),
        );
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_tcp_ledger_capacity_retry_is_typed_and_byte_identical() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar TCP ledger retry oracle must run");
    let capacity_caps = DeviceCapacityCaps {
        tcp_ledger_segments_per_flow: Some(0),
        ..DeviceCapacityCaps::default()
    };

    let strict_error = run_metal_with_observations(
        &image,
        None,
        MetalConfig {
            capacity_caps,
            max_capacity_retries: 0,
            ..MetalConfig::default()
        },
        ObservationMode::Full,
    )
    .expect_err("under-capped TCP ledger must fail in strict mode");
    assert_eq!(
        strict_error,
        MetalError::CapacityExceeded {
            arena: MetalArena::TcpSegmentLedger,
            node: None,
            flow: Some(FLOW),
            stream: None,
            // The zero cap retains the one segment already resident in the image.
            capacity: 1,
            demand: 2,
        }
    );

    let recovered = run_metal_with_observations(
        &image,
        None,
        MetalConfig {
            capacity_caps,
            ..MetalConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("adaptive TCP ledger growth must restart from the immutable image");
    assert_device_full_result_eq(
        &recovered.result,
        &scalar,
        "capacity-retried Metal TCP ledger run",
    );

    let [retry] = recovered.capacity_retry_trace.as_slice() else {
        panic!(
            "expected one TCP ledger retry, got {:?}",
            recovered.capacity_retry_trace
        );
    };
    assert_eq!(retry.retry, 1);
    assert_eq!(retry.arena, MetalArena::TcpSegmentLedger);
    assert_eq!(retry.node, None);
    assert_eq!(retry.flow, Some(FLOW));
    assert_eq!(retry.capacity, 1);
    assert_eq!(retry.demand, 2);
    // The seeded segment sets the occupancy high-water mark to one record.
    // The replacement ledger holds `8 * high_water + 8` records.
    assert_eq!(retry.grown_capacity, 16);
}

/// Capacity overrides change allocation only, not Metal retry semantics or the decoded result.
#[cfg(all(feature = "metal-test-hooks", target_vendor = "apple"))]
#[test]
fn metal_ledger_retry_is_semantic_at_inflated_capacity() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar TCP ledger retry oracle must run");
    let capacity_caps = DeviceCapacityCaps {
        tcp_ledger_segments_per_flow: Some(0),
        ..DeviceCapacityCaps::default()
    };

    let arm = |inflate: Option<usize>| {
        let strict_error = run_metal_with_observations(
            &image,
            None,
            MetalConfig {
                capacity_caps,
                max_capacity_retries: 0,
                max_fel_events_per_lp: inflate,
                max_queue_packets_per_lp: inflate,
                ..MetalConfig::default()
            },
            ObservationMode::Full,
        )
        .expect_err("under-capped TCP ledger must fail in strict mode");

        let recovered = run_metal_with_observations(
            &image,
            None,
            MetalConfig {
                capacity_caps,
                max_fel_events_per_lp: inflate,
                max_queue_packets_per_lp: inflate,
                ..MetalConfig::default()
            },
            ObservationMode::Full,
        )
        .expect("adaptive TCP ledger growth must restart from the immutable image");
        (strict_error, recovered)
    };

    let (strict_error, recovered) = arm(None);
    let (_, large_run) = arm(Some(8_192));

    assert!(
        matches!(
            strict_error,
            MetalError::CapacityExceeded {
                arena: MetalArena::TcpSegmentLedger,
                ..
            }
        ),
        "the screen must still produce the typed ledger fault, got {strict_error:?}"
    );
    assert_device_full_result_eq(&recovered.result, &scalar, "Metal TCP ledger retry run");
    assert_device_full_result_eq(
        &large_run.result,
        &scalar,
        "Metal TCP ledger retry run at the inflated plan size",
    );
    let [retry] = recovered.capacity_retry_trace.as_slice() else {
        panic!(
            "expected one TCP ledger retry, got {:?}",
            recovered.capacity_retry_trace
        );
    };
    assert_eq!(retry.arena, MetalArena::TcpSegmentLedger);
    assert_eq!(retry.flow, Some(FLOW));
    assert_eq!(retry.grown_capacity, 16);
}

/// Capacity overrides change allocation only, not CUDA retry semantics or the decoded result.
#[cfg(feature = "cuda-test-hooks")]
#[test]
fn cuda_ledger_retry_is_semantic_at_inflated_capacity() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar TCP ledger retry oracle must run");
    let capacity_caps = DeviceCapacityCaps {
        tcp_ledger_segments_per_flow: Some(0),
        ..DeviceCapacityCaps::default()
    };

    let arm = |inflate: Option<usize>| {
        let strict_error = run_cuda_with_observations(
            &image,
            None,
            CudaConfig {
                capacity_caps,
                max_capacity_retries: 0,
                max_fel_events_per_lp: inflate,
                max_queue_packets_per_lp: inflate,
                ..CudaConfig::default()
            },
            ObservationMode::Full,
        )
        .expect_err("under-capped TCP ledger must fail in strict mode");

        let recovered = run_cuda_with_observations(
            &image,
            None,
            CudaConfig {
                capacity_caps,
                max_fel_events_per_lp: inflate,
                max_queue_packets_per_lp: inflate,
                ..CudaConfig::default()
            },
            ObservationMode::Full,
        )
        .expect("adaptive TCP ledger growth must restart from the immutable image");
        (strict_error, recovered)
    };

    let (strict_error, recovered) = arm(None);
    let (_, large_run) = arm(Some(8_192));

    assert!(
        matches!(
            strict_error,
            CudaError::CapacityExceeded {
                arena: CudaArena::TcpSegmentLedger,
                ..
            }
        ),
        "the screen must still produce the typed ledger fault, got {strict_error:?}"
    );
    assert_device_full_result_eq(&recovered.result, &scalar, "CUDA TCP ledger retry run");
    assert_device_full_result_eq(
        &large_run.result,
        &scalar,
        "CUDA TCP ledger retry run at the inflated plan size",
    );
    let [retry] = recovered.capacity_retry_trace.as_slice() else {
        panic!(
            "expected one TCP ledger retry, got {:?}",
            recovered.capacity_retry_trace
        );
    };
    assert_eq!(retry.arena, CudaArena::TcpSegmentLedger);
    assert_eq!(retry.flow, Some(FLOW));
    assert_eq!(retry.grown_capacity, 16);
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_tcp_ledger_capacity_retry_is_typed_and_byte_identical() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar TCP ledger retry oracle must run");
    let capacity_caps = DeviceCapacityCaps {
        tcp_ledger_segments_per_flow: Some(0),
        ..DeviceCapacityCaps::default()
    };

    let strict_error = run_cuda_with_observations(
        &image,
        None,
        CudaConfig {
            capacity_caps,
            max_capacity_retries: 0,
            ..CudaConfig::default()
        },
        ObservationMode::Full,
    )
    .expect_err("under-capped TCP ledger must fail in strict mode");
    assert_eq!(
        strict_error,
        CudaError::CapacityExceeded {
            arena: CudaArena::TcpSegmentLedger,
            node: None,
            flow: Some(FLOW),
            stream: None,
            // The zero cap retains the one segment already resident in the image.
            capacity: 1,
            demand: 2,
        }
    );

    let recovered = run_cuda_with_observations(
        &image,
        None,
        CudaConfig {
            capacity_caps,
            ..CudaConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("adaptive TCP ledger growth must restart from the immutable image");
    assert_device_full_result_eq(
        &recovered.result,
        &scalar,
        "capacity-retried CUDA TCP ledger run",
    );

    let [retry] = recovered.capacity_retry_trace.as_slice() else {
        panic!(
            "expected one TCP ledger retry, got {:?}",
            recovered.capacity_retry_trace
        );
    };
    assert_eq!(retry.retry, 1);
    assert_eq!(retry.arena, CudaArena::TcpSegmentLedger);
    assert_eq!(retry.node, None);
    assert_eq!(retry.flow, Some(FLOW));
    assert_eq!(retry.capacity, 1);
    assert_eq!(retry.demand, 2);
    // The seeded segment sets the occupancy high-water mark to one record.
    // The replacement ledger holds `8 * high_water + 8` records.
    assert_eq!(retry.grown_capacity, 16);
}

/// Both flows exhaust their ledgers. Growing only the first flow to fault would require
/// two retries here. The fault reports every flow's peak occupancy so one replacement
/// plan can size both ledgers.
#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_tcp_ledger_occupancy_vector_sizes_every_flow_in_one_replan() {
    let image = tcp_two_flow_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar two-flow ledger oracle must run");
    let capacity_caps = DeviceCapacityCaps {
        tcp_ledger_segments_per_flow: Some(0),
        ..DeviceCapacityCaps::default()
    };

    let strict_error = run_metal_with_observations(
        &image,
        None,
        MetalConfig {
            capacity_caps,
            max_capacity_retries: 0,
            ..MetalConfig::default()
        },
        ObservationMode::Full,
    )
    .expect_err("under-capped TCP ledgers must fail in strict mode");
    let MetalError::CapacityExceeded { arena, flow, .. } = strict_error else {
        panic!("expected a typed ledger capacity fault, got {strict_error:?}");
    };
    assert_eq!(arena, MetalArena::TcpSegmentLedger);
    assert!(
        matches!(flow, Some(FlowId(0)) | Some(FlowId(1))),
        "the fault must still name a flow, got {flow:?}"
    );

    let recovered = run_metal_with_observations(
        &image,
        None,
        MetalConfig {
            capacity_caps,
            max_capacity_retries: 1,
            ..MetalConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("one vector-informed replan must size BOTH flows");
    assert_device_full_result_eq(
        &recovered.result,
        &scalar,
        "vector-retried Metal two-flow TCP ledger run",
    );

    let [retry] = recovered.capacity_retry_trace.as_slice() else {
        panic!(
            "the vector must collapse the chain to one retry, got {:?}",
            recovered.capacity_retry_trace
        );
    };
    assert_eq!(retry.retry, 1);
    assert_eq!(retry.arena, MetalArena::TcpSegmentLedger);
    assert_eq!(retry.capacity, 1);
    assert_eq!(retry.demand, 2);
    assert_eq!(retry.grown_capacity, 16);
}

/// CUDA must also size both ledgers from the per-flow occupancy vector in one retry.
#[cfg(feature = "cuda")]
#[test]
fn cuda_tcp_ledger_occupancy_vector_sizes_every_flow_in_one_replan() {
    let image = tcp_two_flow_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar two-flow ledger oracle must run");
    let capacity_caps = DeviceCapacityCaps {
        tcp_ledger_segments_per_flow: Some(0),
        ..DeviceCapacityCaps::default()
    };

    let strict_error = run_cuda_with_observations(
        &image,
        None,
        CudaConfig {
            capacity_caps,
            max_capacity_retries: 0,
            ..CudaConfig::default()
        },
        ObservationMode::Full,
    )
    .expect_err("under-capped TCP ledgers must fail in strict mode");
    let CudaError::CapacityExceeded { arena, flow, .. } = strict_error else {
        panic!("expected a typed ledger capacity fault, got {strict_error:?}");
    };
    assert_eq!(arena, CudaArena::TcpSegmentLedger);
    assert!(
        matches!(flow, Some(FlowId(0)) | Some(FlowId(1))),
        "the fault must still name a flow, got {flow:?}"
    );

    let recovered = run_cuda_with_observations(
        &image,
        None,
        CudaConfig {
            capacity_caps,
            max_capacity_retries: 1,
            ..CudaConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("one vector-informed replan must size BOTH flows");
    assert_device_full_result_eq(
        &recovered.result,
        &scalar,
        "vector-retried CUDA two-flow TCP ledger run",
    );

    let [retry] = recovered.capacity_retry_trace.as_slice() else {
        panic!(
            "the vector must collapse the chain to one retry, got {:?}",
            recovered.capacity_retry_trace
        );
    };
    assert_eq!(retry.retry, 1);
    assert_eq!(retry.arena, CudaArena::TcpSegmentLedger);
    assert_eq!(retry.capacity, 1);
    assert_eq!(retry.demand, 2);
    assert_eq!(retry.grown_capacity, 16);
}

/// Both ledgers overflow on the cold run. Reusing its [`CapacityWarmStart`] must let
/// Metal finish with a zero retry budget and reproduce the same capacity snapshot.
/// The complete state must match both the cold run and the Scalar oracle.
#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_capacity_warm_start_plans_the_converged_capacity_in_one_attempt() {
    let image = tcp_two_flow_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar two-flow ledger oracle must run");
    let config = MetalConfig {
        capacity_caps: DeviceCapacityCaps {
            tcp_ledger_segments_per_flow: Some(0),
            ..DeviceCapacityCaps::default()
        },
        ..MetalConfig::default()
    };
    let executor = MetalExecutor::new().expect("Metal executor must initialize");

    let cold = executor
        .run_with_observations(&image, None, config, ObservationMode::Full)
        .expect("the cold run must converge through its retry chain");
    assert!(
        !cold.capacity_retry_trace.is_empty(),
        "the fixture must actually discard an attempt, otherwise the test proves nothing"
    );
    assert!(
        !cold.capacity_warm_start.is_empty(),
        "a converged run must emit the capacity it converged on"
    );

    let warm = executor
        .run_with_observations_warm_started(
            &image,
            None,
            MetalConfig {
                max_capacity_retries: 0,
                ..config
            },
            ObservationMode::Full,
            &cold.capacity_warm_start,
        )
        .expect("the warm start must plan right on the FIRST attempt, under a zero retry budget");

    assert!(warm.capacity_retry_trace.is_empty());
    assert_eq!(
        warm.result, cold.result,
        "the warm-started run must reproduce the cold run's complete state byte for byte"
    );
    assert_device_full_result_eq(
        &warm.result,
        &scalar,
        "warm-started Metal two-flow TCP ledger",
    );
    assert_eq!(
        warm.channel_stream_capacity_distribution,
        cold.channel_stream_capacity_distribution
    );
    assert_eq!(
        (warm.rounds, warm.transitions),
        (cold.rounds, cold.transitions)
    );
    assert_eq!(
        warm.capacity_warm_start, cold.capacity_warm_start,
        "the snapshot must be a fixed point: replaying it re-derives it"
    );
    // And the default hint is exactly the stock path: same result, same chain, same snapshot.
    let stock = executor
        .run_with_observations_warm_started(
            &image,
            None,
            config,
            ObservationMode::Full,
            &CapacityWarmStart::default(),
        )
        .expect("an empty warm start must behave exactly like the stock entry point");
    assert_eq!(stock.result, cold.result);
    assert_eq!(stock.capacity_retry_trace, cold.capacity_retry_trace);
    assert_eq!(stock.capacity_warm_start, cold.capacity_warm_start);
}

/// The CUDA sibling of [`metal_capacity_warm_start_plans_the_converged_capacity_in_one_attempt`].
#[cfg(feature = "cuda")]
#[test]
fn cuda_capacity_warm_start_plans_the_converged_capacity_in_one_attempt() {
    let image = tcp_two_flow_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("scalar two-flow ledger oracle must run");
    let config = CudaConfig {
        capacity_caps: DeviceCapacityCaps {
            tcp_ledger_segments_per_flow: Some(0),
            ..DeviceCapacityCaps::default()
        },
        ..CudaConfig::default()
    };
    let executor = CudaExecutor::new().expect("CUDA executor must initialize");

    let cold = executor
        .run_with_observations(&image, None, config, ObservationMode::Full)
        .expect("the cold run must converge through its retry chain");
    assert!(
        !cold.capacity_retry_trace.is_empty(),
        "the fixture must actually discard an attempt, otherwise the test proves nothing"
    );
    assert!(
        !cold.capacity_warm_start.is_empty(),
        "a converged run must emit the capacity it converged on"
    );

    let warm = executor
        .run_with_observations_warm_started(
            &image,
            None,
            CudaConfig {
                max_capacity_retries: 0,
                ..config
            },
            ObservationMode::Full,
            &cold.capacity_warm_start,
        )
        .expect("the warm start must plan right on the FIRST attempt, under a zero retry budget");

    assert!(warm.capacity_retry_trace.is_empty());
    assert_eq!(
        warm.result, cold.result,
        "the warm-started run must reproduce the cold run's complete state byte for byte"
    );
    assert_device_full_result_eq(
        &warm.result,
        &scalar,
        "warm-started CUDA two-flow TCP ledger",
    );
    assert_eq!(
        warm.channel_stream_capacity_distribution,
        cold.channel_stream_capacity_distribution
    );
    assert_eq!(
        (warm.rounds, warm.transitions),
        (cold.rounds, cold.transitions)
    );
    assert_eq!(
        warm.capacity_warm_start, cold.capacity_warm_start,
        "the snapshot must be a fixed point: replaying it re-derives it"
    );
    let stock = executor
        .run_with_observations_warm_started(
            &image,
            None,
            config,
            ObservationMode::Full,
            &CapacityWarmStart::default(),
        )
        .expect("an empty warm start must behave exactly like the stock entry point");
    assert_eq!(stock.result, cold.result);
    assert_eq!(stock.capacity_retry_trace, cold.capacity_retry_trace);
    assert_eq!(stock.capacity_warm_start, cold.capacity_warm_start);
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_tcp_timer_checkpoint_is_byte_identical() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let prefix = run_scalar_with_observations(&image, Some(1), ObservationMode::Full)
        .expect("scalar TCP prefix must run");
    let checkpoint = checkpoint_image(&image, &prefix);
    let scalar = run_scalar_with_observations(&checkpoint, None, ObservationMode::Full)
        .expect("scalar timer checkpoint must resume");
    let metal = run_metal_with_observations(
        &checkpoint,
        None,
        MetalConfig::default(),
        ObservationMode::Full,
    )
    .expect("Metal timer checkpoint must resume");
    assert_device_full_result_eq(&metal.result, &scalar, "Metal timer checkpoint");
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_tcp_timer_checkpoint_is_byte_identical() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let prefix = run_scalar_with_observations(&image, Some(1), ObservationMode::Full)
        .expect("scalar TCP prefix must run");
    let checkpoint = checkpoint_image(&image, &prefix);
    let scalar = run_scalar_with_observations(&checkpoint, None, ObservationMode::Full)
        .expect("scalar timer checkpoint must resume");
    let cuda = run_cuda_with_observations(
        &checkpoint,
        None,
        CudaConfig::default(),
        ObservationMode::Full,
    )
    .expect("CUDA timer checkpoint must resume");
    assert_device_full_result_eq(&cuda.result, &scalar, "CUDA timer checkpoint");
}

#[test]
fn stale_different_timer_checkpoint_is_byte_identical_on_all_available_backends() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 4 * MSS);
    let prefix = run_scalar_with_observations(&image, Some(1), ObservationMode::Full)
        .expect("scalar TCP prefix must run");
    let mut checkpoint = checkpoint_image(&image, &prefix);
    let state = &mut checkpoint.host_states[0];
    let FlowGeneratorKind::Tcp(ref mut tcp) = state.generators[0].kind else {
        unreachable!()
    };
    let live_timer = tcp
        .active_timer
        .expect("blocked sender has an active timer");
    let stale_attempt = FIRST;
    assert_ne!(stale_attempt, live_timer.attempt);
    let stale_deadline = live_timer
        .deadline_ns
        .checked_sub(1)
        .expect("fixture timer deadline follows the stale event");

    let mut stale_event = checkpoint
        .initial_events
        .iter()
        .copied()
        .find(|event| {
            event.kind == EventKind::RetransmissionTimeout
                && event.payload == live_timer.attempt
                && event.key.time_ns == live_timer.deadline_ns
        })
        .expect("checkpoint contains the live timer event");
    stale_event.key.time_ns = stale_deadline;
    stale_event.key.origin_seq = state.next_origin_seq;
    stale_event.payload = stale_attempt;
    state.next_origin_seq += 1;
    checkpoint.initial_events.push(stale_event);
    checkpoint
        .initial_events
        .sort_unstable_by_key(|event| event.key);

    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        validate(&checkpoint, backend)
            .unwrap_or_else(|error| panic!("{backend} must accept a stale timer: {error}"));
    }

    let scalar = run_scalar_with_observations(&checkpoint, None, ObservationMode::Full)
        .expect("scalar stale-timer checkpoint must resume");
    let cpu = run_cpu_with_observations(
        &checkpoint,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU stale-timer checkpoint must resume");
    assert_eq!(cpu.result, scalar, "stale-timer Scalar/CPU identity");

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let metal = run_metal_with_observations(
            &checkpoint,
            None,
            MetalConfig::default(),
            ObservationMode::Full,
        )
        .expect("Metal stale-timer checkpoint must resume");
        assert_device_full_result_eq(&metal.result, &scalar, "stale-timer Scalar/Metal identity");
    }

    #[cfg(feature = "cuda")]
    {
        let cuda = run_cuda_with_observations(
            &checkpoint,
            None,
            CudaConfig::default(),
            ObservationMode::Full,
        )
        .expect("CUDA stale-timer checkpoint must resume");
        assert_device_full_result_eq(&cuda.result, &scalar, "stale-timer Scalar/CUDA identity");
    }
}

/// An imported checkpoint can contain an unowned timeout whose attempt packet
/// has already been reclaimed. Inject one to exercise validation of older images.
fn scalar_checkpoint_with_reclaimed_stale_rto_payload(
    exclusive_horizon_ns: u64,
) -> SimulationImage {
    let image = switched_tcp_image(TcpCongestionControl::reno(MSS), SchedulerKind::Fifo, 1);
    let prefix =
        run_scalar_with_observations(&image, Some(exclusive_horizon_ns), ObservationMode::Summary)
            .expect("Scalar must run the prefix for the stale RTO checkpoint");
    let mut checkpoint = checkpoint_image(&image, &prefix);
    // Execution removes superseded timers before the checkpoint.
    assert_eq!(
        packetless_rto_count(&checkpoint),
        0,
        "execution must not retain a superseded RTO after reclaiming its attempt packet"
    );
    let live = checkpoint
        .initial_events
        .iter()
        .copied()
        .find(|event| event.kind == EventKind::RetransmissionTimeout)
        .expect("the prefix checkpoint must contain a live RTO");
    let state = &mut checkpoint.host_states[SOURCE.0 as usize];
    let mut residue = live;
    residue.key.time_ns = live
        .key
        .time_ns
        .checked_sub(1)
        .expect("the live RTO deadline must be after time zero");
    residue.key.origin_seq = state.next_origin_seq;
    residue.payload = PayloadId(
        checkpoint
            .initial_packets
            .iter()
            .map(|packet| packet.id.0)
            .max()
            .unwrap_or_default()
            + 1,
    );
    state.next_origin_seq = state
        .next_origin_seq
        .checked_add(1)
        .expect("the checkpoint needs an origin sequence for the stale RTO");
    checkpoint.initial_events.push(residue);
    checkpoint
        .initial_events
        .sort_unstable_by_key(|event| event.key);
    assert_eq!(
        packetless_rto_count(&checkpoint),
        1,
        "the checkpoint must carry exactly one packetless stale RTO"
    );
    validate(&checkpoint, Backend::Scalar).expect("Scalar must accept its own checkpoint");

    checkpoint
}

fn packetless_rto_count(image: &SimulationImage) -> usize {
    image
        .initial_events
        .iter()
        .filter(|event| {
            event.kind == EventKind::RetransmissionTimeout
                && !image
                    .initial_packets
                    .iter()
                    .any(|packet| packet.id == event.payload)
        })
        .count()
}

fn validate_stale_rto_checkpoint_on_devices(checkpoint: &SimulationImage, case: &str) {
    for backend in [Backend::Metal, Backend::Cuda] {
        validate(checkpoint, backend)
            .unwrap_or_else(|error| panic!("{backend} must accept {case}: {error}"));
    }
}

fn reclaimed_stale_rto(checkpoint: &SimulationImage) -> Event {
    checkpoint
        .initial_events
        .iter()
        .copied()
        .find(|event| {
            event.kind == EventKind::RetransmissionTimeout
                && !checkpoint
                    .initial_packets
                    .iter()
                    .any(|packet| packet.id == event.payload)
        })
        .expect("the checkpoint must retain its packetless stale RTO")
}

#[test]
fn device_validators_accept_scalar_checkpoint_with_reclaimed_stale_rto_payload() {
    let checkpoint = scalar_checkpoint_with_reclaimed_stale_rto_payload(10_000);
    validate_stale_rto_checkpoint_on_devices(&checkpoint, "a packetless stale RTO checkpoint");
}

#[test]
fn device_validators_accept_stale_rto_horizon_multiplicity_and_resident_boundaries() {
    let checkpoint = scalar_checkpoint_with_reclaimed_stale_rto_payload(10_000);
    let stale_rto = reclaimed_stale_rto(&checkpoint);
    let forward_resident = scalar_checkpoint_with_reclaimed_stale_rto_payload(911);
    assert!(
        forward_resident
            .initial_packets
            .iter()
            .filter(|packet| matches!(packet.kind, PacketKind::TcpData(_)))
            .any(|packet| {
                forward_resident.host_states.iter().any(|state| {
                    state.in_service == Some(packet.id) || state.queue.contains(&packet.id)
                }) || forward_resident.switch_states.iter().any(|state| {
                    state.queues.iter().any(|queue| {
                        queue.in_service == Some(packet.id) || queue.queue.contains(&packet.id)
                    })
                }) || forward_resident.initial_events.iter().any(|event| {
                    event.kind != EventKind::RetransmissionTimeout && event.payload == packet.id
                })
            }),
        "the stale RTO must coexist with positioned forward-route data"
    );
    let reverse_resident = scalar_checkpoint_with_reclaimed_stale_rto_payload(1_272);
    assert!(
        reverse_resident
            .initial_packets
            .iter()
            .filter(|packet| matches!(packet.kind, PacketKind::TcpAck(_)))
            .any(|packet| {
                reverse_resident.host_states.iter().any(|state| {
                    state.in_service == Some(packet.id) || state.queue.contains(&packet.id)
                }) || reverse_resident.switch_states.iter().any(|state| {
                    state.queues.iter().any(|queue| {
                        queue.in_service == Some(packet.id) || queue.queue.contains(&packet.id)
                    })
                }) || reverse_resident.initial_events.iter().any(|event| {
                    event.kind != EventKind::RetransmissionTimeout && event.payload == packet.id
                })
            }),
        "the stale RTO must coexist with a positioned reverse-route ACK: packets={:?}, events={:?}",
        reverse_resident.initial_packets,
        reverse_resident.initial_events
    );

    let mut at_exclusive_horizon = checkpoint.clone();
    at_exclusive_horizon.stop_time_ns = stale_rto
        .key
        .time_ns
        .checked_sub(1)
        .expect("the stale RTO deadline must be after time zero");

    let mut past_exclusive_horizon = checkpoint.clone();
    past_exclusive_horizon.stop_time_ns = stale_rto
        .key
        .time_ns
        .checked_sub(2)
        .expect("the stale RTO deadline must be at least 2 ns");

    let mut inside_horizon = checkpoint.clone();
    inside_horizon.stop_time_ns = stale_rto.key.time_ns;

    let mut multiple_rtos = checkpoint.clone();
    let source_state = &mut multiple_rtos.host_states[SOURCE.0 as usize];
    let mut second_stale_rto = stale_rto;
    second_stale_rto.key.time_ns = second_stale_rto
        .key
        .time_ns
        .checked_add(1)
        .expect("the second stale RTO must fit 1 ns after the first");
    second_stale_rto.key.origin_seq = source_state.next_origin_seq;
    source_state.next_origin_seq = source_state
        .next_origin_seq
        .checked_add(1)
        .expect("small checkpoint leaves origin-sequence capacity");
    multiple_rtos.initial_events.push(second_stale_rto);
    multiple_rtos
        .initial_events
        .sort_unstable_by_key(|event| event.key);
    assert_eq!(
        multiple_rtos
            .initial_events
            .iter()
            .filter(|event| {
                event.kind == EventKind::RetransmissionTimeout
                    && !multiple_rtos
                        .initial_packets
                        .iter()
                        .any(|packet| packet.id == event.payload)
            })
            .count(),
        2
    );

    for (case, variant) in [
        ("a stale RTO inside the run horizon", inside_horizon),
        (
            "a stale RTO at the exact exclusive run horizon",
            at_exclusive_horizon,
        ),
        (
            "a stale RTO past the exclusive run horizon",
            past_exclusive_horizon,
        ),
        ("multiple stale RTOs", multiple_rtos),
        (
            "a stale RTO alongside positioned forward data",
            forward_resident,
        ),
        (
            "a stale RTO alongside a resident reverse ACK",
            reverse_resident,
        ),
    ] {
        validate(&variant, Backend::Scalar)
            .unwrap_or_else(|error| panic!("Scalar must accept {case}: {error}"));
        validate_stale_rto_checkpoint_on_devices(&variant, case);
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_executes_reclaimed_stale_rto_as_a_scalar_identical_noop() {
    let checkpoint = scalar_checkpoint_with_reclaimed_stale_rto_payload(10_000);
    let stale_rto_time = reclaimed_stale_rto(&checkpoint).key.time_ns;
    let exclusive_horizon = stale_rto_time
        .checked_add(1)
        .expect("the exclusive horizon must fit 1 ns after the stale RTO");
    let scalar = run_scalar_with_observations(
        &checkpoint,
        Some(exclusive_horizon),
        ObservationMode::Summary,
    )
    .expect("Scalar must execute the stale RTO as a no-op");
    let metal = run_metal_with_observations(
        &checkpoint,
        Some(exclusive_horizon),
        MetalConfig::default(),
        ObservationMode::Summary,
    )
    .expect("Metal must execute the stale RTO as a no-op");
    assert_eq!(metal.result, scalar);
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_executes_reclaimed_stale_rto_as_a_scalar_identical_noop() {
    let checkpoint = scalar_checkpoint_with_reclaimed_stale_rto_payload(10_000);
    let stale_rto_time = reclaimed_stale_rto(&checkpoint).key.time_ns;
    let exclusive_horizon = stale_rto_time
        .checked_add(1)
        .expect("the exclusive horizon must fit 1 ns after the stale RTO");
    let scalar = run_scalar_with_observations(
        &checkpoint,
        Some(exclusive_horizon),
        ObservationMode::Summary,
    )
    .expect("Scalar must execute the stale RTO as a no-op");
    let cuda = run_cuda_with_observations(
        &checkpoint,
        Some(exclusive_horizon),
        CudaConfig::default(),
        ObservationMode::Summary,
    )
    .expect("CUDA must execute the stale RTO as a no-op");
    assert_eq!(cuda.result, scalar);
}

#[test]
fn device_time_capacity_accepts_a_reachable_short_tcp_tail_without_panicking() {
    let mut image = tcp_image(TcpCongestionControl::reno(u64::MAX), 1);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.mss_bytes = u64::MAX;
    image.links[0].rate_bps = 1;
    image.channels[0] = RemoteChannel::for_packet_link(image.links[0], 1)
        .expect("one-byte tail has a representable link delay");

    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        validate(&image, backend)
            .unwrap_or_else(|error| panic!("{backend} must accept the one-byte TCP tail: {error}"));
    }
}

#[test]
fn tcp_lookahead_admits_one_byte_data_segments_and_forty_byte_acks() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    assert_eq!(image.channels[0].min_delay_ns, 1);
    assert_eq!(image.channels[1].min_delay_ns, 4);

    let run = run_scalar_rounds_with_observations(&image, None, ObservationMode::Full)
        .expect("round execution should run");
    assert_eq!(run.rounds[0].horizon_advance_ns, 1);
}

#[test]
fn sub_mss_final_segment_respects_safe_horizon_and_cpu_byte_identity() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), MSS + 1);
    validate(&image, Backend::Scalar).expect("TCP scalar image should validate");

    let serial = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("serial execution should deliver the one-byte final segment");
    let scalar = run_scalar_rounds_with_observations(&image, None, ObservationMode::Full)
        .expect("safe-horizon scalar execution must admit the one-byte final segment");
    assert_eq!(scalar.result, serial);

    for workers in [1, 2, 4] {
        validate(&image, Backend::Cpu { workers }).expect("TCP CPU image should validate");
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| {
            panic!("safe-horizon CPU execution with {workers} workers failed: {error}")
        });
        assert_eq!(
            cpu.result, serial,
            "CPU byte identity with {workers} workers"
        );
    }

    assert_eq!(serial.summary.received_bytes, u128::from(MSS + 1));
}

#[test]
fn tcp_images_validate_for_device_backends() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 8 * MSS);
    for backend in [Backend::Metal, Backend::Cuda] {
        validate(&image, backend)
            .unwrap_or_else(|error| panic!("{backend} TCP Reno image must validate: {error}"));
    }
}

#[test]
fn dcqcn_cnp_and_non_data_ecn_state_cannot_hide_in_a_tcp_checkpoint() {
    let image = tcp_ack_burst_image(TcpCongestionControl::reno(MSS), MSS, &[MSS]);
    let ack_index = image
        .initial_packets
        .iter()
        .position(|packet| matches!(packet.kind, PacketKind::TcpAck(_)))
        .expect("fixture contains a resident TCP ACK");

    for kind in [
        PacketKind::Feedback,
        PacketKind::TcpAck(TcpAckHeader {
            acknowledgment: 1,
            acknowledged_bytes: 1,
            echoed_sent_time_ns: 0,
        }),
        PacketKind::Pfc(PfcHeader {
            controlled_link: REVERSE,
            priority: 0,
            pause: true,
        }),
        PacketKind::DcqcnCnp(DcqcnCnpHeader {
            trigger_payload: FIRST,
        }),
        PacketKind::RocePacingTimer,
    ] {
        let packet = PacketDescriptor {
            id: PayloadId(99),
            flow: FLOW,
            size_bytes: 64,
            ecn_marked: true,
            kind,
        };
        assert_eq!(packet.ecn_codepoint(), EcnCodepoint::NotEct, "{kind:?}");
    }

    let mut retyped = image.clone();
    let trigger_payload = retyped.initial_packets[0].id;
    retyped.initial_packets[ack_index].kind =
        PacketKind::DcqcnCnp(DcqcnCnpHeader { trigger_payload });
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        let error = validate(&retyped, backend)
            .expect_err("a DCQCN CNP requires a DCQCN generator and the 64-byte contract")
            .to_string();
        assert!(error.contains("DCQCN"), "{backend}: {error}");
    }

    let mut retyped_control = image.clone();
    retyped_control.initial_packets[ack_index].kind = PacketKind::RocePacingTimer;
    retyped_control.initial_packets[ack_index].size_bytes = 0;
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        let error = validate(&retyped_control, backend)
            .expect_err("a timer token requires the queue pair that owns it")
            .to_string();
        assert!(error.contains("queue pair"), "{backend}: {error}");
    }

    let mut orphan_receiver = image.clone();
    orphan_receiver.host_states[1].dcqcn_receivers = Some(Box::new([DcqcnReceiverState {
        flow: FLOW,
        cnp_interval_ns: 1,
        cnp_size_bytes: 64,
        last_cnp_time_ns: None,
    }]));
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        let error = validate(&orphan_receiver, backend)
            .expect_err("DCQCN receiver state requires its DCQCN generator")
            .to_string();
        assert!(error.contains("DCQCN"), "{backend}: {error}");
    }

    let mut marked_ack = image;
    marked_ack.initial_packets[ack_index].ecn_marked = true;
    assert_eq!(
        marked_ack.initial_packets[ack_index].ecn_codepoint(),
        EcnCodepoint::NotEct
    );
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        let error = validate(&marked_ack, backend)
            .expect_err("marked non-data is not a legal checkpoint state")
            .to_string();
        assert!(error.contains("non-data"), "{backend}: {error}");
    }
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn dctcp_device_result(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    let scalar = run_scalar_with_observations(image, cut, ObservationMode::Full).unwrap();
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let metal =
            run_metal_with_observations(image, cut, MetalConfig::default(), ObservationMode::Full)
                .unwrap();
        assert_device_full_result_eq(&metal.result, &scalar, "DCTCP Metal checkpoint");
    }
    #[cfg(feature = "cuda")]
    {
        let cuda =
            run_cuda_with_observations(image, cut, CudaConfig::default(), ObservationMode::Full)
                .unwrap();
        assert_device_full_result_eq(&cuda.result, &scalar, "DCTCP CUDA checkpoint");
    }
    scalar
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
#[test]
fn dctcp_device_cuts_preserve_ece_and_the_open_byte_window() {
    let mut image = switched_tcp_image(TcpCongestionControl::dctcp(MSS), SchedulerKind::Fifo, 64);
    image.flows[0].dctcp = true;
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.total_bytes = 2 * MSS + MSS / 2;
    assert_eq!(
        days_executor::RoundKernel::for_image(&image),
        days_executor::RoundKernel::Mechanisms
    );
    // Mark both full segments. The half-MSS tail will close a partly marked window.
    image.switch_states[0].queues[0].drop_mark = DropMarkPolicy::EcnRamp(EcnRampPolicy {
        capacity_bytes: 65_536,
        kmin_bytes: MSS,
        kmax_bytes: MSS,
        pmax_numerator: 1,
        pmax_denominator: 1,
    });
    for cut in [Some(459), Some(870), None] {
        let scalar = dctcp_device_result(&image, cut);
        let FlowGeneratorKind::Tcp(tcp) = scalar.host_states[0].generators[0].kind else {
            unreachable!()
        };
        let TcpCongestionControl::Dctcp(reno, window) = tcp.control else {
            unreachable!()
        };
        match cut {
            Some(459) => assert!(scalar.resident_packets.iter().any(|packet| {
                matches!(packet.kind, PacketKind::TcpAck(_))
                    && packet.ecn_marked
                    && packet.ecn_codepoint() == EcnCodepoint::NotEct
            })),
            Some(_) => {
                assert_eq!(tcp.highest_ack, 2 * MSS);
                assert_eq!(window.window_end, tcp.highest_ack);
                assert_eq!((window.bytes_acked, window.bytes_marked), (MSS, MSS));
            }
            None => {
                // floor(65536 * 512 / 768) = 43690. The updated estimate is
                // 65536 - 4096 + floor(43690 / 16). The second ACK had ECE and did not grow the
                // window, so the cut starts at 512 bytes and stops at the floor of one MSS.
                assert_eq!(window.alpha, 64_170);
                assert_eq!((window.bytes_acked, window.bytes_marked), (0, 0));
                assert_eq!((reno.cwnd_bytes, reno.ssthresh_bytes), (MSS, MSS));
            }
        }
        image = checkpoint_image(&image, &scalar);
    }
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
#[test]
fn dctcp_device_wide_products_and_loss_precedence() {
    // Reuse the single outstanding segment and timer, shifted to the end of
    // a large observation. Both the fraction and the reduction exceed 64 bits.
    const END: u64 = 1 << 60;
    const UNA: u64 = END - MSS;
    for recover in [0, UNA] {
        let mut image = cubic_wide_magnitude_checkpoint_image();
        image.flows[0].dctcp = true;
        let generator = &mut image.host_states[0].generators[0];
        generator.bytes_emitted = END;
        let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
            unreachable!()
        };
        tcp.total_bytes = END;
        tcp.next_sequence = END;
        tcp.highest_ack = UNA;
        tcp.active_timer.as_mut().unwrap().sequence = UNA;
        tcp.recovery_high_sequence = recover;
        tcp.control = TcpCongestionControl::dctcp(MSS);
        let TcpCongestionControl::Dctcp(reno, window) = &mut tcp.control else {
            unreachable!()
        };
        reno.cwnd_bytes = u64::MAX;
        reno.phase = TcpPhase::CongestionAvoidance;
        reno.recovery_high_sequence = recover;
        window.alpha = 15;
        window.window_end = UNA;
        window.bytes_acked = UNA;
        window.bytes_marked = END / 2;
        image.host_states[1].tcp_receivers[0].next_expected_sequence = END;
        let PacketKind::TcpData(data) = &mut image.initial_packets[0].kind else {
            unreachable!()
        };
        data.sequence = UNA;
        let PacketKind::TcpAck(ack) = &mut image.initial_packets[1].kind else {
            unreachable!()
        };
        ack.acknowledgment = END;
        let result = dctcp_device_result(&image, None);
        let TcpCongestionControl::Dctcp(reno, window) =
            diagnostics(&result).tcp_transitions[0].after
        else {
            unreachable!()
        };
        // The reset below 16 leaves half the scale times the gain, so the
        // factor is 63/64 unless loss already responded to this flight.
        assert_eq!(window.alpha, 2048);
        assert_eq!(window.window_end, END);
        assert_eq!(reno.recovery_high_sequence, 0);
        let expected = if recover == 0 {
            63 * (1_u64 << 58) - 1
        } else {
            u64::MAX
        };
        assert_eq!(reno.cwnd_bytes, expected);
    }
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn reachable_tcp_ack_ecn_image() -> SimulationImage {
    let mut image = switched_tcp_image(TcpCongestionControl::reno(MSS), SchedulerKind::Fifo, 64);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.total_bytes = MSS;
    image.switch_states[1].queues[0].drop_mark = DropMarkPolicy::EcnRamp(EcnRampPolicy {
        capacity_bytes: u64::MAX,
        kmin_bytes: 1,
        kmax_bytes: 1,
        pmax_numerator: 1,
        pmax_denominator: 1,
    });
    image
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn reachable_tcp_ack_scheduler_image(scheduler: SchedulerKind) -> SimulationImage {
    let mut image = reachable_tcp_ack_ecn_image();
    image.switch_states[1].queues[0].drop_mark = DropMarkPolicy::TailDrop;
    image.switch_states[1].queues[0].scheduler = scheduler;
    image
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn ack_descendant_forward_ecn_checkpoint() -> SimulationImage {
    let mut image = switched_tcp_image(TcpCongestionControl::cubic(MSS), SchedulerKind::Fifo, 64);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.total_bytes = 2 * MSS;
    image.switch_states[0].queues[0].drop_mark = DropMarkPolicy::EcnRamp(EcnRampPolicy {
        capacity_bytes: u64::MAX,
        kmin_bytes: 1,
        kmax_bytes: 1,
        pmax_numerator: 1,
        pmax_denominator: 1,
    });
    let prefix = run_scalar_with_observations(&image, Some(459), ObservationMode::Summary)
        .expect("prefix must leave the first ACK at the source-arrival boundary");
    let checkpoint = checkpoint_image(&image, &prefix);
    assert!(checkpoint.initial_events.iter().any(|event| {
        event.key.time_ns == 459
            && event.kind == EventKind::RemoteArrival
            && event.target == SOURCE
            && checkpoint.initial_packets.iter().any(|packet| {
                packet.id == event.payload && matches!(packet.kind, PacketKind::TcpAck(_))
            })
    }));
    checkpoint
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn data_descendant_chain_forward_ecn_checkpoint() -> SimulationImage {
    let mut image = switched_tcp_image(TcpCongestionControl::cubic(MSS), SchedulerKind::Fifo, 64);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.total_bytes = 2 * MSS;
    image.switch_states[0].queues[0].drop_mark = DropMarkPolicy::EcnRamp(EcnRampPolicy {
        capacity_bytes: u64::MAX,
        kmin_bytes: 1,
        kmax_bytes: 1,
        pmax_numerator: 1,
        pmax_denominator: 1,
    });
    let prefix = run_scalar_with_observations(&image, Some(42), ObservationMode::Summary)
        .expect("prefix must leave data in flight after its first forward admission");
    let mut checkpoint = checkpoint_image(&image, &prefix);
    checkpoint.stop_time_ns = 1_000;
    assert!(checkpoint.initial_events.iter().any(|event| {
        event.key.time_ns == 451
            && event.kind == EventKind::TxComplete
            && event.target == NodeId(1)
            && checkpoint.initial_packets.iter().any(|packet| {
                packet.id == event.payload && matches!(packet.kind, PacketKind::TcpData(_))
            })
    }));
    checkpoint
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn ack_descendant_chain_reverse_ecn_checkpoint() -> SimulationImage {
    let mut image = switched_tcp_image(TcpCongestionControl::cubic(MSS), SchedulerKind::Fifo, 64);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.total_bytes = 2 * MSS;
    image.switch_states[1].queues[0].drop_mark = DropMarkPolicy::EcnRamp(EcnRampPolicy {
        capacity_bytes: u64::MAX,
        kmin_bytes: 1,
        kmax_bytes: 1,
        pmax_numerator: 1,
        pmax_denominator: 1,
    });
    let prefix = run_scalar_with_observations(&image, Some(459), ObservationMode::Summary)
        .expect("prefix must leave the first ACK at the source-arrival boundary");
    let mut checkpoint = checkpoint_image(&image, &prefix);
    checkpoint.stop_time_ns = 1_000;
    assert!(checkpoint.initial_events.iter().any(|event| {
        event.key.time_ns == 459
            && event.kind == EventKind::RemoteArrival
            && event.target == SOURCE
            && checkpoint.initial_packets.iter().any(|packet| {
                packet.id == event.payload && matches!(packet.kind, PacketKind::TcpAck(_))
            })
    }));
    checkpoint
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
#[derive(Clone, Copy)]
enum ReachableDeviceMechanism {
    Ecn,
    Drr,
    Wrr,
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn reachable_tcp_measurement_cases() -> Vec<(
    &'static str,
    SimulationImage,
    Option<u64>,
    ReachableDeviceMechanism,
)> {
    vec![
        (
            "reverse ACK ECN",
            reachable_tcp_ack_ecn_image(),
            Some(456),
            ReachableDeviceMechanism::Ecn,
        ),
        (
            "reverse ACK DRR",
            reachable_tcp_ack_scheduler_image(SchedulerKind::deficit_round_robin(vec![1])),
            None,
            ReachableDeviceMechanism::Drr,
        ),
        (
            "reverse ACK WRR",
            reachable_tcp_ack_scheduler_image(SchedulerKind::weighted_round_robin(vec![1])),
            None,
            ReachableDeviceMechanism::Wrr,
        ),
        (
            "ACK descendant forward ECN",
            ack_descendant_forward_ecn_checkpoint(),
            None,
            ReachableDeviceMechanism::Ecn,
        ),
        (
            "data descendant chain forward ECN",
            data_descendant_chain_forward_ecn_checkpoint(),
            None,
            ReachableDeviceMechanism::Ecn,
        ),
        (
            "ACK descendant chain reverse ECN",
            ack_descendant_chain_reverse_ecn_checkpoint(),
            None,
            ReachableDeviceMechanism::Ecn,
        ),
    ]
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn scalar_device_measurement_oracle(
    case: &str,
    image: &SimulationImage,
    horizon: Option<u64>,
    mechanism: ReachableDeviceMechanism,
) -> RunResult {
    let mut scalar = run_scalar_with_observations(image, horizon, ObservationMode::Full)
        .unwrap_or_else(|error| panic!("scalar {case} fixture failed: {error}"));
    let diagnostics = scalar
        .diagnostics
        .as_ref()
        .expect("Full scalar oracle must retain diagnostic planes");
    match mechanism {
        ReachableDeviceMechanism::Ecn => assert!(
            !diagnostics.aqm_transitions.is_empty(),
            "{case} must reach ECN threshold evaluation"
        ),
        ReachableDeviceMechanism::Drr => assert!(
            diagnostics
                .mechanism_transitions
                .iter()
                .any(|record| matches!(record, MechanismTransitionRecord::Drr(_))),
            "{case} must reach DRR selection"
        ),
        ReachableDeviceMechanism::Wrr => assert!(
            diagnostics
                .mechanism_transitions
                .iter()
                .any(|record| matches!(record, MechanismTransitionRecord::Wrr(_))),
            "{case} must reach WRR selection"
        ),
    }
    assert!(
        !scalar.observed_packets.is_empty(),
        "{case} must populate observed packets"
    );
    assert!(
        !scalar.departures.is_empty(),
        "{case} must populate departures"
    );
    assert!(!scalar.arrivals.is_empty(), "{case} must populate arrivals");
    scalar.diagnostics = None;
    scalar
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_reachable_tcp_ecn_drr_wrr_measurements_match_full_scalar_result() {
    for (case, image, horizon, mechanism) in reachable_tcp_measurement_cases() {
        validate(&image, Backend::Metal)
            .unwrap_or_else(|error| panic!("Metal {case} fixture must validate: {error}"));
        let expected = scalar_device_measurement_oracle(case, &image, horizon, mechanism);
        let actual = run_metal_with_observations(
            &image,
            horizon,
            MetalConfig::default(),
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("Metal {case} fixture failed: {error}"));
        assert!(
            actual.result.diagnostics.is_none(),
            "Metal {case} diagnostics must be absent"
        );
        assert_eq!(actual.result, expected, "Metal {case} Full-mode parity");
    }
}

#[cfg(feature = "cuda")]
#[test]
fn cuda_reachable_tcp_ecn_drr_wrr_measurements_match_full_scalar_result() {
    for (case, image, horizon, mechanism) in reachable_tcp_measurement_cases() {
        validate(&image, Backend::Cuda)
            .unwrap_or_else(|error| panic!("CUDA {case} fixture must validate: {error}"));
        let expected = scalar_device_measurement_oracle(case, &image, horizon, mechanism);
        let actual = run_cuda_with_observations(
            &image,
            horizon,
            CudaConfig::default(),
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("CUDA {case} fixture failed: {error}"));
        assert!(
            actual.result.diagnostics.is_none(),
            "CUDA {case} diagnostics must be absent"
        );
        assert_eq!(actual.result, expected, "CUDA {case} Full-mode parity");
    }
}

#[test]
fn device_validators_reject_tcp_packets_without_a_tcp_generator() {
    let packet_kinds = [
        PacketKind::TcpData(TcpDataHeader {
            sequence: 0,
            sent_time_ns: 0,
            retransmission: false,
        }),
        PacketKind::TcpAck(TcpAckHeader {
            acknowledgment: 0,
            acknowledged_bytes: 0,
            echoed_sent_time_ns: 0,
        }),
    ];
    for packet_kind in packet_kinds {
        let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
        image.host_states[0].generators.clear();
        image.host_states[1].tcp_receivers.clear();
        image.initial_packets[0].kind = packet_kind;

        for backend in [Backend::Metal, Backend::Cuda] {
            let error = validate(&image, backend)
                .expect_err("TCP packet metadata requires a TCP generator");
            assert_eq!(
                error.to_string(),
                "TCP packet PayloadId(0) for flow FlowId(0) requires a TCP generator"
            );
        }
    }
}

#[test]
fn device_validators_reject_orphan_tcp_receiver_state() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    image.host_states[0].generators.clear();
    image.initial_packets[0].kind = PacketKind::Data;

    for backend in [Backend::Metal, Backend::Cuda] {
        let error = validate(&image, backend).expect_err("receiver state requires a TCP generator");
        assert_eq!(
            error.to_string(),
            "host node NodeId(1) owns TCP receiver state for flow FlowId(0), but the flow has no generator"
        );
    }
}

#[test]
fn device_validators_accept_tcp_timer_checkpoints() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let prefix = run_scalar_with_observations(&image, Some(1), ObservationMode::Full)
        .expect("initial TCP send should produce a blocked checkpoint");
    let checkpoint = checkpoint_image(&image, &prefix);
    assert!(checkpoint.initial_events.iter().any(|event| {
        event.kind == EventKind::RetransmissionTimeout
            && event.key.phase == event_phase(EventKind::RetransmissionTimeout)
    }));

    for backend in [Backend::Metal, Backend::Cuda] {
        validate(&checkpoint, backend).unwrap_or_else(|error| {
            panic!("{backend} must accept fallback-heap TCP timers: {error}")
        });
    }
}

#[test]
fn device_sizing_derives_a_tcp_plan() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    let report = size_default_device_plan(&image)
        .expect("generic GPU sizing must account for TCP state and exact fallback timers");
    assert!(report.total_device_bytes > 0);
    assert!(report.event_arenas.fallback_heap_event_slots > image.nodes.len());

    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    let checkpoint = {
        let completed = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .expect("single-segment TCP fixture must finish");
        checkpoint_image(&image, &completed)
    };

    // The 1,520-byte baseline includes the savings over 14-word events. Four channel and four
    // service slots save (4 × 3 + 4 × 9) × 8 = 384 bytes. A finished flow has no packet arrival
    // left, so the plan has no generator slots (two of ten words, 160 bytes, for a running flow).
    // Size round scratch separately, including two cached root words per LP.
    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    let round_scratch_bytes =
        days_executor::device_sizing::round_scratch_words(checkpoint.nodes.len())
            .expect("round scratch must size")
            * std::mem::size_of::<u64>();
    // Static LP stream lists omit one generator ID word per distinct flow. This image has one.
    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    let generator_id_bytes = checkpoint
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .map(|generator| generator.flow)
        .collect::<std::collections::BTreeSet<_>>()
        .len()
        * std::mem::size_of::<u64>();
    // Direct ring writes need no staging IDs. Subtract one word for each of the
    // baseline's two staging slots per LP.
    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    let staging_id_bytes = 2 * checkpoint.nodes.len() * std::mem::size_of::<u64>();

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let metal = run_metal_with_observations(
            &checkpoint,
            None,
            MetalConfig::default(),
            ObservationMode::Full,
        )
        .expect("Finished TCP checkpoint must fit the derived Metal plan");
        assert_eq!(metal.memory_layout.legacy_heap_event_slots, 20);
        assert_eq!(metal.memory_layout.fallback_heap_event_slots, 2);
        assert_eq!(metal.memory_layout.channel_stream_event_slots, 4);
        assert_eq!(
            metal.memory_layout.total_event_arena_bytes(),
            1_520 + round_scratch_bytes - generator_id_bytes - staging_id_bytes
        );
    }

    #[cfg(feature = "cuda")]
    {
        let cuda = run_cuda_with_observations(
            &checkpoint,
            None,
            CudaConfig::default(),
            ObservationMode::Full,
        )
        .expect("Finished TCP checkpoint must fit the derived CUDA plan");
        assert_eq!(cuda.memory_layout.legacy_heap_event_slots, 20);
        assert_eq!(cuda.memory_layout.fallback_heap_event_slots, 2);
        assert_eq!(cuda.memory_layout.channel_stream_event_slots, 4);
        assert_eq!(
            cuda.memory_layout.total_event_arena_bytes(),
            1_520 + round_scratch_bytes - generator_id_bytes - staging_id_bytes
        );
    }
}

#[test]
fn validator_rejects_tcp_generator_and_controller_mss_disagreement() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.control = TcpCongestionControl::cubic(1460);

    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("transport and congestion control must share one MSS");
        assert_eq!(
            error.to_string(),
            "flow FlowId(0) TCP generator MSS 512 does not match CUBIC controller MSS 1460"
        );
    }
}

#[test]
fn validator_rejects_inconsistent_tcp_transport_state_without_panicking() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.next_sequence = 2 * MSS;
    let PacketKind::TcpData(ref mut header) = image.initial_packets[0].kind else {
        unreachable!()
    };
    header.sequence = 2 * MSS;

    let error = validate(&image, Backend::Scalar).expect_err("invalid TCP state must be rejected");
    assert!(
        error
            .to_string()
            .contains("TCP emitted byte state exceeds total bytes")
    );
}

#[test]
fn validator_rejects_duplicate_tcp_receiver_ownership() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    image.host_states[1]
        .tcp_receivers
        .push(TcpReceiverState::new(FLOW, ACK_BYTES));

    let error = validate(&image, Backend::Scalar).expect_err("duplicate receiver must be rejected");
    assert!(error.to_string().contains("duplicate receiver state"));
}

#[test]
fn validator_rejects_nonprogressing_tcp_blocked_fresh_flow_without_an_event() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    image.host_states[0].generators[0].next_emission.status = GeneratorStatus::Blocked;
    image.initial_events.clear();

    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("a fresh blocked TCP flow without live work must be rejected");
        assert_eq!(
            error.to_string(),
            "flow FlowId(0) TCP generator is Blocked without an active retransmission timer"
        );
    }
}

#[test]
fn validator_rejects_blocked_tcp_with_only_unscheduled_timer_state() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    image.initial_events.clear();
    let generator = &mut image.host_states[0].generators[0];
    generator.next_emission.status = GeneratorStatus::Blocked;
    generator.packets_emitted = 1;
    generator.bytes_emitted = MSS;
    generator.feedback.outstanding_bytes = MSS;
    generator.feedback.unacknowledged_bytes = MSS;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.next_sequence = MSS;
    tcp.bytes_in_flight = MSS;
    tcp.last_attempt = FIRST;
    tcp.timer_generation = 1;
    tcp.active_timer = Some(TcpTimerState {
        attempt: FIRST,
        sequence: 0,
        deadline_ns: TcpGenerator::INITIAL_RTO_NS,
        generation: 1,
        rto_ns: TcpGenerator::INITIAL_RTO_NS,
    });

    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("timer state without a live timer event cannot make progress");
        assert_eq!(
            error.to_string(),
            "flow FlowId(0) TCP active retransmission timer has 0 matching events; expected 1"
        );
    }
}

#[test]
fn validator_rejects_nonprogressing_tcp_zero_rto_before_execution() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    image.stop_time_ns = 0;
    image.host_states[0].next_payload_seq = u64::MAX / 2 - 4;
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.rto_ns = 0;

    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("a zero-time retransmission cycle must be rejected before execution");
        assert_eq!(
            error.to_string(),
            "flow FlowId(0) TCP retransmission timeout must be positive"
        );
    }
}

#[test]
fn validator_reserves_tcp_timer_generation_capacity_before_execution() {
    let mut rejected = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    rejected.stop_time_ns = 0;
    let FlowGeneratorKind::Tcp(ref mut tcp) = rejected.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.timer_generation = u64::MAX;

    let expected = "flow FlowId(0) TCP timer generation 18446744073709551615 overflows with remaining upper bound 1";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&rejected, backend)
            .expect_err("an exhausted timer generation must reject before execution");
        assert_eq!(error.to_string(), expected);
    }

    let mut boundary = rejected;
    let FlowGeneratorKind::Tcp(ref mut tcp) = boundary.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.timer_generation = u64::MAX - 1;
    validate(&boundary, Backend::Scalar).expect("maximum safe Scalar generation must validate");
    validate(&boundary, Backend::Cpu { workers: 2 })
        .expect("maximum safe CPU generation must validate");
    let scalar = run_scalar_with_observations(&boundary, None, ObservationMode::Full)
        .expect("maximum safe Scalar generation must execute");
    let cpu = run_cpu_with_observations(
        &boundary,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("maximum safe CPU generation must execute")
    .result;
    assert_eq!(cpu, scalar, "timer-generation boundary byte identity");
    let checkpoint = checkpoint_image(&boundary, &scalar);
    validate(&checkpoint, Backend::Scalar)
        .expect("maximum safe generation checkpoint must validate for Scalar");
    validate(&checkpoint, Backend::Cpu { workers: 2 })
        .expect("maximum safe generation checkpoint must validate for CPU");
}

#[test]
fn ack_service_siblings_do_not_double_count_timer_installations() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), 1);
    image.stop_time_ns = 2;
    for link in &mut image.links {
        link.rate_bps = u64::MAX;
    }
    image.channels = vec![
        RemoteChannel::for_packet_link(image.links[0], 1).unwrap(),
        RemoteChannel::for_packet_link(image.links[1], ACK_BYTES).unwrap(),
    ];
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.timer_generation = u64::MAX - 3;

    validate(&image, Backend::Scalar).expect("ACK service siblings must validate for Scalar");
    validate(&image, Backend::Cpu { workers: 2 })
        .expect("ACK service siblings must validate for CPU");
    let scalar = run_scalar_with_observations(&image, Some(2), ObservationMode::Full)
        .expect("Scalar must execute the ACK service prefix");
    let cpu = run_cpu_with_observations(
        &image,
        Some(2),
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU must execute the ACK service prefix")
    .result;
    assert_eq!(cpu, scalar, "ACK service prefix byte identity");
    let FlowGeneratorKind::Tcp(tcp) = scalar.host_states[0].generators[0].kind else {
        unreachable!()
    };
    assert_eq!(tcp.timer_generation, u64::MAX - 2);

    let checkpoint = checkpoint_image(&image, &scalar);
    validate(&checkpoint, Backend::Scalar)
        .expect("the ACK service checkpoint must validate for Scalar");
    validate(&checkpoint, Backend::Cpu { workers: 2 })
        .expect("the ACK service checkpoint must validate for CPU");
}

#[test]
fn validator_reserves_tcp_rto_deadline_headroom_before_execution() {
    let mut rejected = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    rejected.stop_time_ns = 1;
    let generator = &mut rejected.host_states[0].generators[0];
    generator.next_emission.departure_time_ns = 1;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.rto_ns = u64::MAX;
    let PacketKind::TcpData(ref mut header) = rejected.initial_packets[0].kind else {
        unreachable!()
    };
    header.sent_time_ns = 1;
    rejected.initial_events[0].key.time_ns = 1;

    admission::reject(&rejected, "service and timer horizon");
    let service = rejected.links[0].delay_ns(MSS).unwrap();
    let largest = u64::MAX - rejected.stop_time_ns - service;
    for rto in [u64::MAX - rejected.stop_time_ns, largest + 1] {
        let FlowGeneratorKind::Tcp(ref mut tcp) = rejected.host_states[0].generators[0].kind else {
            unreachable!()
        };
        tcp.rto_ns = rto;
        admission::reject(&rejected, "service and timer horizon");
    }
    let mut boundary = rejected;
    let FlowGeneratorKind::Tcp(ref mut tcp) = boundary.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.rto_ns = largest;
    validate(&boundary, Backend::Scalar).expect("maximum safe Scalar RTO must validate");
    validate(&boundary, Backend::Cpu { workers: 2 }).expect("maximum safe CPU RTO must validate");
    let scalar = run_scalar_with_observations(&boundary, None, ObservationMode::Full)
        .expect("maximum safe Scalar RTO must execute");
    let cpu = run_cpu_with_observations(
        &boundary,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("maximum safe CPU RTO must execute")
    .result;
    assert_eq!(cpu, scalar, "RTO deadline boundary byte identity");
    assert!(scalar.pending_events.iter().any(|event| {
        event.kind == EventKind::RetransmissionTimeout && event.key.time_ns == u64::MAX - service
    }));
    let checkpoint = checkpoint_image(&boundary, &scalar);
    validate(&checkpoint, Backend::Scalar)
        .expect("maximum safe RTO checkpoint must validate for Scalar");
    validate(&checkpoint, Backend::Cpu { workers: 2 })
        .expect("maximum safe RTO checkpoint must validate for CPU");
}

#[test]
fn rearm_trace_checkpoint_keeps_only_the_live_timer_event() {
    let acknowledgments = [0, 0, 0, MSS, 2 * MSS, 2 * MSS, 3 * MSS];
    let mut image = tcp_ack_burst_image(TcpCongestionControl::reno(MSS), 4 * MSS, &acknowledgments);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.timer_generation = u64::MAX - 8;

    validate(&image, Backend::Scalar).expect("re-arm trace must validate for Scalar");
    validate(&image, Backend::Cpu { workers: 2 }).expect("re-arm trace must validate for CPU");
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("re-arm trace Scalar run must execute");
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("re-arm trace CPU run must execute")
    .result;
    assert_eq!(cpu, scalar, "re-arm trace byte identity");
    assert_live_timer_closure(
        &image,
        &scalar.host_states,
        &scalar.pending_events,
        "re-arm trace Scalar result",
    );

    let checkpoint = checkpoint_image(&image, &scalar);
    let FlowGeneratorKind::Tcp(tcp) = checkpoint.host_states[0].generators[0].kind else {
        unreachable!()
    };
    let timer = tcp
        .active_timer
        .expect("re-arm checkpoint has a live timer");
    // Rearming replaces the previous timeout, leaving exactly one pending event.
    assert_eq!(
        checkpoint
            .initial_events
            .iter()
            .filter(|event| {
                event.kind == EventKind::RetransmissionTimeout
                    && event.target == SOURCE
                    && event.payload == timer.attempt
                    && event.key.time_ns == timer.deadline_ns
            })
            .count(),
        1,
        "the re-arm checkpoint must retain only the live timer"
    );
    assert_eq!(
        checkpoint
            .initial_events
            .iter()
            .filter(|event| event.kind == EventKind::RetransmissionTimeout)
            .count(),
        1,
        "the re-arm checkpoint must carry no superseded generation"
    );
    validate(&checkpoint, Backend::Scalar).expect("re-arm checkpoint must validate for Scalar");
    validate(&checkpoint, Backend::Cpu { workers: 2 })
        .expect("re-arm checkpoint must validate for CPU");

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let metal = run_metal_with_observations(
            &image,
            None,
            MetalConfig::default(),
            ObservationMode::Full,
        )
        .expect("re-arm trace Metal run must execute");
        assert_device_full_result_eq(&metal.result, &scalar, "re-arm trace Scalar/Metal identity");
        assert_live_timer_closure(
            &image,
            &metal.result.host_states,
            &metal.result.pending_events,
            "re-arm trace Metal result",
        );
    }

    #[cfg(feature = "cuda")]
    {
        let cuda =
            run_cuda_with_observations(&image, None, CudaConfig::default(), ObservationMode::Full)
                .expect("re-arm trace CUDA run must execute");
        assert_device_full_result_eq(&cuda.result, &scalar, "re-arm trace Scalar/CUDA identity");
        assert_live_timer_closure(
            &image,
            &cuda.result.host_states,
            &cuda.result.pending_events,
            "re-arm trace CUDA result",
        );
    }
}

/// Every pending `RetransmissionTimeout` belongs to exactly one armed source timer,
/// and every armed timer owns exactly one pending event. Check both directions to
/// catch stale events and missing live timers.
fn assert_live_timer_closure(
    image: &SimulationImage,
    host_states: &[HostState],
    pending_events: &[Event],
    context: &str,
) {
    let mut armed = BTreeMap::new();
    for node in image
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
    {
        for generator in &host_states[node.state_slot as usize].generators {
            let FlowGeneratorKind::Tcp(tcp) = generator.kind else {
                continue;
            };
            if let Some(timer) = tcp.active_timer {
                assert!(
                    armed.insert((node.id, generator.flow), timer).is_none(),
                    "{context}: flow {:?} is armed twice",
                    generator.flow
                );
            }
        }
    }
    let mut owned = BTreeMap::new();
    for event in pending_events
        .iter()
        .filter(|event| event.kind == EventKind::RetransmissionTimeout)
    {
        let Some((owner, _)) = armed.iter().find(|((node, _), timer)| {
            *node == event.target
                && timer.attempt == event.payload
                && timer.deadline_ns == event.key.time_ns
        }) else {
            panic!(
                "{context}: pending timeout {:?} is not the armed timer of any flow",
                event.key
            );
        };
        assert!(
            owned.insert(*owner, event.key).is_none(),
            "{context}: {owner:?} owns more than one pending retransmission timeout"
        );
    }
    assert_eq!(
        owned.len(),
        armed.len(),
        "{context}: every armed timer must own exactly one pending event"
    );
}

#[test]
fn armed_timers_own_exactly_one_pending_event_on_every_host_backend() {
    let mut checked = 0_usize;
    for control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
    ] {
        let burst = tcp_ack_burst_image(control, 4 * MSS, &[0, 0, 0, MSS, 2 * MSS, 2 * MSS]);
        let switched = switched_tcp_image(control, SchedulerKind::Fifo, 1);
        for (label, image) in [("ack burst", burst), ("switched", switched)] {
            for horizon_ns in [None, Some(911), Some(1_272), Some(10_000), Some(4_000_000)] {
                let scalar =
                    run_scalar_with_observations(&image, horizon_ns, ObservationMode::Full)
                        .expect("live-timer closure Scalar run must execute");
                let context = format!("{label} at horizon {horizon_ns:?}");
                assert_live_timer_closure(
                    &image,
                    &scalar.host_states,
                    &scalar.pending_events,
                    &context,
                );
                let rounds =
                    run_scalar_rounds_with_observations(&image, horizon_ns, ObservationMode::Full)
                        .expect("live-timer closure round run must execute");
                assert_eq!(rounds.result, scalar, "{context}: safe-horizon identity");
                let cpu = run_cpu_with_observations(
                    &image,
                    horizon_ns,
                    CpuConfig {
                        workers: 2,
                        ..CpuConfig::default()
                    },
                    ObservationMode::Full,
                )
                .expect("live-timer closure CPU run must execute")
                .result;
                assert_eq!(cpu, scalar, "{context}: CPU identity");
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 20, "the closure matrix must stay complete");
}

#[test]
fn scalar_adversarial_trace_covers_tcp_leanguard_transition_classes() {
    let mut traces = Vec::new();
    for control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
    ] {
        let image = recovery_campaign_image(control);
        validate(&image, Backend::Scalar).expect("recovery campaign image should validate");
        let run = run_scalar_with_observations(&image, Some(8), ObservationMode::Full)
            .expect("adversarial recovery TailDrop trace should run");
        let retransmissions = run
            .observed_packets
            .iter()
            .filter_map(|packet| match packet.kind {
                PacketKind::TcpData(header) if header.retransmission => Some((packet.id, header)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(!retransmissions.is_empty());
        for (attempt, header) in retransmissions {
            assert!(run.observed_packets.iter().any(|packet| {
                packet.id != attempt
                    && matches!(
                        packet.kind,
                        PacketKind::TcpData(original)
                            if !original.retransmission && original.sequence == header.sequence
                    )
            }));
        }
        let records = run
            .diagnostics
            .expect("full scalar observation retains diagnostics")
            .tcp_transitions;
        assert!(records.iter().any(|record| {
            matches!(record.input, TcpTransitionInput::DuplicateAck { .. })
                && record.before.duplicate_acks() == 2
                && record.after.phase() == TcpPhase::FastRecovery
        }));
        assert!(records.iter().any(|record| {
            matches!(record.input, TcpTransitionInput::DuplicateAck { .. })
                && record.before.phase() == TcpPhase::FastRecovery
                && record.before.duplicate_acks() >= 3
                && record.after.cwnd_scaled() > record.before.cwnd_scaled()
        }));
        assert!(records.iter().any(|record| {
            matches!(
                record.input,
                TcpTransitionInput::NewAck { acknowledgment, .. }
                    if record.before.phase() == TcpPhase::FastRecovery
                        && acknowledgment < record.before.recovery_high_sequence()
            )
        }));
        assert!(records.iter().any(|record| {
            matches!(
                record.input,
                TcpTransitionInput::NewAck { acknowledgment, .. }
                    if record.before.phase() == TcpPhase::FastRecovery
                        && acknowledgment >= record.before.recovery_high_sequence()
            )
        }));
        if control.label() == "CUBIC" {
            // This two-segment peak is also the loss floor. RFC 9438
            // Figure 2 yields K = 0 here. The compiled recovery and
            // tcp_profile vectors cover a nonzero gap.
            let exit = records.last().unwrap();
            assert_eq!(exit.after.w_max_scaled(), 2 * CUBIC_WINDOW_SCALE);
            assert_eq!(exit.after.cwnd_scaled(), exit.after.w_max_scaled());
            assert_eq!(exit.after.epoch_start_ns(), Some(exit.key.time_ns));
            assert_eq!(exit.after.cubic_k_ns(), 0);
        }
        traces.push((format!("{}-recovery", control.label()), records));

        let timeout_run = run_scalar_with_observations(
            &switched_tcp_image(control, SchedulerKind::Fifo, 1),
            None,
            ObservationMode::Full,
        )
        .expect("adversarial timeout TailDrop trace should run");
        assert!(
            timeout_run
                .diagnostics
                .as_ref()
                .unwrap()
                .tcp_transitions
                .iter()
                .any(|record| matches!(record.input, TcpTransitionInput::Timeout { .. }))
        );
        traces.push((
            format!("{}-timeout", control.label()),
            timeout_run
                .diagnostics
                .expect("full scalar observation retains diagnostics")
                .tcp_transitions,
        ));
    }

    assert!(traces.iter().all(|(_, records)| {
        records
            .iter()
            .any(|record| matches!(record.input, TcpTransitionInput::NewAck { .. }))
    }));
    assert!(traces.iter().all(|(_, records)| {
        records
            .iter()
            .any(|record| matches!(record.input, TcpTransitionInput::DuplicateAck { .. }))
    }));
    assert!(traces.iter().any(|(_, records)| {
        records
            .iter()
            .any(|record| matches!(record.input, TcpTransitionInput::Timeout { .. }))
    }));
    let before = TcpCongestionControl::reno(u64::MAX);
    let mut after = before;
    after.on_new_ack(1, 8, 1, u64::MAX, 1);
    traces.push((
        "reno-saturation".to_string(),
        vec![days_executor::TcpTransitionRecord {
            key: EventKey {
                time_ns: 8,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: NodeId(3),
                origin_seq: 99,
            },
            node: SOURCE,
            flow: FlowId(99),
            mss_bytes: u64::MAX,
            input: TcpTransitionInput::NewAck {
                acknowledged_bytes: 1,
                rtt_sample_ns: 1,
                flight_size_bytes: u64::MAX,
                acknowledgment: 1,
            },
            before,
            after,
        }],
    ));
    // Each trace is a committed LeanGuard fixture that CI's `run-tcp-campaign.sh` checks, with its
    // mutations. Set `DAYS_UPDATE_LEANGUARD_FIXTURES=1` to regenerate.
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../lean/fixtures/days/tcp");
    for (algorithm, records) in traces {
        let csv = days_executor::tcp_transitions_csv(&records)
            .expect("one scalar run must have unique canonical event keys");
        assert_eq!(csv.lines().count(), records.len() + 1);
        let path = fixtures.join(format!("{}-tcp-events.csv", algorithm.to_ascii_lowercase()));
        if std::env::var_os("DAYS_UPDATE_LEANGUARD_FIXTURES").is_some() {
            std::fs::create_dir_all(&fixtures).expect("create the TCP fixture directory");
            std::fs::write(&path, &csv).expect("write the TCP LeanGuard fixture");
        }
        assert_eq!(
            csv,
            std::fs::read_to_string(&path).unwrap_or_default(),
            "{}",
            path.display()
        );
    }
}

#[test]
fn retransmission_preserves_cwnd_limited_segment_length() {
    let mut control = TcpCongestionControl::reno(MSS);
    let TcpCongestionControl::Reno(ref mut reno) = control else {
        unreachable!()
    };
    reno.cwnd_bytes = 3 * MSS - 1;

    let image = switched_tcp_image(control, SchedulerKind::Fifo, 1);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("the cwnd-limited TailDrop trace should run");
    let original = scalar
        .observed_packets
        .iter()
        .find(|packet| {
            matches!(
                packet.kind,
                PacketKind::TcpData(header)
                    if !header.retransmission && header.sequence == 2 * MSS
            )
        })
        .expect("sequence 1024 should be emitted before its retransmission");
    let retransmission = scalar
        .observed_packets
        .iter()
        .find(|packet| {
            matches!(
                packet.kind,
                PacketKind::TcpData(header)
                    if header.retransmission && header.sequence == 2 * MSS
            )
        })
        .expect("TailDrop should force sequence 1024 to be retransmitted");

    assert_eq!(original.size_bytes, MSS - 1);
    assert_eq!(retransmission.size_bytes, original.size_bytes);

    for workers in [1, 2, 4] {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("CPU execution with {workers} workers failed: {error}"));
        assert_eq!(
            cpu.result, scalar,
            "CPU byte identity with {workers} workers"
        );
    }
}

#[test]
fn three_duplicates_after_a_partial_ack_do_not_repeat_fast_retransmit() {
    for mut control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
    ] {
        // Eight segments in flight. Loss at offsets 0 and MSS produces two
        // trains of three duplicates separated by one partial ACK.
        match &mut control {
            TcpCongestionControl::Reno(c) | TcpCongestionControl::Dctcp(c, _) => {
                c.cwnd_bytes = 8 * MSS
            }
            TcpCongestionControl::Cubic(c) => c.cwnd_scaled = 8 * CUBIC_WINDOW_SCALE,
        }
        let image = tcp_ack_burst_image(control, 8 * MSS, &[0, 0, 0, MSS, MSS, MSS, MSS]);
        let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        let rows = &diagnostics(&scalar).tcp_transitions;
        assert_eq!(rows.len(), 7);
        let entry = rows[2].after;
        assert!(entry.ssthresh_scaled() < control.ssthresh_scaled());
        for row in &rows[..2] {
            assert_ne!(row.after.phase(), TcpPhase::FastRecovery);
            assert_eq!(row.after.ssthresh_scaled(), control.ssthresh_scaled());
        }
        for row in &rows[2..] {
            assert_eq!(row.after.phase(), TcpPhase::FastRecovery);
            assert_eq!(row.after.recovery_high_sequence(), 8 * MSS);
            assert_eq!(row.after.ssthresh_scaled(), entry.ssthresh_scaled());
        }
        // Even duplicate number three for the new ACK only inflates the window.
        for row in &rows[4..] {
            assert_eq!(
                row.after.cwnd_scaled(),
                row.before.cwnd_scaled() + CUBIC_WINDOW_SCALE
            );
        }
        let retries: Vec<_> = scalar
            .observed_packets
            .iter()
            .filter_map(|p| match p.kind {
                PacketKind::TcpData(h) if h.retransmission => Some(h.sequence),
                _ => None,
            })
            .collect();
        assert_eq!(retries, [0, MSS]);

        let cpu =
            run_cpu_with_observations(&image, None, CpuConfig::default(), ObservationMode::Full)
                .unwrap();
        assert_eq!(cpu.result, scalar);
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let metal = run_metal_with_observations(
                &image,
                None,
                MetalConfig::default(),
                ObservationMode::Full,
            )
            .unwrap();
            assert_device_full_result_eq(&metal.result, &scalar, control.label());
        }
        #[cfg(feature = "cuda")]
        {
            let cuda = run_cuda_with_observations(
                &image,
                None,
                CudaConfig::default(),
                ObservationMode::Full,
            )
            .unwrap();
            assert_device_full_result_eq(&cuda.result, &scalar, control.label());
        }
    }
}

/// One flow whose whole demand is one window. The transmissions in `losses`, each a segment number and
/// whether it is a retransmission, never arrive. The image starts right after the last loss.
fn lossy_window_image(
    mut control: TcpCongestionControl,
    total_bytes: u64,
    losses: &[(u64, bool)],
) -> SimulationImage {
    let window = total_bytes.next_multiple_of(MSS);
    match &mut control {
        TcpCongestionControl::Reno(c) | TcpCongestionControl::Dctcp(c, _) => c.cwnd_bytes = window,
        TcpCongestionControl::Cubic(c) => c.cwnd_scaled = window / MSS * CUBIC_WINDOW_SCALE,
    }
    let mut image = tcp_image(control, total_bytes);
    image.flows[0].dctcp = matches!(control, TcpCongestionControl::Dctcp(..));
    image.stop_time_ns = 10_000_000_000;
    // A packet in flight has left the transmitter, so a lost one leaves no trace in a checkpoint.
    for link in &mut image.links {
        link.propagation_ns = 100;
    }
    image.channels = vec![
        RemoteChannel::for_packet_link(image.links[0], 1).unwrap(),
        RemoteChannel::for_packet_link(image.links[1], ACK_BYTES).unwrap(),
    ];
    for &(segment, resent) in losses {
        loop {
            let lost = image.initial_events.iter().position(|event| {
                event.kind == EventKind::RemoteArrival
                    && !image.initial_events.iter().any(|other| {
                        other.kind == EventKind::TxComplete && other.payload == event.payload
                    })
                    && image.initial_packets.iter().any(|packet| {
                        packet.id == event.payload
                            && matches!(packet.kind, PacketKind::TcpData(header)
                                if header.sequence == segment * MSS && header.retransmission == resent)
                    })
            });
            if let Some(lost) = lost {
                image.initial_events.remove(lost);
                break;
            }
            let next = image.initial_events[0].key.time_ns + 1;
            let prefix =
                run_scalar_with_observations(&image, Some(next), ObservationMode::Full).unwrap();
            image = checkpoint_image(&image, &prefix);
        }
    }
    image
}

/// After a timeout every ACK that advances below the recovery point sends the segment at that ACK, so all
/// holes of the window are filled within a few round trips. Only a second loss needs a second timeout.
#[test]
fn holes_after_a_timeout_are_resent_on_each_partial_ack() {
    type Losses = &'static [(u64, bool)];
    type Resent = &'static [(u64, u64)];
    let cases: [(&str, u64, Losses, Resent, usize); 4] = [
        (
            "two duplicates do not start fast recovery",
            6 * MSS,
            &[(1, false), (2, false), (4, false)],
            &[(1, MSS), (2, MSS), (4, MSS)],
            1,
        ),
        (
            "the fast retransmission is lost as well",
            8 * MSS,
            &[(1, false), (2, false), (5, false), (1, true)],
            &[(1, MSS), (2, MSS), (5, MSS)],
            1,
        ),
        (
            "a segment sent again is lost",
            6 * MSS,
            &[(1, false), (2, false), (4, false), (2, true)],
            &[(2, MSS), (4, MSS)],
            1,
        ),
        (
            "holes up to a short last segment",
            5 * MSS + 100,
            &[(1, false), (4, false), (5, false)],
            &[(1, MSS), (4, MSS), (5, 100)],
            1,
        ),
    ];
    for control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
        TcpCongestionControl::dctcp(MSS),
    ] {
        for (case, total, losses, resent, timeouts) in cases {
            let case = format!("{}: {case}", control.label());
            let image = lossy_window_image(control, total, losses);
            let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
            let rows = &diagnostics(&scalar).tcp_transitions;
            let expired: Vec<_> = rows
                .iter()
                .filter(|row| matches!(row.input, TcpTransitionInput::Timeout { .. }))
                .map(|row| row.key.time_ns)
                .collect();
            assert_eq!(expired.len(), timeouts, "{case}: timeouts at {expired:?}");
            let sent: Vec<_> = scalar
                .observed_packets
                .iter()
                .filter_map(|packet| match packet.kind {
                    PacketKind::TcpData(header)
                        if header.retransmission && header.sent_time_ns >= expired[0] =>
                    {
                        Some((header.sequence / MSS, packet.size_bytes))
                    }
                    _ => None,
                })
                .collect();
            assert_eq!(sent, resent, "{case}");
            let FlowGeneratorKind::Tcp(sender) = scalar.host_states[0].generators[0].kind else {
                unreachable!()
            };
            assert_eq!(sender.highest_ack, total, "{case}");
            // A round trip is below 1 us on this path.
            let end = rows.last().unwrap().key.time_ns;
            assert!(end < expired[0] + 5_000, "{case}: ends at {end}");
            assert!(scalar.pending_events.is_empty(), "{case}");

            // Every state on the way is a checkpoint that validation accepts, and the run goes on from it.
            for row in rows {
                let cut = Some(row.key.time_ns + 1);
                let prefix =
                    run_scalar_with_observations(&image, cut, ObservationMode::Full).unwrap();
                let resumed = checkpoint_image(&image, &prefix);
                for backend in [
                    Backend::Scalar,
                    Backend::Cpu { workers: 2 },
                    Backend::Metal,
                    Backend::Cuda,
                ] {
                    validate(&resumed, backend)
                        .unwrap_or_else(|error| panic!("{case} at {cut:?}: {error}"));
                }
                let suffix =
                    run_scalar_with_observations(&resumed, None, ObservationMode::Full).unwrap();
                assert_eq!(
                    stitch_checkpoint_run(&prefix, &suffix),
                    scalar,
                    "{case} at {cut:?}"
                );
            }

            for workers in [1, 2] {
                let cpu = run_cpu_with_observations(
                    &image,
                    None,
                    CpuConfig {
                        workers,
                        ..CpuConfig::default()
                    },
                    ObservationMode::Full,
                )
                .unwrap();
                assert_eq!(cpu.result, scalar, "{case}: {workers} workers");
            }
            #[cfg(all(feature = "metal", target_vendor = "apple"))]
            {
                let metal = run_metal_with_observations(
                    &image,
                    None,
                    MetalConfig::default(),
                    ObservationMode::Full,
                )
                .unwrap();
                assert_device_full_result_eq(&metal.result, &scalar, &case);
            }
            #[cfg(feature = "cuda")]
            {
                let cuda = run_cuda_with_observations(
                    &image,
                    None,
                    CudaConfig::default(),
                    ObservationMode::Full,
                )
                .unwrap();
                assert_device_full_result_eq(&cuda.result, &scalar, &case);
            }
        }
    }
}

#[test]
fn partial_cumulative_ack_retransmits_only_unacknowledged_remainder() {
    let image = tcp_ack_burst_image(TcpCongestionControl::reno(MSS), 4 * MSS, &[1; 7]);
    validate(&image, Backend::Scalar).expect("partial-ACK scalar image should validate");
    validate(&image, Backend::Cpu { workers: 2 }).expect("partial-ACK CPU image should validate");

    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full);
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    );
    assert!(
        scalar.is_ok() && cpu.is_ok(),
        "partial ACK outcomes: Scalar={:?}, Cpu={:?}",
        scalar.as_ref().err(),
        cpu.as_ref().err()
    );
    let scalar = scalar.expect("checked scalar success");
    let cpu = cpu.expect("checked CPU success");
    assert_eq!(cpu.result, scalar, "partial-ACK Scalar/CPU byte identity");

    let retransmission = scalar
        .observed_packets
        .iter()
        .find(|packet| {
            matches!(
                packet.kind,
                PacketKind::TcpData(header)
                    if header.retransmission && header.sequence == 1
            )
        })
        .expect("the fourth ACK should retransmit the remainder beginning at sequence 1");
    assert_eq!(retransmission.size_bytes, MSS - 1);
}

#[test]
fn same_timestamp_ack_burst_cannot_escape_tcp_payload_reservation() {
    const ACK_COUNT: u64 = 18;
    let mut control = TcpCongestionControl::reno(MSS);
    let TcpCongestionControl::Reno(ref mut reno) = control else {
        unreachable!()
    };
    reno.cwnd_bytes = ACK_COUNT * MSS;
    let acknowledgments = std::iter::repeat_n(0, 3)
        .chain((1..=ACK_COUNT - 3).map(|segments| segments * MSS))
        .collect::<Vec<_>>();
    assert_eq!(acknowledgments.len(), ACK_COUNT as usize);

    let mut image = tcp_ack_burst_image(control, ACK_COUNT * MSS, &acknowledgments);
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.rto_ns = 1;
    let maximum_sequence = u64::MAX / image.nodes.len() as u64;
    image.host_states[0].next_payload_seq = maximum_sequence - (ACK_COUNT - 1);
    let expected = format!(
        "node NodeId(0) payload identity sequence {} overflows while reserving 55 generated packets",
        image.host_states[0].next_payload_seq
    );

    let outcomes = [
        ("Scalar", Backend::Scalar),
        ("Cpu", Backend::Cpu { workers: 2 }),
    ]
    .map(|(label, backend)| match validate(&image, backend) {
        Err(error) => format!("{label}: rejected: {error}"),
        Ok(()) => {
            let execution = match backend {
                Backend::Scalar => {
                    run_scalar_with_observations(&image, None, ObservationMode::Full).map(|_| ())
                }
                Backend::Cpu { workers } => run_cpu_with_observations(
                    &image,
                    None,
                    CpuConfig {
                        workers,
                        ..CpuConfig::default()
                    },
                    ObservationMode::Full,
                )
                .map(|_| ()),
                Backend::Metal | Backend::Cuda => unreachable!(),
            };
            match execution {
                Ok(()) => format!("{label}: validated and completed"),
                Err(error) => format!("{label}: validated then faulted: {error}"),
            }
        }
    });

    assert_eq!(
        outcomes,
        [
            format!("Scalar: rejected: {expected}"),
            format!("Cpu: rejected: {expected}"),
        ]
    );
}

#[test]
fn cpu_checkpoint_retransmission_uses_source_owned_segment_ledger() {
    let mut image = scheduled_tcp_checkpoint_image(2, 4);
    let node_count = image.nodes.len() as u64;
    for origin_seq in 0..3 {
        let payload = PayloadId(SINK.0 + node_count * origin_seq);
        image.initial_packets.push(PacketDescriptor {
            id: payload,
            flow: FLOW,
            size_bytes: ACK_BYTES,
            ecn_marked: false,
            kind: PacketKind::TcpAck(TcpAckHeader {
                acknowledgment: 0,
                acknowledged_bytes: 0,
                echoed_sent_time_ns: 0,
            }),
        });
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SINK,
                origin_seq,
            },
            target: SOURCE,
            kind: EventKind::RemoteArrival,
            payload,
        });
    }
    image.host_states[1].next_origin_seq = 3;
    image.host_states[1].next_payload_seq = 3;
    image.initial_packets.sort_by_key(|packet| packet.id);
    image.initial_events.sort_by_key(|event| event.key);

    validate(&image, Backend::Scalar).expect("checkpoint scalar image should validate");
    validate(&image, Backend::Cpu { workers: 2 }).expect("checkpoint CPU image should validate");
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("checkpoint scalar execution should retransmit sequence zero");
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("checkpoint CPU execution should retransmit sequence zero");
    assert_eq!(cpu.result, scalar, "checkpoint Scalar/CPU byte identity");
    assert!(scalar.observed_packets.iter().any(|packet| {
        matches!(
            packet.kind,
            PacketKind::TcpData(header) if header.retransmission && header.sequence == 0
        )
    }));
}

#[test]
fn ack_normalized_checkpoint_reconstructs_partial_segment_for_both_backends() {
    let mut image = scheduled_tcp_checkpoint_image(1, 2);
    let generator = &mut image.host_states[0].generators[0];
    generator.feedback.outstanding_bytes = MSS - 1;
    generator.feedback.unacknowledged_bytes = MSS - 1;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.highest_ack = 1;
    tcp.bytes_in_flight = MSS - 1;

    let node_count = image.nodes.len() as u64;
    for origin_seq in 0..3 {
        let payload = PayloadId(SINK.0 + node_count * origin_seq);
        image.initial_packets.push(PacketDescriptor {
            id: payload,
            flow: FLOW,
            size_bytes: ACK_BYTES,
            ecn_marked: false,
            kind: PacketKind::TcpAck(TcpAckHeader {
                acknowledgment: 1,
                acknowledged_bytes: 1,
                echoed_sent_time_ns: 0,
            }),
        });
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SINK,
                origin_seq,
            },
            target: SOURCE,
            kind: EventKind::RemoteArrival,
            payload,
        });
    }
    image.host_states[1].next_origin_seq = 3;
    image.host_states[1].next_payload_seq = 3;
    image.initial_packets.sort_by_key(|packet| packet.id);
    image.initial_events.sort_by_key(|event| event.key);

    validate(&image, Backend::Scalar).expect("partial checkpoint Scalar validation");
    validate(&image, Backend::Cpu { workers: 2 }).expect("partial checkpoint CPU validation");
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("Scalar must reconstruct and retransmit the normalized remainder");
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU must reconstruct and retransmit the normalized remainder");

    assert_eq!(cpu.result, scalar, "partial checkpoint Scalar/CPU identity");
    assert!(scalar.observed_packets.iter().any(|packet| {
        packet.size_bytes == MSS - 1
            && matches!(
                packet.kind,
                PacketKind::TcpData(TcpDataHeader {
                    sequence: 1,
                    retransmission: true,
                    ..
                })
            )
    }));
}

#[test]
fn inconsistent_initial_tcp_segment_sizes_are_rejected_by_both_validators() {
    let mut image = scheduled_tcp_checkpoint_image(1, 2);
    image.initial_packets.push(PacketDescriptor {
        id: PayloadId(4),
        flow: FLOW,
        size_bytes: MSS - 1,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: 0,
            sent_time_ns: 0,
            retransmission: true,
        }),
    });
    image.host_states[0].next_payload_seq = 3;
    image.initial_packets.sort_by_key(|packet| packet.id);

    let expected = "TCP flow FlowId(0) sequence 0 changed segment size from 512 to 511 bytes";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("same-sequence TCP segments with distinct sizes must reject");
        assert_eq!(error.to_string(), expected);
    }
}

#[test]
fn ack_normalization_conflicts_are_rejected_by_both_validators() {
    let mut image = scheduled_tcp_checkpoint_image(1, 2);
    let generator = &mut image.host_states[0].generators[0];
    generator.feedback.outstanding_bytes = MSS - 1;
    generator.feedback.unacknowledged_bytes = MSS - 1;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.highest_ack = 1;
    tcp.bytes_in_flight = MSS - 1;
    image.initial_packets.push(PacketDescriptor {
        id: PayloadId(4),
        flow: FLOW,
        size_bytes: MSS - 2,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: 1,
            sent_time_ns: 0,
            retransmission: true,
        }),
    });
    image.host_states[0].next_payload_seq = 3;
    image.initial_packets.sort_by_key(|packet| packet.id);

    let expected = "TCP flow FlowId(0) sequence 1 changed segment size from 510 to 511 bytes";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("ACK-boundary segment conflicts must reject before construction");
        assert_eq!(error.to_string(), expected);
    }
}

#[test]
fn incomplete_initial_tcp_segment_ledger_is_rejected_by_both_validators() {
    let mut image = scheduled_tcp_checkpoint_image(1, 2);
    image.initial_packets.retain(|packet| {
        !matches!(
            packet.kind,
            PacketKind::TcpData(TcpDataHeader { sequence: 0, .. })
        )
    });
    image
        .initial_events
        .retain(|event| event.payload != PayloadId(0));

    let expected = "flow FlowId(0) TCP segment ledger does not cover unacknowledged byte range 0..512; expected segment at sequence 0";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("an in-flight TCP range requires an exact segment ledger");
        assert_eq!(error.to_string(), expected);
    }
}

#[test]
fn future_initial_tcp_segment_is_rejected_before_fresh_send_collision() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    image.initial_packets.push(PacketDescriptor {
        id: PayloadId(2),
        flow: FLOW,
        size_bytes: MSS - 1,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: MSS,
            sent_time_ns: 0,
            retransmission: false,
        }),
    });
    image.host_states[0].next_payload_seq = 2;
    image.initial_packets.sort_by_key(|packet| packet.id);

    let expected = "flow FlowId(0) TCP segment ledger has unexpected initial segment at sequence 512 at or beyond next sequence 0";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("future TCP ledger entries must reject before construction");
        assert_eq!(error.to_string(), expected);
    }
}

#[test]
fn live_raw_segment_precedes_normalized_ledger_seed_at_partial_horizon() {
    let mut image = scheduled_tcp_checkpoint_image(1, 2);
    let generator = &mut image.host_states[0].generators[0];
    generator.feedback.outstanding_bytes = MSS - 1;
    generator.feedback.unacknowledged_bytes = MSS - 1;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.highest_ack = 1;
    tcp.bytes_in_flight = MSS - 1;

    validate(&image, Backend::Scalar).expect("live/ledger overlap Scalar validation");
    validate(&image, Backend::Cpu { workers: 2 }).expect("live/ledger overlap CPU validation");
    let scalar = run_scalar_with_observations(&image, Some(0), ObservationMode::Full)
        .expect("Scalar partial horizon with live raw descriptor");
    let cpu = run_cpu_with_observations(
        &image,
        Some(0),
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU partial horizon with live raw descriptor");

    assert_eq!(cpu.result, scalar);
    assert!(scalar.resident_packets.iter().any(|packet| {
        packet.id == PayloadId(0)
            && packet.size_bytes == MSS
            && matches!(
                packet.kind,
                PacketKind::TcpData(TcpDataHeader { sequence: 0, .. })
            )
    }));
}

#[test]
fn ledger_only_tcp_seeds_do_not_consume_live_counter_capacity() {
    let mut image = scheduled_tcp_checkpoint_image(1, 2);
    image
        .initial_events
        .retain(|event| event.payload != PayloadId(0));
    let generator = &mut image.host_states[0].generators[0];
    generator.feedback.outstanding_bytes = MSS - 1;
    generator.feedback.unacknowledged_bytes = MSS - 1;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.highest_ack = 1;
    tcp.bytes_in_flight = MSS - 1;
    image.host_states[1].received_packets = u64::MAX - 3;

    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        validate(&image, backend)
            .expect("ledger-only TCP seeds must not consume live packet counter capacity");
    }
}

#[test]
fn partial_ack_and_retransmit_checkpoints_round_trip_byte_identically() {
    let mut image = tcp_ack_burst_image(TcpCongestionControl::reno(MSS), 2 * MSS, &[1; 4]);
    image.stop_time_ns = 1_000_000_001;
    image.links[1].propagation_ns = 10_000;
    for (offset, event) in image
        .initial_events
        .iter_mut()
        .filter(|event| event.key.origin_node == SINK)
        .enumerate()
    {
        event.key.time_ns = 100 + offset as u64;
    }
    image.initial_events.sort_by_key(|event| event.key);

    let uninterrupted = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("uninterrupted partial-ACK campaign");
    let partial_prefix = run_scalar_with_observations(&image, Some(103), ObservationMode::Full)
        .expect("checkpoint after partial ACK and two duplicate ACKs");
    assert!(partial_prefix.resident_packets.iter().any(|packet| {
        packet.size_bytes == MSS - 1
            && matches!(
                packet.kind,
                PacketKind::TcpData(TcpDataHeader { sequence: 1, .. })
            )
    }));
    let after_partial_ack = checkpoint_image(&image, &partial_prefix);
    validate(&after_partial_ack, Backend::Scalar)
        .expect("partial-ACK checkpoint Scalar validation");
    validate(&after_partial_ack, Backend::Cpu { workers: 2 })
        .expect("partial-ACK checkpoint CPU validation");

    let scalar_after_partial =
        run_scalar_with_observations(&after_partial_ack, None, ObservationMode::Full)
            .expect("Scalar continuation after partial ACK");
    let cpu_after_partial = run_cpu_with_observations(
        &after_partial_ack,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU continuation after partial ACK");
    assert_eq!(cpu_after_partial.result, scalar_after_partial);
    assert_eq!(
        stitch_checkpoint_run(&partial_prefix, &scalar_after_partial),
        uninterrupted,
        "partial-ACK checkpoint must reproduce the entire uninterrupted result"
    );
    assert!(scalar_after_partial.observed_packets.iter().any(|packet| {
        packet.size_bytes == MSS - 1
            && matches!(
                packet.kind,
                PacketKind::TcpData(TcpDataHeader {
                    sequence: 1,
                    retransmission: true,
                    ..
                })
            )
    }));

    let retransmit_prefix =
        run_scalar_with_observations(&after_partial_ack, Some(200), ObservationMode::Full)
            .expect("checkpoint after retransmitted remainder crosses the forward path");
    assert!(retransmit_prefix.resident_packets.iter().any(|packet| {
        packet.size_bytes == MSS - 1
            && matches!(
                packet.kind,
                PacketKind::TcpData(TcpDataHeader {
                    sequence: 1,
                    retransmission: true,
                    ..
                })
            )
    }));
    let after_retransmit = checkpoint_image(&after_partial_ack, &retransmit_prefix);
    validate(&after_retransmit, Backend::Scalar)
        .expect("post-retransmit checkpoint Scalar validation");
    validate(&after_retransmit, Backend::Cpu { workers: 2 })
        .expect("post-retransmit checkpoint CPU validation");
    let scalar_after_retransmit =
        run_scalar_with_observations(&after_retransmit, None, ObservationMode::Full)
            .expect("Scalar continuation after retransmit");
    let cpu_after_retransmit = run_cpu_with_observations(
        &after_retransmit,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU continuation after retransmit");
    assert_eq!(cpu_after_retransmit.result, scalar_after_retransmit);
    let through_retransmit = stitch_checkpoint_run(&partial_prefix, &retransmit_prefix);
    assert_eq!(
        stitch_checkpoint_run(&through_retransmit, &scalar_after_retransmit),
        uninterrupted,
        "post-retransmit checkpoint must reproduce the entire uninterrupted result"
    );
}

#[test]
fn receiver_reserves_ack_payloads_for_preloaded_in_flight_data() {
    let mut constant_receiver = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    constant_receiver.initial_packets[0].kind = PacketKind::Data;
    constant_receiver.host_states[0].generators[0].kind =
        FlowGeneratorKind::Constant(ConstantGenerator {
            first_departure_ns: 0,
            interval_ns: 1,
            packet_size_bytes: MSS,
            termination: GeneratorTermination::Bytes(MSS),
        });
    let error = validate(&constant_receiver, Backend::Scalar)
        .expect_err("TCP receiver state must require a TCP generator");
    assert_eq!(
        error.to_string(),
        "host node NodeId(1) owns TCP receiver state for flow FlowId(0), but the flow generator is not TCP"
    );

    let mut constant_tcp_packet = constant_receiver;
    constant_tcp_packet.host_states[1].tcp_receivers.clear();
    constant_tcp_packet.initial_packets.push(PacketDescriptor {
        id: PayloadId(2),
        flow: FLOW,
        size_bytes: MSS,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: 0,
            sent_time_ns: 0,
            retransmission: false,
        }),
    });
    constant_tcp_packet.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: SOURCE,
            origin_seq: 1,
        },
        target: SINK,
        kind: EventKind::RemoteArrival,
        payload: PayloadId(2),
    });
    constant_tcp_packet.host_states[0].next_origin_seq = 2;
    constant_tcp_packet.host_states[0].next_payload_seq = 2;
    constant_tcp_packet
        .initial_packets
        .sort_by_key(|packet| packet.id);
    constant_tcp_packet
        .initial_events
        .sort_by_key(|event| event.key);
    let error = validate(&constant_tcp_packet, Backend::Scalar)
        .expect_err("TCP packets must require a TCP generator");
    assert_eq!(
        error.to_string(),
        "TCP packet PayloadId(2) for flow FlowId(0) requires a TCP generator"
    );

    let image = scheduled_tcp_checkpoint_image(4, 5);

    let mut counter_image = image.clone();
    counter_image.host_states[1].sourced_packets = u64::MAX - 3;
    let counter_expected = format!(
        "node NodeId(1) counter sourced_packets value {} overflows with remaining upper bound 7",
        counter_image.host_states[1].sourced_packets
    );
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&counter_image, backend)
            .expect_err("preloaded data ACKs must be included in receiver counter bounds");
        assert_eq!(error.to_string(), counter_expected);
    }

    let mut image = image;
    let maximum_sequence = u64::MAX / image.nodes.len() as u64;
    image.host_states[1].next_payload_seq = maximum_sequence - 2;
    let expected = format!(
        "node NodeId(1) payload identity sequence {} overflows while reserving 7 generated packets",
        image.host_states[1].next_payload_seq
    );

    let outcomes = [
        ("Scalar", Backend::Scalar),
        ("Cpu", Backend::Cpu { workers: 2 }),
    ]
    .map(|(label, backend)| match validate(&image, backend) {
        Err(error) => format!("{label}: rejected: {error}"),
        Ok(()) => {
            let execution = match backend {
                Backend::Scalar => {
                    run_scalar_with_observations(&image, None, ObservationMode::Full).map(|_| ())
                }
                Backend::Cpu { workers } => run_cpu_with_observations(
                    &image,
                    None,
                    CpuConfig {
                        workers,
                        ..CpuConfig::default()
                    },
                    ObservationMode::Full,
                )
                .map(|_| ()),
                Backend::Metal | Backend::Cuda => unreachable!(),
            };
            match execution {
                Ok(()) => format!("{label}: validated and completed"),
                Err(error) => format!("{label}: validated then faulted: {error}"),
            }
        }
    });

    assert_eq!(
        outcomes,
        [
            format!("Scalar: rejected: {expected}"),
            format!("Cpu: rejected: {expected}"),
        ]
    );
}

#[test]
fn fully_sent_unacknowledged_tcp_requires_its_reverse_ack_channel() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    image.stop_time_ns = 3_000_000_000;
    image.links[0].propagation_ns = 1_500_000_000;
    image.channels = vec![
        RemoteChannel::for_packet_link(image.links[0], 1).unwrap(),
        RemoteChannel::for_packet_link(image.links[1], ACK_BYTES).unwrap(),
    ];

    let uninterrupted = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("uninterrupted final-window timer campaign");
    let prefix = run_scalar_with_observations(
        &image,
        Some(TcpGenerator::INITIAL_RTO_NS),
        ObservationMode::Full,
    )
    .expect("reachable final-window timer boundary");
    let FlowGeneratorKind::Tcp(tcp) = prefix.host_states[0].generators[0].kind else {
        unreachable!()
    };
    assert_eq!(tcp.next_sequence, tcp.total_bytes);
    assert!(tcp.highest_ack < tcp.next_sequence);

    let checkpoint = checkpoint_image(&image, &prefix);
    validate(&checkpoint, Backend::Scalar)
        .expect("the reachable reverse ACK channel must validate for Scalar");
    validate(&checkpoint, Backend::Cpu { workers: 2 })
        .expect("the reachable reverse ACK channel must validate for CPU");
    let scalar = run_scalar_with_observations(&checkpoint, None, ObservationMode::Full)
        .expect("Scalar continuation with the reverse channel");
    let cpu = run_cpu_with_observations(
        &checkpoint,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU continuation with the reverse channel");
    assert_eq!(cpu.result, scalar);
    assert_eq!(stitch_checkpoint_run(&prefix, &scalar), uninterrupted);

    let completed_checkpoint = checkpoint_image(&image, &uninterrupted);
    validate(&completed_checkpoint, Backend::Scalar)
        .expect("a completed runtime checkpoint must remain valid for Scalar");
    validate(&completed_checkpoint, Backend::Cpu { workers: 2 })
        .expect("a completed runtime checkpoint must remain valid for CPU");
    let mut quiescent_without_channels = completed_checkpoint;
    quiescent_without_channels.channels.clear();
    validate(&quiescent_without_channels, Backend::Scalar)
        .expect("quiescent completed TCP does not require dormant channels for Scalar");
    validate(&quiescent_without_channels, Backend::Cpu { workers: 2 })
        .expect("quiescent completed TCP does not require dormant channels for CPU");
    // Any data of the flow requires them, also a segment that waits nowhere. Its own route is
    // declared here, so the refusal is about the reverse channel.
    quiescent_without_channels.channels = checkpoint.channels.clone();
    quiescent_without_channels
        .channels
        .retain(|channel| channel.link != REVERSE);
    let segment = *checkpoint
        .initial_packets
        .iter()
        .find(|packet| packet.kind.is_data())
        .expect("the boundary has an unacknowledged segment");
    quiescent_without_channels.initial_packets.push(segment);
    quiescent_without_channels
        .initial_packets
        .sort_by_key(|packet| packet.id);
    let expected = "link LinkId(1) can emit RemoteArrival from node NodeId(1) to node NodeId(0), but no channel is declared";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&quiescent_without_channels, backend)
            .expect_err("resident TCP data requires the reverse ACK channel");
        assert_eq!(error.to_string(), expected);
    }

    let mut missing_reverse = checkpoint;
    missing_reverse
        .channels
        .retain(|channel| channel.link != REVERSE);
    let expected = "link LinkId(1) can emit RemoteArrival from node NodeId(1) to node NodeId(0), but no channel is declared";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&missing_reverse, backend)
            .expect_err("an in-flight TCP segment requires its reverse ACK channel");
        assert_eq!(error.to_string(), expected);
    }
}

#[test]
fn scheduled_active_timer_preserves_validate_execute_checkpoint_closure() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    image.stop_time_ns = 0;
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.last_attempt = PayloadId(2);
    tcp.timer_generation = 1;
    tcp.active_timer = Some(TcpTimerState {
        attempt: PayloadId(2),
        sequence: 0,
        deadline_ns: 0,
        generation: 1,
        rto_ns: TcpGenerator::INITIAL_RTO_NS,
    });

    let outcomes = [Backend::Scalar, Backend::Cpu { workers: 2 }].map(|backend| {
        if let Err(error) = validate(&image, backend) {
            return format!("{backend}: rejected input: {error}");
        }
        let result = match backend {
            Backend::Scalar => run_scalar_with_observations(&image, None, ObservationMode::Full)
                .expect("accepted Scalar image must execute"),
            Backend::Cpu { workers } => {
                run_cpu_with_observations(
                    &image,
                    None,
                    CpuConfig {
                        workers,
                        ..CpuConfig::default()
                    },
                    ObservationMode::Full,
                )
                .expect("accepted CPU image must execute")
                .result
            }
            Backend::Metal | Backend::Cuda => unreachable!(),
        };
        let checkpoint = checkpoint_image(&image, &result);
        match validate(&checkpoint, backend) {
            Ok(()) => format!("{backend}: accepted input and continuation"),
            Err(error) => format!("{backend}: accepted input but rejected continuation: {error}"),
        }
    });

    let expected = "flow FlowId(0) TCP generator is Scheduled with an active retransmission timer";
    assert_eq!(
        outcomes,
        [
            format!("Scalar: rejected input: {expected}"),
            format!("Cpu: rejected input: {expected}"),
        ]
    );
}

#[test]
fn reachable_recovery_timer_may_precede_the_latest_attempt() {
    for control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
    ] {
        let image = recovery_campaign_image(control);
        let prefix = run_scalar_with_observations(&image, Some(6), ObservationMode::Full)
            .unwrap_or_else(|error| panic!("{} recovery prefix: {error}", control.label()));
        let FlowGeneratorKind::Tcp(tcp) = prefix.host_states[0].generators[0].kind else {
            unreachable!()
        };
        let timer = tcp.active_timer.expect("recovery keeps the oldest timer");
        assert_eq!(tcp.control.phase(), TcpPhase::FastRecovery);
        assert_ne!(timer.attempt, tcp.last_attempt);

        let checkpoint = checkpoint_image(&image, &prefix);
        validate(&checkpoint, Backend::Scalar)
            .unwrap_or_else(|error| panic!("{} Scalar checkpoint: {error}", control.label()));
        validate(&checkpoint, Backend::Cpu { workers: 2 })
            .unwrap_or_else(|error| panic!("{} CPU checkpoint: {error}", control.label()));
        let scalar = run_scalar_with_observations(&checkpoint, None, ObservationMode::Full)
            .unwrap_or_else(|error| panic!("{} Scalar continuation: {error}", control.label()));
        let cpu = run_cpu_with_observations(
            &checkpoint,
            None,
            CpuConfig {
                workers: 2,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("{} CPU continuation: {error}", control.label()));
        assert_eq!(cpu.result, scalar, "{} continuation", control.label());
    }
}

#[test]
fn retransmission_timer_requires_unacknowledged_ledger_coverage() {
    for status in [GeneratorStatus::Finished, GeneratorStatus::Blocked] {
        let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
        image.stop_time_ns = 0;
        image.initial_events.clear();
        let generator = &mut image.host_states[0].generators[0];
        generator.packets_emitted = 1;
        generator.bytes_emitted = MSS;
        generator.next_emission.status = status;
        generator.feedback.outstanding_bytes = 0;
        generator.feedback.unacknowledged_bytes = 0;
        let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
            unreachable!()
        };
        tcp.next_sequence = MSS;
        tcp.highest_ack = MSS;
        tcp.last_attempt = FIRST;
        tcp.timer_generation = 1;
        tcp.active_timer = Some(TcpTimerState {
            attempt: FIRST,
            sequence: MSS,
            deadline_ns: 0,
            generation: 1,
            rto_ns: TcpGenerator::INITIAL_RTO_NS,
        });
        image.host_states[0].sourced_packets = 1;
        image.host_states[0].departed_packets = 1;
        image.host_states[1].sourced_packets = 1;
        image.host_states[1].departed_packets = 1;
        image.host_states[1].received_packets = 1;
        image.host_states[1].tcp_receivers[0].next_expected_sequence = MSS;
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::RetransmissionTimeout),
                origin_node: SOURCE,
                origin_seq: 0,
            },
            target: SOURCE,
            kind: EventKind::RetransmissionTimeout,
            payload: FIRST,
        });

        let expected = match status {
            GeneratorStatus::Finished => {
                "flow FlowId(0) TCP generator is Finished with an active retransmission timer"
            }
            GeneratorStatus::Blocked => {
                "flow FlowId(0) TCP generator is Blocked without unacknowledged data"
            }
            GeneratorStatus::Scheduled | GeneratorStatus::Stopped => unreachable!(),
        };
        for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
            let error = validate(&image, backend)
                .expect_err("a timer cannot target the empty acknowledged ledger range");
            assert_eq!(error.to_string(), expected);
        }
    }
}

#[test]
fn a_host_sends_only_its_own_flows_in_order() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    let rejected = |change: fn(&mut SimulationImage), expected: String| {
        let mut image = image.clone();
        change(&mut image);
        let error = validate(&image, Backend::Scalar).expect_err(&expected);
        assert_eq!(error.to_string(), expected);
    };
    rejected(
        |image| {
            let sender = image.host_states[0].generators[0];
            image.host_states[0].generators.push(sender);
        },
        format!(
            "host node {SOURCE:?} generator 1 flow FlowId(0) does not advance previous flow FlowId(0)"
        ),
    );
    rejected(
        |image| image.host_states[0].generators[0].flow = FlowId(7),
        format!("host node {SOURCE:?} generator 0 references unknown flow FlowId(7)"),
    );
    rejected(
        |image| {
            let sender = image.host_states[0].generators.pop().expect("one sender");
            image.host_states[1].generators.push(sender);
        },
        format!(
            "host node {SINK:?} owns generator for flow FlowId(0), but the flow source is {SOURCE:?}"
        ),
    );
}

/// The status, the byte counters and the timer of a sender must agree.
#[test]
fn sender_status_must_agree_with_its_counters() {
    let fresh = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    let at = |stop| {
        let run = run_scalar_with_observations(&fresh, Some(stop), ObservationMode::Full)
            .expect("TCP prefix");
        checkpoint_image(&fresh, &run)
    };
    let (blocked, done) = (at(1), at(fresh.stop_time_ns));
    let status =
        |status| move |sender: &mut FlowGeneratorState| sender.next_emission.status = status;
    let newer_timer = |sender: &mut FlowGeneratorState| {
        let FlowGeneratorKind::Tcp(ref mut tcp) = sender.kind else {
            unreachable!()
        };
        tcp.timer_generation += 1;
    };
    let fewer_bytes = |sender: &mut FlowGeneratorState| sender.bytes_emitted -= 1;
    let sent = format!(
        "TCP emitted bytes {} do not match next sequence {MSS}",
        MSS - 1
    );
    type Change<'a> = &'a dyn Fn(&mut FlowGeneratorState);
    let cases: [(&SimulationImage, Change<'_>, &str); 5] = [
        (
            &done,
            &status(GeneratorStatus::Scheduled),
            "has a scheduled emission after its TCP generator finished",
        ),
        (
            &fresh,
            &status(GeneratorStatus::Finished),
            "TCP generator is Finished before all bytes are acknowledged",
        ),
        (
            &fresh,
            &status(GeneratorStatus::Stopped),
            "TCP generator cannot use the open-loop Stopped state",
        ),
        (
            &blocked,
            &newer_timer,
            "TCP active retransmission timer is inconsistent with sender state",
        ),
        (&blocked, &fewer_bytes, &sent),
    ];
    for (image, change, expected) in cases {
        let mut image = image.clone();
        change(&mut image.host_states[0].generators[0]);
        let error = validate(&image, Backend::Scalar).expect_err(expected);
        assert_eq!(error.to_string(), format!("flow FlowId(0) {expected}"));
    }
}

#[test]
fn active_timer_attempt_must_be_source_allocated() {
    let image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let prefix = run_scalar_with_observations(&image, Some(1), ObservationMode::Full)
        .expect("initial TCP send should produce a blocked checkpoint");
    let mut checkpoint = checkpoint_image(&image, &prefix);
    let next_payload_seq = checkpoint.host_states[0].next_payload_seq;
    let unallocated =
        PayloadId::from_node_sequence(SOURCE, checkpoint.nodes.len() as u64, next_payload_seq)
            .expect("small fixture payload identity");
    let FlowGeneratorKind::Tcp(ref mut tcp) = checkpoint.host_states[0].generators[0].kind else {
        unreachable!()
    };
    let timer = tcp
        .active_timer
        .as_mut()
        .expect("blocked sender has an active timer");
    let old_attempt = timer.attempt;
    timer.attempt = unallocated;
    checkpoint
        .initial_events
        .iter_mut()
        .find(|event| {
            event.kind == EventKind::RetransmissionTimeout && event.payload == old_attempt
        })
        .expect("checkpoint contains the timer event")
        .payload = unallocated;

    let expected = format!(
        "flow FlowId(0) TCP active retransmission timer attempt {unallocated:?} was not allocated by source node NodeId(0)"
    );
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&checkpoint, backend)
            .expect_err("timer identity must name an already allocated source attempt");
        assert_eq!(error.to_string(), expected);
    }
}

#[test]
fn a_cubic_window_outside_the_fixed_point_domain_is_refused() {
    let image = recovery_campaign_image(TcpCongestionControl::cubic(MSS));
    let refused = |window: Option<usize>| {
        let mut image = image.clone();
        let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
            unreachable!()
        };
        let TcpCongestionControl::Cubic(state) = &mut tcp.control else {
            unreachable!()
        };
        let windows = [
            &mut state.cwnd_scaled,
            &mut state.ssthresh_scaled,
            &mut state.w_est_scaled,
            &mut state.w_max_scaled,
            &mut state.w_last_max_scaled,
        ];
        for (index, value) in windows.into_iter().enumerate() {
            if window == Some(index) {
                *value = u64::MAX;
            }
        }
        if window == Some(5) {
            state.cwnd_scaled = 0;
        }
        validate(&image, Backend::Scalar)
            .err()
            .map(|error| error.to_string())
    };
    assert_eq!(refused(None), None);
    for window in 0..6 {
        assert_eq!(
            refused(Some(window)).as_deref(),
            Some("flow FlowId(0) CUBIC window outside the fixed-point domain")
        );
    }
}

#[test]
fn fast_recovery_cannot_retransmit_beyond_the_sent_ledger() {
    for control in [
        TcpCongestionControl::reno(MSS),
        TcpCongestionControl::cubic(MSS),
    ] {
        let image = recovery_campaign_image(control);
        let prefix = run_scalar_with_observations(&image, Some(6), ObservationMode::Full)
            .unwrap_or_else(|error| panic!("{} recovery prefix: {error}", control.label()));
        for corrupt_generator_bound in [false, true] {
            let mut checkpoint = checkpoint_image(&image, &prefix);
            let FlowGeneratorKind::Tcp(ref mut tcp) = checkpoint.host_states[0].generators[0].kind
            else {
                unreachable!()
            };
            assert_eq!(tcp.control.phase(), TcpPhase::FastRecovery);
            let unsent_sequence = tcp.next_sequence + 1;
            if corrupt_generator_bound {
                tcp.recovery_high_sequence = unsent_sequence;
            } else {
                match &mut tcp.control {
                    TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
                        state.recovery_high_sequence = unsent_sequence;
                    }
                    TcpCongestionControl::Cubic(state) => {
                        state.recovery_high_sequence = unsent_sequence;
                    }
                }
            }

            let expected = format!(
                "flow FlowId(0) TCP recovery can retransmit beyond next sequence {}",
                tcp.next_sequence
            );
            for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
                let error = validate(&checkpoint, backend).expect_err(
                    "every recovery retransmission target must stay inside the sent ledger",
                );
                assert_eq!(error.to_string(), expected);
            }
        }
    }
}

#[test]
fn one_timeout_event_cannot_drive_two_blocked_tcp_flows() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    image.stop_time_ns = TcpGenerator::INITIAL_RTO_NS;
    image.initial_events.clear();
    image.initial_packets[0].size_bytes = MSS;
    let generator = &mut image.host_states[0].generators[0];
    generator.packets_emitted = 1;
    generator.bytes_emitted = MSS;
    generator.next_emission.status = GeneratorStatus::Blocked;
    generator.feedback.outstanding_bytes = MSS;
    generator.feedback.unacknowledged_bytes = MSS;
    let FlowGeneratorKind::Tcp(ref mut tcp) = generator.kind else {
        unreachable!()
    };
    tcp.next_sequence = MSS;
    tcp.bytes_in_flight = MSS;
    tcp.last_attempt = FIRST;
    tcp.timer_generation = 1;
    tcp.active_timer = Some(TcpTimerState {
        attempt: FIRST,
        sequence: 0,
        deadline_ns: TcpGenerator::INITIAL_RTO_NS,
        generation: 1,
        rto_ns: TcpGenerator::INITIAL_RTO_NS,
    });
    image.host_states[0].sourced_packets = 1;
    image.host_states[0].departed_packets = 1;

    let mut second_flow = image.flows[0].clone();
    second_flow.id = FlowId(1);
    image.flows.push(second_flow);
    let mut second_generator = image.host_states[0].generators[0];
    second_generator.flow = FlowId(1);
    second_generator.next_emission.payload = PayloadId(2);
    let FlowGeneratorKind::Tcp(ref mut second_tcp) = second_generator.kind else {
        unreachable!()
    };
    second_tcp.last_attempt = PayloadId(2);
    image.host_states[0].generators.push(second_generator);
    image.host_states[0].next_payload_seq = 2;
    image.host_states[0].sourced_packets = 2;
    image.host_states[0].departed_packets = 2;
    let mut second_receiver = image.host_states[1].tcp_receivers[0].clone();
    second_receiver.flow = FlowId(1);
    image.host_states[1].tcp_receivers.push(second_receiver);
    image.initial_packets.push(PacketDescriptor {
        id: PayloadId(2),
        flow: FlowId(1),
        size_bytes: MSS,
        ecn_marked: false,
        kind: PacketKind::TcpData(TcpDataHeader {
            sequence: 0,
            sent_time_ns: 0,
            retransmission: false,
        }),
    });
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: TcpGenerator::INITIAL_RTO_NS,
            phase: event_phase(EventKind::RetransmissionTimeout),
            origin_node: SOURCE,
            origin_seq: 0,
        },
        target: SOURCE,
        kind: EventKind::RetransmissionTimeout,
        payload: FIRST,
    });

    let expected = "flows FlowId(0) and FlowId(1) TCP active retransmission timers share event identity at node NodeId(0), payload PayloadId(0), deadline 1000000000";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("one timeout event cannot be claimed by two blocked generators");
        assert_eq!(error.to_string(), expected);
    }
}

#[test]
fn zero_flight_duplicate_acks_do_not_preempt_a_scheduled_send() {
    let mut image = tcp_ack_burst_image(TcpCongestionControl::reno(MSS), MSS, &[0, 0, 0]);
    image.stop_time_ns = 100;
    image.host_states[0].generators[0]
        .next_emission
        .departure_time_ns = 100;
    let PacketKind::TcpData(ref mut header) = image.initial_packets[0].kind else {
        unreachable!()
    };
    header.sent_time_ns = 100;
    image
        .initial_events
        .iter_mut()
        .find(|event| event.kind == EventKind::PacketArrival)
        .expect("scheduled source event")
        .key
        .time_ns = 100;
    image.initial_events.sort_by_key(|event| event.key);

    validate(&image, Backend::Scalar).expect("stale zero-flight ACKs are safe for Scalar");
    validate(&image, Backend::Cpu { workers: 2 }).expect("stale zero-flight ACKs are safe for CPU");
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("zero-flight ACKs must not invalidate the scheduled send");
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU zero-flight ACK handling")
    .result;
    assert_eq!(cpu, scalar);
    assert_eq!(
        scalar.host_states[0].generators[0].packets_emitted, 1,
        "the original scheduled segment must be emitted exactly once"
    );
}

#[test]
fn advancing_ack_does_not_preempt_a_scheduled_send() {
    let mut image = scheduled_tcp_checkpoint_image(1, 2);
    image.stop_time_ns = 200;
    let scheduled_payload = image.host_states[0].generators[0].next_emission.payload;
    image.host_states[0].generators[0]
        .next_emission
        .departure_time_ns = 100;
    let scheduled_event = image
        .initial_events
        .iter_mut()
        .find(|event| event.kind == EventKind::PacketArrival)
        .expect("scheduled source event");
    scheduled_event.key.time_ns = 100;
    let scheduled_packet = image
        .initial_packets
        .iter_mut()
        .find(|packet| packet.id == scheduled_payload)
        .expect("scheduled source descriptor");
    let PacketKind::TcpData(ref mut header) = scheduled_packet.kind else {
        unreachable!()
    };
    header.sent_time_ns = 100;
    image.initial_events.sort_by_key(|event| event.key);

    validate(&image, Backend::Scalar).expect("advancing-ACK image is valid for Scalar");
    validate(&image, Backend::Cpu { workers: 2 }).expect("advancing-ACK image is valid for CPU");
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("the advancing ACK must preserve the reserved scheduled send");
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU advancing-ACK handling")
    .result;

    assert_eq!(cpu, scalar);
    let prefix = run_scalar_with_observations(&image, Some(100), ObservationMode::Full)
        .expect("Scalar prefix after ACK and before the scheduled send");
    let cpu_prefix = run_cpu_with_observations(
        &image,
        Some(100),
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU prefix after ACK and before the scheduled send")
    .result;
    assert_eq!(cpu_prefix, prefix);
    let FlowGeneratorKind::Tcp(prefix_tcp) = prefix.host_states[0].generators[0].kind else {
        unreachable!()
    };
    assert_eq!(prefix_tcp.highest_ack, MSS);
    assert_eq!(
        prefix.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Scheduled
    );
    let prefix_checkpoint = checkpoint_image(&image, &prefix);
    validate(&prefix_checkpoint, Backend::Scalar).expect("Scalar prefix checkpoint must validate");
    validate(&prefix_checkpoint, Backend::Cpu { workers: 2 })
        .expect("CPU prefix checkpoint must validate");
    let scalar_continuation =
        run_scalar_with_observations(&prefix_checkpoint, None, ObservationMode::Full)
            .expect("Scalar continuation must preserve the scheduled send");
    let cpu_continuation = run_cpu_with_observations(
        &prefix_checkpoint,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU continuation must preserve the scheduled send")
    .result;
    assert_eq!(cpu_continuation, scalar_continuation);
    assert_eq!(stitch_checkpoint_run(&prefix, &scalar_continuation), scalar);
    assert_eq!(scalar.host_states[0].generators[0].packets_emitted, 2);
    assert_eq!(
        scalar
            .observed_packets
            .iter()
            .filter(|packet| packet.id == scheduled_payload)
            .count(),
        1,
        "the reserved scheduled descriptor must be emitted exactly once"
    );
    let checkpoint = checkpoint_image(&image, &scalar);
    validate(&checkpoint, Backend::Scalar).expect("Scalar continuation must validate");
    validate(&checkpoint, Backend::Cpu { workers: 2 }).expect("CPU continuation must validate");
}

#[test]
fn loss_acks_before_a_scheduled_send_still_retransmit() {
    let mut image = scheduled_tcp_checkpoint_image(1, 2);
    image.stop_time_ns = 200;
    let scheduled_payload = image.host_states[0].generators[0].next_emission.payload;
    image.host_states[0].generators[0]
        .next_emission
        .departure_time_ns = 100;
    image.initial_events.retain(|event| event.payload != FIRST);
    let scheduled_event = image
        .initial_events
        .iter_mut()
        .find(|event| event.kind == EventKind::PacketArrival)
        .expect("scheduled source event");
    scheduled_event.key.time_ns = 100;
    let scheduled_packet = image
        .initial_packets
        .iter_mut()
        .find(|packet| packet.id == scheduled_payload)
        .expect("scheduled source descriptor");
    let PacketKind::TcpData(ref mut header) = scheduled_packet.kind else {
        unreachable!()
    };
    header.sent_time_ns = 100;

    let node_count = image.nodes.len() as u64;
    for origin_seq in 0..3 {
        let payload = PayloadId(SINK.0 + node_count * origin_seq);
        image.initial_packets.push(PacketDescriptor {
            id: payload,
            flow: FLOW,
            size_bytes: ACK_BYTES,
            ecn_marked: false,
            kind: PacketKind::TcpAck(TcpAckHeader {
                acknowledgment: 0,
                acknowledged_bytes: 0,
                echoed_sent_time_ns: 0,
            }),
        });
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: origin_seq + 1,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SINK,
                origin_seq,
            },
            target: SOURCE,
            kind: EventKind::RemoteArrival,
            payload,
        });
    }
    image.host_states[1].next_origin_seq = 3;
    image.host_states[1].next_payload_seq = 3;
    image.initial_packets.sort_by_key(|packet| packet.id);
    image.initial_events.sort_by_key(|event| event.key);

    validate(&image, Backend::Scalar).expect("loss-ACK image is valid for Scalar");
    validate(&image, Backend::Cpu { workers: 2 }).expect("loss-ACK image is valid for CPU");
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("Scalar must retain fast retransmit before the scheduled send");
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU must retain fast retransmit before the scheduled send")
    .result;

    assert_eq!(cpu, scalar);
    let prefix = run_scalar_with_observations(&image, Some(100), ObservationMode::Full)
        .expect("Scalar loss-recovery prefix before the scheduled send");
    let cpu_prefix = run_cpu_with_observations(
        &image,
        Some(100),
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU loss-recovery prefix before the scheduled send")
    .result;
    assert_eq!(cpu_prefix, prefix);
    assert_eq!(
        prefix.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Scheduled
    );
    let prefix_checkpoint = checkpoint_image(&image, &prefix);
    validate(&prefix_checkpoint, Backend::Scalar).expect("Scalar prefix checkpoint must validate");
    validate(&prefix_checkpoint, Backend::Cpu { workers: 2 })
        .expect("CPU prefix checkpoint must validate");
    let scalar_continuation =
        run_scalar_with_observations(&prefix_checkpoint, None, ObservationMode::Full)
            .expect("Scalar loss-recovery continuation");
    let cpu_continuation = run_cpu_with_observations(
        &prefix_checkpoint,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("CPU loss-recovery continuation")
    .result;
    assert_eq!(cpu_continuation, scalar_continuation);
    assert_eq!(stitch_checkpoint_run(&prefix, &scalar_continuation), scalar);
    assert!(scalar.observed_packets.iter().any(|packet| {
        matches!(
            packet.kind,
            PacketKind::TcpData(TcpDataHeader {
                sequence: 0,
                retransmission: true,
                ..
            })
        )
    }));
    let checkpoint = checkpoint_image(&image, &scalar);
    validate(&checkpoint, Backend::Scalar).expect("Scalar continuation must validate");
    validate(&checkpoint, Backend::Cpu { workers: 2 }).expect("CPU continuation must validate");
}

/// The TCP segment-ledger scan reports the *first* offending initial segment of the generator's
/// flow, in `initial_packets` order. Two future segments pin that order: a walk that visited the
/// flow's packets in any other order would name sequence 1024 instead of 512.
#[test]
fn future_initial_tcp_segments_report_the_first_offender_in_initial_packet_order() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), 4 * MSS);
    // SOURCE is node 0 of 2, so it owns the even PayloadIds at sequences 1 and 2.
    for (id, sequence) in [(2_u64, MSS), (4, 2 * MSS)] {
        image.initial_packets.push(PacketDescriptor {
            id: PayloadId(id),
            flow: FLOW,
            size_bytes: MSS - 1,
            ecn_marked: false,
            kind: PacketKind::TcpData(TcpDataHeader {
                sequence,
                sent_time_ns: 0,
                retransmission: false,
            }),
        });
    }
    image.host_states[0].next_payload_seq = 3;
    image.initial_packets.sort_by_key(|packet| packet.id);

    let expected = "flow FlowId(0) TCP segment ledger has unexpected initial segment at sequence 512 at or beyond next sequence 0";
    for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
        let error = validate(&image, backend)
            .expect_err("future TCP ledger entries must reject before construction");
        assert_eq!(error.to_string(), expected);
    }
}

#[test]
fn acknowledged_tcp_ready_token_cannot_be_imported() {
    let mut image = scheduled_tcp_checkpoint_image(2, 3);
    let source = &mut image.host_states[0];
    source.queue.push_back(PayloadId(2));
    source.tx_ready_pending = true;
    let generator = &mut source.generators[0];
    let FlowGeneratorKind::Tcp(tcp) = &mut generator.kind else {
        unreachable!()
    };
    tcp.highest_ack = MSS;
    tcp.bytes_in_flight = MSS;
    generator.feedback.outstanding_bytes = MSS;
    generator.feedback.unacknowledged_bytes = MSS;
    image.host_states[1].tcp_receivers[0].next_expected_sequence = MSS;
    // The first segment is already acknowledged. Its payload is still a
    // live TxReady token for the next queued segment.
    image.initial_events.truncate(1);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::TxReady),
            origin_node: SOURCE,
            origin_seq: 1,
        },
        target: SOURCE,
        kind: EventKind::TxReady,
        payload: FIRST,
    });

    admission::reject_ready(&image);

    // ACK 0 really has arrived, but its same-instant ready trigger was drained.
    let fresh = tcp_image(TcpCongestionControl::reno(MSS), 3 * MSS);
    let prefix = admission::checkpoint(fresh, 46);
    let FlowGeneratorKind::Tcp(sender) = prefix.host_states[0].generators[0].kind else {
        unreachable!()
    };
    assert_eq!(sender.highest_ack, MSS);
    let zero = admission::resume(&prefix, Some(0));
    assert_eq!(zero.resident_packets, prefix.initial_packets);
    assert_eq!(zero.pending_events, prefix.initial_events);
    admission::resume(&checkpoint_image(&prefix, &zero), None);
}

#[test]
fn tcp_scheduled_payload_belongs_to_its_flow() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    // Add a second sender and receiver, keeping just flow 0's packet and event.
    let mut flow = image.flows[0].clone();
    flow.id = FlowId(1);
    let mut generator = image.host_states[0].generators[0];
    let mut receiver = image.host_states[1].tcp_receivers[0].clone();
    generator.flow = flow.id;
    receiver.flow = flow.id;
    image.flows.push(flow);
    image.host_states[0].generators.push(generator);
    image.host_states[0].next_origin_seq = 2;
    image.host_states[0].next_payload_seq = 2;
    image.host_states[1].tcp_receivers.push(receiver);
    if validate(&image, Backend::Scalar).is_ok() {
        let result = days_executor::run_scalar(&image, None).unwrap();
        let second = &result.host_states[0].generators[1];
        panic!(
            "one PacketArrival cannot start two flows, second {:?} with {} pending events",
            second.next_emission,
            result.pending_events.len()
        );
    }
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[test]
fn metal_restart_keeps_the_ledger_only_segment_unmarked() {
    // Scalar stopped after the switch marked the first segment, before delivery at 451 ns.
    let image = data_descendant_chain_forward_ecn_checkpoint();
    let marked = image
        .initial_packets
        .iter()
        .find(|p| p.id == FIRST)
        .unwrap();
    assert!(marked.ecn_marked);
    validate(&image, Backend::Metal).unwrap();

    // After delivery and before its ACK (459 ns), only the sender ledger holds this segment.
    let end = Some(452);
    let mode = ObservationMode::Summary;
    let scalar = run_scalar_with_observations(&image, end, mode).unwrap();
    // Both continuous and resumed runs must retain the unmarked ledger copy of
    // payload 0 from delivery at 451 ns until the ACK at 459 ns.
    let mut fresh = switched_tcp_image(TcpCongestionControl::cubic(MSS), SchedulerKind::Fifo, 64);
    let FlowGeneratorKind::Tcp(ref mut tcp) = fresh.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.total_bytes = 2 * MSS;
    fresh.stop_time_ns = image.stop_time_ns;
    fresh.switch_states[0].queues[0].drop_mark = image.switch_states[0].queues[0].drop_mark;
    let continuous = run_scalar_with_observations(&fresh, end, mode).unwrap();
    assert!(continuous.resident_packets.contains(&PacketDescriptor {
        ecn_marked: false,
        ..*marked
    }));
    assert_eq!(scalar.resident_packets, continuous.resident_packets);
    let metal = run_metal_with_observations(&image, end, MetalConfig::default(), mode).unwrap();
    assert_eq!(metal.result.resident_packets, scalar.resident_packets);
    assert_eq!(metal.result, scalar);
}

fn tcp_ready_checkpoint(marked: bool) -> SimulationImage {
    let mut image = scheduled_tcp_checkpoint_image(2, 3);
    let source = &mut image.host_states[0];
    source.queue.push_back(PayloadId(2));
    source.tx_ready_pending = true;
    image.initial_packets[0].ecn_marked = marked;
    image.initial_events.truncate(1);
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: event_phase(EventKind::TxReady),
            origin_node: SOURCE,
            origin_seq: 1,
        },
        target: SOURCE,
        kind: EventKind::TxReady,
        payload: FIRST,
    });
    image
}

#[test]
fn tcp_ready_alone_cannot_carry_a_wire_mark() {
    admission::reject_ready(&tcp_ready_checkpoint(true));
}

#[test]
fn tcp_ready_preserves_a_separately_referenced_marked_segment() {
    // A separate queue or wire placement cannot make an imported
    // same-instant continuation part of a producer checkpoint.
    let mut queued = tcp_ready_checkpoint(true);
    queued.host_states[0].queue.push_back(FIRST);
    let mut in_flight = tcp_ready_checkpoint(true);
    in_flight.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: SOURCE,
            origin_seq: 2,
        },
        target: SINK,
        kind: EventKind::RemoteArrival,
        payload: FIRST,
    });

    for image in [tcp_ready_checkpoint(false), queued, in_flight] {
        admission::reject_ready(&image);
    }

    // A real cut can contain both marked segments, one in flight
    // and the other waiting for the switch port.
    let saved = admission::checkpoint(two_segment_switch_image(true), 100);
    let queue = &saved.switch_states[0].queues[0];
    assert_eq!(queue.in_service, Some(FIRST));
    assert_eq!(queue.queue.len(), 1);
    assert!(!queue.tx_ready_pending);
    for id in [FIRST, queue.queue[0]] {
        assert!(
            saved
                .initial_packets
                .iter()
                .any(|p| p.id == id && p.ecn_marked)
        );
    }
    let zero = admission::resume(&saved, Some(0));
    assert_eq!(zero.pending_events, saved.initial_events);
    assert_eq!(zero.resident_packets, saved.initial_packets);
}

#[test]
fn tcp_receive_intervals_are_canonical_and_bounded() {
    use days_executor::TcpReceiveRange;
    let mut valid = scheduled_tcp_checkpoint_image(4, 5);
    valid
        .initial_events
        .retain(|e| e.kind == EventKind::PacketArrival || e.payload == FIRST);
    let span = |start, end| TcpReceiveRange { start, end };
    valid.host_states[1].tcp_receivers[0].out_of_order =
        vec![span(MSS, 2 * MSS), span(3 * MSS, 4 * MSS)];
    for invalid in [
        span(0, 1),
        span(MSS, MSS),
        span(2 * MSS, 3 * MSS),
        span(MSS + 1, 3 * MSS),
        span(3 * MSS, 5 * MSS + 1),
    ] {
        let mut edited = valid.clone();
        edited.host_states[1].tcp_receivers[0].out_of_order[1] = invalid;
        admission::reject(&edited, "noncanonical TCP receive range");
    }
    let received = admission::resume(&valid, None);
    assert_eq!(
        received.host_states[1].tcp_receivers[0].next_expected_sequence,
        2 * MSS
    );
}

#[test]
fn tcp_duplicate_must_fit_the_sequence_space_before_ledger_trimming() {
    let fresh = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let finished = admission::checkpoint(fresh.clone(), 100);
    let mut edited = finished.clone();
    let mut data = fresh.initial_packets[0];
    let PacketKind::TcpData(ref mut header) = data.kind else {
        unreachable!()
    };
    header.sequence = 2 * MSS - 1;
    edited.initial_packets.push(data);
    admission::reject(&edited, "TCP data exceeds its byte sequence space");
    admission::resume(&finished, None);
}

#[test]
fn generic_data_cannot_replace_a_tcp_segment() {
    let valid = scheduled_tcp_checkpoint_image(1, 2);
    let mut wrong = valid.clone();
    wrong.initial_packets[0].kind = PacketKind::Data;
    admission::reject(&wrong, "generic Data on a TCP flow");
    admission::resume(&valid, Some(0));
}

#[test]
fn scheduled_tcp_segment_names_its_sender() {
    let fresh = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    let mut edited = fresh.clone();
    edited.initial_packets[0].flow = FlowId(1);
    admission::reject(&edited, "belongs to flow");
    admission::resume(&fresh, None);
}

#[test]
fn unmarked_tcp_completion_requires_a_remote_arrival() {
    // A missing wire copy would survive completion on the host even after
    // the RTO replaces the unmarked ledger entry with another attempt.
    let fresh = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    let mut orphan = admission::checkpoint(fresh, 1);
    assert_eq!(orphan.host_states[0].in_service, Some(FIRST));
    let drained = admission::resume(&orphan, None);
    assert!(drained.resident_packets.is_empty());
    orphan
        .initial_events
        .retain(|event| event.kind != EventKind::RemoteArrival || event.payload != FIRST);
    admission::reject(&orphan, "completion has no RemoteArrival");
}

#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
#[test]
fn marked_tcp_completion_requires_a_remote_arrival() {
    let mut orphan = data_descendant_chain_forward_ecn_checkpoint();
    for (end, marked) in [(451, true), (452, false)] {
        let output = admission::resume(&orphan, Some(end));
        let packet = output
            .resident_packets
            .iter()
            .find(|packet| packet.id == FIRST)
            .unwrap();
        assert_eq!(packet.ecn_marked, marked);
    }
    orphan
        .initial_events
        .retain(|event| event.kind != EventKind::RemoteArrival || event.payload != FIRST);
    admission::reject(&orphan, "completion has no RemoteArrival");
}

#[test]
fn reject_invalid_ready_on_resume() {
    let mut start = tcp_ready_checkpoint(false);
    start.stop_time_ns = 1_000_000_200;
    start.initial_events[1].key.time_ns = 1_000_000_100;
    admission::reject_ready(&start);
}

fn check_delivery_cuts(start: SimulationImage, cuts: &[(u64, Option<bool>)]) {
    let mut checkpoint = start.clone();
    for &(end, expected_mark) in cuts {
        let resumed = admission::resume(&checkpoint, Some(end));
        // Exercise the owned readback too, with service streams disabled.
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let image =
                days_executor::ValidatedImage::new(checkpoint.clone(), Backend::Metal).unwrap();
            let config = MetalConfig {
                streams_enabled: false,
                ..Default::default()
            };
            assert_eq!(
                days_executor::run_metal(image, Some(end), config)
                    .unwrap()
                    .result,
                resumed
            );
        }
        #[cfg(feature = "cuda")]
        {
            let image =
                days_executor::ValidatedImage::new(checkpoint.clone(), Backend::Cuda).unwrap();
            let config = CudaConfig {
                streams_enabled: false,
                ..Default::default()
            };
            assert_eq!(
                days_executor::run_cuda(image, Some(end), config)
                    .unwrap()
                    .result,
                resumed
            );
        }
        let continuous = admission::resume(&start, Some(end));
        checkpoint = checkpoint_image(&checkpoint, &resumed);
        assert_eq!(
            checkpoint,
            checkpoint_image(&start, &continuous),
            "at {end}"
        );
        assert!(
            checkpoint
                .initial_events
                .iter()
                .all(|e| e.kind != EventKind::TxReady)
        );
        let first = checkpoint.initial_packets.iter().find(|p| p.id == FIRST);
        assert_eq!(first.map(|p| p.ecn_marked), expected_mark, "at {end}");
    }
    let drained = admission::resume(&checkpoint, None);
    assert!(drained.resident_packets.is_empty());
    assert_eq!(
        checkpoint_image(&checkpoint, &drained),
        checkpoint_image(&start, &admission::resume(&start, None))
    );
}

fn delayed_trim_checkpoint(size: u64) -> SimulationImage {
    let mut start = tcp_ready_checkpoint(false);
    start.stop_time_ns = 1_000_000_200;
    start.initial_events[1].key.time_ns = 1000;
    let generator = &mut start.host_states[0].generators[0];
    let FlowGeneratorKind::Tcp(tcp) = &mut generator.kind else {
        unreachable!()
    };
    tcp.highest_ack = 256;
    tcp.bytes_in_flight = 768;
    generator.feedback.outstanding_bytes = 768;
    generator.feedback.unacknowledged_bytes = 768;
    start.host_states[1].tcp_receivers[0].next_expected_sequence = 256;

    // The sender clips 128..512 at the ACK. The delayed token at 0
    // must not compete with the resulting 256..512 segment on reload.
    start.initial_packets[0].size_bytes = size;
    let mut sender = start.initial_packets[0];
    sender.id = PayloadId(6);
    sender.size_bytes = 384;
    let PacketKind::TcpData(header) = &mut sender.kind else {
        unreachable!()
    };
    header.sequence = 128;
    start.initial_packets.push(sender);
    start.host_states[0].next_payload_seq = 4;

    start
}

#[test]
fn review_closure_delayed_trim() {
    for size in [500, MSS, MSS + 12] {
        admission::reject_ready(&delayed_trim_checkpoint(size));
    }
}

#[test]
fn delayed_trim_preserves_a_queued_copy_at_the_same_sequence() {
    let mut start = delayed_trim_checkpoint(500);
    let mut copy = start.initial_packets[0];
    copy.id = PayloadId(8);
    start.initial_packets.push(copy);
    start.host_states[0].next_payload_seq = 5;
    start.host_states[0].queue.extend([PayloadId(6), copy.id]);
    admission::reject_ready(&start);
}

#[test]
fn tcp_ready_fires_before_or_after_replacement() {
    for delayed in [false, true] {
        let mut start = tcp_ready_checkpoint(false);
        start.stop_time_ns = 1_000_000_200;
        if delayed {
            // The last retransmission reaches the receiver at 1_000_000_223.
            start.stop_time_ns = 1_000_000_300;
            start.initial_events[1].key.time_ns = 1_000_000_100;
        }
        admission::reject_ready(&start);
    }
}

#[test]
fn tcp_ready_outlives_delivery_and_ack_without_retaining_ce() {
    for marked in [false, true] {
        let mut start = tcp_ready_checkpoint(marked);
        start.stop_time_ns = 1_000_000_200;
        start.initial_events[1].key.time_ns = 1000;
        start.initial_events.push(Event {
            key: EventKey {
                time_ns: 1,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: SOURCE,
                origin_seq: 2,
            },
            target: SINK,
            kind: EventKind::RemoteArrival,
            payload: FIRST,
        });
        start.initial_events.sort_by_key(|event| event.key);
        admission::reject_ready(&start);

        // Real data is delivered at 451 and acknowledged at 459. Only
        // the unmarked sender ledger remains between these instants.
        check_delivery_cuts(
            two_segment_switch_image(marked),
            &[
                (100, Some(marked)),
                (451, Some(marked)),
                (452, Some(false)),
                (459, Some(false)),
                (460, None),
                (501, None),
            ],
        );
    }
}

fn two_segment_switch_image(marked: bool) -> SimulationImage {
    let mut fresh = switched_tcp_image(TcpCongestionControl::reno(MSS), SchedulerKind::Fifo, 64);
    let FlowGeneratorKind::Tcp(ref mut tcp) = fresh.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.total_bytes = 2 * MSS;
    if marked {
        fresh.switch_states[0].queues[0].drop_mark =
            days_executor::DropMarkPolicy::EcnRamp(days_executor::EcnRampPolicy {
                capacity_bytes: u64::MAX,
                kmin_bytes: 1,
                kmax_bytes: 1,
                pmax_numerator: 1,
                pmax_denominator: 1,
            });
    }
    fresh
}

fn switch_ready_checkpoint() -> SimulationImage {
    let mut start = admission::checkpoint(two_segment_switch_image(false), 100);
    let queue = &mut start.switch_states[0].queues[0];
    assert_eq!(queue.in_service.take(), Some(FIRST));
    assert_eq!(queue.queue.len(), 1);
    queue.tx_ready_pending = true;
    // Import an idle switch with the first segment already on its last
    // link. The delayed wakeup names that segment, not the queue head.
    let wake = start
        .initial_events
        .iter_mut()
        .find(|event| event.kind == EventKind::TxComplete && event.payload == FIRST)
        .unwrap();
    wake.kind = EventKind::TxReady;
    wake.key.phase = event_phase(wake.kind);
    wake.key.time_ns = 500;
    start.initial_events.sort_by_key(|event| event.key);
    start
}

fn two_wakes_checkpoint(size: u64) -> SimulationImage {
    let mut start = switch_ready_checkpoint();
    start.initial_packets[0].size_bytes = size;
    let mut sender = start.initial_packets[0];
    sender.id = PayloadId(8);
    sender.size_bytes = 384;
    let PacketKind::TcpData(header) = &mut sender.kind else {
        unreachable!()
    };
    header.sequence = 128;
    let mut wake = start.initial_packets[0];
    wake.id = PayloadId(12);
    start.initial_packets.extend([sender, wake]);

    let source = &mut start.host_states[0];
    source.next_payload_seq = 4;
    source.queue.push_back(sender.id);
    source.tx_ready_pending = true;
    let generator = &mut source.generators[0];
    let FlowGeneratorKind::Tcp(tcp) = &mut generator.kind else {
        unreachable!()
    };
    tcp.highest_ack = 256;
    tcp.active_timer.as_mut().unwrap().sequence = 256;
    tcp.bytes_in_flight = 768;
    generator.feedback.outstanding_bytes = 768;
    generator.feedback.unacknowledged_bytes = 768;
    start.initial_events.push(Event {
        key: EventKey {
            time_ns: 1000,
            phase: event_phase(EventKind::TxReady),
            origin_node: SOURCE,
            origin_seq: source.next_origin_seq,
        },
        target: SOURCE,
        kind: EventKind::TxReady,
        payload: wake.id,
    });
    source.next_origin_seq += 1;
    start.host_states[1].tcp_receivers[0].next_expected_sequence = 256;
    start.initial_events.sort_by_key(|event| event.key);
    start
}

fn retired_copy_checkpoint(size: u64) -> SimulationImage {
    let mut start = delayed_trim_checkpoint(size);
    start.host_states[0].queue.push_back(PayloadId(6));
    let mut copy = start.initial_packets[0];
    copy.id = PayloadId(8);
    start.initial_packets.push(copy);
    start.host_states[0].next_payload_seq = 5;
    start.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: SOURCE,
            origin_seq: 2,
        },
        target: SINK,
        kind: EventKind::RemoteArrival,
        payload: copy.id,
    });
    start.initial_events.sort_by_key(|event| event.key);
    start
}

fn wire_twins(size: u64, first_ns: u64, twin_ns: u64) -> SimulationImage {
    let mut start = retired_copy_checkpoint(size);
    let twin = start
        .initial_events
        .iter_mut()
        .find(|event| event.payload == PayloadId(8))
        .unwrap();
    twin.key.time_ns = twin_ns;
    let mut first = *twin;
    first.key.time_ns = first_ns;
    first.key.origin_seq = start.host_states[0].next_origin_seq;
    start.host_states[0].next_origin_seq += 1;
    first.payload = FIRST;
    start.initial_events.push(first);
    start.initial_events.sort_by_key(|event| event.key);
    start
}

#[test]
fn rejects_imported_tx_ready_with_duplicate_tcp_data_in_flight() {
    for (size, delivery) in [(128, 1), (128, 2), (128, 3), (1, 1), (500, 1)] {
        admission::reject_ready(&wire_twins(size, delivery, 2));
    }
}

#[test]
fn rejects_imported_tx_ready_with_a_late_duplicate_after_an_advancing_ack() {
    for size in [500, 512, 524] {
        for delivery in [5, 6] {
            admission::reject_ready(&wire_twins(size, 1, delivery));
        }
    }
}

fn two_wakes_with_release(release: u64) -> SimulationImage {
    let mut start = two_wakes_checkpoint(500);
    let source_ready = start
        .initial_events
        .iter_mut()
        .find(|e| e.kind == EventKind::TxReady && e.target == SOURCE)
        .unwrap();
    assert_eq!(source_ready.key.time_ns, 1000);
    source_ready.key.time_ns = release;
    start.initial_events.sort_by_key(|event| event.key);
    start
}

#[test]
fn delta_tcp_copy_moves() {
    for release in [1, 499, 500, 1000] {
        admission::reject_ready(&two_wakes_with_release(release));
    }
}

#[test]
fn rejects_imported_tx_ready_with_an_advancing_ack_and_queued_segment() {
    for release in [1, 499, 500, 1000] {
        // The ACK at 440 exposes the queued segment starting at 256
        // as a predecessor of the switch control, which fires at 500.
        let mut start = two_wakes_with_release(release);
        let copy = start
            .initial_packets
            .iter_mut()
            .find(|p| p.id == PayloadId(12))
            .unwrap();
        copy.size_bytes = 256;
        let PacketKind::TcpData(header) = &mut copy.kind else {
            unreachable!()
        };
        header.sequence = 256;
        start.host_states[0].queue[0] = PayloadId(12);

        add_delayed_trim_ack(&mut start, 300);
        start.initial_packets[1].id = PayloadId(2);
        start.switch_states[1].next_origin_seq = 1;
        let ack = start
            .initial_events
            .iter_mut()
            .find(|e| e.payload == PayloadId(1))
            .unwrap();
        ack.payload = PayloadId(2);
        ack.key.origin_node = NodeId(3);
        ack.key.time_ns = 440;
        let mut arrival = *start
            .initial_events
            .iter()
            .find(|e| e.kind == EventKind::RemoteArrival && e.payload == FIRST)
            .unwrap();
        arrival.key.origin_seq = start.switch_states[0].next_origin_seq;
        start.switch_states[0].next_origin_seq += 1;
        arrival.payload = PayloadId(8);
        start.initial_events.push(arrival);
        start.initial_events.sort_by_key(|e| e.key);
        admission::reject_ready(&start);
    }
}

#[test]
fn rejects_unreachable_pair_of_tx_ready_events() {
    for size in [500, MSS + 12, MSS] {
        admission::reject_ready(&two_wakes_checkpoint(size));
    }
}

#[test]
fn retired_copy_cannot_justify_a_ready_event() {
    for size in [500, MSS + 12, MSS] {
        admission::reject_ready(&retired_copy_checkpoint(size));
    }
}

#[test]
fn rejects_imported_tx_ready_with_swapped_host_and_switch_packets() {
    let mut start = two_wakes_checkpoint(500);
    start.host_states[0].queue[0] = PayloadId(4);
    start.switch_states[0].queues[0].queue[0] = PayloadId(8);
    admission::reject_ready(&start);
}

#[test]
fn remote_copy_cannot_justify_an_unreachable_wakeup() {
    let mut start = retired_copy_checkpoint(500);
    let source = &mut start.host_states[0];
    assert_eq!(source.queue.pop_back(), Some(PayloadId(6)));
    start.initial_events.push(Event {
        key: EventKey {
            time_ns: 2,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: SOURCE,
            origin_seq: source.next_origin_seq,
        },
        target: SINK,
        kind: EventKind::RemoteArrival,
        payload: PayloadId(6),
    });
    source.next_origin_seq += 1;
    start.initial_events.sort_by_key(|event| event.key);
    admission::reject_ready(&start);
}

#[test]
fn rejects_imported_tx_ready_with_a_ledger_only_predecessor() {
    let mut start = retired_copy_checkpoint(500);
    assert_eq!(start.host_states[0].queue.pop_back(), Some(PayloadId(6)));
    // The sender's ledger trims 6, but the only live copy is remote 8.
    admission::reject_ready(&start);
}

#[test]
fn retired_wakeup_cannot_depend_on_a_remote_twin() {
    for size in [1, 2, 128, 256] {
        admission::reject_ready(&retired_copy_checkpoint(size));
    }
}

fn check_partitioned_tcp_cuts(start: &SimulationImage, cuts: &[u64]) {
    use days_executor::partition::{
        PartitionPolicy, PartitionedConfig, PartitionedResult, run_partitioned,
    };

    for &end in cuts {
        let expected = admission::resume(start, Some(end));
        let fingerprint = PartitionedResult::Whole(Box::new(expected.clone()))
            .fingerprint(start)
            .unwrap();
        for k in [2, 3, 4] {
            for workers in [1, 2] {
                let config = PartitionedConfig::cpu(
                    k,
                    PartitionPolicy::Lpt,
                    CpuConfig {
                        workers,
                        ..Default::default()
                    },
                );
                let run =
                    run_partitioned(start, Some(end), &config, ObservationMode::Summary).unwrap();
                assert_eq!(run.result.fingerprint(start).unwrap(), fingerprint);
                assert_eq!(run.result.into_run_result(start).unwrap(), expected);
            }
        }
    }
}

#[test]
fn partitioned_tcp_wakeups_preserve_only_the_live_wire_mark() {
    for queued_twin in [false, true] {
        let mut start = two_wakes_checkpoint(500);
        start.initial_packets[0].ecn_marked = true;
        if queued_twin {
            start.host_states[0].queue.push_back(PayloadId(12));
        }
        admission::reject_ready(&start);
    }

    let saved = admission::checkpoint(two_segment_switch_image(true), 100);
    check_partitioned_tcp_cuts(&saved, &[451, 452, 459, 460, 500, 501]);
}

fn add_delayed_trim_ack(start: &mut SimulationImage, acknowledgment: u64) {
    let sink = &mut start.host_states[1];
    sink.next_origin_seq = 1;
    sink.next_payload_seq = 1;
    sink.tcp_receivers[0].next_expected_sequence = acknowledgment;
    let ack = PacketDescriptor {
        id: PayloadId(1),
        flow: FLOW,
        size_bytes: ACK_BYTES,
        ecn_marked: false,
        kind: PacketKind::TcpAck(TcpAckHeader {
            acknowledgment,
            acknowledged_bytes: acknowledgment - 256,
            echoed_sent_time_ns: 0,
        }),
    };
    start.initial_packets.insert(1, ack);
    start.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: SINK,
            origin_seq: 0,
        },
        target: SOURCE,
        kind: EventKind::RemoteArrival,
        payload: ack.id,
    });
    start.initial_events.sort_by_key(|event| event.key);
}

#[test]
fn rejects_imported_tx_ready_with_a_split_segment() {
    let mut start = delayed_trim_checkpoint(MSS);
    let head = start.initial_packets.last_mut().unwrap();
    assert_eq!(head.id, PayloadId(6));
    head.size_bytes = 256;
    let mut suffix = *head;
    suffix.id = PayloadId(8);
    suffix.size_bytes = 128;
    let PacketKind::TcpData(header) = &mut suffix.kind else {
        unreachable!()
    };
    header.sequence = 384;
    start.initial_packets.push(suffix);
    start.host_states[0].next_payload_seq = 5;
    add_delayed_trim_ack(&mut start, 384);
    admission::reject_ready(&start);
}

#[test]
fn retired_wakeup_length_is_stable_as_the_ack_advances() {
    for (size, acknowledgment) in [
        (500, 300),
        (500, 500),
        (500, 512),
        (524, 513),
        (524, 768),
        (524, 1024),
    ] {
        let mut start = delayed_trim_checkpoint(size);
        add_delayed_trim_ack(&mut start, acknowledgment);
        admission::reject_ready(&start);
    }
}

#[test]
fn switch_tcp_ready_still_selects_its_egress_after_ack() {
    admission::reject_ready(&switch_ready_checkpoint());

    let saved = admission::checkpoint(two_segment_switch_image(false), 460);
    let queue = &saved.switch_states[0].queues[0];
    assert_eq!(queue.in_service, Some(PayloadId(4)));
    assert!(!queue.tx_ready_pending);
    admission::resume(&saved, None);
}

#[test]
fn tcp_rearm_cannot_claim_another_senders_packetless_attempt() {
    let fresh = tcp_two_flow_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let mut live = admission::checkpoint(fresh, 1);
    let host = &mut live.host_states[0];
    let token =
        PayloadId::from_node_sequence(SOURCE, live.nodes.len() as u64, host.next_payload_seq)
            .unwrap();
    host.next_payload_seq += 1;
    let FlowGeneratorKind::Tcp(ref mut tcp) = host.generators[1].kind else {
        unreachable!()
    };
    let timer = tcp.active_timer.as_mut().unwrap();
    let event = live
        .initial_events
        .iter_mut()
        .find(|e| e.kind == EventKind::RetransmissionTimeout && e.payload == timer.attempt)
        .unwrap();
    timer.attempt = token;
    timer.deadline_ns = 1_000_000_045;
    event.payload = token;
    event.key.time_ns = timer.deadline_ns;
    live.initial_events.sort_by_key(|event| event.key);
    assert!(live.initial_packets.iter().all(|p| p.id != token));
    // Only flow 1 owns the packetless timer. The ACK at 45 ns would
    // otherwise rearm flow 0 on the very same payload and deadline.
    let mut shared = live.clone();
    let FlowGeneratorKind::Tcp(ref mut tcp) = shared.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.last_attempt = token;
    admission::reject(&shared, "TCP attempt is reserved by another flow");
    admission::resume(&live, Some(46));
}

#[test]
fn switch_tcp_ready_survives_partial_ack_on_another_partition() {
    let partial_ack = |start: &mut SimulationImage| {
        let ack = start
            .initial_packets
            .iter_mut()
            .find_map(|packet| match &mut packet.kind {
                PacketKind::TcpAck(ack) => Some(ack),
                _ => None,
            })
            .unwrap();
        ack.acknowledgment = MSS / 2;
        ack.acknowledged_bytes = MSS / 2;
    };
    // Reproduce the original constructed save with the raw Scalar oracle.
    let seed = switch_ready_checkpoint();
    let mut imported =
        checkpoint_image(&seed, &days_executor::run_scalar(&seed, Some(452)).unwrap());
    partial_ack(&mut imported);
    admission::reject_ready(&imported);

    // The same partial ACK is valid with the real switch transmission.
    let mut saved = admission::checkpoint(two_segment_switch_image(false), 452);
    partial_ack(&mut saved);
    check_partitioned_tcp_cuts(&saved, &[453, 460, 502]);
}

#[test]
fn tcp_ready_keeps_its_token_across_partial_ack_and_replacement() {
    let mut start = tcp_ready_checkpoint(false);
    start.stop_time_ns = 1_000_000_800;
    start.initial_events[1].key.time_ns = 1_000_000_500;
    start.host_states[1].next_origin_seq = 1;
    start.host_states[1].next_payload_seq = 1;
    start.host_states[1].tcp_receivers[0].next_expected_sequence = MSS / 2;
    let ack = PacketDescriptor {
        id: PayloadId(1),
        flow: FLOW,
        size_bytes: ACK_BYTES,
        ecn_marked: false,
        kind: PacketKind::TcpAck(TcpAckHeader {
            acknowledgment: MSS / 2,
            acknowledged_bytes: MSS / 2,
            echoed_sent_time_ns: 0,
        }),
    };
    start.initial_packets.insert(1, ack);
    start.initial_events.push(Event {
        key: EventKey {
            time_ns: 1,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: SINK,
            origin_seq: 0,
        },
        target: SOURCE,
        kind: EventKind::RemoteArrival,
        payload: ack.id,
    });
    start.initial_events.sort_by_key(|event| event.key);
    admission::reject_ready(&start);
}

#[test]
fn rejects_imported_tx_ready_with_a_queued_ack() {
    let mut image = tcp_ack_burst_image(TcpCongestionControl::reno(MSS), 2 * MSS, &[0, 0]);
    image.stop_time_ns = 200;
    let sink = &mut image.host_states[1];
    sink.queue.push_back(PayloadId(3));
    sink.tx_ready_pending = true;
    let ready = image
        .initial_events
        .iter_mut()
        .find(|e| e.payload == PayloadId(3))
        .unwrap();
    ready.kind = EventKind::TxReady;
    ready.key.time_ns = 100;
    ready.key.phase = event_phase(ready.kind);
    ready.target = SINK;
    ready.payload = PayloadId(1);
    image.initial_events.sort_by_key(|event| event.key);
    admission::reject_ready(&image);

    // Naming the ACK still in the queue cannot defer a continuation.
    let ready = image
        .initial_events
        .iter_mut()
        .find(|e| e.kind == EventKind::TxReady)
        .unwrap();
    ready.payload = PayloadId(3);
    admission::reject_ready(&image);

    // The real ACK is already in service after the 41 ns receiver event.
    let fresh = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    let saved = admission::checkpoint(fresh.clone(), 42);
    let sink = &saved.host_states[1];
    assert_eq!(sink.in_service, Some(PayloadId(1)));
    assert!(!sink.tx_ready_pending);
    let resumed = admission::resume(&saved, Some(46));
    let direct = admission::resume(&fresh, Some(46));
    assert_eq!(
        checkpoint_image(&saved, &resumed),
        checkpoint_image(&fresh, &direct)
    );
}

#[test]
fn imported_timeout_cannot_overlap_a_possible_tcp_rearm() {
    let mut start = tcp_image(TcpCongestionControl::reno(MSS), 2 * MSS);
    start.stop_time_ns = 1_000_000_100;
    let mut image = admission::checkpoint(start, 1);
    let sink = &mut image.host_states[1];
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 1_000_000_045,
            phase: event_phase(EventKind::RetransmissionTimeout),
            origin_node: SINK,
            origin_seq: sink.next_origin_seq,
        },
        target: SINK,
        kind: EventKind::RetransmissionTimeout,
        payload: PayloadId(2),
    });
    sink.next_origin_seq += 1;
    image.initial_events.sort_by_key(|event| event.key);
    admission::reject(&image, "foreign timeout overlaps a possible TCP rearm");

    // A stale timeout just after the original deadline precedes any
    // possible rearm. It remains a valid import across the actual ACK.
    image.initial_events.last_mut().unwrap().key.time_ns = 1_000_000_001;
    let before = admission::checkpoint(image, 45);
    let saved = admission::resume(&before, Some(46));
    assert!(
        saved
            .pending_events
            .contains(before.initial_events.last().unwrap())
    );
    assert!(admission::resume(&before, None).pending_events.is_empty());
}

#[test]
fn tcp_resumes_near_the_payload_sequence_limit() {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    image.stop_time_ns = 45;
    image.host_states[0].next_payload_seq = u64::MAX / 2 - 91;
    let before = admission::checkpoint(image, 41);
    admission::resume(&before, Some(42));
}

#[test]
fn last_byte_cannot_rearm_the_same_tcp_attempt() {
    let mut start = tcp_image(TcpCongestionControl::reno(MSS), 1);
    start.stop_time_ns = 1_000_000_100;
    let mut image = admission::checkpoint(start, 1);
    let sink = &mut image.host_states[1];
    let residue = Event {
        key: EventKey {
            time_ns: 1_000_000_045,
            phase: event_phase(EventKind::RetransmissionTimeout),
            origin_node: SINK,
            origin_seq: sink.next_origin_seq,
        },
        target: SINK,
        kind: EventKind::RetransmissionTimeout,
        payload: FIRST,
    };
    sink.next_origin_seq += 1;
    image.initial_events.push(residue);
    let saved = admission::resume(&image, Some(46));
    assert_eq!(saved.pending_events, [residue]);
    assert!(admission::resume(&image, None).pending_events.is_empty());
}

fn timeout_at_ack(rto_ns: u64, remaining: u64) -> SimulationImage {
    let mut image = tcp_image(TcpCongestionControl::reno(MSS), MSS);
    image.stop_time_ns = rto_ns + remaining;
    let FlowGeneratorKind::Tcp(ref mut tcp) = image.host_states[0].generators[0].kind else {
        unreachable!()
    };
    tcp.rto_ns = rto_ns;
    image.links[0].propagation_ns = rto_ns - 41;
    image.links[1].rate_bps = 400_000_000_000;
    image.channels[0] = RemoteChannel::for_packet_link(image.links[0], 1).unwrap();
    image.channels[1] = RemoteChannel::for_packet_link(image.links[1], ACK_BYTES).unwrap();
    admission::checkpoint(image, rto_ns)
}

#[test]
fn simultaneous_timeout_and_ack_advance_the_payload_cursor_once() {
    for rto_ns in [41, TcpGenerator::INITIAL_RTO_NS] {
        for remaining in [4, 0] {
            let mut image = timeout_at_ack(rto_ns, remaining);
            let slots = 2 * (remaining + 1);
            let cursor = u64::MAX / 2 - (slots - 1);
            image.host_states[0].next_payload_seq = cursor;
            let saved = admission::resume(&image, Some(rto_ns + 1));
            assert_eq!(saved.host_states[0].next_payload_seq, cursor + 1);
        }
    }
}

#[test]
fn timeout_at_ack_preserves_unclaimed_import() {
    for rto_ns in [41, TcpGenerator::INITIAL_RTO_NS] {
        for remaining in [4, 0] {
            let mut image = timeout_at_ack(rto_ns, remaining);
            let mut residue = *image
                .initial_events
                .iter()
                .find(|event| event.kind == EventKind::RetransmissionTimeout)
                .unwrap();
            residue.payload = PayloadId(if remaining == 4 { 22 } else { 6 });
            residue.key.time_ns = image.stop_time_ns + 100;
            residue.key.origin_seq = image.host_states[0].next_origin_seq;
            image.host_states[0].next_origin_seq += 1;
            image.initial_events.push(residue);
            image.initial_events.sort_unstable_by_key(|event| event.key);
            let saved = admission::resume(&image, Some(rto_ns + 1));
            assert!(saved.pending_events.contains(&residue));
        }
    }
}
