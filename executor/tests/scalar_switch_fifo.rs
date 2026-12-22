#[allow(dead_code)]
#[path = "support/checkpoint_admission.rs"]
mod admission;

use std::collections::VecDeque;

use days_executor::{
    ArrivalDisposition, CpuConfig, Event, EventKey, EventKind, FlowDescriptor, FlowId, HostState,
    LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind, ObservationMode,
    PacketArrivalObservation, PacketDeparture, PacketDescriptor, PayloadId, PfcQueueState,
    RemoteChannel, SchedulerKind, SimulationImage, SwitchLinkControl, SwitchQueueState,
    SwitchState, event_phase, run_cpu_with_observations, run_scalar_with_observations,
};

const SOURCE: NodeId = NodeId(0);
const SWITCH: NodeId = NodeId(1);
const SINK: NodeId = NodeId(2);
const SOURCE_LINK: LinkId = LinkId(0);
const SWITCH_LINK: LinkId = LinkId(1);
const SINK_EGRESS: LinkId = LinkId(2);
const FLOW: FlowId = FlowId(0);
const P0: PayloadId = PayloadId(0);
const P1: PayloadId = PayloadId(1);
const P2: PayloadId = PayloadId(2);
const P3: PayloadId = PayloadId(3);
const P4: PayloadId = PayloadId(4);

fn source_arrival(time_ns: u64, origin_seq: u64, payload: PayloadId) -> Event {
    Event {
        key: EventKey {
            time_ns,
            phase: event_phase(EventKind::PacketArrival),
            origin_node: SOURCE,
            origin_seq,
        },
        target: SOURCE,
        kind: EventKind::PacketArrival,
        payload,
    }
}

fn image() -> SimulationImage {
    SimulationImage {
        stop_time_ns: 1_000_000,
        nodes: vec![
            NodeDescriptor {
                id: SOURCE,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: SWITCH,
                kind: NodeKind::Switch,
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
                egress_link: SOURCE_LINK,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: days_executor::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_payload_seq: 0,
                next_origin_seq: 5,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: SINK_EGRESS,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: days_executor::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_payload_seq: 0,
                next_origin_seq: 0,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
        ],
        switch_states: vec![SwitchState {
            physical_switch: 0,
            queues: vec![SwitchQueueState {
                egress_link: Some(SWITCH_LINK),
                scheduler: SchedulerKind::Fifo,
                queue_capacity_packets: 2,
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
        }],
        flows: vec![FlowDescriptor {
            id: FLOW,
            source: SOURCE,
            target: SINK,
            priority: 0,
            feedback_priority: 0,
            dctcp: false,
            route: vec![SOURCE_LINK, SWITCH_LINK],
            reverse_route: vec![],
        }],
        initial_packets: vec![
            PacketDescriptor {
                id: P0,
                flow: FLOW,
                size_bytes: 2,
                ecn_marked: false,
                kind: days_executor::PacketKind::Data,
            },
            PacketDescriptor {
                id: P1,
                flow: FLOW,
                size_bytes: 2,
                ecn_marked: false,
                kind: days_executor::PacketKind::Data,
            },
            PacketDescriptor {
                id: P2,
                flow: FLOW,
                size_bytes: 2,
                ecn_marked: false,
                kind: days_executor::PacketKind::Data,
            },
            PacketDescriptor {
                id: P3,
                flow: FLOW,
                size_bytes: 2,
                ecn_marked: false,
                kind: days_executor::PacketKind::Data,
            },
            PacketDescriptor {
                id: P4,
                flow: FLOW,
                size_bytes: 2,
                ecn_marked: false,
                kind: days_executor::PacketKind::Data,
            },
        ],
        links: vec![
            LinkDescriptor {
                id: SOURCE_LINK,
                source: SOURCE,
                target: SWITCH,
                rate_bps: 8_000_000_000,
                propagation_ns: 0,
            },
            LinkDescriptor {
                id: SWITCH_LINK,
                source: SWITCH,
                target: SINK,
                rate_bps: 3_000_000_000,
                propagation_ns: 0,
            },
            LinkDescriptor {
                id: SINK_EGRESS,
                source: SINK,
                target: SWITCH,
                rate_bps: 8_000_000_000,
                propagation_ns: 0,
            },
        ],
        channels: vec![
            RemoteChannel {
                source: SOURCE,
                target: SWITCH,
                link: SOURCE_LINK,
                event_kind: EventKind::RemoteArrival,
                min_delay_ns: 2,
            },
            RemoteChannel {
                source: SWITCH,
                target: SINK,
                link: SWITCH_LINK,
                event_kind: EventKind::RemoteArrival,
                min_delay_ns: 6,
            },
        ],
        initial_events: vec![
            source_arrival(0, 0, P0),
            source_arrival(0, 1, P1),
            source_arrival(0, 2, P2),
            source_arrival(7, 3, P3),
            source_arrival(8, 4, P4),
        ],
        seed: 7,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Box::default(),
        spray: None,
    }
}

#[test]
fn switch_fifo_selects_one_packet_per_tx_ready_and_reaches_the_sink() {
    /*
    P0, P1, and P2 reach the switch at 2, 4, and 6 ns. The switch's 3 Gb/s
    egress serializes each 2 B packet in 6 ns, so P0 is in service from 2 to
    8 ns while P1 and P2 wait.

    At the 8 ns TxReady, correct service commits only P1. P3 arrives at 9 ns
    and fills the second waiting slot; P4 arrives at 11 ns and TailDrops.
    A greedy TxReady that also reserves P2 at 8 ns frees an extra slot and
    incorrectly admits P4. The 20 ns P2 departure also distinguishes the
    correct independently rounded intervals from cumulative serialization,
    which would depart P2 at 19 ns.
    */
    let result = run_scalar_with_observations(&image(), Some(27), ObservationMode::Full)
        .expect("the complete path must execute");

    assert_eq!(
        result.departures,
        vec![
            PacketDeparture {
                payload: P0,
                time_ns: 2,
            },
            PacketDeparture {
                payload: P1,
                time_ns: 4,
            },
            PacketDeparture {
                payload: P2,
                time_ns: 6,
            },
            PacketDeparture {
                payload: P0,
                time_ns: 8,
            },
            PacketDeparture {
                payload: P3,
                time_ns: 9,
            },
            PacketDeparture {
                payload: P4,
                time_ns: 11,
            },
            PacketDeparture {
                payload: P1,
                time_ns: 14,
            },
            PacketDeparture {
                payload: P2,
                time_ns: 20,
            },
            PacketDeparture {
                payload: P3,
                time_ns: 26,
            },
        ]
    );
    assert_eq!(
        result.arrivals,
        vec![
            PacketArrivalObservation {
                payload: P0,
                time_ns: 2,
                disposition: ArrivalDisposition::Admitted,
            },
            PacketArrivalObservation {
                payload: P1,
                time_ns: 4,
                disposition: ArrivalDisposition::Admitted,
            },
            PacketArrivalObservation {
                payload: P2,
                time_ns: 6,
                disposition: ArrivalDisposition::Admitted,
            },
            PacketArrivalObservation {
                payload: P0,
                time_ns: 8,
                disposition: ArrivalDisposition::Delivered,
            },
            PacketArrivalObservation {
                payload: P3,
                time_ns: 9,
                disposition: ArrivalDisposition::Admitted,
            },
            PacketArrivalObservation {
                payload: P4,
                time_ns: 11,
                disposition: ArrivalDisposition::Dropped,
            },
            PacketArrivalObservation {
                payload: P1,
                time_ns: 14,
                disposition: ArrivalDisposition::Delivered,
            },
            PacketArrivalObservation {
                payload: P2,
                time_ns: 20,
                disposition: ArrivalDisposition::Delivered,
            },
            PacketArrivalObservation {
                payload: P3,
                time_ns: 26,
                disposition: ArrivalDisposition::Delivered,
            },
        ]
    );
    assert!(result.pending_events.is_empty());
    assert_eq!(
        result.host_states,
        vec![
            HostState {
                egress_link: SOURCE_LINK,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: days_executor::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_payload_seq: 0,
                next_origin_seq: 20,
                sourced_packets: 5,
                departed_packets: 5,
                received_packets: 0,
            },
            HostState {
                egress_link: SINK_EGRESS,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators: vec![],
                stages: Vec::new(),
                tcp_receivers: days_executor::TcpReceivers::new(),
                dcqcn_receivers: None,
                roce_receivers: None,
                roce_selective: None,
                swift_receivers: None,
                pfc: None,
                next_payload_seq: 0,
                next_origin_seq: 0,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 4,
            },
        ]
    );
    assert_eq!(
        result.switch_states,
        vec![SwitchState {
            physical_switch: 0,
            queues: vec![SwitchQueueState {
                egress_link: Some(SWITCH_LINK),
                scheduler: SchedulerKind::Fifo,
                queue_capacity_packets: 2,
                drop_mark: Default::default(),
                pfc: None,
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
            }],
            next_origin_seq: 12,
            arrived_packets: 5,
            dropped_packets: 1,
            departed_packets: 4,
        }]
    );
}

#[test]
fn resolved_switch_routes_keep_complete_cpu_state_identical() {
    let image = image();
    let expected = run_scalar_with_observations(&image, Some(27), ObservationMode::Full).unwrap();

    for workers in [1, 2, 4] {
        let actual = run_cpu_with_observations(
            &image,
            Some(27),
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap();
        assert_eq!(actual.result, expected, "worker count {workers}");
    }
}

#[test]
fn an_ingress_free_pfc_monitor_serves_exactly_what_no_monitor_serves() {
    // A switch egress queue without a PFC monitor is served from its head, because nothing can
    // report a paused priority; a queue with a monitor is served from an eligible-packet scan.
    // The two must agree whenever no priority is paused, and an ingress-free monitor can never
    // pause one. This pins that agreement on the complete `RunResult`: the only field the two
    // runs may differ in is the monitor the reference image does not carry.
    let reference =
        run_scalar_with_observations(&image(), Some(27), ObservationMode::Full).unwrap();

    let mut monitored = image();
    for state in &mut monitored.switch_states {
        for queue in &mut state.queues {
            queue.pfc = Some(SwitchLinkControl::Pfc(PfcQueueState::default()));
        }
    }
    let mut observed =
        run_scalar_with_observations(&monitored, Some(27), ObservationMode::Full).unwrap();
    for state in &mut observed.switch_states {
        for queue in &mut state.queues {
            assert_eq!(
                queue.pfc.take(),
                Some(SwitchLinkControl::Pfc(PfcQueueState::default())),
                "an ingress-free monitor has no state to change"
            );
        }
    }
    assert_eq!(observed, reference);
}

/// The raw Scalar certificate records a service reservation outside image admission.
/// The arrival of P1 at 2 ns must leave that reservation in force.
#[test]
fn fifo_certificate_carries_the_initial_ready_reservation() {
    let mut image = image();
    // A flow without a generator accepts one source arrival. Additional packets would drop
    // while the two-packet egress queue is full.
    image.initial_packets.truncate(2);
    let arriving = PayloadId::from_node_sequence(SOURCE, image.nodes.len() as u64, 1).unwrap();
    image.initial_packets[1].id = arriving;
    image.initial_events = vec![source_arrival(0, 1, arriving)];
    image.host_states[0].next_payload_seq = 2;
    let state = &mut image.switch_states[0];
    state.queues[0].queue.push_back(P0);
    state.queues[0].tx_ready_pending = true;
    state.next_origin_seq = 1;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns: 50,
            phase: event_phase(EventKind::TxReady),
            origin_node: SWITCH,
            origin_seq: 0,
        },
        target: SWITCH,
        kind: EventKind::TxReady,
        payload: P0,
    });
    let sibling = admission::after_ready(image.clone(), 51);
    assert_eq!(sibling.switch_states[0].queues[0].in_service, Some(P0));
    let result = run_scalar_with_observations(&image, Some(100), ObservationMode::Full).unwrap();
    let csv = days_executor::fifo_transitions_csv(&result, &image).unwrap();
    let expected = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../lean/fixtures/days/protocols/fifo_initial_ready_executor_accept.csv");
    let initial = csv.lines().nth(1).unwrap();
    let ready = csv
        .lines()
        .next()
        .unwrap()
        .split(',')
        .position(|column| column == "ready_time_ns")
        .expect("missing initial ready_time_ns");
    assert_eq!(initial.split(',').nth(ready), Some("50"));
    if std::env::var_os("DAYS_UPDATE_LEANGUARD_FIXTURES").is_some() {
        std::fs::write(&expected, &csv).unwrap();
    }
    assert_eq!(csv, std::fs::read_to_string(expected).unwrap());
}
