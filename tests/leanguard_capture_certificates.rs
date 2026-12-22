//! LeanGuard TailDrop and ECMP certificates for Scalar runs from the initial state.
//! Capture rejects checkpoints even before the first packet leaves. Compare captured
//! results with ordinary Scalar, CPU and partitioned CPU runs under full observation.
//!
//! TailDrop fixtures cover packet limits, byte-count overflow, PFC and ECN byte caps,
//! unlimited queues and drain events. FIFO and PFC traces accompany the relevant cases.
//! ECMP fixtures cover path diversity under `FatTreeEcmp` and `SimAiEcmp`. Compare exported
//! input manifests with hand-authored ones for `tcp_loss_k4` and `rail_mini_roce`.
//! The Lean campaigns check admission, shortest paths and hash-selected hops against
//! accepted and deliberately corrupted fixtures.
//!
//! Set `DAYS_UPDATE_LEANGUARD_FIXTURES=1` to regenerate the committed fixtures.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::Path;

use days::scenario::{compile_config, compile_config_with_ecmp_manifest};
use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
use days_executor::{
    Backend, CaptureRequest, CertificateCaptureError, CpuConfig, DropMarkPolicy, Event, EventKey,
    EventKind, FlowDescriptor, FlowId, HostState, LinkDescriptor, LinkId, NodeDescriptor, NodeId,
    NodeKind, ObservationMode, PacketDescriptor, PacketKind, PayloadId, PfcIngressState,
    PfcQueueState, RemoteChannel, RunResult, SchedulerKind, SimulationImage, SwitchQueueState,
    SwitchState, TailDropDisposition, TailDropEventRecord, ecmp_transitions_csv, event_phase,
    fifo_transitions_csv, pfc_transitions_csv, run_cpu_with_observations,
    run_scalar_with_certificate_capture, run_scalar_with_observations, taildrop_transitions_csv,
    validate,
};

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn scenario_path(relative: &str) -> std::path::PathBuf {
    repo_root().join(relative)
}

fn assert_fixture(content: &str, relative: &str) {
    let path = repo_root().join("lean/fixtures/days").join(relative);
    if std::env::var_os("DAYS_UPDATE_LEANGUARD_FIXTURES").is_some() {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, content).unwrap();
    }
    let committed = fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("missing committed fixture {}: {error}", path.display()));
    assert_eq!(content, committed, "fixture drift: {relative}");
}

fn verify_scalar_cpu_and_partition_identity(
    label: &str,
    image: &SimulationImage,
    horizon: Option<u64>,
    captured_result: &RunResult,
) {
    let ordinary = run_scalar_with_observations(image, horizon, ObservationMode::Full).unwrap();
    assert_eq!(
        captured_result, &ordinary,
        "{label}: capture run diverged from ordinary Scalar Full"
    );
    let cpu = run_cpu_with_observations(
        image,
        horizon,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .unwrap();
    assert_eq!(
        &cpu.result, &ordinary,
        "{label}: two-worker CPU diverged from Scalar Full"
    );
    let part_cfg = PartitionedConfig::cpu(
        2,
        PartitionPolicy::Lpt,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
    );
    let part = run_partitioned(image, horizon, &part_cfg, ObservationMode::Full).unwrap();
    let part_result = part.result.into_run_result(image).unwrap();
    assert_eq!(
        &part_result, &ordinary,
        "{label}: partitioned CPU diverged from Scalar Full"
    );
}

#[test]
fn hand_authored_ecmp_manifests_match_exported_manifests() {
    for (config, hand_authored_path) in [
        (
            "configs/benchmarks/evaluation/tcp_loss_k4.toml",
            "lean/fixtures/days/protocols/ecmp_fattree_tcp_loss_k4_hand_authored.manifest.csv",
        ),
        (
            "configs/rail/rail_mini_roce.toml",
            "lean/fixtures/days/protocols/ecmp_rail_mini_roce_hand_authored.manifest.csv",
        ),
    ] {
        let (_image, manifest) = compile_config_with_ecmp_manifest(scenario_path(config))
            .unwrap_or_else(|error| panic!("{config} must export ECMP manifest: {error}"));
        let exported = manifest.to_csv();
        let expected = fs::read_to_string(repo_root().join(hand_authored_path))
            .unwrap_or_else(|error| panic!("missing {hand_authored_path}: {error}"));
        assert_eq!(
            exported, expected,
            "exported manifest for {config} disagreed with hand-authored {hand_authored_path}"
        );
    }
}

#[test]
fn capture_refuses_resumed_and_checkpoint_images_with_named_error() {
    for (config, horizon) in [
        ("configs/leanguard/tcp_reno.toml", 50_000_u64),
        ("configs/leanguard/fifo_pfc.toml", 20_000_u64),
    ] {
        let image = compile_config(scenario_path(config)).unwrap();
        let prefix =
            run_scalar_with_observations(&image, Some(horizon), ObservationMode::Full).unwrap();
        let mut checkpoint = image.clone();
        checkpoint.host_states.clone_from(&prefix.host_states);
        checkpoint.switch_states.clone_from(&prefix.switch_states);
        checkpoint
            .initial_packets
            .clone_from(&prefix.resident_packets);
        checkpoint.initial_events.clone_from(&prefix.pending_events);

        let err = run_scalar_with_certificate_capture(&checkpoint, None, CaptureRequest::both())
            .expect_err("resumed/checkpoint image must be refused");
        assert!(
            matches!(err, CertificateCaptureError::ResumedImageUnsupported { .. }),
            "{config}: expected ResumedImageUnsupported, got {err:?}"
        );
    }

    // Delay all flows to 0.0001 s. At 6 ns, host 0 has completed its 5 ns compute stage
    // without sending traffic. The checkpoint passes `validate`, but capture must return
    // `ResumedImageUnsupported` because execution has already advanced.
    let base_toml = fs::read_to_string(scenario_path("configs/leanguard/ecmp_fattree_short.toml"))
        .expect("read ecmp_fattree_short.toml");
    let delayed_toml = format!(
        "{}\n[[compute]]\nname = \"pre_traffic\"\nhosts = [0]\nduration_ns = 5\n",
        base_toml.replace("initial_delay = 0.0", "initial_delay = 0.0001")
    );
    let tmp_path = std::env::temp_dir().join(format!(
        "leanguard_pre_traffic_checkpoint_{}.toml",
        std::process::id()
    ));
    fs::write(&tmp_path, delayed_toml).expect("write temp pre-traffic checkpoint config");
    let pre_img = compile_config(&tmp_path).expect("compile pre-traffic compute scenario");
    let _ = fs::remove_file(&tmp_path);
    let pre_prefix =
        run_scalar_with_observations(&pre_img, Some(6), ObservationMode::Full).unwrap();
    let mut pre_checkpoint = pre_img.clone();
    pre_checkpoint
        .host_states
        .clone_from(&pre_prefix.host_states);
    pre_checkpoint
        .switch_states
        .clone_from(&pre_prefix.switch_states);
    pre_checkpoint
        .initial_packets
        .clone_from(&pre_prefix.resident_packets);
    pre_checkpoint
        .initial_events
        .clone_from(&pre_prefix.pending_events);
    validate(&pre_checkpoint, Backend::Scalar)
        .expect("pre-traffic compute checkpoint must remain a validated image");
    assert_eq!(
        pre_checkpoint.initial_events.len(),
        pre_img.initial_events.len() - 1
    );
    let pre_err =
        run_scalar_with_certificate_capture(&pre_checkpoint, None, CaptureRequest::both())
            .expect_err("validated pre-traffic compute checkpoint must be refused");
    assert!(
        matches!(
            pre_err,
            CertificateCaptureError::ResumedImageUnsupported { .. }
        ),
        "pre-traffic checkpoint: expected ResumedImageUnsupported, got {pre_err:?}"
    );

    // At 1,001 ns the 2 Gbps pacers in `ecmp_fattree_dcqcn` have ticked twice, earning
    // 250 B per tick toward a 1,000 B packet. Even with no packets sent, capture must
    // reject this valid checkpoint.
    let dcqcn_img = compile_config(scenario_path("configs/leanguard/ecmp_fattree_dcqcn.toml"))
        .expect("compile ecmp_fattree_dcqcn");
    let pacer_prefix =
        run_scalar_with_observations(&dcqcn_img, Some(1_001), ObservationMode::Full).unwrap();
    assert_eq!(pacer_prefix.summary.sourced_packets, 0);
    let mut pacer_checkpoint = dcqcn_img.clone();
    pacer_checkpoint
        .host_states
        .clone_from(&pacer_prefix.host_states);
    pacer_checkpoint
        .switch_states
        .clone_from(&pacer_prefix.switch_states);
    pacer_checkpoint
        .initial_packets
        .clone_from(&pacer_prefix.resident_packets);
    pacer_checkpoint
        .initial_events
        .clone_from(&pacer_prefix.pending_events);
    validate(&pacer_checkpoint, Backend::Scalar)
        .expect("progressed pacer checkpoint must remain a validated image");
    let pacer_err =
        run_scalar_with_certificate_capture(&pacer_checkpoint, None, CaptureRequest::both())
            .expect_err("validated progressed pacer checkpoint must be refused");
    assert!(
        matches!(
            pacer_err,
            CertificateCaptureError::ResumedImageUnsupported { .. }
        ),
        "progressed pacer checkpoint: expected ResumedImageUnsupported, got {pacer_err:?}"
    );
}

/// Builds a from-zero image where a monitored PFC ingress class fills its byte pool exactly
/// (equality fits), then overflows its ingress byte capacity while packet slots remain available.
fn pfc_ingress_overflow_image() -> SimulationImage {
    let h0 = NodeId(0);
    let h1 = NodeId(1);
    let sw = NodeId(2);
    let sink = NodeId(3);
    let l_h0_sw = LinkId(0);
    let l_h1_sw = LinkId(1);
    let l_sw_sink = LinkId(2);
    let l_sw_h0 = LinkId(3);
    let l_sink_egress = LinkId(4);

    // Host 0 sends a small blocker packet (100 B, priority 0, PFC disabled) at t=0 on a fast link
    // so the switch egress link (slow: 80_000 bps -> 100 B takes 10_000_000 ns) enters service
    // immediately and stays busy while Host 1 sends three 1000 B priority-3 packets.
    // Ingress buffer_capacity_bytes[3] = 2000 (xoff = 1500, xon = 500), queue packet capacity = 16:
    // - Packet 1 (1000 B): ingress occ 0 -> 1000 <= 2000 -> ADMIT
    // - Packet 2 (1000 B): ingress occ 1000 -> 2000 == 2000 (equality fits!) -> ADMIT (asserts XOFF)
    // - Packet 3 (1000 B): ingress occ 2000 + 1000 = 3000 > 2000 -> DROP (PFC ingress overflow,
    //   even though only 2 of 16 packet slots are used!)
    let packets = vec![
        PacketDescriptor {
            id: PayloadId(0),
            flow: FlowId(0),
            size_bytes: 100,
            ecn_marked: false,
            kind: PacketKind::Data,
        },
        PacketDescriptor {
            id: PayloadId(1),
            flow: FlowId(1),
            size_bytes: 1000,
            ecn_marked: false,
            kind: PacketKind::Data,
        },
        PacketDescriptor {
            id: PayloadId(2),
            flow: FlowId(1),
            size_bytes: 1000,
            ecn_marked: false,
            kind: PacketKind::Data,
        },
        PacketDescriptor {
            id: PayloadId(3),
            flow: FlowId(1),
            size_bytes: 1000,
            ecn_marked: false,
            kind: PacketKind::Data,
        },
    ];
    let fast_rate = 8_000_000_000_u64; // 1 B/ns: 1000 B = 1000 ns
    let slow_rate = 80_000_u64; // 100 B = 10_000_000 ns
    let links = vec![
        LinkDescriptor {
            id: l_h0_sw,
            source: h0,
            target: sw,
            rate_bps: fast_rate,
            propagation_ns: 10,
        },
        LinkDescriptor {
            id: l_h1_sw,
            source: h1,
            target: sw,
            rate_bps: fast_rate,
            propagation_ns: 10,
        },
        LinkDescriptor {
            id: l_sw_sink,
            source: sw,
            target: sink,
            rate_bps: slow_rate,
            propagation_ns: 10,
        },
        LinkDescriptor {
            id: l_sw_h0,
            source: sw,
            target: h1,
            rate_bps: fast_rate,
            propagation_ns: 100_000, // slow PFC feedback so H1 sends all 3 before pause arrives
        },
        LinkDescriptor {
            id: l_sink_egress,
            source: sink,
            target: sw,
            rate_bps: fast_rate,
            propagation_ns: 10,
        },
    ];
    let channels = vec![
        RemoteChannel::for_packet_link(links[0], 100).unwrap(),
        RemoteChannel::for_packet_link(links[1], 1000).unwrap(),
        RemoteChannel::for_packet_link(links[2], 100).unwrap(),
        RemoteChannel::for_packet_link(links[3], 64).unwrap(),
    ];
    let mut xoff = [0_u64; 8];
    let mut xon = [0_u64; 8];
    let mut cap = [0_u64; 8];
    let mut max_frame = [0_u64; 8];
    xoff[3] = 1500;
    xon[3] = 500;
    cap[3] = 2000;
    max_frame[3] = 1000;
    let pfc = PfcQueueState {
        paused_by_controller: std::array::from_fn(|_| BTreeSet::new()),
        ingresses: vec![PfcIngressState {
            controlled_link: l_h1_sw,
            control_channel_index: 3,
            buffer_capacity_bytes: cap,
            max_frame_bytes: max_frame,
            xoff_threshold_bytes: xoff,
            xon_threshold_bytes: xon,
            occupancy_bytes: [0; 8],
            pause_asserted: [false; 8],
        }],
    };
    let initial_events = vec![
        Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: h0,
                origin_seq: 0,
            },
            target: h0,
            kind: EventKind::PacketArrival,
            payload: PayloadId(0),
        },
        Event {
            key: EventKey {
                time_ns: 200,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: h1,
                origin_seq: 0,
            },
            target: h1,
            kind: EventKind::PacketArrival,
            payload: PayloadId(1),
        },
        Event {
            key: EventKey {
                time_ns: 200,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: h1,
                origin_seq: 1,
            },
            target: h1,
            kind: EventKind::PacketArrival,
            payload: PayloadId(2),
        },
        Event {
            key: EventKey {
                time_ns: 200,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: h1,
                origin_seq: 2,
            },
            target: h1,
            kind: EventKind::PacketArrival,
            payload: PayloadId(3),
        },
    ];
    let image = SimulationImage {
        stop_time_ns: 250_000_000,
        nodes: vec![
            NodeDescriptor {
                id: h0,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: h1,
                kind: NodeKind::Host,
                state_slot: 1,
            },
            NodeDescriptor {
                id: sw,
                kind: NodeKind::Switch,
                state_slot: 0,
            },
            NodeDescriptor {
                id: sink,
                kind: NodeKind::Host,
                state_slot: 2,
            },
        ],
        host_states: vec![
            HostState {
                egress_link: l_h0_sw,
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
                next_origin_seq: 1,
                next_payload_seq: 0,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: l_h1_sw,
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
                pfc: Some(Box::new(days_executor::HostPfcState::default())),
                next_origin_seq: 3,
                next_payload_seq: 0,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: l_sink_egress,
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
            },
        ],
        switch_states: vec![SwitchState {
            physical_switch: 0,
            queues: vec![SwitchQueueState {
                egress_link: Some(l_sw_sink),
                scheduler: SchedulerKind::Fifo,
                queue_capacity_packets: 16,
                drop_mark: DropMarkPolicy::TailDrop,
                pfc: Some(pfc.into()),
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
            }],
            next_origin_seq: 0,
            arrived_packets: 0,
            dropped_packets: 0,
            departed_packets: 0,
        }],
        flows: vec![
            FlowDescriptor {
                id: FlowId(0),
                source: h0,
                target: sink,
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![l_h0_sw, l_sw_sink],
                reverse_route: vec![],
            },
            FlowDescriptor {
                id: FlowId(1),
                source: h1,
                target: sink,
                priority: 3,
                feedback_priority: 3,
                dctcp: false,
                route: vec![l_h1_sw, l_sw_sink],
                reverse_route: vec![],
            },
        ],
        initial_packets: packets,
        links,
        channels,
        initial_events,
        seed: 1,
        stage_joins: vec![],
        seeded_all_to_alls: vec![],
        stage_streams: Box::default(),
        spray: None,
    };
    // Exercising `pfc_overflow` in `switch_remote_arrival` needs a hand-built image.
    // It satisfies `xon < xoff <= capacity` but leaves less headroom than `validate()`
    // requires for lossless PFC.
    let headroom_err = validate(&image, Backend::Scalar)
        .expect_err("under-headroom PFC image must be rejected by validator")
        .to_string();
    assert!(
        headroom_err.contains("bytes of headroom, below derived requirement"),
        "unexpected validation error: {headroom_err}"
    );
    image
}

/// Builds a from-zero image where a waiting packet of `u64::MAX` bytes causes a subsequent 1-byte
/// arrival to drop on u64 byte-sum overflow while packet slots remain available.
fn u64_byte_overflow_from_zero_image() -> SimulationImage {
    let h0 = NodeId(0);
    let h1 = NodeId(1);
    let h2 = NodeId(2);
    let sw = NodeId(3);
    let sink = NodeId(4);
    let l0 = LinkId(0);
    let l1 = LinkId(1);
    let l2 = LinkId(2);
    let l_sw = LinkId(3);
    let l_sink = LinkId(4);

    // All links run at `u64::MAX` bps (`u64::MAX` bytes serializes in 8_000_000_000 ns, 1 byte in 1 ns):
    // - Payload 0 (blocker, u64::MAX B) starts at t=0, arrives at sw at t=8e9 ns and occupies
    //   switch egress until t=16e9 ns.
    // - Payload 1 (u64::MAX B) starts at t=1e9 ns, arrives at sw at t=9e9 ns (while sw is busy)
    //   -> ADMITTED (waiting_bytes = u64::MAX).
    // - Payload 2 (1 B) starts at t=10e9 ns, arrives at sw at t=10e9+1 ns (while sw is busy)
    //   -> u64::MAX + 1 overflows -> DROPPED even though capacity_packets = 10!
    let links = vec![
        LinkDescriptor {
            id: l0,
            source: h0,
            target: sw,
            rate_bps: u64::MAX,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: l1,
            source: h1,
            target: sw,
            rate_bps: u64::MAX,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: l2,
            source: h2,
            target: sw,
            rate_bps: u64::MAX,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: l_sw,
            source: sw,
            target: sink,
            rate_bps: u64::MAX,
            propagation_ns: 0,
        },
        LinkDescriptor {
            id: l_sink,
            source: sink,
            target: sw,
            rate_bps: u64::MAX,
            propagation_ns: 0,
        },
    ];
    let channels = vec![
        RemoteChannel::for_packet_link(links[0], u64::MAX).unwrap(),
        RemoteChannel::for_packet_link(links[1], u64::MAX).unwrap(),
        RemoteChannel::for_packet_link(links[2], 1).unwrap(),
        RemoteChannel::for_packet_link(links[3], 1).unwrap(),
    ];
    let mk_host = |egress_link, next_origin_seq| HostState {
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
        next_origin_seq,
        next_payload_seq: 0,
        sourced_packets: 0,
        departed_packets: 0,
        received_packets: 0,
    };
    let image = SimulationImage {
        stop_time_ns: 30_000_000_000,
        nodes: vec![
            NodeDescriptor {
                id: h0,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: h1,
                kind: NodeKind::Host,
                state_slot: 1,
            },
            NodeDescriptor {
                id: h2,
                kind: NodeKind::Host,
                state_slot: 2,
            },
            NodeDescriptor {
                id: sw,
                kind: NodeKind::Switch,
                state_slot: 0,
            },
            NodeDescriptor {
                id: sink,
                kind: NodeKind::Host,
                state_slot: 3,
            },
        ],
        host_states: vec![
            mk_host(l0, 1),
            mk_host(l1, 1),
            mk_host(l2, 1),
            mk_host(l_sink, 0),
        ],
        switch_states: vec![SwitchState {
            physical_switch: 0,
            queues: vec![SwitchQueueState {
                egress_link: Some(l_sw),
                scheduler: SchedulerKind::Fifo,
                queue_capacity_packets: 10,
                drop_mark: DropMarkPolicy::TailDrop,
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
        flows: vec![
            FlowDescriptor {
                id: FlowId(0),
                source: h0,
                target: sink,
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![l0, l_sw],
                reverse_route: vec![],
            },
            FlowDescriptor {
                id: FlowId(1),
                source: h1,
                target: sink,
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![l1, l_sw],
                reverse_route: vec![],
            },
            FlowDescriptor {
                id: FlowId(2),
                source: h2,
                target: sink,
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![l2, l_sw],
                reverse_route: vec![],
            },
        ],
        initial_packets: vec![
            PacketDescriptor {
                id: PayloadId(0),
                flow: FlowId(0),
                size_bytes: u64::MAX,
                ecn_marked: false,
                kind: PacketKind::Data,
            },
            PacketDescriptor {
                id: PayloadId(1),
                flow: FlowId(1),
                size_bytes: u64::MAX,
                ecn_marked: false,
                kind: PacketKind::Data,
            },
            PacketDescriptor {
                id: PayloadId(2),
                flow: FlowId(2),
                size_bytes: 1,
                ecn_marked: false,
                kind: PacketKind::Data,
            },
        ],
        links,
        channels,
        initial_events: vec![
            Event {
                key: EventKey {
                    time_ns: 0,
                    phase: event_phase(EventKind::PacketArrival),
                    origin_node: h0,
                    origin_seq: 0,
                },
                target: h0,
                kind: EventKind::PacketArrival,
                payload: PayloadId(0),
            },
            Event {
                key: EventKey {
                    time_ns: 1_000_000_000,
                    phase: event_phase(EventKind::PacketArrival),
                    origin_node: h1,
                    origin_seq: 0,
                },
                target: h1,
                kind: EventKind::PacketArrival,
                payload: PayloadId(1),
            },
            Event {
                key: EventKey {
                    time_ns: 10_000_000_000,
                    phase: event_phase(EventKind::PacketArrival),
                    origin_node: h2,
                    origin_seq: 0,
                },
                target: h2,
                kind: EventKind::PacketArrival,
                payload: PayloadId(2),
            },
        ],
        seed: 1,
        stage_joins: vec![],
        seeded_all_to_alls: vec![],
        stage_streams: Box::default(),
        spray: None,
    };
    validate(&image, Backend::Scalar).expect("u64 byte overflow from-zero image validates");
    image
}

/// Builds a from-zero image with `queue_capacity_packets = 0` (unlimited) that queues 12 packets
/// simultaneously without dropping any.
fn unlimited_capacity_image() -> SimulationImage {
    let h0 = NodeId(0);
    let sw = NodeId(1);
    let sink = NodeId(2);
    let l0 = LinkId(0);
    let l_sw = LinkId(1);
    let l_sink = LinkId(2);

    let count = 13_u64;
    let payload_id = |i: u64| PayloadId::from_node_sequence(h0, 3, i).unwrap();
    let packets = (0..count)
        .map(|i| PacketDescriptor {
            id: payload_id(i),
            flow: FlowId(i),
            size_bytes: 1000,
            ecn_marked: false,
            kind: PacketKind::Data,
        })
        .collect();
    let initial_events = (0..count)
        .map(|i| Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::PacketArrival),
                origin_node: h0,
                origin_seq: i,
            },
            target: h0,
            kind: EventKind::PacketArrival,
            payload: payload_id(i),
        })
        .collect();
    let links = vec![
        LinkDescriptor {
            id: l0,
            source: h0,
            target: sw,
            rate_bps: 8_000_000_000,
            propagation_ns: 10,
        },
        LinkDescriptor {
            id: l_sw,
            source: sw,
            target: sink,
            rate_bps: 80_000_000,
            propagation_ns: 10,
        },
        LinkDescriptor {
            id: l_sink,
            source: sink,
            target: sw,
            rate_bps: 8_000_000_000,
            propagation_ns: 10,
        },
    ];
    let channels = vec![
        RemoteChannel::for_packet_link(links[0], 1000).unwrap(),
        RemoteChannel::for_packet_link(links[1], 1000).unwrap(),
    ];
    let image = SimulationImage {
        stop_time_ns: 5_000_000,
        nodes: vec![
            NodeDescriptor {
                id: h0,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: sw,
                kind: NodeKind::Switch,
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
                egress_link: l0,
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
                next_origin_seq: count,
                next_payload_seq: count,
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            },
            HostState {
                egress_link: l_sink,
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
            },
        ],
        switch_states: vec![SwitchState {
            physical_switch: 0,
            queues: vec![SwitchQueueState {
                egress_link: Some(l_sw),
                scheduler: SchedulerKind::Fifo,
                queue_capacity_packets: 0,
                drop_mark: DropMarkPolicy::TailDrop,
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
        flows: (0..count)
            .map(|i| FlowDescriptor {
                id: FlowId(i),
                source: h0,
                target: sink,
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![l0, l_sw],
                reverse_route: vec![],
            })
            .collect(),
        initial_packets: packets,
        links,
        channels,
        initial_events,
        seed: 1,
        stage_joins: vec![],
        seeded_all_to_alls: vec![],
        stage_streams: Box::default(),
        spray: None,
    };
    validate(&image, Backend::Scalar).expect("unlimited capacity image validates");
    image
}

#[test]
fn taildrop_capture_covers_all_implemented_branches_and_matches_ordinary_runs() {
    // 1. TCP Reno: plain TailDrop capacity=10, asserts real drops, 10th-slot fill, and drain
    // freeing a slot while a packet is still transmitting.
    let reno_image = compile_config(scenario_path("configs/leanguard/tcp_reno.toml")).unwrap();
    let (reno_res, reno_cap) =
        run_scalar_with_certificate_capture(&reno_image, None, CaptureRequest::taildrop_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity("tcp_reno", &reno_image, None, &reno_res);
    let mut depth_by_queue: BTreeMap<(NodeId, u64), u64> = BTreeMap::new();
    let mut hit_tenth_slot = false;
    let mut hit_capacity_drop = false;
    let mut drained_slot = false;
    for ev in &reno_cap.taildrop_events {
        match *ev {
            TailDropEventRecord::Arrival {
                node,
                queue_id,
                disposition,
                ..
            } => {
                let d = depth_by_queue.entry((node, queue_id)).or_default();
                match disposition {
                    TailDropDisposition::Admit => {
                        *d += 1;
                        if *d == 10 {
                            hit_tenth_slot = true;
                        }
                    }
                    TailDropDisposition::Drop => {
                        assert_eq!(*d, 10, "drop must occur at full 10-packet queue");
                        hit_capacity_drop = true;
                    }
                }
            }
            TailDropEventRecord::Drain { node, queue_id, .. } => {
                let d = depth_by_queue.entry((node, queue_id)).or_default();
                if *d == 10 {
                    drained_slot = true;
                }
                *d -= 1;
            }
        }
    }
    assert!(hit_tenth_slot, "tcp_reno must fill the tenth waiting slot");
    assert!(
        hit_capacity_drop,
        "tcp_reno must exercise a real packet-limit drop"
    );
    assert!(drained_slot, "tcp_reno must drain from a full queue");
    let reno_td_csv = taildrop_transitions_csv(&reno_cap, &reno_res, &reno_image).unwrap();
    let reno_fifo_csv = fifo_transitions_csv(&reno_res, &reno_image).unwrap();
    assert_fixture(
        &reno_td_csv,
        "protocols/taildrop_tcp_reno_compiled_executor_accept.csv",
    );
    assert_fixture(
        &reno_fifo_csv,
        "protocols/taildrop_tcp_reno_compiled_executor_accept.fifo.csv",
    );

    // 2. FIFO + PFC: active class 3, disabled class 0, PFC bypass, cross-checked against PFC + FIFO.
    let pfc_image = compile_config(scenario_path("configs/leanguard/fifo_pfc.toml")).unwrap();
    let (pfc_res, pfc_cap) =
        run_scalar_with_certificate_capture(&pfc_image, None, CaptureRequest::taildrop_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity("fifo_pfc", &pfc_image, None, &pfc_res);
    let pfc_td_csv = taildrop_transitions_csv(&pfc_cap, &pfc_res, &pfc_image).unwrap();
    let pfc_pfc_csv =
        pfc_transitions_csv(&pfc_res.diagnostics.as_ref().unwrap().mechanism_transitions).unwrap();
    let pfc_fifo_csv = fifo_transitions_csv(&pfc_res, &pfc_image).unwrap();
    assert_fixture(
        &pfc_td_csv,
        "protocols/taildrop_fifo_pfc_compiled_executor_accept.csv",
    );
    assert_fixture(
        &pfc_pfc_csv,
        "protocols/taildrop_fifo_pfc_compiled_executor_accept.pfc.csv",
    );
    assert_fixture(
        &pfc_fifo_csv,
        "protocols/taildrop_fifo_pfc_compiled_executor_accept.fifo.csv",
    );

    // 3. Plain TailDrop on RoCE (ECN removed from roce_gbn_lossy geometry).
    let roce_image = compile_config(scenario_path("configs/leanguard/taildrop_roce.toml")).unwrap();
    assert!(
        roce_image
            .switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .all(|q| q.drop_mark == DropMarkPolicy::TailDrop),
        "taildrop_roce must lower to plain DropMarkPolicy::TailDrop"
    );
    let (roce_res, roce_cap) =
        run_scalar_with_certificate_capture(&roce_image, None, CaptureRequest::taildrop_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity("taildrop_roce", &roce_image, None, &roce_res);
    assert!(
        roce_res.summary.dropped_packets > 0,
        "taildrop_roce must experience real packet-limit drops"
    );
    let roce_td_csv = taildrop_transitions_csv(&roce_cap, &roce_res, &roce_image).unwrap();
    let roce_fifo_csv = fifo_transitions_csv(&roce_res, &roce_image).unwrap();
    assert_fixture(
        &roce_td_csv,
        "protocols/taildrop_roce_compiled_executor_accept.csv",
    );
    assert_fixture(
        &roce_fifo_csv,
        "protocols/taildrop_roce_compiled_executor_accept.fifo.csv",
    );

    // 4. Lowered ECN ramp byte-cap branch.
    let ecn_image =
        compile_config(scenario_path("configs/leanguard/taildrop_ecn_bytecap.toml")).unwrap();
    assert!(
        ecn_image
            .switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .all(|q| matches!(q.drop_mark, DropMarkPolicy::EcnRamp(_))),
        "taildrop_ecn_bytecap must lower to DropMarkPolicy::EcnRamp"
    );
    let (ecn_res, ecn_cap) =
        run_scalar_with_certificate_capture(&ecn_image, None, CaptureRequest::taildrop_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity("taildrop_ecn_bytecap", &ecn_image, None, &ecn_res);
    assert!(
        ecn_res.summary.dropped_packets > 0,
        "taildrop_ecn_bytecap must experience real ECN byte-capacity drops"
    );
    let ecn_td_csv = taildrop_transitions_csv(&ecn_cap, &ecn_res, &ecn_image).unwrap();
    let ecn_fifo_csv = fifo_transitions_csv(&ecn_res, &ecn_image).unwrap();
    assert_fixture(
        &ecn_td_csv,
        "protocols/taildrop_ecn_bytecap_compiled_executor_accept.csv",
    );
    assert_fixture(
        &ecn_fifo_csv,
        "protocols/taildrop_ecn_bytecap_compiled_executor_accept.fifo.csv",
    );

    // 5. Focused PFC ingress exact-fit then overflow drop while packet slots remain.
    let ingress_img = pfc_ingress_overflow_image();
    let (ingress_res, ingress_cap) =
        run_scalar_with_certificate_capture(&ingress_img, None, CaptureRequest::taildrop_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity(
        "pfc_ingress_overflow",
        &ingress_img,
        None,
        &ingress_res,
    );
    assert_eq!(ingress_res.summary.dropped_packets, 1);
    let ingress_td_csv =
        taildrop_transitions_csv(&ingress_cap, &ingress_res, &ingress_img).unwrap();
    let ingress_pfc_csv = pfc_transitions_csv(
        &ingress_res
            .diagnostics
            .as_ref()
            .unwrap()
            .mechanism_transitions,
    )
    .unwrap();
    let ingress_fifo_csv = fifo_transitions_csv(&ingress_res, &ingress_img).unwrap();
    assert_fixture(
        &ingress_td_csv,
        "protocols/taildrop_pfc_ingress_overflow_executor_accept.csv",
    );
    assert_fixture(
        &ingress_pfc_csv,
        "protocols/taildrop_pfc_ingress_overflow_executor_accept.pfc.csv",
    );
    assert_fixture(
        &ingress_fifo_csv,
        "protocols/taildrop_pfc_ingress_overflow_executor_accept.fifo.csv",
    );

    // 6. From-zero u64 byte-sum overflow drop while packet slots remain.
    let ovf_img = u64_byte_overflow_from_zero_image();
    let (ovf_res, ovf_cap) =
        run_scalar_with_certificate_capture(&ovf_img, None, CaptureRequest::taildrop_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity("u64_byte_overflow", &ovf_img, None, &ovf_res);
    assert_eq!(ovf_res.summary.dropped_packets, 1);
    let ovf_td_csv = taildrop_transitions_csv(&ovf_cap, &ovf_res, &ovf_img).unwrap();
    let ovf_fifo_csv = fifo_transitions_csv(&ovf_res, &ovf_img).unwrap();
    assert_fixture(
        &ovf_td_csv,
        "protocols/taildrop_byte_overflow_executor_accept.csv",
    );
    assert_fixture(
        &ovf_fifo_csv,
        "protocols/taildrop_byte_overflow_executor_accept.fifo.csv",
    );

    // 7. Unlimited capacity (C = 0) admits >10 simultaneous waiting packets without drops.
    let unlim_img = unlimited_capacity_image();
    let (unlim_res, unlim_cap) =
        run_scalar_with_certificate_capture(&unlim_img, None, CaptureRequest::taildrop_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity("unlimited_capacity", &unlim_img, None, &unlim_res);
    assert_eq!(unlim_res.summary.dropped_packets, 0);
    assert_eq!(unlim_res.summary.admitted_packets, 13);
    let unlim_td_csv = taildrop_transitions_csv(&unlim_cap, &unlim_res, &unlim_img).unwrap();
    let unlim_fifo_csv = fifo_transitions_csv(&unlim_res, &unlim_img).unwrap();
    assert_fixture(
        &unlim_td_csv,
        "protocols/taildrop_unlimited_capacity_executor_accept.csv",
    );
    assert_fixture(
        &unlim_fifo_csv,
        "protocols/taildrop_unlimited_capacity_executor_accept.fifo.csv",
    );

    // 8. Compiled single-ToR incast where every TailDrop drop arrives directly on a host link.
    let tor_image =
        compile_config(scenario_path("configs/leanguard/taildrop_tor_incast.toml")).unwrap();
    let (tor_res, tor_cap) =
        run_scalar_with_certificate_capture(&tor_image, None, CaptureRequest::taildrop_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity("taildrop_tor_incast", &tor_image, None, &tor_res);
    assert!(
        tor_res.summary.dropped_packets > 0,
        "taildrop_tor_incast must experience real TailDrop drops on host links"
    );
    let host_nodes: std::collections::BTreeSet<u64> = tor_image
        .nodes
        .iter()
        .filter(|n| n.kind == NodeKind::Host)
        .map(|n| n.id.0)
        .collect();
    let tor_td_csv = taildrop_transitions_csv(&tor_cap, &tor_res, &tor_image).unwrap();
    let tor_fifo_csv = fifo_transitions_csv(&tor_res, &tor_image).unwrap();
    let host_link_drops = tor_td_csv
        .lines()
        .skip(1)
        .filter(|line| {
            let cols: Vec<&str> = line.split(',').collect();
            cols.get(4) == Some(&"arrival")
                && cols.get(19) == Some(&"drop")
                && cols
                    .get(2)
                    .and_then(|s| s.parse::<u64>().ok())
                    .is_some_and(|origin| host_nodes.contains(&origin))
        })
        .count();
    assert_eq!(
        u128::try_from(host_link_drops).unwrap(),
        tor_res.summary.dropped_packets,
        "every drop in taildrop_tor_incast must arrive directly from a host link"
    );
    assert_fixture(
        &tor_td_csv,
        "protocols/taildrop_tor_incast_compiled_executor_accept.csv",
    );
    assert_fixture(
        &tor_fifo_csv,
        "protocols/taildrop_tor_incast_compiled_executor_accept.fifo.csv",
    );
    // Dropping a host-link packet's departure from `RunResult::departures` must make
    // `fifo_transitions_csv` refuse to fabricate its `external_drop` witness.
    let dropped_payload = tor_res
        .arrivals
        .iter()
        .find(|a| a.disposition == days_executor::ArrivalDisposition::Dropped)
        .expect("tor_incast has a dropped host-link arrival")
        .payload;
    let mut missing_dep_res = tor_res.clone();
    missing_dep_res
        .departures
        .retain(|d| d.payload != dropped_payload);
    assert!(matches!(
        fifo_transitions_csv(&missing_dep_res, &tor_image),
        Err(days_executor::SchedulerTraceError::MissingTransmission { payload, .. })
            if payload == dropped_payload
    ));
}

#[test]
fn ecmp_capture_exercises_multi_path_spread_and_matches_ordinary_runs() {
    // 1. FatTreeEcmp: tcp_loss_k4.toml (k=4, 16-member cross-pod TCP Reno).
    let (tcp_loss_k4_img, tcp_loss_k4_manifest) = compile_config_with_ecmp_manifest(scenario_path(
        "configs/benchmarks/evaluation/tcp_loss_k4.toml",
    ))
    .unwrap();
    let (tcp_loss_k4_res, tcp_loss_k4_cap) =
        run_scalar_with_certificate_capture(&tcp_loss_k4_img, None, CaptureRequest::ecmp_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity(
        "tcp_loss_k4",
        &tcp_loss_k4_img,
        None,
        &tcp_loss_k4_res,
    );
    // Assert >1 core switch is actually traversed by data departures.
    let core_switches_used: BTreeSet<u64> = tcp_loss_k4_cap
        .ecmp_tx_starts
        .iter()
        .filter_map(|row| {
            let node = tcp_loss_k4_img.nodes[row.sender_lp.0 as usize];
            if node.kind == NodeKind::Switch {
                let sw = tcp_loss_k4_img.switch_states[node.state_slot as usize].physical_switch;
                (sw >= 16).then_some(sw)
            } else {
                None
            }
        })
        .collect();
    assert!(
        core_switches_used.len() > 1,
        "tcp_loss_k4 must traverse more than one core switch, saw {core_switches_used:?}"
    );
    assert_fixture(
        &ecmp_transitions_csv(&tcp_loss_k4_cap, &tcp_loss_k4_res).unwrap(),
        "protocols/ecmp_fattree_tcp_loss_k4_compiled_executor_accept.csv",
    );
    assert_fixture(
        &tcp_loss_k4_manifest.to_csv(),
        "protocols/ecmp_fattree_tcp_loss_k4_compiled_executor_accept.manifest.csv",
    );

    // 2. FatTreeEcmp: ecmp_fattree_short.toml (same-edge, same-pod, cross-pod explicit flows).
    let (ft_short_img, ft_short_manifest) = compile_config_with_ecmp_manifest(scenario_path(
        "configs/leanguard/ecmp_fattree_short.toml",
    ))
    .unwrap();
    let (ft_short_res, ft_short_cap) =
        run_scalar_with_certificate_capture(&ft_short_img, None, CaptureRequest::ecmp_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity(
        "ecmp_fattree_short",
        &ft_short_img,
        None,
        &ft_short_res,
    );
    let route_lens: BTreeSet<usize> = ft_short_img.flows.iter().map(|f| f.route.len()).collect();
    assert_eq!(
        route_lens,
        BTreeSet::from([2, 4, 6]),
        "ecmp_fattree_short must include same-edge (2 links), same-pod (4 links) and cross-pod (6 links)"
    );
    let ft_short_cores: BTreeSet<u64> = ft_short_cap
        .ecmp_tx_starts
        .iter()
        .filter_map(|row| {
            let node = ft_short_img.nodes[row.sender_lp.0 as usize];
            if node.kind == NodeKind::Switch {
                let sw = ft_short_img.switch_states[node.state_slot as usize].physical_switch;
                (sw >= 16).then_some(sw)
            } else {
                None
            }
        })
        .collect();
    assert!(
        ft_short_cores.len() > 1,
        "ecmp_fattree_short must traverse more than one core switch, saw {ft_short_cores:?}"
    );
    assert_fixture(
        &ecmp_transitions_csv(&ft_short_cap, &ft_short_res).unwrap(),
        "protocols/ecmp_fattree_short_compiled_executor_accept.csv",
    );
    assert_fixture(
        &ft_short_manifest.to_csv(),
        "protocols/ecmp_fattree_short_compiled_executor_accept.manifest.csv",
    );

    // At 1 ns each transmission start has two pending events and none has completed.
    let (ft_1ns_res, ft_1ns_cap) =
        run_scalar_with_certificate_capture(&ft_short_img, Some(1), CaptureRequest::ecmp_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity(
        "ecmp_fattree_short_1ns_prefix",
        &ft_short_img,
        Some(1),
        &ft_1ns_res,
    );
    assert!(!ft_1ns_cap.ecmp_tx_starts.is_empty());
    assert!(ft_1ns_cap.ecmp_tx_completes.is_empty());
    assert_eq!(
        ft_1ns_cap.ecmp_pending_events.len(),
        ft_1ns_cap.ecmp_tx_starts.len() * 2
    );
    assert_fixture(
        &ecmp_transitions_csv(&ft_1ns_cap, &ft_1ns_res).unwrap(),
        "protocols/ecmp_fattree_short_1ns_prefix_executor_accept.csv",
    );
    assert_fixture(
        &ft_short_manifest.to_csv(),
        "protocols/ecmp_fattree_short_1ns_prefix_executor_accept.manifest.csv",
    );

    // Both DCQCN and RoCE-DCQCN use a 2 Gbps initial rate and a 100 Gbps maximum.
    // The FatTreeEcmp manifest must preserve both rates and the distinct feedback priorities.
    let (ft_dcqcn_img, ft_dcqcn_manifest) = compile_config_with_ecmp_manifest(scenario_path(
        "configs/leanguard/ecmp_fattree_dcqcn.toml",
    ))
    .unwrap();
    let ft_dcqcn_manifest_csv = ft_dcqcn_manifest.to_csv();
    for needle in [
        "initial_rate_bps=2000000000",
        "minimum_rate_bps=100000000",
        "maximum_rate_bps=100000000000",
        "additive_rate_bps=50000000",
        "hyper_rate_bps=100000000",
        "cnp_priority=6",
        "cnp_priority=5",
    ] {
        assert!(
            ft_dcqcn_manifest_csv.contains(needle),
            "ECMP manifest must export named DCQCN field '{needle}', got:\n{ft_dcqcn_manifest_csv}"
        );
    }
    let (ft_dcqcn_res, ft_dcqcn_cap) =
        run_scalar_with_certificate_capture(&ft_dcqcn_img, None, CaptureRequest::ecmp_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity(
        "ecmp_fattree_dcqcn",
        &ft_dcqcn_img,
        None,
        &ft_dcqcn_res,
    );
    let ft_dcqcn_cores: BTreeSet<u64> = ft_dcqcn_cap
        .ecmp_tx_starts
        .iter()
        .filter_map(|row| {
            let node = ft_dcqcn_img.nodes[row.sender_lp.0 as usize];
            if node.kind == NodeKind::Switch {
                let sw = ft_dcqcn_img.switch_states[node.state_slot as usize].physical_switch;
                (sw >= 16).then_some(sw)
            } else {
                None
            }
        })
        .collect();
    assert!(
        ft_dcqcn_cores.len() > 1,
        "ecmp_fattree_dcqcn must traverse >1 core switch, saw {ft_dcqcn_cores:?}"
    );
    assert_fixture(
        &ecmp_transitions_csv(&ft_dcqcn_cap, &ft_dcqcn_res).unwrap(),
        "protocols/ecmp_fattree_dcqcn_compiled_executor_accept.csv",
    );
    assert_fixture(
        &ft_dcqcn_manifest_csv,
        "protocols/ecmp_fattree_dcqcn_compiled_executor_accept.manifest.csv",
    );

    // 3. SimAiEcmp: rail_mini_roce.toml (8-GPU Spectrum-X, RingAllReduce RoCE).
    let (rail_img, rail_manifest) =
        compile_config_with_ecmp_manifest(scenario_path("configs/rail/rail_mini_roce.toml"))
            .unwrap();
    let (rail_res, rail_cap) =
        run_scalar_with_certificate_capture(&rail_img, None, CaptureRequest::ecmp_only()).unwrap();
    verify_scalar_cpu_and_partition_identity("rail_mini_roce", &rail_img, None, &rail_res);
    // Assert both PSW 0 (switch 4) and PSW 1 (switch 5) are used for data AND for feedback!
    let mut data_psws = BTreeSet::new();
    let mut fb_psws = BTreeSet::new();
    for row in &rail_cap.ecmp_tx_starts {
        let node = rail_img.nodes[row.sender_lp.0 as usize];
        if node.kind == NodeKind::Switch {
            let sw = rail_img.switch_states[node.state_slot as usize].physical_switch;
            if sw >= 4 {
                if row.packet_kind.is_data() {
                    data_psws.insert(sw);
                } else {
                    fb_psws.insert(sw);
                }
            }
        }
    }
    assert_eq!(
        data_psws,
        BTreeSet::from([4, 5]),
        "rail data must use both PSWs"
    );
    assert_eq!(
        fb_psws,
        BTreeSet::from([4, 5]),
        "rail feedback must use both PSWs"
    );
    assert_fixture(
        &ecmp_transitions_csv(&rail_cap, &rail_res).unwrap(),
        "protocols/ecmp_rail_mini_roce_compiled_executor_accept.csv",
    );
    assert_fixture(
        &rail_manifest.to_csv(),
        "protocols/ecmp_rail_mini_roce_compiled_executor_accept.manifest.csv",
    );

    // Also capture a prefix horizon of rail_mini_roce to verify pending_event boundary witness.
    let (rail_pfx_res, rail_pfx_cap) =
        run_scalar_with_certificate_capture(&rail_img, Some(15_000), CaptureRequest::ecmp_only())
            .unwrap();
    verify_scalar_cpu_and_partition_identity(
        "rail_mini_roce_prefix",
        &rail_img,
        Some(15_000),
        &rail_pfx_res,
    );
    assert!(
        !rail_pfx_cap.ecmp_pending_events.is_empty(),
        "prefix capture must record pending boundary events"
    );
    assert_fixture(
        &ecmp_transitions_csv(&rail_pfx_cap, &rail_pfx_res).unwrap(),
        "protocols/ecmp_rail_mini_roce_prefix_executor_accept.csv",
    );
    assert_fixture(
        &rail_manifest.to_csv(),
        "protocols/ecmp_rail_mini_roce_prefix_executor_accept.manifest.csv",
    );

    // 4. SimAiEcmp: ecmp_rail_multi.toml (same-ASW pair + 4 duplicate flows spreading across PSWs).
    let (rm_img, rm_manifest) =
        compile_config_with_ecmp_manifest(scenario_path("configs/leanguard/ecmp_rail_multi.toml"))
            .unwrap();
    let (rm_res, rm_cap) =
        run_scalar_with_certificate_capture(&rm_img, None, CaptureRequest::ecmp_only()).unwrap();
    verify_scalar_cpu_and_partition_identity("ecmp_rail_multi", &rm_img, None, &rm_res);
    let rm_data_psws: BTreeSet<u64> = rm_cap
        .ecmp_tx_starts
        .iter()
        .filter(|row| row.packet_kind.is_data())
        .filter_map(|row| {
            let node = rm_img.nodes[row.sender_lp.0 as usize];
            if node.kind == NodeKind::Switch {
                let sw = rm_img.switch_states[node.state_slot as usize].physical_switch;
                (sw >= 4).then_some(sw)
            } else {
                None
            }
        })
        .collect();
    assert_eq!(
        rm_data_psws,
        BTreeSet::from([4, 5]),
        "ecmp_rail_multi per-pair ordinals must spread across both PSWs"
    );
    assert_fixture(
        &ecmp_transitions_csv(&rm_cap, &rm_res).unwrap(),
        "protocols/ecmp_rail_multi_compiled_executor_accept.csv",
    );
    assert_fixture(
        &rm_manifest.to_csv(),
        "protocols/ecmp_rail_multi_compiled_executor_accept.manifest.csv",
    );
}

#[test]
fn taildrop_campaign_script_and_fixtures_are_wired_in_ci() {
    // Lean execution belongs to `.github/workflows/leanguard.yml` and the Mac merge gate
    // (`lg-taildrop`), because default Rust CI shards do not install `lake`. Here the Rust
    // suite pins script presence, CI wiring, and non-empty accept/reject `.expected` pairs.
    let script = repo_root().join("lean/scripts/run-days-taildrop-campaign.sh");
    assert!(
        script.exists(),
        "missing TailDrop campaign script: {}",
        script.display()
    );
    let workflow = fs::read_to_string(repo_root().join(".github/workflows/leanguard.yml"))
        .expect("read leanguard.yml");
    assert!(
        workflow.contains("bash lean/scripts/run-days-taildrop-campaign.sh"),
        "leanguard.yml must run run-days-taildrop-campaign.sh"
    );

    let fixture_dir = repo_root().join("lean/fixtures/days/protocols");
    let mut accepted = 0_usize;
    let mut rejected = 0_usize;
    for entry in fs::read_dir(&fixture_dir).expect("read lean/fixtures/days/protocols") {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_str().unwrap();
        if !name.starts_with("taildrop_")
            || !name.ends_with(".csv")
            || name.ends_with(".pfc.csv")
            || name.ends_with(".fifo.csv")
        {
            continue;
        }
        let expected_path = path.with_extension("expected");
        let expected = fs::read_to_string(&expected_path).unwrap_or_else(|err| {
            panic!("missing expected file for {name}: {err}");
        });
        let first_line = expected.lines().next().unwrap_or("");
        match first_line {
            "exit=0" => {
                let fifo_path = path.with_extension("fifo.csv");
                assert!(
                    fifo_path.exists(),
                    "accepted TailDrop fixture {name} must commit a required FIFO companion: {}",
                    fifo_path.display()
                );
                accepted += 1;
            }
            "exit=1" => rejected += 1,
            other => panic!(
                "unexpected first line in {}: '{other}'",
                expected_path.display()
            ),
        }
    }
    assert!(
        accepted > 0 && rejected > 0,
        "TailDrop campaign must have non-empty accepted ({accepted}) and rejected ({rejected}) fixtures"
    );
}

#[test]
fn ecmp_campaign_script_and_fixtures_are_wired_in_ci() {
    // Lean execution belongs to `.github/workflows/leanguard.yml` and the Mac merge gate
    // (`lg-ecmp`), because default Rust CI shards do not install `lake`. Here the Rust suite
    // pins script presence, CI wiring, and non-empty accept/reject `.manifest.csv` + `.expected`
    // pairs.
    let script = repo_root().join("lean/scripts/run-days-ecmp-campaign.sh");
    assert!(
        script.exists(),
        "missing ECMP campaign script: {}",
        script.display()
    );
    let workflow = fs::read_to_string(repo_root().join(".github/workflows/leanguard.yml"))
        .expect("read leanguard.yml");
    assert!(
        workflow.contains("bash lean/scripts/run-days-ecmp-campaign.sh"),
        "leanguard.yml must run run-days-ecmp-campaign.sh"
    );

    let fixture_dir = repo_root().join("lean/fixtures/days/protocols");
    let mut accepted = 0_usize;
    let mut rejected = 0_usize;
    for entry in fs::read_dir(&fixture_dir).expect("read lean/fixtures/days/protocols") {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_str().unwrap();
        if !name.starts_with("ecmp_") || !name.ends_with(".csv") || name.ends_with(".manifest.csv")
        {
            continue;
        }
        let manifest_path = path.with_extension("manifest.csv");
        assert!(
            manifest_path.exists(),
            "missing manifest for {name}: {}",
            manifest_path.display()
        );
        let expected_path = path.with_extension("expected");
        let expected = fs::read_to_string(&expected_path).unwrap_or_else(|err| {
            panic!("missing expected file for {name}: {err}");
        });
        let first_line = expected.lines().next().unwrap_or("");
        match first_line {
            "exit=0" => accepted += 1,
            "exit=1" => rejected += 1,
            other => panic!(
                "unexpected first line in {}: '{other}'",
                expected_path.display()
            ),
        }
    }
    assert!(
        accepted > 0 && rejected > 0,
        "ECMP campaign must have non-empty accepted ({accepted}) and rejected ({rejected}) fixtures"
    );
}
