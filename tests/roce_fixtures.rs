//! Compare full-observation results for RoCE queue pairs on Scalar and CPU with one to
//! four workers. Selected fixtures also check counts of retransmissions, feedback, PFC
//! frames, drops, completions and stalls.
//!
//! `tests/roce_device.rs` compares Metal and CUDA against Scalar on the supported fixtures
//! and on checkpoints with pending timeouts or paused queue pairs.

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, FlowGeneratorKind, GeneratorStatus, MechanismTransitionRecord, ObservationMode,
    PacketKind, PfcControlAction, RoceSenderKind, RoceTransitionRecord, RunResult, SimulationImage,
    run_cpu_with_observations, run_scalar_with_observations,
};

fn lower(name: &str) -> SimulationImage {
    compile_config(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/{name}")))
        .unwrap_or_else(|error| panic!("configs/{name} must lower: {error}"))
}

/// The Scalar full-observation result, after checking that every CPU worker count matches it.
fn run_identical(name: &str) -> RunResult {
    let image = lower(name);
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .unwrap_or_else(|error| panic!("{name}: Scalar run failed: {error}"));
    for workers in 1..=4 {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("{name}: CPU run with {workers} workers failed: {error}"));
        assert!(
            cpu.result == scalar,
            "{name}: CPU with {workers} workers differs from Scalar"
        );
    }
    scalar
}

#[derive(Debug, Default)]
struct Contract {
    queue_pairs: usize,
    finished_pairs: usize,
    complete_receivers: usize,
    fresh_data: usize,
    retransmissions: usize,
    acks: usize,
    nacks: usize,
    /// ACKs and NACKs echo congestion marks. A queue-pair receiver sends no CNP.
    echoes: usize,
    cnps: usize,
    /// PFC pause and resume transitions (the frames are switch-sourced control, not observed).
    pfc_controls: usize,
    /// PFC pauses applied at a host's egress (host-link PFC).
    host_pauses: usize,
    /// Sender ticks that found their queue pair's data class paused, and RESUME restarts.
    class_paused_ticks: usize,
    resumes: usize,
    timeouts: usize,
    dropped: u128,
}

fn contract(result: &RunResult) -> Contract {
    let mut contract = Contract {
        dropped: result.summary.dropped_packets,
        ..Contract::default()
    };
    for generator in result
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
    {
        if let FlowGeneratorKind::Roce(roce) = generator.kind {
            contract.queue_pairs += 1;
            if generator.next_emission.status == GeneratorStatus::Finished {
                assert_eq!(roce.snd_una, roce.pacer.total_bytes);
                contract.finished_pairs += 1;
            }
        }
    }
    for receiver in result
        .host_states
        .iter()
        .filter_map(|state| state.roce_receivers.as_deref())
        .flatten()
    {
        if receiver.expected_psn == receiver.total_bytes {
            contract.complete_receivers += 1;
        }
    }
    for packet in &result.observed_packets {
        match packet.kind {
            PacketKind::RoceData(header) if header.retransmission => contract.retransmissions += 1,
            PacketKind::RoceData(_) => contract.fresh_data += 1,
            PacketKind::RoceAck(header) => {
                contract.acks += 1;
                contract.echoes += usize::from(header.ce_echo);
            }
            PacketKind::RoceNack(header) => {
                contract.nacks += 1;
                contract.echoes += usize::from(header.ce_echo);
            }
            PacketKind::DcqcnCnp(_) => contract.cnps += 1,
            _ => {}
        }
    }
    for record in &result
        .diagnostics
        .as_ref()
        .expect("full observation carries diagnostics")
        .mechanism_transitions
    {
        match record {
            MechanismTransitionRecord::PfcControl(control) => {
                contract.pfc_controls += 1;
                if result
                    .host_states
                    .iter()
                    .any(|state| state.egress_link == control.controlled_link)
                    && control.action == PfcControlAction::Pause
                {
                    contract.host_pauses += 1;
                }
            }
            MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(sender))
                if sender.kind == RoceSenderKind::Resume =>
            {
                assert!(!sender.class_paused, "{sender:?}");
                contract.resumes += 1;
            }
            MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(sender))
                if sender.class_paused =>
            {
                assert_eq!(sender.kind, RoceSenderKind::Tick, "{sender:?}");
                contract.class_paused_ticks += 1;
            }
            MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(sender))
                if sender.kind == RoceSenderKind::Timeout =>
            {
                contract.timeouts += 1;
            }
            _ => {}
        }
    }
    contract
}

#[test]
fn lossless_pfc_completes_without_loss_or_recovery() {
    let result = run_identical("roce/roce_lossless_pfc.toml");
    let contract = contract(&result);
    assert_eq!(contract.queue_pairs, 2, "{contract:?}");
    assert_eq!(contract.finished_pairs, 2, "{contract:?}");
    assert_eq!(contract.complete_receivers, 2, "{contract:?}");
    assert_eq!(contract.fresh_data, 400, "{contract:?}");
    assert_eq!(
        (
            contract.dropped,
            contract.nacks,
            contract.retransmissions,
            contract.timeouts
        ),
        (0, 0, 0, 0),
        "{contract:?}"
    );
    assert_eq!(
        contract.acks, 400,
        "one ACK per in-order packet: {contract:?}"
    );
    assert!(contract.pfc_controls > 0, "{contract:?}");
}

/// Host-link PFC must keep the incast lossless with retransmission timeouts disabled.
/// The switches pause the sender NICs, and the affected queue pairs park and resume.
#[test]
fn host_pfc_incast_pauses_sender_nics_and_loses_nothing() {
    let image = lower("host_pfc/host_pfc_incast_lossless.toml");
    let paused_hosts = image
        .host_states
        .iter()
        .filter(|state| state.pfc.is_some())
        .count();
    assert_eq!(
        paused_hosts, 4,
        "every host link carries data or feedback, so every host owns egress pause state"
    );
    let result = run_identical("host_pfc/host_pfc_incast_lossless.toml");
    let contract = contract(&result);
    assert_eq!(contract.queue_pairs, 3, "{contract:?}");
    assert_eq!(contract.finished_pairs, 3, "{contract:?}");
    assert_eq!(contract.complete_receivers, 3, "{contract:?}");
    assert_eq!(contract.fresh_data, 3000, "{contract:?}");
    assert_eq!(
        (
            contract.dropped,
            contract.nacks,
            contract.retransmissions,
            contract.timeouts
        ),
        (0, 0, 0, 0),
        "{contract:?}"
    );
    assert!(contract.host_pauses > 0, "{contract:?}");
    assert!(contract.class_paused_ticks > 0, "{contract:?}");
    assert!(contract.resumes > 0, "{contract:?}");
    no_host_starts_a_paused_class(&image, &result);
}

/// No host may start transmitting a packet while its class is paused. Subtract one
/// serialization time from each packet's first departure to recover the host's service
/// start. Apply all `PfcControl` records through that instant because PFC frames precede
/// `TxReady` at the same timestamp. Count starts that coincide with a RESUME lifting a pause.
fn no_host_starts_a_paused_class(image: &SimulationImage, result: &RunResult) -> usize {
    use std::collections::{BTreeMap, BTreeSet};
    let records = &result
        .diagnostics
        .as_ref()
        .expect("full observation carries diagnostics")
        .mechanism_transitions;
    let host_nodes = image
        .nodes
        .iter()
        .filter(|node| node.kind == days_executor::NodeKind::Host)
        .filter(|node| image.host_states[node.state_slot as usize].pfc.is_some())
        .map(|node| node.id)
        .collect::<BTreeSet<_>>();
    // (host, class) -> that class's pause transitions at the host, in key order.
    let mut controls = BTreeMap::<(days_executor::NodeId, u8), Vec<(u64, bool)>>::new();
    for record in records {
        if let MechanismTransitionRecord::PfcControl(control) = record {
            if host_nodes.contains(&control.node) {
                controls
                    .entry((control.node, control.priority))
                    .or_default()
                    .push((control.key.time_ns, !control.after_controllers.is_empty()));
            }
        }
    }
    let paused_at = |node, class: u8, time_ns: u64| {
        controls.get(&(node, class)).is_some_and(|transitions| {
            transitions
                .iter()
                .rev()
                .find(|(at, _)| *at <= time_ns)
                .is_some_and(|(_, paused)| *paused)
        })
    };
    let packets = result
        .observed_packets
        .iter()
        .map(|packet| (packet.id, *packet))
        .collect::<BTreeMap<_, _>>();
    let mut seen = BTreeSet::new();
    let mut released = 0;
    for departure in &result.departures {
        if !seen.insert(departure.payload) {
            continue;
        }
        let packet = packets[&departure.payload];
        let flow = &image.flows[packet.flow.0 as usize];
        let host = if packet.kind.is_feedback() {
            flow.target
        } else {
            flow.source
        };
        if !host_nodes.contains(&host) {
            continue;
        }
        let state = &image.host_states[image.nodes[host.0 as usize].state_slot as usize];
        let link = image.links[state.egress_link.0 as usize];
        let serialization_ns =
            link.delay_ns(packet.size_bytes).expect("link delay") - link.propagation_ns;
        let start_ns = departure.time_ns - serialization_ns;
        let class = flow.packet_priority(packet.kind);
        assert!(
            !paused_at(host, class, start_ns),
            "host {host:?} started {packet:?} (class {class}) at {start_ns} ns while that class \
             was paused there"
        );
        released += usize::from(
            start_ns > 0
                && paused_at(host, class, start_ns - 1)
                && controls[&(host, class)]
                    .iter()
                    .any(|(at, paused)| *at == start_ns && !paused),
        );
    }
    released
}

/// In `configs/host_pfc/host_pfc_multi_qp_tcp.toml`, host 1 runs several queue pairs and host 2
/// sends TCP traffic on the same paused class. All five pairs and the TCP flow must finish
/// without loss. A single RESUME must restart multiple pairs.
#[test]
fn several_queue_pairs_and_tcp_on_a_paused_class() {
    let image = lower("host_pfc/host_pfc_multi_qp_tcp.toml");
    let result = run_identical("host_pfc/host_pfc_multi_qp_tcp.toml");
    let contract = contract(&result);
    assert_eq!(
        (
            contract.queue_pairs,
            contract.finished_pairs,
            contract.complete_receivers
        ),
        (5, 5, 5),
        "{contract:?}"
    );
    assert_eq!(contract.dropped, 0, "{contract:?}");
    assert!(contract.host_pauses > 0, "{contract:?}");
    let tcp_done = result
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter_map(|generator| match generator.kind {
            FlowGeneratorKind::Tcp(tcp) => Some(tcp.highest_ack == tcp.total_bytes),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        tcp_done,
        [true],
        "the TCP flow on the paused class completes"
    );
    // Each restarted pair contributes one row at the RESUME's event key.
    let mut resumes_by_key = std::collections::BTreeMap::<_, usize>::new();
    for record in &result
        .diagnostics
        .as_ref()
        .expect("full observation")
        .mechanism_transitions
    {
        if let MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(sender)) = record {
            if sender.kind == RoceSenderKind::Resume {
                *resumes_by_key.entry(sender.key).or_default() += 1;
            }
        }
    }
    assert!(
        resumes_by_key.values().any(|rows| *rows >= 2),
        "no RESUME restarted two pairs: {resumes_by_key:?}"
    );
    // Egress eligibility is exercised: packets of the paused class wait in a host queue and start
    // at the RESUME that releases them, and no host starts a paused-class packet.
    assert!(
        no_host_starts_a_paused_class(&image, &result) > 0,
        "no packet was held by a host pause and released by its RESUME"
    );
}

/// `configs/host_pfc/host_pfc_incast_lossless.toml` with its `host_links` line replaced.
fn host_links_variant(test: &str, line: &str) -> SimulationImage {
    let text = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("configs/host_pfc/host_pfc_incast_lossless.toml"),
    )
    .expect("read the host-PFC fixture");
    assert_eq!(text.matches("\nhost_links = true\n").count(), 1);
    let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("roce_host_pfc_{test}_{}.toml", std::process::id()));
    std::fs::write(&path, text.replace("\nhost_links = true\n", line)).expect("write variant");
    let image = compile_config(&path).expect("the variant lowers");
    let _ = std::fs::remove_file(&path);
    image
}

/// The mechanism is what keeps the incast lossless: without host-link PFC the senders overrun
/// their first switch.
#[test]
fn without_host_links_the_host_pfc_incast_drops() {
    let image = host_links_variant("off", "\nhost_links = false\n");
    assert!(image.host_states.iter().all(|state| state.pfc.is_none()));
    let result = run_scalar_with_observations(&image, None, ObservationMode::Summary)
        .expect("the Scalar run succeeds");
    assert!(result.summary.dropped_packets > 0, "{:?}", result.summary);
}

/// `host_links` defaults to off, and off lowers exactly as a PFC image without the key does.
#[test]
fn host_links_default_off() {
    assert_eq!(
        host_links_variant("default", "\n"),
        host_links_variant("explicit", "\nhost_links = false\n")
    );
}

#[test]
fn lossy_go_back_n_recovers_every_loss_by_nack() {
    let result = run_identical("roce/roce_gbn_lossy.toml");
    let contract = contract(&result);
    assert_eq!(contract.finished_pairs, 2, "{contract:?}");
    assert_eq!(contract.complete_receivers, 2, "{contract:?}");
    assert!(contract.dropped > 0, "{contract:?}");
    assert!(contract.nacks > 0, "{contract:?}");
    assert!(contract.retransmissions > 0, "{contract:?}");
}

#[test]
fn timeout_arm_completes_through_retransmission_timeouts() {
    let result = run_identical("roce/roce_timeout.toml");
    let contract = contract(&result);
    assert_eq!(
        (contract.queue_pairs, contract.finished_pairs),
        (1, 1),
        "{contract:?}"
    );
    assert!(contract.timeouts > 0, "{contract:?}");
    assert!(contract.nacks > 0, "{contract:?}");
    assert!(contract.retransmissions > 0, "{contract:?}");
}

#[test]
fn nack_only_profile_has_no_timeout_and_can_stall() {
    let result = run_identical("roce/roce_nack_only.toml");
    let contract = contract(&result);
    assert!(contract.nacks > 0, "{contract:?}");
    assert_eq!(contract.timeouts, 0, "{contract:?}");
    assert!(
        result
            .pending_events
            .iter()
            .all(|event| event.kind != days_executor::EventKind::RetransmissionTimeout),
        "the timeout is off"
    );
    // roce_timeout.toml is this scenario with the timeout on, and completes.
    assert_eq!(
        (
            contract.queue_pairs,
            contract.finished_pairs,
            contract.complete_receivers
        ),
        (1, 0, 0),
        "with the timeout off an unrepaired loss stalls the queue pair: {contract:?}"
    );
    let stalled = result
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .find_map(|generator| match generator.kind {
            FlowGeneratorKind::Roce(roce) => Some((generator.next_emission.status, roce)),
            _ => None,
        })
        .expect("the fixture has a queue pair");
    assert_eq!(stalled.0, GeneratorStatus::Blocked);
    assert!(!stalled.1.pacer_armed, "the stalled pair's pacer is parked");
    assert!(stalled.1.snd_una < stalled.1.pacer.total_bytes);
}

/// Under PFC, queue pairs still echo ECN marks on ACKs and NACKs. No separate CNP is sent.
#[test]
fn echoes_under_pfc_complete_every_queue_pair() {
    let result = run_identical("roce/roce_cnp_under_pfc.toml");
    let contract = contract(&result);
    assert_eq!(contract.finished_pairs, 4, "{contract:?}");
    assert!(contract.echoes > 0 && contract.cnps == 0, "{contract:?}");
    assert!(contract.pfc_controls > 0, "{contract:?}");
    assert_eq!(contract.dropped, 0, "{contract:?}");
}

#[test]
fn a_separate_feedback_class_changes_the_run() {
    let shared = run_identical("roce/roce_cnp_under_pfc.toml");
    let separate = run_identical("roce/roce_feedback_priority.toml");
    let contract = contract(&separate);
    assert_eq!(contract.finished_pairs, 4, "{contract:?}");
    assert!(contract.echoes > 0 && contract.cnps == 0, "{contract:?}");
    assert_ne!(
        shared.departures, separate.departures,
        "feedback on an unpaused class must change the schedule"
    );
}

#[test]
fn tcp_and_queue_pairs_share_a_bottleneck() {
    let result = run_identical("roce/roce_mixed_tcp.toml");
    let contract = contract(&result);
    assert_eq!(contract.finished_pairs, 2, "{contract:?}");
    let tcp_done = result
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter_map(|generator| match generator.kind {
            FlowGeneratorKind::Tcp(tcp) => Some(tcp.highest_ack == tcp.total_bytes),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(tcp_done, [true]);
}

/// Class 0 feedback waits behind paused class 3 data in the DRR and WRR switch queues.
/// Both fixtures must match Scalar on CPU at one to four workers. `tests/roce_device.rs`
/// checks the same fixtures on Metal and CUDA.
#[test]
fn bidirectional_drr_and_wrr_host_pfc_fixtures_match_cpu_at_one_to_four_workers() {
    for name in [
        "host_pfc/host_pfc_bidir_drr.toml",
        "host_pfc/host_pfc_bidir_wrr.toml",
    ] {
        run_identical(name);
    }
}

/// Byte length and FNV-1a64 of the pretty-printed result, as reported by the CLI.
fn fingerprint(value: &impl std::fmt::Debug) -> (u64, u64) {
    let text = format!("{value:#?}");
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    (text.len() as u64, hash)
}

/// The Scalar summary-mode result of a fixture: the complete state every backend must return.
fn scalar_anchor(name: &str) -> (u64, u64) {
    let image = lower(name);
    let result =
        days_executor::run_scalar_with_observations(&image, None, ObservationMode::Summary)
            .unwrap_or_else(|error| panic!("{name}: Scalar run failed: {error}"));
    fingerprint(&result)
}

/// Frozen Scalar summary fingerprints. In `roce_cnp_under_pfc` and `roce_feedback_priority`,
/// hosts both send and acknowledge data. RoCE ACKs take priority at the host and their
/// queued bytes count toward the switch's 50,000-byte ECN threshold.
const ANCHORS: [(&str, u64, u64); 7] = [
    ("roce/roce_lossless_pfc.toml", 46_261, 0xaa03_bbd8_1cd7_b0c5),
    ("roce/roce_gbn_lossy.toml", 46_488, 0x9159_37dc_3c0c_15fb),
    ("roce/roce_timeout.toml", 35_202, 0xf44b_63d3_0ee8_dda7),
    ("roce/roce_nack_only.toml", 35_181, 0xdd48_bebf_f7f0_7cb1),
    (
        "roce/roce_cnp_under_pfc.toml",
        57_734,
        0x53db_c9e5_6ced_42d3,
    ),
    (
        "roce/roce_feedback_priority.toml",
        57_735,
        0xcfc7_1a67_970b_d572,
    ),
    // The RoCE pairs acknowledge every four packets while sharing a bottleneck with TCP.
    ("roce/roce_mixed_tcp.toml", 52_642, 0x4e3c_6abf_c4c7_e05d),
];

/// Frozen Scalar summary fingerprints for host-link PFC with and without competing TCP.
const HOST_PFC_ANCHORS: [(&str, u64, u64); 2] = [
    (
        "host_pfc/host_pfc_incast_lossless.toml",
        67_898,
        0x2974_fef5_6bb8_bae3,
    ),
    (
        "host_pfc/host_pfc_multi_qp_tcp.toml",
        78_210,
        0x1a69_bd0c_f289_d7e5,
    ),
];

#[test]
fn roce_fixtures_match_their_frozen_anchors() {
    for (name, bytes, fnv1a64) in ANCHORS.into_iter().chain(HOST_PFC_ANCHORS) {
        let actual = scalar_anchor(name);
        assert_eq!(
            actual,
            (bytes, fnv1a64),
            "{name}: frozen anchor moved (got bytes={} fnv1a64={:016x})",
            actual.0,
            actual.1
        );
    }
}

/// In the HPCC 64-to-1 incast, router 0 pauses the sender NICs. All pairs must finish
/// without loss or retransmission timeouts.
#[test]
#[ignore = "release-only: 64 queue pairs on a 390-host Dragonfly embedding"]
fn hpcc_incast_with_host_pfc_loses_nothing() {
    let image = lower("roce/hpcc_incast64_dragonfly.toml");
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("the Scalar run succeeds");
    let contract = contract(&result);
    assert_eq!(contract.queue_pairs, 64, "{contract:?}");
    assert_eq!(contract.finished_pairs, 64, "{contract:?}");
    assert_eq!(contract.complete_receivers, 64, "{contract:?}");
    assert_eq!(
        (contract.dropped, contract.timeouts),
        (0, 0),
        "{contract:?}"
    );
    assert!(contract.host_pauses > 0, "{contract:?}");
    assert!(contract.resumes > 0, "{contract:?}");
}

/// Run both HPCC checks for 64 queue pairs at 100 Gbps with
/// `cargo test --release -p days --test roce_fixtures -- --ignored`.
#[test]
#[ignore = "release-only: 64 queue pairs on a 390-host Dragonfly embedding"]
fn hpcc_fixture_matches_its_frozen_anchor() {
    assert_eq!(
        scalar_anchor("roce/hpcc_incast64_dragonfly.toml"),
        // The PFC ingress bound accounts for this fixture's 60-byte ACKs.
        (1_279_643, 0x98b2_7c76_1370_cd5e)
    );
}
