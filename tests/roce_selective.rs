//! End-to-end semantic, refusal, cut, S1-stage, targeted-NACK, retry/exhaustion,
//! mixed GBN+selective, and zero-cost budget tests for RoCE selective recovery
//! (R25, Ultra Ethernet 1.0.2 RUD).

#[path = "roce_selective/timeouts.rs"]
mod timeouts;

use std::fs;
use std::path::Path;

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::roce_selective::{
    apply_selective_ack, apply_selective_nack, apply_selective_timeout, next_ordinal,
    receive_selective, ring_set, ring_test,
};
use days_executor::{
    Backend, CpuConfig, Event, EventKey, EventKind, FlowGeneratorKind, GeneratorStatus, HostState,
    MechanismTransitionRecord, ObservationMode, PacketDescriptor, PacketKind, PayloadId,
    RoceAckHeader, RoceDataHeader, RoceGenerator, RoceNackReason, RoceReceiverState,
    RoceSelectiveAckHeader, RoceSelectiveNackHeader, RoceSelectiveReceiverAction,
    RoceSelectiveSenderKind, RoceSelectiveTransitionRecord, SimulationImage,
    roce_selective_receiver_transitions_csv, roce_selective_sender_transitions_csv,
    run_cpu_with_observations, run_scalar_with_observations, validate,
};

#[cfg(all(feature = "metal", target_vendor = "apple"))]
fn assert_metal_matches_summary(image: &SimulationImage, label: &str) {
    let scalar = run_scalar_with_observations(image, None, ObservationMode::Summary)
        .unwrap_or_else(|e| panic!("{label}: scalar failed: {e}"));
    let metal = days_executor::run_metal_with_observations(
        image,
        None,
        days_executor::MetalConfig::default(),
        ObservationMode::Summary,
    )
    .unwrap_or_else(|e| panic!("{label}: metal failed: {e}"));
    assert_eq!(scalar, metal.result, "{label}: Metal differs from Scalar");
}

fn write_temp_toml(name: &str, body: &str) -> std::path::PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("roce_selective_{name}_{}.toml", std::process::id()));
    fs::write(&path, body).expect("write temporary scenario TOML");
    path
}

fn two_host_selective_toml(
    size: u64,
    mtu: u64,
    roce_extra: &str,
    queue_capacity: u64,
    duration_s: &str,
) -> String {
    format!(
        r#"seed = 7
edges = [[0, 1]]
hosts = [0, 1]
duration = {duration_s}

[switch]
port_rate = 1000000000
capacity = {queue_capacity}
discipline = "FIFO"
drop = "TailDrop"

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[0, 1]]

[flow.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {mtu}, high = {mtu} }}

[flow.traffic.roce]
congestion_control = "none"
{roce_extra}
"#
    )
}

#[test]
fn selective_recovery_preserves_all_hot_struct_size_budgets() {
    #[cfg(target_pointer_width = "64")]
    {
        assert_eq!(std::mem::size_of::<HostState>(), 208);
        assert_eq!(std::mem::size_of::<RoceGenerator>(), 224);
        assert_eq!(std::mem::size_of::<RoceReceiverState>(), 88);
        assert_eq!(std::mem::size_of::<RoceAckHeader>(), 24);
        assert_eq!(std::mem::size_of::<RoceSelectiveAckHeader>(), 24);
        assert_eq!(std::mem::size_of::<PacketKind>(), 32);
        assert_eq!(std::mem::size_of::<MechanismTransitionRecord>(), 368);
    }
}

#[test]
fn selective_config_refuses_invalid_timeout_frame_size_window_and_retry_bounds() {
    let bad_cases = [
        (
            "disabled_rto",
            "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 3\nretransmit_timeout_ns = 0",
            "retransmit_timeout_ns",
        ),
        (
            "tiny_ack_frame",
            "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 3\nretransmit_timeout_ns = 10000\nack_size_bytes = 24",
            "ack_size_bytes",
        ),
        (
            "zero_reorder",
            "recovery = \"selective\"\nreorder_packets = 0\nretry_limit = 3\nretransmit_timeout_ns = 10000",
            "reorder_packets",
        ),
        (
            "huge_reorder",
            "recovery = \"selective\"\nreorder_packets = 32641\nretry_limit = 3\nretransmit_timeout_ns = 10000",
            "reorder_packets",
        ),
        (
            "missing_reorder",
            "recovery = \"selective\"\nretry_limit = 3\nretransmit_timeout_ns = 10000",
            "reorder_packets",
        ),
        (
            "zero_retry",
            "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 0\nretransmit_timeout_ns = 10000",
            "retry_limit",
        ),
        (
            "huge_retry",
            "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 4294967296\nretransmit_timeout_ns = 10000",
            "retry_limit",
        ),
        (
            "missing_retry",
            "recovery = \"selective\"\nreorder_packets = 8\nretransmit_timeout_ns = 10000",
            "retry_limit",
        ),
        (
            "coalesced_ack",
            "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 3\nretransmit_timeout_ns = 10000\nack_every_packets = 2",
            "ack_every_packets",
        ),
        (
            "no_dup_ack",
            "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 3\nretransmit_timeout_ns = 10000\nduplicate_ack = false",
            "duplicate_ack",
        ),
        (
            "gbn_with_reorder",
            "recovery = \"go_back_n\"\nreorder_packets = 8\nretransmit_timeout_ns = 10000",
            "reorder_packets",
        ),
        (
            "gbn_with_retry",
            "recovery = \"go_back_n\"\nretry_limit = 3\nretransmit_timeout_ns = 10000",
            "retry_limit",
        ),
    ];

    for (name, extra, expected_substr) in bad_cases {
        let toml = two_host_selective_toml(4_000, 1_000, extra, 100, "0.001");
        let path = write_temp_toml(name, &toml);
        let result = compile_config_with_route_workers(&path, RouteWorkers::serial());
        let _ = fs::remove_file(&path);
        let err = result
            .expect_err(&format!("case `{name}` must be refused at lowering"))
            .to_string();
        assert!(
            err.contains(expected_substr),
            "case `{name}` refused with unexpected message `{err}` (expected `{expected_substr}`)"
        );
    }
}

#[test]
fn selective_reorder_0_2_2_1_credits_frontier_exactly_once_including_short_tail() {
    // 4 packets: 0 (0..1000), 1 (1000..2000), 2 (2000..3000), 3 (3000..3500 short tail).
    let toml = two_host_selective_toml(
        3_500,
        1_000,
        "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 3\nretransmit_timeout_ns = 500000",
        100,
        "0.01",
    );
    let path = write_temp_toml("reorder_0221", &toml);
    let image =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers cleanly");
    let _ = fs::remove_file(&path);

    // 1) Direct receiver sequence 0, 2, 2, 1, 3: verify exact contiguous frontier advance.
    let mut rx = image.host_states[1]
        .selective_receiver(image.flows[0].id)
        .expect("selective receiver exists")
        .clone();
    let o0 = receive_selective(&mut rx, 0, 1_000, false).unwrap();
    assert_eq!(o0.action, RoceSelectiveReceiverAction::Ack);
    assert_eq!(o0.frontier_advance, 1_000);
    assert_eq!(rx.expected_psn, 1_000);

    let o2a = receive_selective(&mut rx, 2_000, 1_000, true).unwrap();
    assert_eq!(o2a.action, RoceSelectiveReceiverAction::OutOfOrderAck);
    assert_eq!(o2a.frontier_advance, 0);
    assert_eq!(rx.expected_psn, 1_000);
    let h2a = o2a.reply.unwrap();
    assert_eq!(h2a.acknowledgment, 1_000);
    assert_eq!(h2a.trigger_offset, 1); // trigger_ord 2 - cack_ord 1 = 1
    assert_eq!(h2a.sack_offset, 0);
    assert_eq!(h2a.sack_bitmap, 1 << 1); // bit 1 = ordinal 2
    assert!(h2a.ce_echo);

    // Duplicate of 2 earns 0 frontier bytes.
    let o2b = receive_selective(&mut rx, 2_000, 1_000, false).unwrap();
    assert_eq!(o2b.action, RoceSelectiveReceiverAction::DuplicateAck);
    assert_eq!(o2b.frontier_advance, 0);
    assert_eq!(rx.expected_psn, 1_000);

    // Arrival of 1 releases BOTH 1 and 2 (2000 B total).
    let o1 = receive_selective(&mut rx, 1_000, 1_000, false).unwrap();
    assert_eq!(o1.action, RoceSelectiveReceiverAction::Ack);
    assert_eq!(o1.frontier_advance, 2_000);
    assert_eq!(rx.expected_psn, 3_000);
    assert_eq!(rx.expected_ord, 3);
    assert_eq!(rx.received[0], 0); // rotated/cleared consumed bits!

    // Arrival of short tail 3 (500 B) advances by exact 500 B.
    let o3 = receive_selective(&mut rx, 3_000, 500, false).unwrap();
    assert_eq!(o3.action, RoceSelectiveReceiverAction::Ack);
    assert_eq!(o3.frontier_advance, 500);
    assert_eq!(rx.expected_psn, 3_500);
    assert_eq!(rx.expected_ord, 4);

    // 2) Full end-to-end execution on Scalar, CPU-1, and CPU-4 matches byte-for-byte.
    let direct = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("direct selective run succeeds");
    assert_eq!(
        direct.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Finished
    );
    let diagnostics = direct.diagnostics.as_ref().unwrap();
    let sender_csv = roce_selective_sender_transitions_csv(&diagnostics.mechanism_transitions)
        .expect("sender CSV");
    let receiver_csv = roce_selective_receiver_transitions_csv(&diagnostics.mechanism_transitions)
        .expect("receiver CSV");
    assert!(sender_csv.lines().count() > 5);
    assert_eq!(receiver_csv.lines().count(), 5); // header + 4 data packets

    for workers in [1, 4] {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .expect("cpu matches");
        assert_eq!(direct, cpu.result);
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&image, "reorder_0221_short_tail");
}

#[test]
fn selective_sender_or_only_targeted_nack_retry_order_cancellation_and_exhaustion() {
    let toml = two_host_selective_toml(
        5_000,
        1_000,
        "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 2\nretransmit_timeout_ns = 100000",
        100,
        "0.01",
    );
    let path = write_temp_toml("sender_rules", &toml);
    let image =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers cleanly");
    let _ = fs::remove_file(&path);

    let FlowGeneratorKind::Roce(mut sender) = image.host_states[0].generators[0].kind else {
        panic!("expected RoCE generator");
    };
    let mut sel = image.host_states[0]
        .selective_sender(image.flows[0].id)
        .unwrap()
        .clone();

    // Simulate 5 fresh packets sent (ordinals 0..5).
    sel.high_ord = 5;
    sender.next_psn = 5_000;
    sel.timer_generation = 1;
    sel.active_timer_generation = 1;
    sender.rto_deadline_ns = 100_000;
    sel.first_send_time_ns = Some(0);

    // SACK arrives carrying positive evidence for ordinal 2 only.
    let ack2 = RoceSelectiveAckHeader {
        acknowledgment: 0,
        sack_bitmap: 1 << 2,
        trigger_offset: 2,
        sack_offset: 0,
        ce_echo: false,
    };
    let u1 = apply_selective_ack(&mut sender, &mut sel, ack2, 10_000)
        .unwrap()
        .unwrap();
    assert!(!u1.una_advanced);
    assert!(ring_test(&sel.acked, 2));
    assert_eq!(sel.pending_repair_count, 0); // Never infer loss from clear bits 0, 1!
    assert_eq!(sel.active_timer_generation, 1); // Timer untouched without cumulative advance!

    // Another SACK arrives with bit 2 CLEAR and bit 4 SET: OR-only keeps bit 2 set!
    let ack4 = RoceSelectiveAckHeader {
        acknowledgment: 0,
        sack_bitmap: 1 << 4,
        trigger_offset: 4,
        sack_offset: 0,
        ce_echo: false,
    };
    let _ = apply_selective_ack(&mut sender, &mut sel, ack4, 12_000)
        .unwrap()
        .unwrap();
    assert!(ring_test(&sel.acked, 2));
    assert!(ring_test(&sel.acked, 4));
    assert_eq!(sel.pending_repair_count, 0);

    // Targeted NACK for already-acked ordinal 2: ignored!
    let n2 = apply_selective_nack(&mut sender, &mut sel, 2_000, 15_000)
        .unwrap()
        .unwrap();
    assert!(!n2.scheduled_repair);
    assert_eq!(sel.pending_repair_count, 0);

    // Targeted NACK for unacked ordinal 3: schedules ONLY ordinal 3 (not 0 or 1)!
    let n3 = apply_selective_nack(&mut sender, &mut sel, 3_000, 16_000)
        .unwrap()
        .unwrap();
    assert!(n3.scheduled_repair);
    assert_eq!(sel.pending_repair_count, 1);
    assert_eq!(next_ordinal(&sender, &sel), Some(3));
    assert_eq!(sel.retry_count, 0); // A targeted NACK spends no retry.

    // Intervening SACK for ordinal 3 cancels the queued repair!
    let ack3 = RoceSelectiveAckHeader {
        acknowledgment: 0,
        sack_bitmap: 1 << 3,
        trigger_offset: 3,
        sack_offset: 0,
        ce_echo: false,
    };
    let _ = apply_selective_ack(&mut sender, &mut sel, ack3, 18_000)
        .unwrap()
        .unwrap();
    assert!(ring_test(&sel.acked, 3));
    assert_eq!(sel.pending_repair_count, 0);

    // Timeout 1 (retry_count 0 -> 1): queues unacked {0, 1} in increasing order (skips 2, 3, 4!).
    let t1 = apply_selective_timeout(&mut sender, &mut sel, 116_000).unwrap();
    assert!(!t1.exhausted_now);
    assert_eq!(sel.retry_count, 1);
    assert_eq!(sel.pending_repair_count, 2);
    assert_eq!(next_ordinal(&sender, &sel), Some(0));
    assert!(ring_test(&sel.pending_repairs, 0));
    assert!(ring_test(&sel.pending_repairs, 1));
    assert!(!ring_test(&sel.pending_repairs, 2));
    assert!(!ring_test(&sel.pending_repairs, 3));
    assert!(!ring_test(&sel.pending_repairs, 4));

    // Timeout 2 (retry_count 1 -> 2 == retry_limit): still queues repairs.
    assert_eq!(t1.armed_deadline_ns, Some(316_000));
    let t2 = apply_selective_timeout(&mut sender, &mut sel, 316_000).unwrap();
    assert!(!t2.exhausted_now);
    assert_eq!(sel.retry_count, 2);

    // Timeout 3 (retry_count 2 >= retry_limit 2): clean terminal exhaustion!
    assert_eq!(t2.armed_deadline_ns, Some(716_000));
    let t3 = apply_selective_timeout(&mut sender, &mut sel, 716_000).unwrap();
    assert!(t3.exhausted_now);
    assert!(sel.exhausted);
    assert_eq!(sel.pending_repair_count, 0);
    assert_eq!(sel.active_timer_generation, 0);
    assert_eq!(sender.rto_deadline_ns, 0);
}

#[test]
fn selective_dropped_last_ack_recovers_via_duplicate_ack_and_rto() {
    let toml = two_host_selective_toml(
        3_500,
        1_000,
        "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 3\nretransmit_timeout_ns = 100000",
        100,
        "0.01",
    );
    let path = write_temp_toml("dropped_last_ack", &toml);
    let mut image =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers cleanly");
    let _ = fs::remove_file(&path);
    // Add 500 ns link propagation delay so the final ACK is purely in flight on the wire
    // (after TxComplete) strictly before its RemoteArrival instant.
    for link in &mut image.links {
        link.propagation_ns = 500;
    }
    for channel in &mut image.channels {
        channel.min_delay_ns += 500;
    }

    // Run full to find the exact arrival time of the final selective ACK at host 0.
    let full = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let final_ack_time = full
        .diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions
        .iter()
        .filter_map(|r| match r {
            MechanismTransitionRecord::RoceSelective(inner) => match inner.as_ref() {
                RoceSelectiveTransitionRecord::Sender(s)
                    if s.kind == RoceSelectiveSenderKind::Ack && s.after.snd_una == 3_500 =>
                {
                    Some(s.key.time_ns)
                }
                _ => None,
            },
            _ => None,
        })
        .next()
        .expect("final completing selective ACK");

    // Cut strictly before the final ACK arrives at host 0, then drop that in-flight ACK!
    let prefix =
        run_scalar_with_observations(&image, Some(final_ack_time), ObservationMode::Summary)
            .unwrap();
    let mut cut = image.clone();
    cut.host_states = prefix.host_states;
    cut.switch_states = prefix.switch_states;
    let ack_payload = prefix
        .pending_events
        .iter()
        .find(|e| {
            e.kind == EventKind::RemoteArrival
                && e.target.0 == 0
                && prefix.resident_packets.iter().any(|p| {
                    p.id == e.payload
                        && matches!(p.kind, PacketKind::RoceSelectiveAck(h) if h.acknowledgment == 3_500)
                })
        })
        .expect("final ACK pending in flight")
        .payload;
    cut.initial_events = prefix
        .pending_events
        .into_iter()
        .filter(|e| e.payload != ack_payload)
        .collect();
    cut.initial_packets = prefix
        .resident_packets
        .into_iter()
        .filter(|p| p.id != ack_payload)
        .collect();
    validate(&cut, Backend::Scalar).expect("cut with dropped last ACK validates");

    // Resume: RTO must fire, retransmit packet 3, receiver answers with DuplicateAck,
    // and sender finishes cleanly!
    let resumed =
        run_scalar_with_observations(&cut, None, ObservationMode::Full).expect("recovers via RTO");
    assert_eq!(
        resumed.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Finished
    );
    let diag = resumed.diagnostics.as_ref().unwrap();
    assert!(diag.mechanism_transitions.iter().any(|r| matches!(
        r,
        MechanismTransitionRecord::RoceSelective(inner)
            if matches!(inner.as_ref(), RoceSelectiveTransitionRecord::Sender(s) if s.kind == RoceSelectiveSenderKind::Timeout)
    )));
    assert!(diag.mechanism_transitions.iter().any(|r| matches!(
        r,
        MechanismTransitionRecord::RoceSelective(inner)
            if matches!(inner.as_ref(), RoceSelectiveTransitionRecord::Receiver(rx) if rx.action == RoceSelectiveReceiverAction::DuplicateAck)
    )));
    let cpu = run_cpu_with_observations(
        &cut,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .unwrap();
    assert_eq!(resumed, cpu.result);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&cut, "dropped_last_ack_rto");
}

#[test]
fn selective_wrap_across_cut_and_lossy_incast_match_scalar_and_cpu() {
    // 140 packets with reorder_packets = 8 wraps the circular bitmap >17 times.
    let toml = two_host_selective_toml(
        140_500,
        1_000,
        "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 4\nretransmit_timeout_ns = 50000",
        100,
        "0.05",
    );
    let path = write_temp_toml("wrap_cut", &toml);
    let image =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers cleanly");
    let _ = fs::remove_file(&path);

    let direct = run_scalar_with_observations(&image, None, ObservationMode::Summary)
        .expect("direct run succeeds");
    assert_eq!(
        direct.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Finished
    );
    let prefix = run_scalar_with_observations(&image, Some(250_000), ObservationMode::Summary)
        .expect("prefix cut succeeds");
    assert!(!prefix.pending_events.is_empty());

    let mut cut: SimulationImage = image.clone();
    cut.host_states = prefix.host_states;
    cut.switch_states = prefix.switch_states;
    cut.initial_packets = prefix.resident_packets;
    cut.initial_events = prefix.pending_events;
    validate(&cut, Backend::Scalar).expect("wrapped cut validates");

    let resumed = run_scalar_with_observations(&cut, None, ObservationMode::Summary)
        .expect("resumed cut succeeds");
    assert_eq!(resumed.host_states, direct.host_states);
    assert_eq!(resumed.switch_states, direct.switch_states);
    assert_eq!(resumed.pending_events, direct.pending_events);
    assert_eq!(resumed.resident_packets, direct.resident_packets);

    let cpu4 = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        },
        ObservationMode::Summary,
    )
    .expect("cpu-4 matches");
    assert_eq!(direct, cpu4.result);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        assert_metal_matches_summary(&image, "wrap_direct");
        assert_metal_matches_summary(&cut, "wrap_cut");
    }
}

const MIXED_LOSSY_DCQCN: &str = r#"seed = 42
edges = [[0, 1], [1, 2]]
hosts = [0, 1, 2]
duration = 0.05

[switch]
port_rate = 1000000000
capacity = 6
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 6000
ecn = { kmin_bytes = 2000, kmax_bytes = 5000, pmax = 1 }

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[1, 0]]

[flow.traffic]
initial_delay = 0.0
size = 60500
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
max_rate_gbps = 1.0
rate_gbps = 1.0
min_rate_gbps = 0.25

[flow.traffic.roce]
recovery = "selective"
reorder_packets = 16
retry_limit = 16
retransmit_timeout_ns = 150000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[2, 0]]

[flow.traffic]
initial_delay = 0.0
size = 60000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
max_rate_gbps = 1.0
rate_gbps = 1.0
min_rate_gbps = 0.25

[flow.traffic.roce]
recovery = "go_back_n"
retransmit_timeout_ns = 150000
"#;

/// A sender never looks for a repair behind its cursor, so none may be queued there.
#[test]
fn selective_validation_refuses_a_repair_behind_the_cursor() {
    let image = compile_config_with_route_workers(
        Path::new("tests/selective_acked_repair.toml"),
        RouteWorkers::serial(),
    )
    .expect("lowers cleanly");
    let prefix = run_scalar_with_observations(&image, Some(40_000), ObservationMode::Summary)
        .expect("the fixture runs");
    let mut cut = image.clone();
    cut.host_states = prefix.host_states;
    cut.switch_states = prefix.switch_states;
    cut.initial_packets = prefix.resident_packets;
    cut.initial_events = prefix.pending_events;
    validate(&cut, Backend::Scalar).expect("the checkpoint validates");
    let sender = &mut cut.host_states[2]
        .roce_selective
        .as_deref_mut()
        .expect("the fixture has a selective sender")
        .senders[0];
    assert!(sender.pending_repair_count == 1 && sender.repair_cursor < sender.high_ord);
    sender.repair_cursor = sender.high_ord;
    let error = validate(&cut, Backend::Scalar).expect_err("the edited cursor is refused");
    assert!(
        error
            .to_string()
            .contains("pending_repairs bitmap has bits set outside [repair_cursor, high_ord)"),
        "{error}"
    );
}

#[test]
fn selective_lossy_incast_and_mixed_gbn_with_dcqcn_complete_identically() {
    // 3 hosts -> host 0 incast across an 8-packet TailDrop+ECN switch:
    // flow 0 = selective + DCQCN, flow 1 = Go-Back-N + DCQCN (mixed on same sink host!).
    let path = write_temp_toml("mixed_lossy_dcqcn", MIXED_LOSSY_DCQCN);
    let image =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers cleanly");
    let _ = fs::remove_file(&path);

    let scalar =
        run_scalar_with_observations(&image, None, ObservationMode::Full).expect("scalar succeeds");
    // Both flows complete under TailDrop loss + ECN marking!
    assert_eq!(
        scalar.host_states[1].generators[0].next_emission.status,
        GeneratorStatus::Finished
    );
    assert_eq!(
        scalar.host_states[2].generators[0].next_emission.status,
        GeneratorStatus::Finished
    );
    // Verify drops actually occurred so selective recovery did real work!
    assert!(
        scalar.switch_states.iter().any(|s| s.dropped_packets > 0),
        "expected switch drops in lossy incast"
    );
    for workers in [1, 4] {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .expect("cpu succeeds");
        assert_eq!(scalar, cpu.result);
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&image, "mixed_lossy_dcqcn");
}

#[test]
fn selective_collective_stage_completes_on_selective_roce() {
    let toml = r#"seed = 9
edges = [[0, 1], [1, 2]]
hosts = [0, 1, 2]
duration = 0.05

[switch]
port_rate = 1000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[[collective]]
collective_type = "RingAllReduce"
flow_type = "RoCE"
flow_count = 3
sources = [0, 1, 2]
sinks = [1, 2, 0]

[collective.traffic]
initial_delay = 0.0
size = 9000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[collective.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 8
retry_limit = 4
retransmit_timeout_ns = 100000
"#;
    let path = write_temp_toml("collective_stage", toml);
    let image =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers cleanly");
    let _ = fs::remove_file(&path);

    let scalar =
        run_scalar_with_observations(&image, None, ObservationMode::Full).expect("scalar succeeds");
    for host in &scalar.host_states {
        for gen in &host.generators {
            assert_eq!(gen.next_emission.status, GeneratorStatus::Finished);
        }
    }
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 3,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("cpu succeeds");
    assert_eq!(scalar, cpu.result);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&image, "collective_stage");
}

#[test]
fn selective_validation_refuses_corrupted_checkpoints_and_cross_kind_feedback() {
    let toml = two_host_selective_toml(
        4_000,
        1_000,
        "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 3\nretransmit_timeout_ns = 100000",
        100,
        "0.01",
    );
    let path = write_temp_toml("val_corrupt", &toml);
    let image =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers cleanly");
    let _ = fs::remove_file(&path);

    // 1) Stray bit in receiver bitmap when expected_ord == high_ord == 0.
    let mut bad_rx = image.clone();
    let _ = ring_set(
        &mut bad_rx.host_states[1]
            .roce_selective
            .as_deref_mut()
            .unwrap()
            .receivers[0]
            .received,
        0,
    );
    assert!(validate(&bad_rx, Backend::Scalar).is_err());

    // 2) Overlapping acked & pending_repairs (or non-zero acked at start).
    let mut bad_tx = image.clone();
    let _ = ring_set(
        &mut bad_tx.host_states[0]
            .roce_selective
            .as_deref_mut()
            .unwrap()
            .senders[0]
            .acked,
        0,
    );
    assert!(validate(&bad_tx, Backend::Scalar).is_err());

    // 3) GBN RoceAck packet targeting a selective queue pair.
    let mut bad_pkt = image.clone();
    let bad_id = PayloadId(999);
    bad_pkt.initial_packets.push(PacketDescriptor {
        id: bad_id,
        flow: bad_pkt.flows[0].id,
        size_bytes: 64,
        ecn_marked: false,
        kind: PacketKind::RoceAck(RoceAckHeader {
            acknowledgment: 0,
            echoed_sent_time_ns: 0,
            acknowledged_bytes: 1_000,
            ce_echo: false,
        }),
    });
    bad_pkt.initial_packets.sort_by_key(|p| p.id);
    assert!(validate(&bad_pkt, Backend::Scalar).is_err());

    // 4) Valid selective image is accepted by all 4 backends (Scalar, CPU, Metal, CUDA).
    validate(&image, Backend::Metal).expect("Metal accepts selective");
    validate(&image, Backend::Cuda).expect("CUDA accepts selective");

    let _: (Event, EventKey, RoceDataHeader);
}

#[test]
fn selective_targeted_nack_and_retry_exhaustion_match_backends() {
    let toml = two_host_selective_toml(
        4_000,
        1_000,
        "recovery = \"selective\"\nreorder_packets = 8\nretry_limit = 2\nretransmit_timeout_ns = 100000",
        100,
        "0.01",
    );
    let path = write_temp_toml("nack_and_exhaust", &toml);
    let mut image =
        compile_config_with_route_workers(&path, RouteWorkers::serial()).expect("lowers cleanly");
    let _ = fs::remove_file(&path);
    for link in &mut image.links {
        link.propagation_ns = 500;
    }
    for channel in &mut image.channels {
        channel.min_delay_ns += 500;
    }

    // 1) Cut after 2 packets are emitted, inject an in-flight targeted RoceSelectiveNack for
    //    ordinal 1 (PSN 1000) arriving at host 0, and verify Scalar == CPU == Metal.
    let prefix = run_scalar_with_observations(&image, Some(10_000), ObservationMode::Summary)
        .expect("prefix succeeds");
    assert!(
        prefix.host_states[0]
            .selective_sender(image.flows[0].id)
            .unwrap()
            .high_ord
            >= 2
    );
    let mut nack_cut = image.clone();
    nack_cut.host_states = prefix.host_states;
    nack_cut.switch_states = prefix.switch_states;
    nack_cut.initial_packets = prefix.resident_packets;
    nack_cut.initial_events = prefix.pending_events;
    let nack_id = PayloadId::from_node_sequence(
        image.flows[0].target,
        image.nodes.len() as u64,
        nack_cut.host_states[1].next_payload_seq,
    )
    .unwrap();
    nack_cut.host_states[1].next_payload_seq += 1;
    nack_cut.host_states[1].sourced_packets += 1;
    nack_cut.initial_packets.push(PacketDescriptor {
        id: nack_id,
        flow: image.flows[0].id,
        size_bytes: 64,
        ecn_marked: false,
        kind: PacketKind::RoceSelectiveNack(RoceSelectiveNackHeader {
            acknowledgment: 1_000,
            echoed_sent_time_ns: 0,
            acknowledged_bytes: 1_000,
            ce_echo: false,
            reason: RoceNackReason::Missing,
            retransmission: false,
        }),
    });
    nack_cut.initial_packets.sort_by_key(|p| p.id);
    let last_rev_link = *image.flows[0].reverse_route.last().unwrap();
    let last_rev_src = image.links[last_rev_link.0 as usize].source;
    let origin_seq = {
        let node = &nack_cut.nodes[last_rev_src.0 as usize];
        match node.kind {
            days_executor::NodeKind::Host => {
                let s = &mut nack_cut.host_states[node.state_slot as usize].next_origin_seq;
                let cur = *s;
                *s += 1;
                cur
            }
            days_executor::NodeKind::Switch => {
                let s = &mut nack_cut.switch_states[node.state_slot as usize].next_origin_seq;
                let cur = *s;
                *s += 1;
                cur
            }
        }
    };
    nack_cut.initial_events.push(Event {
        key: EventKey {
            time_ns: 10_200,
            phase: 0,
            origin_node: last_rev_src,
            origin_seq,
        },
        kind: EventKind::RemoteArrival,
        target: image.flows[0].source,
        payload: nack_id,
    });
    nack_cut.initial_events.sort_by_key(|e| e.key);
    validate(&nack_cut, Backend::Scalar).expect("targeted NACK cut validates");
    // Even at the retry limit, a NACK of the first gap repairs it and
    // restarts the timer at the current interval.
    let mut at_limit = nack_cut.clone();
    let sender = &mut at_limit.host_states[0]
        .roce_selective
        .as_mut()
        .unwrap()
        .senders[0];
    sender.retry_count = sender.retry_limit;
    let packet = at_limit
        .initial_packets
        .iter_mut()
        .find(|p| p.id == nack_id)
        .unwrap();
    let PacketKind::RoceSelectiveNack(ref mut header) = packet.kind else {
        unreachable!()
    };
    header.acknowledgment = 0;
    let after = timeouts::check_cut(&at_limit, Some(10_201));
    let sender = after.host_states[0]
        .selective_sender(image.flows[0].id)
        .unwrap();
    assert!(!sender.exhausted);
    assert_eq!(sender.retry_count, 2);
    let timers: Vec<_> = after
        .pending_events
        .iter()
        .filter(|e| e.kind == EventKind::RetransmissionTimeout)
        .map(|e| e.key.time_ns)
        .collect();
    assert_eq!(timers, [410_200]);

    // Only packet trimming gives a NACK a reason or answers a retransmission with one.
    for (reason, retransmission) in [
        (RoceNackReason::Trimmed, false),
        (RoceNackReason::TrimmedLastHop, false),
        (RoceNackReason::Missing, true),
    ] {
        let mut trimmed = nack_cut.clone();
        let nack = trimmed.initial_packets.iter_mut().find(|p| p.id == nack_id);
        let Some(PacketKind::RoceSelectiveNack(header)) = nack.map(|p| &mut p.kind) else {
            panic!("the cut holds the NACK");
        };
        header.reason = reason;
        header.retransmission = retransmission;
        let error = validate(&trimmed, Backend::Scalar).unwrap_err().to_string();
        assert_eq!(
            error,
            format!(
                "packet {nack_id:?} of kind roce_selective_nack needs packet trimming, which no \
                 engine supports yet"
            )
        );
    }
    let nack_scalar =
        run_scalar_with_observations(&nack_cut, None, ObservationMode::Full).expect("scalar");
    assert!(nack_scalar
        .diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions
        .iter()
        .any(|r| matches!(
            r,
            MechanismTransitionRecord::RoceSelective(inner)
                if matches!(inner.as_ref(), RoceSelectiveTransitionRecord::Sender(s) if s.kind == RoceSelectiveSenderKind::Nack)
        )));
    let nack_cpu = run_cpu_with_observations(
        &nack_cut,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .expect("cpu");
    assert_eq!(nack_scalar, nack_cpu.result);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&nack_cut, "targeted_nack_cut");

    // 2) Let host 0 naturally emit all 4 packets and park its pacer (with 50 us wire delay),
    //    drop all 4 in-flight data packets at retry_count == retry_limit so the armed RTO
    //    transitions cleanly to terminal exhaustion on Scalar == CPU == Metal.
    let mut exh_base = image.clone();
    for link in &mut exh_base.links {
        link.propagation_ns = 50_000;
    }
    for channel in &mut exh_base.channels {
        channel.min_delay_ns += 49_500;
    }
    let prefix2 = run_scalar_with_observations(&exh_base, Some(40_000), ObservationMode::Summary)
        .expect("prefix2 succeeds");
    assert_eq!(
        prefix2.host_states[0]
            .selective_sender(image.flows[0].id)
            .unwrap()
            .high_ord,
        4
    );
    let mut exh_cut = exh_base.clone();
    exh_cut.host_states = prefix2.host_states;
    exh_cut.switch_states = prefix2.switch_states;
    exh_cut.initial_packets = prefix2
        .resident_packets
        .into_iter()
        .filter(|p| !matches!(p.kind, PacketKind::RoceData(_)))
        .collect();
    exh_cut.initial_events = prefix2
        .pending_events
        .into_iter()
        .filter(|e| exh_cut.initial_packets.iter().any(|p| p.id == e.payload))
        .collect();
    let sel = exh_cut.host_states[0]
        .roce_selective
        .as_deref_mut()
        .unwrap();
    sel.senders[0].retry_count = sel.senders[0].retry_limit;
    validate(&exh_cut, Backend::Scalar).expect("exhaustion cut validates");

    let exh_scalar =
        run_scalar_with_observations(&exh_cut, None, ObservationMode::Summary).expect("scalar exh");
    assert!(
        exh_scalar.host_states[0]
            .selective_sender(image.flows[0].id)
            .unwrap()
            .exhausted
    );
    assert_eq!(
        exh_scalar.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Stopped
    );
    let exh_cpu = run_cpu_with_observations(
        &exh_cut,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Summary,
    )
    .expect("cpu exh");
    assert_eq!(exh_scalar, exh_cpu.result);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&exh_cut, "retry_exhaustion_cut");
}

#[test]
fn selective_pfc_flow_control_match_backends() {
    // Selective RoCE with host-link PFC pause/resume.
    let pfc_toml = r#"seed = 17
edges = [[0, 1], [1, 2]]
hosts = [0, 1, 2]
duration = 0.02

[switch]
port_rate = 1000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"

[link.pfc]
host_links = true
buffer_capacity = [0, 0, 0, 16000, 0, 0, 0, 0]
xoff = [0, 0, 0, 4000, 0, 0, 0, 0]
xon = [0, 0, 0, 2000, 0, 0, 0, 0]

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 0]]

[flow.traffic]
initial_delay = 0.0
size = 20500
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "none"
feedback_priority = 0
recovery = "selective"
reorder_packets = 16
retry_limit = 8
retransmit_timeout_ns = 200000

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[2, 0]]

[flow.traffic]
initial_delay = 0.0
size = 20000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "none"
feedback_priority = 0
recovery = "selective"
reorder_packets = 16
retry_limit = 8
retransmit_timeout_ns = 200000
"#;
    let pfc_path = write_temp_toml("selective_pfc", pfc_toml);
    let pfc_image =
        compile_config_with_route_workers(&pfc_path, RouteWorkers::serial()).expect("pfc lowers");
    let _ = fs::remove_file(&pfc_path);

    let pfc_scalar =
        run_scalar_with_observations(&pfc_image, None, ObservationMode::Summary).expect("pfc");
    for h in [1, 2] {
        assert_eq!(
            pfc_scalar.host_states[h].generators[0].next_emission.status,
            GeneratorStatus::Finished
        );
    }
    let pfc_cpu = run_cpu_with_observations(
        &pfc_image,
        None,
        CpuConfig {
            workers: 3,
            ..CpuConfig::default()
        },
        ObservationMode::Summary,
    )
    .expect("pfc cpu");
    assert_eq!(pfc_scalar, pfc_cpu.result);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&pfc_image, "selective_pfc");
}

#[test]
fn selective_credit_flow_control_match_backends() {
    // Selective RoCE with credit flow control (SelectiveCredit variant).
    let credit_toml = r#"seed = 23
edges = [[0, 1], [1, 2]]
hosts = [0, 1, 2]
duration = 0.02

[switch]
port_rate = 1000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Credit"
propagation_ns = 50

[link.credit]
initial_credits = 4
unit_bytes = 1000
coalesce_units = 2

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[1, 0]]

[flow.traffic]
initial_delay = 0.0
size = 16500
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 16
retry_limit = 8
retransmit_timeout_ns = 200000

[[flow]]
flow_type = "RoCE"
priority = 0
graph = [[2, 0]]

[flow.traffic]
initial_delay = 0.0
size = 16000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 16
retry_limit = 8
retransmit_timeout_ns = 200000
"#;
    let credit_path = write_temp_toml("selective_credit", credit_toml);
    let credit_image = compile_config_with_route_workers(&credit_path, RouteWorkers::serial())
        .expect("credit lowers");
    let _ = fs::remove_file(&credit_path);

    let credit_scalar = run_scalar_with_observations(&credit_image, None, ObservationMode::Summary)
        .expect("credit");
    for h in [1, 2] {
        assert_eq!(
            credit_scalar.host_states[h].generators[0]
                .next_emission
                .status,
            GeneratorStatus::Finished
        );
    }
    let credit_cpu = run_cpu_with_observations(
        &credit_image,
        None,
        CpuConfig {
            workers: 3,
            ..CpuConfig::default()
        },
        ObservationMode::Summary,
    )
    .expect("credit cpu");
    assert_eq!(credit_scalar, credit_cpu.result);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&credit_image, "selective_credit");
}

/// An acknowledgment that covers the last repair takes the waiting sender away from the card.
#[test]
fn a_waiting_selective_sender_leaves_the_card_with_its_last_repair() {
    let image = compile_config_with_route_workers(
        Path::new("tests/selective_acked_repair.toml"),
        RouteWorkers::serial(),
    )
    .expect("lowers cleanly");
    let scalar =
        run_scalar_with_observations(&image, None, ObservationMode::Full).expect("scalar succeeds");
    let left: Vec<_> = scalar
        .diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions
        .iter()
        .filter_map(|r| match r {
            MechanismTransitionRecord::RoceSelective(inner) => match inner.as_ref() {
                RoceSelectiveTransitionRecord::Sender(s)
                    if s.kind == RoceSelectiveSenderKind::Ack
                        && s.before.status == GeneratorStatus::Scheduled
                        && s.after.snd_una < s.total_bytes =>
                {
                    let repairs = (s.before.pending_repair_count, s.after.pending_repair_count);
                    Some((s.key.time_ns, repairs, s.after.status))
                }
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(left, [(42_048, (1, 0), GeneratorStatus::Blocked)]);
    for workers in [1, 4] {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .expect("cpu succeeds");
        assert_eq!(scalar, cpu.result);
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_matches_summary(&image, "acked_repair");
}
