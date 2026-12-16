//! Transport sidecars come from real Scalar dispatches, including unfinished runs.

use std::collections::HashMap;

use days::scenario::compile_config;
use days_executor::{SimulationImage, run_scalar_with_witnesses};

fn rows(csv: &str) -> Vec<HashMap<String, String>> {
    csv::Reader::from_reader(csv.as_bytes())
        .deserialize()
        .map(Result::unwrap)
        .collect()
}

fn lower(text: &str) -> SimulationImage {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("scenario.toml");
    std::fs::write(&path, text).unwrap();
    compile_config(path).unwrap()
}

#[test]
fn constant_witnesses_distinguish_byte_overshoot_and_half_open_duration() {
    let image = lower(
        &include_str!("../configs/leanguard/sched_fifo.toml")
            .replace("size = 6000", "size = 2501")
            .replace("size = 3000", "duration = 0.0000006"),
    );
    let (_, trace) = run_scalar_with_witnesses(&image, None).unwrap();
    let sources = rows(&trace.transport.sources);
    let senders = rows(&trace.transport.senders);
    for (i, mode, limit, packets, bytes) in [
        (0, "bytes", "2501", "3", "3000"),
        (1, "duration_ns", "600", "2", "1000"),
    ] {
        assert_eq!(sources[i]["termination"], mode);
        assert_eq!(sources[i]["limit"], limit);
        let end = senders
            .iter()
            .find(|row| row["at"] == "final" && row["flow_id"] == sources[i]["flow_id"])
            .unwrap();
        assert_eq!(end["bytes_emitted"], bytes);
        assert_eq!(end["packets_emitted"], packets);
        assert_eq!(end["status"], "finished");
    }
}

#[test]
fn unreliable_ticks_capture_credit_even_when_no_packet_is_emitted() {
    let image = lower(
        &include_str!("../configs/dcqcn/dcqcn_single_flow.toml")
            .replace("rate_gbps = 10.0", "rate_gbps = 1.0"),
    );
    let (_, trace) = run_scalar_with_witnesses(&image, Some(2000)).unwrap();
    let sources = rows(&trace.transport.sources);
    assert_eq!(sources[0]["interval_ns"], "1000");
    assert_eq!(sources[0]["rate_numerator_bps"], "1000000000");
    let senders = rows(&trace.transport.senders);
    assert_eq!(senders.len(), 4);
    for (i, row) in senders.iter().enumerate() {
        let ticks = i.min(2);
        assert_eq!(
            row["credit_quanta"],
            (ticks * 1_000_000_000_000).to_string()
        );
        assert_eq!(row["next_time_ns"], (ticks * 1000).to_string());
        assert_eq!(row["status"], "blocked");
        assert_eq!(row["bytes_emitted"], "0");
    }
}

#[test]
fn cnp_receiver_records_all_suppressed_arrivals_and_the_interval_boundary() {
    let image = compile_config("configs/dcqcn/dcqcn_single_flow.toml").unwrap();
    let (_, trace) = run_scalar_with_witnesses(&image, None).unwrap();
    let receivers = rows(&trace.transport.dcqcn_receivers);
    assert_eq!(receivers.len(), 22);
    assert_eq!(receivers[0]["cnp_interval_ns"], "10000");
    assert_eq!(receivers[0]["last_cnp_time_ns"], "");
    for row in &receivers[1..11] {
        assert_eq!(row["last_cnp_time_ns"], "540");
    }
    for row in &receivers[11..] {
        assert_eq!(row["last_cnp_time_ns"], "10540");
    }
    let senders = rows(&trace.transport.senders);
    let end = senders.last().unwrap();
    assert_eq!(end["feedback_arrivals"], "2");
    assert_eq!(end["status"], "finished");
    assert_eq!(end["bytes_emitted"], "20000");
    assert_eq!(rows(&trace.transport.controllers).len(), 2);
}

#[test]
fn tcp_ledger_timers_and_receivers_join_across_a_real_cut() {
    for (config, algorithm) in [("tcp_reno", "Reno"), ("tcp_cubic", "CUBIC")] {
        let mut image = compile_config(format!("configs/leanguard/{config}.toml")).unwrap();
        // Both fixtures have out-of-order data, active timers and holes at 300 us.
        let (cut, prefix) = run_scalar_with_witnesses(&image, Some(300_000)).unwrap();
        assert!(
            rows(&prefix.transport.sources)
                .iter()
                .all(|row| row["algorithm"] == algorithm)
        );
        let ledger = rows(&prefix.transport.ledger);
        let tcp = rows(&prefix.transport.tcp);
        assert_eq!(
            tcp.iter().filter(|r| r["at"] == "final").count(),
            image.flows.len()
        );
        assert!(
            tcp.iter()
                .any(|r| r["srtt_ns"] != "0" && r["active_generation"] == "2")
        );
        for row in tcp.iter().filter(|row| row["at"] == "final") {
            let bytes = ledger
                .iter()
                .filter(|segment| segment["at"] == "final" && segment["flow_id"] == row["flow_id"])
                .map(|segment| segment["size_bytes"].parse::<u64>().unwrap())
                .sum::<u64>();
            assert_ne!(bytes, 0);
            assert_eq!(row["bytes_in_flight"], bytes.to_string());
            assert_eq!(row["active_generation"], row["timer_generation"]);
            assert_eq!(row["timer_sequence"], row["highest_ack"]);
            assert!(cut.pending_events.iter().any(|e| e.kind
                == days_executor::EventKind::RetransmissionTimeout
                && row["timer_attempt"] == e.payload.0.to_string()
                && row["timer_deadline_ns"] == e.key.time_ns.to_string()));
        }
        image.host_states = cut.host_states;
        image.switch_states = cut.switch_states;
        image.initial_packets = cut.resident_packets;
        image.initial_events = cut.pending_events;
        let (_, suffix) = run_scalar_with_witnesses(&image, None).unwrap();
        let tail = suffix.transport;
        for (before, after) in [
            (&prefix.transport.ledger, &tail.ledger),
            (&prefix.transport.tcp, &tail.tcp),
            (&prefix.transport.tcp_receivers, &tail.tcp_receivers),
        ] {
            assert!(
                before
                    .lines()
                    .filter_map(|line| line.strip_prefix("final,"))
                    .eq(after
                        .lines()
                        .filter_map(|line| line.strip_prefix("initial,")))
            );
        }
        assert!(
            rows(&tail.tcp_receivers)
                .iter()
                .any(|r| r["at"] == "initial" && !r["ranges"].is_empty())
        );
        assert!(rows(&tail.tcp).iter().any(|r| r["rto_ns"] == "2000000000"));
    }
}

#[test]
fn mixed_collectives_bind_each_transport_to_its_own_endpoints() {
    let image = compile_config("configs/roce/roce_tcp_mixed_collectives.toml").unwrap();
    let (_, trace) = run_scalar_with_witnesses(&image, None).unwrap();
    let transport = trace.transport;
    let sources = rows(&transport.sources);
    assert_eq!(sources.len(), image.flows.len());
    for (kind, received, frontier, sent, ack) in [
        (
            "tcp",
            &transport.tcp_receivers,
            "next_expected_sequence",
            &transport.tcp,
            "highest_ack",
        ),
        (
            "roce",
            &transport.roce_receivers,
            "expected_psn",
            &transport.roce,
            "snd_una",
        ),
    ] {
        let receivers = rows(received);
        let senders = rows(sent);
        assert!(!receivers.is_empty());
        for row in sources.iter().filter(|row| row["kind"] == kind) {
            let flow = &image.flows[row["flow_id"].parse::<usize>().unwrap()];
            assert_eq!(row["node_id"], flow.source.0.to_string());
            assert!(receivers.iter().any(|r| r["at"] == "final"
                && r["flow_id"] == row["flow_id"]
                && r["node_id"] == flow.target.0.to_string()
                && r[frontier] == row["limit"]));
            assert!(senders.iter().any(|s| s["at"] == "final"
                && s["flow_id"] == row["flow_id"]
                && s["node_id"] == row["node_id"]
                && s[ack] == row["limit"]));
        }
    }
}

#[test]
fn standalone_rational_rate_charges_the_short_packet_on_the_last_grid_point() {
    // Standalone Rate is an image API. Use the lowerer's real links and short-packet
    // channel bounds, as in the Metal Rate control.
    let mut image = lower(
        &include_str!("../configs/dcqcn/dcqcn_single_flow.toml")
            .replace("size = 20_000", "size = 1250"),
    );
    let g = &mut image.host_states[0].generators[0];
    let days_executor::FlowGeneratorKind::Dcqcn(d) = g.kind else {
        unreachable!()
    };
    g.kind = days_executor::FlowGeneratorKind::Rate(days_executor::RateGenerator {
        rate_denominator: 3,
        ..d.rate
    });
    g.next_emission.status = days_executor::GeneratorStatus::Blocked;
    image.host_states[1].dcqcn_receivers.clear();
    image
        .channels
        .retain(|c| image.flows[0].route.contains(&c.link));
    image.stop_time_ns = 3000;
    let (_, before) = run_scalar_with_witnesses(&image, Some(3000)).unwrap();
    assert_eq!(rows(&before.transport.sources)[0]["rate_denominator"], "3");
    let senders = rows(&before.transport.senders);
    let end = senders.last().unwrap();
    assert_eq!(end["credit_quanta"], "6000000000000");
    assert_eq!(end["status"], "scheduled");
    assert_eq!(end["next_time_ns"], "3000");
    assert_eq!(end["bytes_emitted"], "1000");

    let (result, through) = run_scalar_with_witnesses(&image, None).unwrap();
    let senders = rows(&through.transport.senders);
    assert_eq!(senders.len(), 6);
    assert_eq!(result.summary.sourced_bytes, 1250);
    assert_eq!(senders.last().unwrap()["credit_quanta"], "10000000000000");
    assert_eq!(senders.last().unwrap()["status"], "finished");
}

#[test]
fn each_segment_and_ack_updates_only_its_own_transport_on_a_shared_host() {
    let image = compile_config("configs/leanguard/tcp_reno.toml").unwrap();
    let (_, trace) = run_scalar_with_witnesses(&image, Some(300_000)).unwrap();
    let packets: HashMap<_, _> = rows(&trace.packets)
        .into_iter()
        .map(|row| (row["payload"].clone(), row["flow_id"].clone()))
        .collect();
    let events = rows(&trace.events);
    for (direction, csv) in [
        ("delivered", &trace.transport.tcp_receivers),
        ("feedback", &trace.transport.tcp),
    ] {
        let actual = rows(csv);
        let mut count = 0;
        for event in events.iter().filter(|e| e["disposition"] == direction) {
            let mut matching = actual.iter().filter(|r| r["at"] == event["at"]);
            let row = matching.next().unwrap();
            assert_eq!(row["flow_id"], packets[&event["payload"]]);
            assert_eq!(row["node_id"], event["target"]);
            assert!(matching.next().is_none());
            count += 1;
        }
        assert!(count > image.flows.len());
    }
}
