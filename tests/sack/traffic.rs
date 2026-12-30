//! End-to-end scenarios. Count the actual frames dropped or marked on the wire.
use super::*;

fn complete(config: &str) -> RunResult {
    let image = lower(config).unwrap();
    assert!(image.has_sack());
    let r = check(&image, None);
    assert!(
        r.host_states
            .iter()
            .flat_map(|h| &h.generators)
            .all(|g| g.next_emission.status == GeneratorStatus::Finished)
    );
    assert!(
        r.host_states
            .iter()
            .all(|h| h.tcp_receivers.sack().is_none_or(|t| t.live.is_empty()))
    );
    assert!(
        r.switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .all(|q| !matches!(&q.pfc,Some(SwitchLinkControl::Sack(s)) if !s.live.is_empty()))
    );
    r
}

fn losses(r: &RunResult) -> impl Iterator<Item = &PacketDescriptor> {
    r.arrivals
        .iter()
        .filter(|a| a.disposition == ArrivalDisposition::Dropped)
        .map(|a| {
            let i = r
                .observed_packets
                .binary_search_by_key(&a.payload, |p| p.id)
                .unwrap();
            &r.observed_packets[i]
        })
}

#[test]
fn one_lost_segment_lost_retransmission_and_lost_sack_ack() {
    for algorithm in ["Reno", "CUBIC", "DCTCP"] {
        let short = EXAMPLE
            .replace("Reno", algorithm)
            .replace("capacity = 8", "capacity = 1");
        let pair = short
            .rsplit_once("[[flow]]")
            .unwrap()
            .0
            .replace("100_000", "1000");
        let r = complete(&pair);
        assert_eq!(r.summary.dropped_packets, 1);
        assert!(losses(&r).any(|p| matches!(p.kind,PacketKind::TcpData(h) if !h.retransmission)));
        let r = complete(&short.replace("100_000", "50000"));
        assert!(losses(&r).any(|p| matches!(p.kind,PacketKind::TcpData(h) if h.retransmission)));
        let bidirectional = EXAMPLE
            .replace("Reno", algorithm)
            .replace("capacity = 8", "capacity = 4")
            .replace("[[1, 4]]", "[[1, 0]]")
            .replace("[[2, 4]]", "[[2, 0]]");
        let r = complete(&bidirectional);
        assert!(losses(&r).any(|p| matches!(p.kind, PacketKind::TcpSackAck(_))));
    }
}

#[test]
fn sixteen_way_incast() {
    let edges: Vec<_> = (0..16).map(|k| [k, 16]).chain([[16, 17]]).collect();
    let hosts: Vec<_> = (0..16).chain([17]).collect();
    let one = single();
    let (top, flow) = one.split_once("[[flow]]").unwrap();
    let mut case = top
        .replace("[[0, 3], [1, 3], [2, 3], [3, 4]]", &format!("{edges:?}"))
        .replace("[0, 1, 2, 4]", &format!("{hosts:?}"))
        .replace("capacity = 8", "capacity = 16");
    for k in 0..16 {
        case += "[[flow]]";
        case += &flow
            .replace("[[0, 4]]", &format!("[[{k}, 17]]"))
            .replace("100_000", "12000");
    }
    let r = complete(&case);
    assert_eq!(losses(&r).count(), 16);
    assert!(
        r.observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::TcpSackAck(_)))
    );
}

#[test]
fn mixed_cumulative_and_selective() {
    let config = EXAMPLE.replacen("sack = true", "", 1);
    let image = lower(&config).unwrap();
    assert_eq!(
        image
            .flows
            .iter()
            .filter(|f| image.sack_sender(f.id).is_some())
            .count(),
        2
    );
    let r = complete(&config);
    assert!(
        r.observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::TcpSackAck(_)))
    );
    for p in &r.observed_packets {
        if matches!(p.kind, PacketKind::TcpSackAck(_)) {
            assert!(image.sack_sender(p.flow).is_some());
        }
    }
}

#[test]
fn tcp_queue_disciplines() {
    for q in ["SP", "DRR", "WRR", "WFQ"] {
        let config = EXAMPLE.replace(
            "discipline = \"FIFO\"",
            &format!("weights = [1, 3]\npriorities = [1, 2]\ndiscipline = \"{q}\""),
        );
        let r = if q == "WFQ" {
            let image = lower(&config).unwrap();
            for backend in [Backend::Cuda, Backend::Metal] {
                assert!(
                    validate(&image, backend)
                        .unwrap_err()
                        .to_string()
                        .contains("WFQ")
                );
            }
            check_host(&image, None)
        } else {
            complete(&config)
        };
        assert!(
            r.observed_packets
                .iter()
                .any(|p| matches!(p.kind, PacketKind::TcpSackAck(_)))
        );
    }
}

#[test]
fn host_link_pause_and_resume() {
    let config = EXAMPLE.replace("capacity = 8", "capacity = 64").replace(
        "propagation_ns = 5000",
        r#"
mode = "Pfc"
propagation_ns = 100
[link.pfc]
xoff = [4000, 0, 0, 0, 0, 0, 0, 0]
xon = [2000, 0, 0, 0, 0, 0, 0, 0]
buffer_capacity = [64000, 0, 0, 0, 0, 0, 0, 0]
host_links = true"#,
    );
    let r = complete(&config);
    assert!(
        r.diagnostics
            .unwrap()
            .mechanism_transitions
            .iter()
            .any(|p| matches!(p, MechanismTransitionRecord::PfcControl(_)))
    );
    assert_eq!(r.summary.dropped_packets, 0);
}

#[test]
fn collective_over_tcp() {
    let case = include_str!("../fixtures/collective_witness.toml")
        .split("# One ring in sinks order")
        .next()
        .unwrap()
        .replace(
            "[collective.traffic.tcp]",
            "[collective.traffic.tcp]\nsack = true",
        );
    let result = complete(&case);
    assert!(result.summary.received_packets > 0);
}

const SPRAY_FLOWS: &str = r#"
seed = 51001
duration = 3.0
model_host_attachment = true

[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 2

[switch]
port_rate = 8_000_000_000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 64000
ecn = { kmin_bytes = 1000, kmax_bytes = 1000, pmax = 1 }

[link]
propagation_ns = 1000

[routing]
policy = "Spray"
spray = "feedback"
entropy_count = 16
hold_ns = 10000
saturated_pct = 67

[[flow_set]]
flow_type = "TCP"
flow_count = 16
pairing = "SwitchOffsetHalf"
[flow_set.traffic]
initial_delay = 0.0
size = 24000
arr_dist = { type = "Uniform", low = 1.0, high = 1.0 }
pkt_size_dist = { type = "DiscreteUniform", low = 1460, high = 1460 }

[flow_set.traffic.tcp]
cc_algorithm = "DCTCP"
sack = true
"#;

#[test]
fn fat_tree_spray_with_dctcp_flow_set() {
    let r = complete(SPRAY_FLOWS);
    assert!(
        r.observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::TcpSackAck(_)))
    );
    assert!(
        r.observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::TcpAck(_)) && p.ecn_marked)
    );
    assert!(r.spray.is_some());
}

#[test]
fn spray_and_pause_on_a_tcp_collective() {
    let fabric = SPRAY_FLOWS.split("[[flow_set]]").next().unwrap().replace(
        "propagation_ns = 1000",
        r#"propagation_ns = 100
mode = "Pfc"
[link.pfc]
xoff = [1000, 0, 0, 0, 0, 0, 0, 0]
xon = [500, 0, 0, 0, 0, 0, 0, 0]
buffer_capacity = [64000, 0, 0, 0, 0, 0, 0, 0]
host_links = true"#,
    );
    let workload = include_str!("../fixtures/collective_witness.toml")
        .split("# One ring in sinks order")
        .next()
        .unwrap()
        .split_once("[[compute]]")
        .unwrap()
        .1
        .replace("[0, 1, 2, 3]", "[0, 4, 8, 12]")
        .replace("[0, 3, 2, 1]", "[0, 12, 8, 4]")
        .replace("size = 8003", "size = 32003")
        .replace(
            "[collective.traffic.tcp]",
            "[collective.traffic.tcp]\nsack = true",
        );
    let r = complete(&format!("{fabric}[[compute]]{workload}"));
    assert!(
        r.observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::TcpSackAck(_)))
    );
    assert!(
        r.diagnostics
            .unwrap()
            .mechanism_transitions
            .iter()
            .any(|p| matches!(p, MechanismTransitionRecord::PfcControl(_)))
    );
    assert_eq!(r.summary.dropped_packets, 0);
}

#[test]
fn completion_after_two_drops_in_the_same_window() {
    for (capacity, stamp, start, plain, selective) in [
        (8, 146_480, 20_000, 913_200, 1_000_814_152),
        (12, 198_640, 36_000, 1_000_471_600, 679_368),
    ] {
        for (sack, finish) in [(false, plain), (true, selective)] {
            let mut case = EXAMPLE.replace("capacity = 8", &format!("capacity = {capacity}"));
            if !sack {
                case = case.replace("sack = true", "");
            }
            let r = check(&lower(&case).unwrap(), None);
            let sequences = losses(&r)
                .filter_map(|p| match p.kind {
                    PacketKind::TcpData(h)
                        if p.flow == FlowId(2) && h.sent_time_ns == stamp && !h.retransmission =>
                    {
                        Some(h.sequence)
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert_eq!(sequences, [start, start + 1000]);
            let mut done = [u64::MAX; 3];
            for a in r
                .arrivals
                .iter()
                .filter(|a| a.disposition == ArrivalDisposition::Feedback)
            {
                let p = &r.observed_packets[r
                    .observed_packets
                    .binary_search_by_key(&a.payload, |p| p.id)
                    .unwrap()];
                if matches!(p.kind,PacketKind::TcpAck(h) if h.acknowledgment==100_000) {
                    let t = &mut done[p.flow.0 as usize];
                    *t = (*t).min(a.time_ns);
                }
            }
            assert_eq!(done.into_iter().max(), Some(finish));
        }
    }
}
