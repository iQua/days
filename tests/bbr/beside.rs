//! BBR beside the other transports, pauses, stages of collectives and compute groups.
use super::*;

pub(super) const DCQCN: &str = r#"
[[flow]]
flow_type = "RoCE"
graph = [[1, 4]]
[flow.traffic]
initial_delay = 0.0
size = 200000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.00390625
ai_rate_gbps = 0.005
hai_rate_gbps = 0.05
rp_timer_ns = 50000
[flow.traffic.roce]
retransmit_timeout_ns = 1000000
"#;

#[test]
fn beside_the_other_controllers() {
    for keys in [
        "cc_algorithm = \"CUBIC\"\n",
        "cc_algorithm = \"CUBIC\"\nsack = true\n",
        "cc_algorithm = \"Reno\"\n",
        "cc_algorithm = \"DCTCP\"\nsack = true\n",
    ] {
        let text = format!(
            "{}{}{}",
            BASE.replace("capacity = 64", "capacity = 16"),
            bbr(0, 4, 200_000),
            tcp(1, 4, 200_000, keys)
        );
        let run = check(&lower(&text).unwrap(), None);
        finished(&run);
        assert!(run.summary.dropped_packets > 0);
    }
    let text = format!("{BASE}{}{DCQCN}", bbr(0, 4, 200_000));
    let run = check(&lower(&text).unwrap(), None);
    finished(&run);
}

/// A ramp marks the data of BBR too, and BBR ignores the marks.
#[test]
fn a_ramp_that_marks() {
    let mut text = BASE.replace("seed = 42", "seed = 102").replace(
        "capacity = 64",
        "capacity = 32\necn_capacity_bytes = 12000\n\
         ecn = { kmin_bytes = 2000, kmax_bytes = 8000, pmax = 1 }",
    );
    text += &bbr(0, 4, 80_000);
    text += &tcp(1, 4, 80_000, "cc_algorithm = \"DCTCP\"\nsack = true\n");
    text += &tcp(2, 4, 80_000, "cc_algorithm = \"DCTCP\"\n");
    let image = lower(&text).unwrap();
    let run = check(&image, None);
    finished(&run);
    let (flow, _) = senders(&image.host_states).next().unwrap();
    let marked = |bbr: bool| {
        let data = run.observed_packets.iter().filter(|p| p.ecn_marked);
        data.filter(|p| matches!(p.kind, PacketKind::TcpData(_)) && (p.flow == flow) == bbr)
            .count()
    };
    assert!(marked(true) > 0 && marked(false) > 0);
    assert!(run.summary.dropped_packets > 0);
}

/// The senders of one host take turns at its card.
#[test]
fn two_flows_of_one_host() {
    let text = format!(
        "{}{}{}{}",
        BASE.replace("capacity = 64", "capacity = 8"),
        bbr(0, 4, 150_000),
        bbr(0, 1, 50_500),
        tcp(0, 2, 80_000, "cc_algorithm = \"Reno\"\nsack = true\n"),
    );
    finished(&check(&lower(&text).unwrap(), None));
}

#[test]
fn a_paused_link() {
    let text = incast(3, 100_000, 64).replace(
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
    let run = check(&lower(&text).unwrap(), None);
    finished(&run);
    assert_eq!(run.summary.dropped_packets, 0);
    let transitions = run.diagnostics.unwrap().mechanism_transitions;
    assert!(
        transitions
            .iter()
            .any(|p| matches!(p, MechanismTransitionRecord::PfcControl(_)))
    );
}

fn collective(text: &str) -> String {
    text.replace("cc_algorithm = \"TCPReno\"", KEYS)
}

#[test]
fn stages_of_a_collective_behind_a_compute_group() {
    let text = include_str!("../fixtures/collective_witness.toml");
    let ring = text.split("# One ring in sinks order").next().unwrap();
    for capacity in [200, 6] {
        let text = collective(ring).replace("capacity = 200", &format!("capacity = {capacity}"));
        let image = lower(&text.replace("duration = 0.05", "duration = 9.0")).unwrap();
        assert!(senders(&image.host_states).count() > 1);
        let run = check(&image, None);
        finished(&run);
    }
}

#[test]
fn a_collective_that_waits_for_its_receivers() {
    let text = collective(include_str!("../../configs/collective_rendezvous.toml"));
    let image = lower(&text.replace("duration = 0.001", "duration = 1.0")).unwrap();
    assert!(senders(&image.host_states).count() > 1);
    let run = check(&image, None);
    finished(&run);
}

/// Classes and the disciplines that share a port among them.
#[test]
fn disciplines() {
    for name in ["SP", "DRR", "WRR", "WFQ"] {
        let port = format!("weights = [1, 3]\npriorities = [1, 2]\ndiscipline = \"{name}\"");
        let mut text = incast(4, 80_000, 10).replace("discipline = \"FIFO\"", &port);
        for source in 0..4 {
            let graph = format!("graph = [[{source}, 4]]");
            text = text.replace(&graph, &format!("{graph}\npriority = {}", 1 + source % 2));
        }
        let image = lower(&text).unwrap();
        let classes: Vec<_> = image.flows.iter().map(|flow| flow.priority).collect();
        assert_eq!(classes, [1, 2, 1, 2]);
        // WFQ needs integers without a bound, which no GPU engine has.
        let run = if name == "WFQ" {
            check_host(&image, None, ObservationMode::Full)
        } else {
            check(&image, None)
        };
        finished(&run);
        assert!(run.summary.dropped_packets > 0);
    }
}
