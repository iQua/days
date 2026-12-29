//! The return paths and channel counts of Proof/Spray/Examples.lean.
use days_executor::spray::{DIR_FORWARD, feedback_penalize, flow_key};
use days_executor::{RemoteChannel, SprayMode};

use super::*;

fn tree() -> String {
    include_str!("../sprayed_pair.toml")
        .replace("hosts_per_edge = 1", "hosts_per_edge = 2")
        .replace("[0, 3]", "[0, 5]")
        .replace("size = 8000", "size = 4000")
}

fn rail() -> String {
    include_str!("../accept/Spray.toml")
        .replace("gpus = 2", "gpus = 4")
        .replace("gpus_per_server = 1", "gpus_per_server = 2")
        .replace("nics_per_asw = 1", "nics_per_asw = 2")
        .replace("psws = 2", "psws = 4")
}

fn switches(image: &SimulationImage, path: &[LinkId]) -> Vec<u64> {
    path.iter()
        .skip(1)
        .map(|link| {
            let id = image.links[link.0 as usize].source;
            image.switch_states[image.nodes[id.0 as usize].state_slot as usize].physical_switch
        })
        .collect()
}

fn back(input: &str, mode: &str, held: &[u32], key: u64) -> Vec<Vec<u64>> {
    let extra = match mode {
        "feedback" => "\nentropy_count = 8\nhold_ns = 1000\nsaturated_pct = 50",
        "ecmp" => "\nentropy_count = 8",
        _ => "",
    };
    let text = input
        .replace("seed = 26", "seed = 7")
        .replace("initial_delay = 0.0", "initial_delay = 0.0000005")
        .replace(
            r#"spray = "permute""#,
            &format!(r#"spray = "{mode}"{extra}"#),
        );
    let mut image = lower(&text).unwrap();
    let flow = &mut image.spray.as_mut().unwrap().flows[0];
    flow.flow_key = key;
    for &value in held {
        assert!(feedback_penalize(
            flow.feedback.as_mut().unwrap(),
            1000,
            0,
            value
        ));
    }
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let mut paths = vec![Vec::new(); 4];
    for packet in &result.observed_packets {
        let PacketKind::RoceSelectiveAck(ack) = packet.kind else {
            continue;
        };
        let ordinal = (ack.acknowledgment / 1000)
            .checked_add_signed(i64::from(ack.trigger_offset))
            .unwrap();
        let path = observed_route(
            &image.flows,
            Some((7, image.spray.as_ref().unwrap())),
            &result,
            packet,
        );
        paths[ordinal as usize] = switches(&image, &path);
    }
    paths
}

#[test]
fn back_and_back_held() {
    let a = flow_key(7, 1, DIR_FORWARD, 0, 5);
    let b = flow_key(7, 2, DIR_FORWARD, 8, 13);
    let c = flow_key(7, 1, DIR_FORWARD, 0, 1);
    let d = flow_key(7, 2, DIR_FORWARD, 2, 3);
    let t = [
        [5, 12, 16, 8, 0],
        [5, 12, 17, 8, 0],
        [5, 13, 18, 9, 0],
        [5, 13, 19, 9, 0],
    ];
    let r = [[1, 2, 0], [1, 3, 0], [1, 4, 0], [1, 5, 0]];
    for (mode, cores, spines) in [
        ("random", [0, 3, 1, 2], [2, 0, 0, 2]),
        ("permute", [2, 3, 0, 1], [2, 3, 0, 1]),
        ("ecmp", [2, 3, 1, 1], [3, 3, 3, 1]),
        ("feedback", [2, 3, 1, 1], [3, 3, 3, 1]),
    ] {
        assert_eq!(back(&tree(), mode, &[], a), cores.map(|i| t[i]));
        assert_eq!(back(&rail(), mode, &[], c), spines.map(|i| r[i]));
    }
    assert_eq!(back(&tree(), "feedback", &[6], a)[0], t[3]);
    assert_eq!(back(&rail(), "feedback", &[2, 3, 4], c)[0], r[1]);
    let second = tree().replace("[0, 5]", "[8, 13]");
    assert_eq!(back(&second, "permute", &[], b)[0], t[0]);
    assert_eq!(back(&second, "ecmp", &[], b)[2], t[2]);
    let second = rail().replace("[0, 1]", "[2, 3]");
    assert_eq!(back(&second, "random", &[], d)[0], r[0]);
    assert_eq!(back(&second, "ecmp", &[], d)[2], r[2]);
}

#[test]
fn feedback_switch_path() {
    for text in [tree(), rail()] {
        let image = lower(&text).unwrap();
        let mut run = run_scalar_with_observations(&image, Some(0), ObservationMode::Full).unwrap();
        let mut spray = image.spray.as_deref().unwrap().clone();
        let mut packet = image.initial_packets[0];
        packet.kind = PacketKind::Feedback;
        let mut path = |mode, from, to, choice| {
            spray.config.mode = mode;
            spray.flows[0].src_slot = from;
            spray.flows[0].dst_slot = to;
            run.spray.as_mut().unwrap().observed_choices = vec![SprayPacketChoice {
                payload: packet.id,
                value: choice,
            }];
            observed_route(&image.flows, Some((7, &spray)), &run, &packet).into_owned()
        };
        let dst = if text.contains("FatTree") { 5 } else { 1 };
        for mode in [SprayMode::Random, SprayMode::Permute] {
            assert!(path(mode, 0, dst, 4).is_empty());
        }
        if dst == 5 {
            assert_eq!(
                switches(&image, &path(SprayMode::Permute, 0, 1, 1)),
                [1, 9, 0]
            );
            assert_eq!(switches(&image, &path(SprayMode::Permute, 0, 8, 0)), [0]);
        } else {
            assert_eq!(switches(&image, &path(SprayMode::Ecmp, 1, 3, 6)), [1]);
        }
    }
}

#[test]
fn feedback_links_and_flow_union_channels() {
    for (text, links) in [(tree(), 48), (rail(), 32)] {
        let image = lower(&text).unwrap();
        let mut run = run_scalar_with_observations(&image, Some(0), ObservationMode::Full).unwrap();
        let mut spray = image.spray.as_deref().unwrap().clone();
        let sf = &spray.flows[0];
        let mut packet = image.initial_packets[0];
        let mut total = 0;
        let mut sample = 7_u64;
        for mode in [
            SprayMode::Permute,
            SprayMode::Random,
            SprayMode::Ecmp,
            SprayMode::Feedback,
        ] {
            spray.config.mode = mode;
            for i in 0..256 {
                sample = sample.wrapping_mul(6364136223846793005).wrapping_add(1);
                let value = if i < 8 { i } else { (sample >> 32) as u32 % 8 };
                run.spray.as_mut().unwrap().observed_choices = vec![SprayPacketChoice {
                    payload: packet.id,
                    value,
                }];
                let mut route = |kind| {
                    packet.kind = kind;
                    observed_route(&image.flows, Some((7, &spray)), &run, &packet).into_owned()
                };
                let forward = route(PacketKind::Data);
                let reverse = route(PacketKind::Feedback);
                let mut expected = switches(&image, &forward);
                expected.reverse();
                assert_eq!(switches(&image, &reverse), expected);
                if forward.is_empty() {
                    assert!(reverse.is_empty());
                    continue;
                }
                assert_eq!(reverse[0], spray.fabric.host_uplink[sf.dst_slot as usize]);
                assert_eq!(
                    reverse.last(),
                    Some(&spray.fabric.host_downlink[sf.src_slot as usize])
                );
                if mode != SprayMode::Permute || i >= 4 {
                    continue;
                }
                for (path, terminal, bytes) in [
                    (&forward, image.flows[0].target, 1000),
                    (&reverse, image.flows[0].source, 64),
                ] {
                    for (k, link) in path.iter().enumerate() {
                        let target = path
                            .get(k + 1)
                            .map_or(terminal, |l| image.links[l.0 as usize].source);
                        let channel = RemoteChannel::for_packet_link_to(
                            image.links[link.0 as usize],
                            target,
                            bytes,
                        )
                        .unwrap();
                        assert!(image.channels.contains(&channel), "missing {channel:?}");
                        total += 1;
                    }
                }
            }
        }
        assert_eq!(total, links);
        run_all_backends(&image, "four paths in each direction");
    }
}

#[test]
fn admission_requires_the_ack_delay_even_outside_the_first_path() {
    for text in [tree(), rail()] {
        let image = lower(&text).unwrap();
        let flow = &image.flows[0];
        let index = image
            .channels
            .iter()
            .position(|channel| {
                !flow.route.contains(&channel.link)
                    && !flow.reverse_route.contains(&channel.link)
                    && channel.min_delay_ns
                        == image.links[channel.link.0 as usize].delay_ns(64).unwrap()
            })
            .expect("another ACK path");
        let mut missing = image.clone();
        missing.channels.remove(index);
        let mut late = image;
        late.channels[index].min_delay_ns += 1;
        for backend in [
            Backend::Scalar,
            Backend::Cpu { workers: 4 },
            Backend::Metal,
            Backend::Cuda,
        ] {
            validate(&missing, backend).unwrap_err();
            validate(&late, backend).unwrap_err();
        }
    }
}

#[test]
fn replies_cross_monitored_links_and_resume_mid_route() {
    let pfc = r#"mode = "Pfc"
propagation_ns = 100
[link.pfc]
xoff = [8000, 8000, 0, 0, 0, 0, 0, 0]
xon = [4000, 4000, 0, 0, 0, 0, 0, 0]
buffer_capacity = [64000, 64000, 0, 0, 0, 0, 0, 0]
host_links = true"#;
    let credit = r#"mode = "Credit"
propagation_ns = 100
[link.credit]
initial_credits = 8
unit_bytes = 1000
coalesce_units = 1"#;
    for (control, priority) in [(pfc, 0), (pfc, 1), (credit, 0)] {
        let input = tree()
            .replace("mode = \"None\"\npropagation_ns = 100", control)
            .replace(
                "flow_type = \"RoCE\"",
                &format!("flow_type = \"RoCE\"\npriority = {priority}"),
            )
            .replace("recovery =", "feedback_priority = 0\nrecovery =");
        let input = if priority == 1 {
            input.replace(
                "discipline = \"FIFO\"",
                "discipline = \"SP\"\npriorities = [7]",
            )
        } else {
            input
        };
        let image = lower(&input).unwrap();
        let spray = image.spray.as_deref().unwrap();
        let (from, to) = spray.flows[0].slots(true);
        for rank in 0..4 {
            let path =
                days_executor::spray::decode_path_links(&spray.fabric, from, to, rank).unwrap();
            for pair in path.links[..path.len as usize].windows(2) {
                let owner = image.links[pair[1].0 as usize].source;
                let slot = image.nodes[owner.0 as usize].state_slot;
                let queue = &image.switch_states[slot as usize].queues[0];
                if control == pfc {
                    let ingress = queue
                        .pfc_state()
                        .and_then(|state| {
                            state
                                .ingresses
                                .iter()
                                .find(|p| p.controlled_link == pair[0])
                        })
                        .expect("PFC must monitor every return path");
                    assert_eq!(ingress.max_frame_bytes[0], 64);
                } else {
                    assert!(
                        queue.credit_state().is_some_and(|state| state
                            .ingresses
                            .iter()
                            .any(|p| p.controlled_link == pair[0])),
                        "credit must monitor every return path"
                    );
                }
            }
        }
        let full = run_all_backends(&image, "monitored links on reply paths");
        let prefix =
            run_scalar_with_observations(&image, Some(1_300), ObservationMode::Summary).unwrap();
        assert!(
            prefix
                .resident_packets
                .iter()
                .any(|p| matches!(p.kind, PacketKind::RoceSelectiveAck(_)))
        );
        let saved = checkpoint_from(&image, &prefix);
        if priority == 1 {
            for start in [&image, &saved] {
                let run = run_scalar_with_observations(start, None, ObservationMode::Full).unwrap();
                let records = &run.diagnostics.as_ref().unwrap().mechanism_transitions;
                let text = days_executor::sp_transitions_csv(records, start).unwrap();
                let mut reader = csv::Reader::from_reader(text.as_bytes());
                let header = reader.headers().unwrap().clone();
                let col = |name: &str| header.iter().position(|s| s == name).unwrap();
                let mut seen = 0;
                for row in reader.records().map(Result::unwrap) {
                    if !row[col("packet_id")].is_empty() && !row[col("pfc_priority")].is_empty() {
                        let class = match &row[col("size_bytes")] {
                            "64" => "0",
                            "1000" => "1",
                            size => panic!("unexpected size {size}"),
                        };
                        assert_eq!(
                            &row[col("pfc_priority")],
                            class,
                            "wrong physical priority on {row:?}"
                        );
                        seen += 1;
                    }
                }
                assert!(seen > 0);
            }
        }
        let resumed = run_all_backends(&saved, "sprayed replies in flight");
        assert_eq!(resumed.host_states, full.host_states);
        assert_eq!(resumed.switch_states, full.switch_states);
        assert_eq!(resumed.pending_events, full.pending_events);
        assert_eq!(resumed.spray, full.spray);
    }
}

#[cfg(any(feature = "cuda", feature = "metal"))]
#[test]
fn kernel_reverses_the_same_endpoints_as_rust() {
    use std::fmt::Write;
    use std::process::Command;
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("reply.cpp");
    fs::write(
        &src,
        r#"
#include <iostream>
using uint = unsigned;
constexpr uint DATA_PACKET = 0, TCP_DATA_PACKET = 2, ROCE_DATA_PACKET = 7;
int main() {
    uint pk, src_slot, dst_slot, src_sw, dst_sw, a, b, x, y, back;
    while (std::cin >> pk >> src_slot >> dst_slot >> src_sw >> dst_sw >> a >> b >> x >> y >> back) {
        #include "spray_reply.inc"
        if (src_slot != a || dst_slot != b || src_sw != x || dst_sw != y || reply != back) return 1;
    }
    return !std::cin.eof();
}
"#,
    )
    .unwrap();
    let exe = dir.path().join("reply");
    assert!(
        Command::new("c++")
            .args(["-std=c++17", "-Iexecutor/src/kernels"])
            .arg(src)
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap()
            .success()
    );
    let mut cases = String::new();
    let mut sample = 17_u64;
    for text in [tree(), rail()] {
        let image = lower(&text).unwrap();
        let spray = image.spray.as_ref().unwrap();
        let mut flow = spray.flows[0].clone();
        let switch = &spray.fabric.host_switch;
        for i in 0..1024 {
            sample = sample.wrapping_mul(6364136223846793005).wrapping_add(1);
            flow.src_slot = (sample as u32) % switch.len() as u32;
            flow.dst_slot = (sample >> 32) as u32 % switch.len() as u32;
            let kind = [0, 1, 2, 3, 7, 13, 14][i % 7];
            let reply = matches!(kind, 1 | 3 | 13 | 14);
            let (s, d) = flow.slots(false);
            let (a, b) = flow.slots(reply);
            writeln!(
                cases,
                "{kind} {s} {d} {} {} {a} {b} {} {} {}",
                switch[s],
                switch[d],
                switch[a],
                switch[b],
                u8::from(reply)
            )
            .unwrap();
        }
    }
    let input = dir.path().join("cases");
    fs::write(&input, cases).unwrap();
    assert!(
        Command::new(exe)
            .stdin(fs::File::open(input).unwrap())
            .status()
            .unwrap()
            .success()
    );
}
