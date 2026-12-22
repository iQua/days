//! Check the messages of the channel, stage-notify lane and notify-flow validation, and the order
//! in which their errors take precedence.
//!
//! The Dispatch proof extracts these checks (`executor/src/validate/channel.rs`), so they return
//! typed refusals and build the message on the error path. Each row breaks a lowered image and
//! expects the first error. A row that breaks several rules fixes the order of those rules.
//!
//! Run: `cargo test -p days --test validate_channels` (default matrix, any profile).

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, FlowGeneratorKind, GeneratorStatus, LinkId, NodeId, NodeKind,
    RemoteChannel, SimulationImage, run_scalar, validate,
};

const NOWHERE: u64 = u64::MAX;

fn lowered(config: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(config);
    let image = compile_config(path).expect("the fixture lowers");
    validate(&image, Backend::Scalar).expect("the fixture validates");
    image
}

fn first_error(base: &SimulationImage, edit: impl FnOnce(&mut SimulationImage)) -> String {
    let mut image = base.clone();
    edit(&mut image);
    validate(&image, Backend::Scalar)
        .expect_err("the edited image is rejected")
        .to_string()
}

#[test]
fn channel_rejections_keep_their_messages_and_precedence() {
    let base = lowered("configs/ci/executor_smoke.toml");
    let RemoteChannel {
        source,
        target,
        link,
        min_delay_ns,
        ..
    } = base.channels[0];
    let elsewhere = NodeId(source.0 + 1);
    let other = base
        .nodes
        .iter()
        .map(|node| node.id)
        .find(|&id| id != target && id != source)
        .expect("a third node");

    assert_eq!(
        first_error(&base, |image| {
            image.channels[0] = RemoteChannel {
                source: elsewhere,
                target: NodeId(NOWHERE),
                link: LinkId(NOWHERE),
                event_kind: EventKind::TxReady,
                min_delay_ns: 0,
            };
        }),
        "channel 0 references unknown link LinkId(18446744073709551615)"
    );
    assert_eq!(
        first_error(&base, |image| {
            image.channels[0].source = elsewhere;
            image.channels[0].target = NodeId(NOWHERE);
        }),
        format!(
            "channel 0 source {elsewhere:?} does not match physical link {link:?} source {source:?}"
        )
    );
    assert_eq!(
        first_error(&base, |image| {
            image.channels[0].target = NodeId(NOWHERE);
            image.channels[0].event_kind = EventKind::TxReady;
        }),
        "channel 0 names unknown target node NodeId(18446744073709551615)"
    );
    assert_eq!(
        first_error(&base, |image| {
            image.channels[0].event_kind = EventKind::TxReady;
            image.channels[0].target = other;
        }),
        "channel 0 declares unsupported TxReady; packet links emit RemoteArrival"
    );
    // The earlier channel decides, and the message names the first of the pair.
    let count = base.channels.len();
    assert_eq!(
        first_error(&base, |image| {
            image.channels.push(RemoteChannel {
                min_delay_ns: 0,
                ..image.channels[0]
            });
            image.channels.push(image.channels[0]);
        }),
        format!("channel {count} duplicates channel 0 for link {link:?} to node {target:?}")
    );
    assert_eq!(
        first_error(&base, |image| {
            image.channels[0].target = other;
            image.channels[0].min_delay_ns = 0;
        }),
        format!(
            "channel 0 references link {link:?} to node {other:?}, which has no possible \
             route-selected packet emission"
        )
    );
    assert_eq!(
        first_error(&base, |image| image.channels[0].min_delay_ns = 0),
        "channel 0 has zero min_delay_ns"
    );
    assert_eq!(
        first_error(&base, |image| image.channels[0].min_delay_ns += 1),
        format!(
            "channel 0 declares min_delay_ns {}, exceeding derived bound {min_delay_ns} for link \
             {link:?}",
            min_delay_ns + 1
        )
    );
    // A missing channel is reported only after every declared one passed.
    assert_eq!(
        first_error(&base, |image| {
            image.channels.remove(0);
            image.channels[0].min_delay_ns = 0;
        }),
        "channel 0 has zero min_delay_ns"
    );
    assert_eq!(
        first_error(&base, |image| {
            image.channels.remove(0);
        }),
        format!(
            "link {link:?} can emit RemoteArrival from node {source:?} to node {target:?}, but no \
             channel is declared"
        )
    );
}

/// A `Stopped` sender may send again: an ACK can shorten the gap of a Swift sender. So its route
/// needs its channels, although this flow starts after the stop time.
#[test]
fn a_stopped_sender_needs_its_channels() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/roce/swift_example.toml");
    let text = std::fs::read_to_string(path).unwrap();
    let late = text.replace("initial_delay = 0.0", "initial_delay = 0.01");
    assert_ne!(late, text);
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("late.toml");
    std::fs::write(&config, late).unwrap();
    let image = compile_config(&config).expect("the late flow lowers");
    validate(&image, Backend::Scalar).expect("the late flow validates");
    let sender = image.host_states[0].generators[0];
    assert_eq!(sender.next_emission.status, GeneratorStatus::Stopped);

    let RemoteChannel {
        source,
        target,
        link,
        ..
    } = image.channels[0];
    assert_eq!(
        first_error(&image, |image| {
            image.channels.remove(0);
        }),
        format!(
            "link {link:?} can emit RemoteArrival from node {source:?} to node {target:?}, but no \
             channel is declared"
        )
    );
}

/// A `Finished` DCQCN sender needs its reply channels as long as the image has data of its flow,
/// also when that data has no mark and is past every queue that could mark it. So the rule is the
/// one of the other transports; `executor/tests/tcp_semantics.rs` has the case for TCP.
#[test]
fn a_finished_dcqcn_sender_needs_its_reply_channels_while_data_remains() {
    let base = lowered("configs/dcqcn/dcqcn_single_flow.toml");
    let flow = &base.flows[0];
    let checkpoint = |end| {
        let run = run_scalar(&base, Some(end)).expect("the prefix runs");
        SimulationImage {
            host_states: run.host_states,
            switch_states: run.switch_states,
            initial_packets: run.resident_packets,
            initial_events: run.pending_events,
            ..base.clone()
        }
    };
    // The last packet is on its last hop. The queue marked it; without the bit it causes no CNP.
    let mut image = (1..=base.stop_time_ns / 100)
        .map(|step| checkpoint(step * 100))
        .find(|image| {
            let sender = image.host_states[0].generators[0];
            sender.flow == flow.id
                && sender.next_emission.status == GeneratorStatus::Finished
                && matches!(image.initial_packets[..], [packet] if packet.kind.is_data())
                && image.initial_events.iter().any(|event| {
                    event.kind == EventKind::RemoteArrival && event.target == flow.target
                })
        })
        .expect("the last packet reaches its last hop");
    image.initial_packets[0].ecn_marked = false;
    validate(&image, Backend::Scalar).expect("the checkpoint validates");

    let reply = flow.reverse_route[0];
    let index = image
        .channels
        .iter()
        .position(|channel| channel.link == reply)
        .expect("the reverse route has a channel");
    let RemoteChannel { source, target, .. } = image.channels[index];
    assert_eq!(
        first_error(&image, |image| {
            image.channels.remove(index);
        }),
        format!(
            "link {reply:?} can emit RemoteArrival from node {source:?} to node {target:?}, but no \
             channel is declared"
        )
    );
}

/// The stage-notify lanes of the image in ascending order of their host pairs.
fn notify_lanes(image: &SimulationImage) -> Vec<usize> {
    let host = |id: NodeId| image.nodes[id.0 as usize].kind == NodeKind::Host;
    let mut lanes = (0..image.channels.len())
        .filter(|&index| host(image.channels[index].source) && host(image.channels[index].target))
        .collect::<Vec<_>>();
    lanes.sort_by_key(|&index| (image.channels[index].source, image.channels[index].target));
    assert!(lanes.len() > 2, "the rail fixture has notify lanes");
    lanes
}

/// Gives lane `index` no latency, and tells its notifies' timers, which are checked first.
fn without_latency(image: &mut SimulationImage, index: usize) {
    image.channels[index].min_delay_ns = 0;
    let RemoteChannel { source, target, .. } = image.channels[index];
    for state in &mut image.host_states {
        for generator in &mut state.generators {
            let flow = &image.flows[generator.flow.0 as usize];
            if let FlowGeneratorKind::Constant(constant) = &mut generator.kind {
                if (flow.source, flow.target) == (source, target) {
                    constant.first_departure_ns = 0;
                }
            }
        }
    }
}

#[test]
fn notify_lane_rejections_keep_their_messages_and_precedence() {
    let base = lowered("configs/rail/rail_mini_tcp_allgather.toml");
    let lanes = notify_lanes(&base);
    let (first, second) = (lanes[0], lanes[1]);
    let RemoteChannel { source, target, .. } = base.channels[first];
    let not_a_lane = |index: usize| {
        format!(
            "channel {index} is not a stage-notify lane: it must deliver RemoteArrival after a \
             positive latency on a link no routed packet crosses"
        )
    };

    assert_eq!(
        first_error(&base, |image| without_latency(image, first)),
        not_a_lane(first)
    );
    assert_eq!(
        first_error(&base, |image| {
            image.channels[first].event_kind = EventKind::TxReady;
        }),
        not_a_lane(first)
    );
    assert_eq!(
        first_error(&base, |image| {
            image.channels.push(image.channels[first]);
        }),
        format!("stage notifies from {source:?} to {target:?} need exactly one lane, found 2")
    );
    // The lowest host pair decides, whichever rule a later pair breaks.
    assert_eq!(
        first_error(&base, |image| {
            without_latency(image, first);
            image.channels.push(image.channels[second]);
        }),
        not_a_lane(first)
    );
    assert_eq!(
        first_error(&base, |image| {
            without_latency(image, second);
            image.channels.push(image.channels[first]);
        }),
        format!("stage notifies from {source:?} to {target:?} need exactly one lane, found 2")
    );
    // The lanes are checked before the channel table.
    assert_eq!(
        first_error(&base, |image| {
            without_latency(image, second);
            let service = (0..image.channels.len())
                .find(|index| !lanes.contains(index))
                .expect("a service channel");
            image.channels[service].event_kind = EventKind::TxReady;
        }),
        not_a_lane(second)
    );
}

#[test]
fn flow_rejections_keep_their_messages_and_precedence() {
    let base = lowered("configs/rail/rail_mini_tcp_allgather.toml");
    let lanes = notify_lanes(&base);
    let pair = base.channels[lanes[0]];
    let notify = base
        .flows
        .iter()
        .position(|flow| {
            flow.route.is_empty() && flow.source == pair.source && flow.target == pair.target
        })
        .expect("a notify flow on the first lane");
    let switch = base
        .nodes
        .iter()
        .find(|node| node.kind == NodeKind::Switch)
        .expect("a switch")
        .id;
    let id = base.flows[notify].id;
    let count = base.flows.len();

    assert_eq!(
        first_error(&base, |image| {
            image.flows[notify].source = NodeId(NOWHERE);
            image.flows[notify].target = NodeId(NOWHERE);
        }),
        format!("flow {id:?} names unknown source node NodeId(18446744073709551615)")
    );
    assert_eq!(
        first_error(&base, |image| {
            image.flows[notify].source = switch;
            image.flows[notify].target = NodeId(NOWHERE);
        }),
        format!("flow {id:?} names unknown target node NodeId(18446744073709551615)")
    );
    assert_eq!(
        first_error(&base, |image| image.flows[notify].target = switch),
        format!("flow {id:?} endpoints must both be Host nodes, got Host and Switch")
    );
    assert_eq!(
        first_error(&base, |image| {
            image.flows[notify].target = image.flows[notify].source;
        }),
        format!("stage notify flow {id:?} must join two hosts with empty routes")
    );
    assert_eq!(
        first_error(&base, |image| {
            image.flows[notify].route = vec![LinkId(0)];
        }),
        format!("stage notify flow {id:?} must join two hosts with empty routes")
    );
    assert_eq!(
        first_error(&base, |image| {
            image.flows[2].id = image.flows[1].id;
            image.flows[3].id.0 = NOWHERE;
        }),
        "duplicate flow ID FlowId(1) at descriptor 2"
    );
    assert_eq!(
        first_error(&base, |image| image.flows[1].id.0 = count as u64),
        format!("flow ID FlowId({count}) at descriptor 1 is outside dense range 0..{count}")
    );
    assert_eq!(
        first_error(&base, |image| image.flows.swap(1, 2)),
        "flow ID FlowId(2) at descriptor 1 does not match dense table index 1"
    );
}
