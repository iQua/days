//! Declarations of the serving scheduler that must survive every graft, including the first one on an idle fabric.
#![cfg(feature = "serving")]

mod serving_helpers;

use std::collections::BTreeSet;

use days::scenario::workload::Workload;
use days::serving::graft::{Graft, Instance};
use days_executor::{
    Backend, FlowGeneratorKind, FlowGeneratorState, NodeKind, SimulationImage, ValidatedImage,
};
use serving_helpers::{MINI, kv};

fn instances() -> [Instance; 2] {
    [
        Instance {
            ranks: vec![0, 1, 2, 4],
            min_ep_message_bytes: 9_000,
        },
        Instance {
            ranks: vec![3, 5, 6, 7],
            min_ep_message_bytes: 3_600,
        },
    ]
}

fn base(training: Option<&Workload>) -> Graft {
    Graft::new(MINI, training, &instances(), 9_000, 1_000).unwrap()
}

fn validate(image: &SimulationImage) {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        ValidatedImage::new(image.clone(), backend)
            .unwrap_or_else(|error| panic!("{backend}: {error}"));
    }
}

#[test]
fn empty_fabric_has_all_non_uturn_monitors_and_only_control_channels() {
    let run = base(None);
    let image = run.image();
    validate(image);
    assert!(image.flows.is_empty());
    assert!(image.host_states.iter().all(|host| host.pfc.is_some()));
    // Four ASWs and two PSWs with four ports each. Each egress monitors all other inputs.
    let mut controls = BTreeSet::new();
    assert_eq!(image.switch_states.len(), 6 * 4);
    for switch in &image.switch_states {
        let queue = &switch.queues[0];
        let owner = image.links[queue.egress_link.unwrap().0 as usize].source;
        let ingresses = &queue.pfc_state().unwrap().ingresses;
        let xoff = if switch.physical_switch < 4 {
            2_928_768
        } else {
            4_036_112
        };
        assert_eq!(ingresses.len(), 3);
        for ingress in ingresses {
            let incoming = image.links[ingress.controlled_link.0 as usize];
            assert_ne!(incoming.target, owner, "U-turn");
            assert_eq!(ingress.xoff_threshold_bytes[3], xoff);
            assert_eq!(ingress.xon_threshold_bytes[3], xoff - 3_072);
            assert_eq!(ingress.buffer_capacity_bytes[3], xoff + 75_000);
            assert_eq!(ingress.max_frame_bytes, [0, 0, 0, 9_000, 0, 0, 0, 0]);
            let index = ingress.control_channel_index as usize;
            assert!(controls.insert(index));
            let channel = image.channels[index];
            assert_eq!((channel.source, channel.target), (owner, incoming.source));
            let reverse = image.links[channel.link.0 as usize];
            assert_eq!(reverse.source, incoming.target);
            assert_eq!(channel.min_delay_ns, reverse.delay_ns(64).unwrap());
        }
    }
    assert_eq!(controls.len(), image.channels.len());
    let lanes = image.links.iter().filter(|link| {
        [link.source, link.target]
            .iter()
            .all(|id| image.nodes[id.0 as usize].kind == NodeKind::Host)
    });
    let pairs: Vec<_> = lanes.map(|link| (link.source.0, link.target.0)).collect();
    assert_eq!(pairs, [(0, 1), (1, 0), (6, 7), (7, 6)]);
}

#[test]
fn notify_channels_appear_once_at_the_declared_floor_for_each_instance() {
    let mut run = base(None);
    let links = run.image().links.clone();
    let controls = run.image().channels.clone();
    // At 360 B/ns, a 9,000 B declaration sets the lane to 50 + 25 + 25 - 1 ns.
    // The first, larger message still takes 50 + 50 + 25 ns in all.
    run.graft(1_000, &kv(0, 1, 18_000, 1)).unwrap();
    validate(run.image());
    let channels = &run.image().channels;
    assert_eq!(&channels[..controls.len()], controls);
    assert_eq!(channels.len(), controls.len() + 1);
    assert_eq!(channels.last().unwrap().min_delay_ns, 99);
    let generators = &run.image().host_states[0].generators;
    let notify = generators
        .iter()
        .find_map(|g| match g.kind {
            FlowGeneratorKind::Constant(timer) if timer.packet_size_bytes != 0 => Some(timer),
            _ => None,
        })
        .unwrap();
    assert_eq!((notify.first_departure_ns, notify.interval_ns), (99, 26));
    let before = channels.clone();
    run.graft(2_000, &kv(0, 1, 9_000, 2)).unwrap();
    assert_eq!(run.image().channels, before);
    run.graft(3_000, &kv(6, 7, 9_000, 3)).unwrap();
    assert_eq!(run.image().channels.last().unwrap().min_delay_ns, 69);
    assert_eq!(run.image().links, links);
    validate(run.image());
}

#[test]
fn refused_lanes_leave_the_checkpoint_and_next_graft_unchanged() {
    let mut run = base(None);
    let mut clean = base(None);
    for invalid in [kv(0, 1, 360, 1), kv(2, 3, 9_000, 1)] {
        assert!(run.graft(1_000, &invalid).is_err());
        assert_eq!(run.image(), clean.image());
    }
    let valid = kv(0, 1, 9_000, 1);
    run.graft(1_000, &valid).unwrap();
    clean.graft(1_000, &valid).unwrap();
    assert_eq!(run.image(), clean.image());
}

#[test]
fn training_and_new_routes_keep_a_one_byte_bound_even_before_a_short_tail() {
    // Hosts 0 and 2 share one ASW, so the next transfer necessarily reuses the route.
    let controls = base(None).image().channels.clone();
    let mut run = base(Some(&kv(0, 2, 9_000, 1)));
    let initial = run.image().channels.clone();
    assert_eq!(&initial[..controls.len()], controls);
    assert_eq!(initial.len(), controls.len() + 4);
    validate(run.image());
    run.graft(1_000, &kv(0, 2, 9_040, 2)).unwrap();
    assert_eq!(run.image().channels, initial);
    validate(run.image());
    run.graft(2_000, &kv(0, 4, 9_000, 3)).unwrap();
    let image = run.image();
    assert!(image.channels.len() > initial.len());
    assert_eq!(&image.channels[..initial.len()], initial);
    for channel in &image.channels[controls.len()..] {
        assert_eq!(
            channel.min_delay_ns,
            image.links[channel.link.0 as usize].delay_ns(1).unwrap()
        );
    }
    validate(image);
}

#[test]
fn frames_larger_than_the_declared_maximum_are_refused() {
    let mut run = Graft::new(MINI, None, &instances(), 8_999, 1_000).unwrap();
    let before = run.image().clone();
    assert!(run.graft(1_000, &kv(0, 2, 9_000, 1)).is_err());
    assert_eq!(run.image(), &before);
}

#[test]
fn a_second_priority_is_ready_on_switches_without_host_pfc() {
    let temp = tempfile::NamedTempFile::new().unwrap();
    let scenario = std::fs::read_to_string(MINI)
        .unwrap()
        .replace("host_links = true", "host_links = false")
        .replace("2928768, 0", "2928768, 2928768")
        .replace("2925696, 0", "2925696, 2925696")
        .replace("4036112, 0", "4036112, 4036112")
        .replace("4033040, 0", "4033040, 4033040");
    std::fs::write(temp.path(), scenario).unwrap();
    let mut run = Graft::new(temp.path(), Some(&kv(0, 4, 9000, 1)), &[], 9000, 1000).unwrap();
    let image = run.image();
    // Without PFC on host links only a host with a RoCE sender has the record, for its card.
    for host in &image.host_states {
        let roce = |g: &FlowGeneratorState| matches!(g.kind, FlowGeneratorKind::Roce(_));
        let record = host.generators.iter().any(roce).then(Default::default);
        assert_eq!(host.pfc.as_deref(), record.as_ref());
    }
    for switch in &image.switch_states {
        for ingress in &switch.queues[0].pfc_state().unwrap().ingresses {
            assert_eq!(ingress.max_frame_bytes, [0, 0, 0, 9000, 9000, 0, 0, 0]);
        }
    }
    let mut transfer = kv(0, 4, 9000, 2);
    transfer.transports[0].priority = 4;
    run.graft(1000, &transfer).unwrap();
    validate(run.image());
}
