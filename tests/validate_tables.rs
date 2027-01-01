//! Check which row of an image a refusal names, for the tables that validation reads in a loop.
//!
//! The loops are `monitors` and `packets` in `executor/src/validate/`. The flow, packet and port
//! tables have their tests in `executor/tests/validate.rs`, and the replies in `validate_delays.rs`.
//!
//! Run: `cargo test -p days-sh --test validate_tables` (default matrix, any profile).

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{Backend, LinkId, SimulationImage, validate};

const TOO_LATE: &str = "link arrival time exceeds the u64 nanosecond domain";

fn image(config: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(config);
    let image = compile_config(path).expect("the fixture lowers");
    validate(&image, Backend::Scalar).expect("the fixture validates");
    image
}

fn error(image: &SimulationImage) -> String {
    validate(image, Backend::Scalar)
        .expect_err("the edited image is rejected")
        .to_string()
}

/// The last switch state with at least `count` monitors, as counted by `monitors`, and its node.
fn port(
    image: &SimulationImage,
    count: usize,
    monitors: impl Fn(&days_executor::SwitchQueueState) -> usize,
) -> (usize, days_executor::NodeId) {
    let slot = image
        .switch_states
        .iter()
        .rposition(|state| state.queues.iter().any(|queue| monitors(queue) >= count))
        .expect("a port with enough monitors");
    let node = image.nodes.iter().find(|node| {
        node.kind == days_executor::NodeKind::Switch && node.state_slot as usize == slot
    });
    (slot, node.expect("a node owns the state").id)
}

#[test]
fn a_pause_monitor_refusal_names_its_port_and_link() {
    let base = image("configs/host_pfc/host_pfc_incast_lossless.toml");
    let (slot, node) = port(&base, 2, |queue| {
        queue.pfc_state().map_or(0, |pfc| pfc.ingresses.len())
    });
    let edited = |edit: &dyn Fn(&mut Vec<days_executor::PfcIngressState>)| {
        let mut image = base.clone();
        let queue = &mut image.switch_states[slot].queues[0];
        edit(&mut queue.pfc_state_mut().expect("PFC").ingresses);
        error(&image)
    };
    assert_eq!(
        edited(&|monitors| monitors[1].controlled_link = LinkId(u64::MAX)),
        format!(
            "switch node {node:?} queue 0 PFC ingress references unknown controlled link LinkId(18446744073709551615)"
        )
    );
    // The first monitor is checked in full before the second one.
    let both = edited(&|monitors| {
        monitors[0].occupancy_bytes[0] += 1;
        monitors[1].controlled_link = LinkId(u64::MAX);
    });
    let first = edited(&|monitors| monitors[0].occupancy_bytes[0] += 1);
    assert_eq!(both, first);
    assert!(first.contains("occupancy"), "{first}");
    let queue = &base.switch_states[slot].queues[0];
    let lane = queue.pfc_state().expect("PFC").ingresses[0].control_channel_index;
    assert_eq!(
        edited(&|monitors| monitors[1].control_channel_index = lane),
        format!("PFC control channel {lane} is referenced by more than one ingress monitor")
    );
}

#[test]
fn a_credit_monitor_refusal_names_its_port_and_link() {
    let base = image("tests/credit_monitors.toml");
    let (slot, node) = port(&base, 3, |queue| {
        queue
            .credit_state()
            .map_or(0, |credit| credit.ingresses.len())
    });
    let mut image = base.clone();
    let queue = &mut image.switch_states[slot].queues[0];
    queue.queue_capacity_packets = 5;
    assert_eq!(
        error(&image),
        format!(
            "switch node {node:?} queue 0 capacity 5 packets is below sum of credited input pools (6 units); credited switch queues must be lossless"
        )
    );
    // A monitor is refused before the sum of all of them.
    let queue = &mut image.switch_states[slot].queues[0];
    let monitors = &mut queue.credit_state_mut().expect("credits").ingresses;
    monitors[2].controlled_link = LinkId(u64::MAX);
    let error = error(&image);
    assert!(
        error.starts_with(&format!("switch node {node:?} queue 0"))
            && error.contains("LinkId(18446744073709551615)"),
        "{error}"
    );
}

/// The links whose delay is refused for later data of a sender.
fn refused_for_data(base: &SimulationImage) -> Vec<LinkId> {
    let mut refused = Vec::new();
    for index in 0..base.links.len() {
        let mut image = base.clone();
        image.links[index].propagation_ns = u64::MAX;
        let Err(error) = validate(&image, Backend::Scalar) else {
            continue;
        };
        let link = image.links[index].id;
        let text =
            format!("link {link:?} delay overflows for flow FlowId(0) generator: {TOO_LATE}");
        if error.to_string() == text {
            refused.push(link);
        }
    }
    refused
}

#[test]
fn a_data_hop_refusal_names_the_sender() {
    let base = image("configs/roce/roce_gbn_lossy.toml");
    let mut route = base.flows[0].route.clone();
    route.sort_unstable();
    assert_eq!(refused_for_data(&base), route);
}

/// A sprayed flow takes the links of all its paths, not only those of its first route.
#[test]
fn a_sprayed_sender_is_refused_for_a_link_of_any_path() {
    let base = image("tests/sprayed_pair.toml");
    let refused = refused_for_data(&base);
    let route = &base.flows[0].route;
    assert!(route.iter().all(|link| refused.contains(link)));
    // Four paths between pods: one host link at each end, then 2, 4, 4 and 2 links.
    assert_eq!(refused.len(), 14, "{refused:?}");
}
