//! Imported generator tokens must stay on their source before execution or partitioning.
use std::error::Error;
use std::mem::size_of;
use std::path::Path;

use days_executor::{
    Backend, Event, EventKey, EventKind, ExecutionError, FlowGeneratorKind, NodeId, PayloadId,
    SimulationImage, ValidationError, event_phase, validate,
};

const BACKENDS: [Backend; 4] = [
    Backend::Scalar,
    Backend::Cpu { workers: 2 },
    Backend::Metal,
    Backend::Cuda,
];

fn import_timeout(image: &mut SimulationImage, host: NodeId, payload: PayloadId, time_ns: u64) {
    let state = &mut image.host_states[image.nodes[host.0 as usize].state_slot as usize];
    let kind = EventKind::RetransmissionTimeout;
    image.initial_events.push(Event {
        key: EventKey {
            time_ns,
            phase: event_phase(kind),
            origin_node: host,
            origin_seq: state.next_origin_seq,
        },
        target: host,
        kind,
        payload,
    });
    state.next_origin_seq += 1;
    image.initial_events.sort_unstable_by_key(|event| event.key);
}

fn assert_foreign_token_rejected(image: &SimulationImage, source: NodeId, target: NodeId) {
    let mut missing_cause = Vec::new();
    for backend in BACKENDS {
        let error =
            validate(image, backend).expect_err("foreign timeout token must fail validation");
        let message = error.to_string();
        assert!(
            message.contains("RetransmissionTimeout")
                && message.contains("generator owner")
                && message.contains(&format!("{source:?}"))
                && message.contains(&format!("{target:?}")),
            "{backend}: {error}",
        );
        let cause = error
            .source()
            .and_then(|cause| cause.downcast_ref::<ExecutionError>());
        if !matches!(cause, Some(ExecutionError::TimeoutOwnerMismatch { owner, target: actual, .. })
            if *owner == source && *actual == target)
        {
            missing_cause.push(backend);
        }
    }
    assert!(
        missing_cause.is_empty(),
        "missing typed ExecutionError on {missing_cause:?}"
    );
}

#[test]
fn imported_timeout_with_foreign_roce_pacing_token_is_rejected() {
    let mut image = days::scenario::compile_config(Path::new(
        "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml",
    ))
    .expect("RoCE fixture lowers");
    let flow = &image.flows[0];
    let (source, target) = (flow.source, flow.target);
    let generator = image.host_states[image.nodes[source.0 as usize].state_slot as usize]
        .generators
        .iter()
        .find(|g| g.flow == flow.id)
        .unwrap();
    let FlowGeneratorKind::Roce(roce) = generator.kind else {
        panic!("expected RoCE")
    };

    for backend in BACKENDS {
        validate(&image, backend).expect("clean image validates");
    }
    import_timeout(&mut image, target, roce.pacing_timer_payload, 10);
    assert_foreign_token_rejected(&image, source, target);
}

#[test]
fn imported_timeout_with_foreign_scheduled_emission_is_rejected() {
    for fixture in [
        "configs/ci/executor_smoke.toml",
        "configs/leanguard/tcp_reno.toml",
        "configs/dcqcn/dcqcn_single_flow.toml",
    ] {
        let mut image = days::scenario::compile_config(Path::new(fixture)).expect("fixture lowers");
        let event = image
            .initial_events
            .iter()
            .find(|event| {
                matches!(
                    event.kind,
                    EventKind::PacketArrival | EventKind::PacingTimer
                )
            })
            .unwrap();
        let payload = event.payload;
        let packet = image
            .initial_packets
            .iter()
            .find(|p| p.id == payload)
            .unwrap();
        let flow = &image.flows[packet.flow.0 as usize];
        let (source, target) = (flow.source, flow.target);
        assert_ne!(source, target);
        for backend in BACKENDS {
            validate(&image, backend).expect("clean image validates");
        }
        import_timeout(&mut image, target, payload, 10);
        assert_foreign_token_rejected(&image, source, target);
    }
}

#[test]
fn imported_tcp_timeout_only_claims_the_armed_attempt_and_deadline() {
    let mut image = days::scenario::compile_config(Path::new("configs/leanguard/tcp_reno.toml"))
        .expect("TCP fixture lowers");
    let horizon = image.initial_events[0].key.time_ns + 1;
    let prefix = days_executor::run_scalar(&image, Some(horizon)).expect("TCP prefix runs");
    image.host_states = prefix.host_states;
    image.switch_states = prefix.switch_states;
    image.initial_events = prefix.pending_events;
    image.initial_packets = prefix.resident_packets;
    let (flow, timer) = image
        .host_states
        .iter()
        .flat_map(|host| &host.generators)
        .find_map(|g| match g.kind {
            FlowGeneratorKind::Tcp(tcp) => tcp.active_timer.map(|timer| (g.flow, timer)),
            _ => None,
        })
        .expect("checkpoint has an active TCP timer");
    let (source, target) = (
        image.flows[flow.0 as usize].source,
        image.flows[flow.0 as usize].target,
    );
    // The wrong deadline is imported TCP residue. Only the genuine identity has an owner.
    import_timeout(&mut image, target, timer.attempt, timer.deadline_ns + 1);
    for backend in BACKENDS {
        validate(&image, backend).expect("unclaimed imported TCP timer remains valid");
    }
    import_timeout(&mut image, target, timer.attempt, timer.deadline_ns);
    assert_foreign_token_rejected(&image, source, target);
}

#[test]
fn moving_the_only_armed_timeout_reports_the_foreign_owner() {
    for fixture in [
        "configs/leanguard/tcp_reno.toml",
        "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml",
    ] {
        let mut image = days::scenario::compile_config(fixture).unwrap();
        let cut = image.initial_events[0].key.time_ns + 1;
        let prefix = days_executor::run_scalar(&image, Some(cut)).unwrap();
        image.host_states = prefix.host_states;
        image.switch_states = prefix.switch_states;
        image.initial_packets = prefix.resident_packets;
        image.initial_events = prefix.pending_events;
        let index = image
            .initial_events
            .iter()
            .position(|e| e.kind == EventKind::RetransmissionTimeout)
            .expect("first sends arm a retransmission timeout");
        let event = image.initial_events.remove(index);
        let source = event.target;
        let target = image
            .flows
            .iter()
            .find(|flow| flow.source == source && flow.target != source)
            .expect("flow crosses hosts")
            .target;
        import_timeout(&mut image, target, event.payload, event.key.time_ns);
        assert_foreign_token_rejected(&image, source, target);
    }
}

#[test]
fn ordinary_validation_errors_keep_their_layout_and_diagnostic() {
    assert_eq!(size_of::<ValidationError>(), size_of::<String>());
    assert_eq!(
        size_of::<Result<(), ValidationError>>(),
        size_of::<Result<(), String>>()
    );
    let image = days::scenario::compile_config(Path::new(
        "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml",
    ))
    .unwrap();
    let error = validate(&image, Backend::Cpu { workers: 0 }).unwrap_err();
    assert_eq!(
        error.to_string(),
        "parallel backend Cpu requires at least one worker"
    );
    assert!(error.source().is_none());
}
