//! Validation of RoCE collective stages in lowered images and Scalar checkpoints.
//!
//! Gated, released and finished stages must validate. Each mutation must trigger
//! the diagnostic for the specific invariant it breaks.

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Backend, Event, EventKey, EventKind, FlowGeneratorKind, NodeKind, ObservationMode, PacketKind,
    SimulationImage, StageRole, ValidatedImage, run_scalar_with_observations, validate,
};

fn lower(name: &str) -> SimulationImage {
    compile_config(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("configs/{name}")))
        .unwrap_or_else(|error| panic!("configs/{name} must lower: {error}"))
}

/// The state after a Scalar run up to `horizon_ns`, as a continuation image.
fn checkpoint(image: &SimulationImage, horizon_ns: u64) -> SimulationImage {
    let result = run_scalar_with_observations(image, Some(horizon_ns), ObservationMode::Full)
        .expect("the Scalar run to the horizon succeeds");
    SimulationImage {
        stop_time_ns: image.stop_time_ns,
        nodes: image.nodes.clone(),
        host_states: result.host_states,
        switch_states: result.switch_states,
        flows: image.flows.clone(),
        initial_packets: result.resident_packets,
        links: image.links.clone(),
        channels: image.channels.clone(),
        initial_events: result.pending_events,
        seed: image.seed,
        stage_joins: image.stage_joins.clone(),
        seeded_all_to_alls: image.seeded_all_to_alls.clone(),
        stage_streams: image.stage_streams.clone(),
        spray: None,
    }
}

fn refused(image: &SimulationImage, needle: &str) {
    let error = validate(image, Backend::Scalar)
        .expect_err("the broken image must be refused")
        .to_string();
    assert!(error.contains(needle), "expected `{needle}` in: {error}");
}

/// (host slot, generator position) of every RoCE stage, with its release flag.
fn roce_stage_slots(image: &SimulationImage) -> Vec<(usize, usize, bool)> {
    image
        .host_states
        .iter()
        .enumerate()
        .flat_map(|(slot, state)| {
            state.generators_with_stages().enumerate().filter_map(
                move |(position, (generator, stage))| {
                    let stage = stage?;
                    (matches!(generator.kind, FlowGeneratorKind::Roce(_))
                        && matches!(stage.role, StageRole::Collective(_)))
                    .then_some((slot, position, stage.activated))
                },
            )
        })
        .collect()
}

fn with_roce(
    image: &SimulationImage,
    slot: usize,
    position: usize,
    edit: impl FnOnce(&mut days_executor::FlowGeneratorState, &mut days_executor::RoceGenerator),
) -> SimulationImage {
    let mut broken = image.clone();
    let generator = &mut broken.host_states[slot].generators[position];
    let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
        unreachable!()
    };
    edit(generator, &mut roce);
    generator.kind = FlowGeneratorKind::Roce(roce);
    broken
}

/// `image` with one more pending `PacingTimer` at `time_ns` on the host in `slot`, carrying
/// `payload`, keyed by the host's next origin sequence.
fn with_tick(
    image: &SimulationImage,
    slot: usize,
    payload: days_executor::PayloadId,
    time_ns: u64,
) -> SimulationImage {
    let mut broken = image.clone();
    let owner = broken
        .nodes
        .iter()
        .find(|node| node.kind == NodeKind::Host && node.state_slot as usize == slot)
        .expect("the host's node")
        .id;
    let origin_seq = broken.host_states[slot].next_origin_seq;
    broken.initial_events.push(Event {
        key: EventKey {
            time_ns,
            phase: 1,
            origin_node: owner,
            origin_seq,
        },
        target: owner,
        kind: EventKind::PacingTimer,
        payload,
    });
    broken.host_states[slot].next_origin_seq += 1;
    broken.initial_events.sort_by_key(|event| event.key);
    broken
}

/// A gated stage owns no pending pacing tick, even at a time unrelated to its
/// scheduled departure. Validation must check the token across all event times.
#[test]
fn a_gated_stage_owns_no_tick_at_any_time() {
    let image = lower("roce/roce_compute_dag.toml");
    let (slot, position, activated) = roce_stage_slots(&image)[0];
    assert!(!activated);
    let FlowGeneratorKind::Roce(roce) = image.host_states[slot].generators[position].kind else {
        unreachable!()
    };
    for time_ns in [1_000, 4_000, 777_777] {
        refused(
            &with_tick(&image, slot, roce.pacing_timer_payload, time_ns),
            "does not own one pending tick exactly if its pacer is armed",
        );
    }
}

/// A pair that waits for the card, or rests with a closed window, has data left to send. Its pacing
/// token has no pending tick.
#[test]
fn a_waiting_pair_owns_no_tick_at_any_time() {
    let image = lower("host_pfc/host_pfc_incast_lossless.toml");
    let mut without_tick = 0;
    for horizon_ns in [350_000, 375_000] {
        let state = checkpoint(&image, horizon_ns);
        validate(&state, Backend::Scalar).expect("the mid-pause checkpoint validates");
        for (slot, host) in state.host_states.iter().enumerate() {
            for generator in &host.generators {
                let FlowGeneratorKind::Roce(roce) = generator.kind else {
                    continue;
                };
                if roce.pacer_armed || roce.next_psn >= roce.pacer.total_bytes {
                    continue;
                }
                without_tick += 1;
                refused(
                    &with_tick(
                        &state,
                        slot,
                        roce.pacing_timer_payload,
                        horizon_ns + 3_000_001,
                    ),
                    "does not own one pending tick exactly if its pacer is armed",
                );
            }
        }
    }
    assert!(
        without_tick > 0,
        "every pair with data has a tick at each checkpoint"
    );
}

/// A zero-frontier NACK can restart an idle pacer. Even a stale ACK or generic
/// feedback changes the sender's arrival count before the stage is released.
#[test]
fn feedback_requires_a_released_roce_stage() {
    // An ACK is on the last link to its sender, and the next stage uses the same reverse route.
    let lowered = lower("roce/roce_compute_dag.toml");
    let (mut image, index, gated) = (20_000..200_000)
        .step_by(500)
        .find_map(|horizon_ns| {
            let image = checkpoint(&lowered, horizon_ns);
            let index = image.initial_packets.iter().position(|packet| {
                matches!(packet.kind, PacketKind::RoceAck(_))
                    && image.initial_events.iter().any(|event| {
                        event.kind == EventKind::RemoteArrival
                            && event.payload == packet.id
                            && event.target == image.flows[packet.flow.0 as usize].source
                    })
            })?;
            let flow = &image.flows[image.initial_packets[index].flow.0 as usize];
            let host = &image.host_states[image.nodes[flow.source.0 as usize].state_slot as usize];
            let (gated, _) = host.generators_with_stages().find(|(g, stage)| {
                matches!(g.kind, FlowGeneratorKind::Roce(_))
                    && stage.is_some_and(|s| !s.activated)
                    && image.flows[g.flow.0 as usize].reverse_route == flow.reverse_route
            })?;
            let gated = gated.flow;
            Some((image, index, gated))
        })
        .expect("an ACK arrives while a later stage of its host waits");
    let active = image.initial_packets[index].flow;
    let PacketKind::RoceAck(mut header) = image.initial_packets[index].kind else {
        unreachable!()
    };
    header.acknowledgment = 0;
    for kind in [
        PacketKind::RoceAck(header),
        PacketKind::RoceNack(header),
        PacketKind::Feedback,
    ] {
        image.initial_packets[index].kind = kind;
        for backend in [
            Backend::Scalar,
            Backend::Cpu { workers: 1 },
            Backend::Cpu { workers: 16 },
            Backend::Metal,
            Backend::Cuda,
        ] {
            image.initial_packets[index].flow = active;
            validate(&image, backend).expect("the released stage may receive feedback");
            image.initial_packets[index].flow = gated;
            let error =
                validate(&image, backend).expect_err("the gated stage cannot receive feedback");
            assert!(
                error.to_string().contains("unreleased RoCE stage"),
                "{error}"
            );
            assert_eq!(
                ValidatedImage::new(image.clone(), backend).unwrap_err(),
                error
            );
        }
    }
}

/// A PAUSE addresses a link, even when the frame names a gated flow.
#[test]
fn pfc_can_name_an_unreleased_roce_stage() {
    let lowered = lower("roce/roce_ring_release_paused.toml");
    let (mut image, frame) = (100_000..1_000_000)
        .step_by(100)
        .find_map(|horizon_ns| {
            let image = checkpoint(&lowered, horizon_ns);
            let frame = image
                .initial_packets
                .iter()
                .position(|p| matches!(p.kind, PacketKind::Pfc(header) if header.pause))?;
            Some((image, frame))
        })
        .expect("a PAUSE is on its way");
    let (slot, position, _) = roce_stage_slots(&image)
        .into_iter()
        .find(|&(_, _, activated)| !activated)
        .unwrap();
    image.initial_packets[frame].flow = image.host_states[slot].generators[position].flow;
    validate(&image, Backend::Scalar).expect("the PAUSE never reaches the sender's feedback path");
}

/// A gated stage retains its pristine state until release.
#[test]
fn a_gated_roce_stage_is_pristine_and_idle() {
    let image = lower("roce/roce_compute_dag.toml");
    validate(&image, Backend::Scalar).expect("the lowered DAG validates");
    let (slot, position, activated) = roce_stage_slots(&image)[0];
    assert!(!activated, "every stage of the DAG is gated at lowering");

    let anchored = with_roce(&image, slot, position, |_, roce| {
        roce.pacer.first_pacing_time_ns = 1_000;
    });
    refused(
        &anchored,
        "dependency-blocked after its sending state changed",
    );
    let control = with_roce(&image, slot, position, |_, roce| {
        roce.controller.current_rate_bps -= 1;
    });
    refused(
        &control,
        "has a DCQCN controller that moved before its first feedback",
    );
    // A pending tick for a gated stage's token, at its scheduled departure.
    let mut ticking = image.clone();
    let host = &ticking.host_states[slot];
    let FlowGeneratorKind::Roce(roce) = host.generators[position].kind else {
        unreachable!()
    };
    let owner = ticking
        .nodes
        .iter()
        .find(|node| node.kind == NodeKind::Host && node.state_slot as usize == slot)
        .expect("the host's node")
        .id;
    ticking.initial_events.push(Event {
        key: EventKey {
            time_ns: 0,
            phase: 1,
            origin_node: owner,
            origin_seq: host.next_origin_seq,
        },
        target: owner,
        kind: EventKind::PacingTimer,
        payload: roce.pacing_timer_payload,
    });
    ticking.host_states[slot].next_origin_seq += 1;
    ticking.initial_events.sort_by_key(|event| event.key);
    refused(
        &ticking,
        "does not own one pending tick exactly if its pacer is armed",
    );
}

/// Gated RoCE stages reserve the payload identities of their future sends, as TCP stages do.
#[test]
fn gated_roce_stages_reserve_their_payload_identities() {
    let image = lower("roce/roce_compute_dag.toml");
    let node_count = image.nodes.len() as u64;
    let mut exhausted = image;
    for node in exhausted
        .nodes
        .iter()
        .filter(|node| node.kind == NodeKind::Host)
    {
        let maximum_sequence = (u64::MAX - node.id.0) / node_count;
        exhausted.host_states[node.state_slot as usize].next_payload_seq = maximum_sequence + 1;
    }
    refused(&exhausted, "payload identity sequence");
}

/// A RoCE stage's inbound byte count must match its receiver's Go-back-N frontier.
#[test]
fn a_roce_stage_counts_its_receivers_frontier() {
    let image = lower("roce/roce_ring_lossy.toml");
    let state = checkpoint(&image, 3_000_000);
    validate(&state, Backend::Scalar).expect("the checkpoint validates");
    // A gated stage whose inbound predecessor has delivered some bytes but not all.
    let (slot, position) = state
        .host_states
        .iter()
        .enumerate()
        .flat_map(|(slot, host)| {
            host.stages
                .iter()
                .enumerate()
                .filter_map(move |(position, stage)| {
                    let dependencies = stage.as_ref()?.dependencies;
                    (dependencies.inbound_bytes_received > 0 && !dependencies.inbound_complete())
                        .then_some((slot, position))
                })
        })
        .next()
        .expect("a stage part-way through its inbound chunk at 3 ms");
    let mut broken = state.clone();
    let stage = broken.host_states[slot].stages[position]
        .as_mut()
        .expect("a stage");
    stage.dependencies.inbound_bytes_received -= 1;
    refused(&broken, "disagree with the in-order frontiers");
}

/// A host pause can overlap a gated stage. The stage stays off the host's parked
/// list until it is released and a paused tick parks it.
#[test]
fn gated_stages_on_a_paused_host_stay_off_its_parked_list() {
    let image = lower("roce/roce_ring_allreduce_lossless.toml");
    let mut found = 0;
    for horizon_ns in (1..=60).map(|step| step * 50_000) {
        let state = checkpoint(&image, horizon_ns);
        validate(&state, Backend::Scalar)
            .unwrap_or_else(|error| panic!("checkpoint at {horizon_ns} ns: {error}"));
        for (slot, position, activated) in roce_stage_slots(&state) {
            let host = &state.host_states[slot];
            let Some(pfc) = host.pfc.as_deref() else {
                continue;
            };
            if activated || !pfc.is_paused(3) {
                continue;
            }
            found += 1;
            let mut listed = state.clone();
            listed.host_states[slot]
                .pfc
                .as_deref_mut()
                .expect("pause state")
                .waiting[3]
                .insert(position);
            refused(&listed, "those that wait for the card are");
        }
    }
    assert!(
        found > 0,
        "no checkpoint held a gated stage on a paused host"
    );
}
