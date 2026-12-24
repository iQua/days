//! Validate host egress pause state in the lossless incast fixture.
//!
//! Each PFC-controlled host link needs pause state. Only switches monitoring that link
//! can pause it. The sets of the card hold exactly the pairs that wait for it.
//! Scalar and CPU revalidate mid-pause checkpoints. Scalar must reject each mutation.

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Backend, FlowGeneratorKind, HostPfcState, NodeId, ObservationMode, SimulationImage,
    run_scalar_with_observations, validate,
};

const FIXTURE: &str = "configs/host_pfc/host_pfc_incast_lossless.toml";

fn lower(text_edit: Option<(&str, &str)>) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURE);
    let Some((from, to)) = text_edit else {
        return compile_config(&path).expect("the host-PFC fixture lowers");
    };
    let text = std::fs::read_to_string(&path).expect("read the host-PFC fixture");
    assert_eq!(text.matches(from).count(), 1, "{from:?}");
    let edited = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("host_pfc_validation_{}.toml", std::process::id()));
    std::fs::write(&edited, text.replace(from, to)).expect("write the edited fixture");
    let image = compile_config(&edited).expect("the edited fixture lowers");
    let _ = std::fs::remove_file(&edited);
    image
}

/// The image's state after a Scalar run up to `horizon_ns`, as a continuation image.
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
    assert!(error.contains(needle), "{error}");
}

fn host_pfc_mut(image: &mut SimulationImage, host: usize) -> &mut HostPfcState {
    image.host_states[host]
        .pfc
        .as_deref_mut()
        .expect("the host owns egress pause state")
}

/// Every backend accepts host-link PFC. Devices store host rows in the PFC region.
#[test]
fn the_lowered_image_validates_on_every_backend() {
    let image = lower(None);
    assert!(image.host_states.iter().all(|state| state.pfc.is_some()));
    validate(&image, Backend::Scalar).expect("Scalar accepts host-link PFC");
    validate(&image, Backend::Cpu { workers: 4 }).expect("CPU accepts host-link PFC");
    for backend in [Backend::Metal, Backend::Cuda] {
        validate(&image, backend)
            .unwrap_or_else(|error| panic!("{backend:?} accepts host-link PFC: {error}"));
    }
}

#[test]
fn a_host_with_senders_owns_the_state_of_its_card() {
    let mut missing = lower(None);
    missing.host_states[1].pfc = None;
    refused(&missing, "has RoCE senders but no state of its card");

    let mut missing = lower(Some(("\nhost_links = true\n", "\nhost_links = false\n")));
    validate(&missing, Backend::Scalar).expect("switch-only PFC validates");
    missing.host_states[1].pfc = None;
    refused(&missing, "has RoCE senders but no state of its card");
}

/// Checkpoints mid-run revalidate; the pause state and the waiting senders are pinned.
#[test]
fn mid_pause_checkpoints_revalidate_and_pin_the_waiting_senders() {
    let image = lower(None);
    let mut paused_checkpoints = 0;
    let mut parked_checkpoints = 0;
    for horizon_ns in (1..=40).map(|step| step * 250_000) {
        let state = checkpoint(&image, horizon_ns);
        validate(&state, Backend::Scalar)
            .unwrap_or_else(|error| panic!("checkpoint at {horizon_ns} ns: {error}"));
        validate(&state, Backend::Cpu { workers: 2 })
            .unwrap_or_else(|error| panic!("checkpoint at {horizon_ns} ns: {error}"));
        let Some((host, pfc)) = state
            .host_states
            .iter()
            .enumerate()
            .find_map(|(host, state)| {
                state
                    .pfc
                    .as_deref()
                    .filter(|pfc| (0..8).any(|class| pfc.is_paused(class)))
                    .map(|pfc| (host, pfc.clone()))
            })
        else {
            continue;
        };
        paused_checkpoints += 1;
        let class = (0..8).find(|class| pfc.is_paused(*class)).expect("paused");

        // A controller that does not monitor the host's link.
        let mut undeclared = state.clone();
        host_pfc_mut(&mut undeclared, host).paused_by_controller[class].insert(NodeId(u64::MAX));
        refused(&undeclared, "undeclared controller");

        if let Some(position) = pfc.waiting[class].first().copied() {
            parked_checkpoints += 1;
            // A waiting queue pair that the card does not know would never send.
            let mut dropped = state.clone();
            host_pfc_mut(&mut dropped, host).waiting[class].remove(&position);
            refused(&dropped, "waiting senders");
            // A waiting queue pair in the set of another class.
            let mut misfiled = state.clone();
            host_pfc_mut(&mut misfiled, host).waiting[class].remove(&position);
            host_pfc_mut(&mut misfiled, host).waiting[(class + 1) % 8].insert(position);
            refused(&misfiled, "waiting senders");
            // A queue pair in the set that has a tick.
            let mut armed = state.clone();
            if let FlowGeneratorKind::Roce(roce) =
                &mut armed.host_states[host].generators[position].kind
            {
                roce.pacer_armed = true;
            }
            assert!(validate(&armed, Backend::Scalar).is_err());
        }
    }
    assert!(paused_checkpoints > 0, "no checkpoint caught a host pause");
    assert!(
        parked_checkpoints > 0,
        "no checkpoint caught a waiting queue pair"
    );
}

/// A reply or a timeout can change what a waiting sender may do. The multi-pair fixture with TCP on
/// the paused class has such replies during pauses: every checkpoint around one is valid.
#[test]
fn checkpoints_around_replies_to_waiting_senders_revalidate() {
    use days_executor::{
        MechanismTransitionRecord, RocePacerState, RoceSenderKind, RoceTransitionRecord,
    };
    let image = compile_config(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/host_pfc/host_pfc_multi_qp_tcp.toml"),
    )
    .expect("the multi-pair fixture lowers");
    let full = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("the Scalar run succeeds");
    let times = full
        .diagnostics
        .as_ref()
        .expect("full observation")
        .mechanism_transitions
        .iter()
        .filter_map(|record| match record {
            MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(sender))
                if sender.kind != RoceSenderKind::Frame
                    && sender.before.pacer == RocePacerState::Waiting =>
            {
                Some(sender.key.time_ns)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert!(!times.is_empty(), "no reply to a waiting sender");
    for time in times.iter().step_by(times.len().div_ceil(40)) {
        for horizon_ns in [*time, time + 1] {
            let state = checkpoint(&image, horizon_ns);
            for backend in [Backend::Scalar, Backend::Cpu { workers: 2 }] {
                validate(&state, backend)
                    .unwrap_or_else(|error| panic!("checkpoint at {horizon_ns} ns: {error}"));
            }
        }
    }
}
