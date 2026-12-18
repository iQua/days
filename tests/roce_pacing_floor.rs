//! RoCE pacing when a send closes the window with data left to send.
//! The pacer can park immediately, storing the next grid point as its floor in
//! `next_emission.departure_time_ns`. It keeps the tick if a variable-window controller
//! update is due by the floor or the retransmission deadline equals the floor.
//!
//! Non-stale feedback at or before the floor leaves the pacer parked if the window
//! still binds and no such update is due. Otherwise it re-arms at the floor on the
//! original grid. Later non-stale feedback restarts the pacer on a new grid at the
//! feedback instant. Even a stale CE echo can make a controller update due by the floor.

use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, EventKind, FlowGeneratorKind, GeneratorStatus, MechanismTransitionRecord,
    ObservationMode, PfcControlAction, RocePacerState, RoceSenderKind, RoceSenderRecord,
    RoceTransitionRecord, RunResult, SimulationImage, run_cpu_with_observations,
    run_scalar_with_observations, validate,
};
use tempfile::TempDir;

fn repo_path(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

fn lower_toml(name: &str, toml: &str) -> SimulationImage {
    let directory = TempDir::new().unwrap();
    let path = directory.path().join(name);
    fs::write(&path, toml).unwrap();
    compile_config(&path).unwrap_or_else(|error| panic!("{name} must lower: {error}"))
}

fn run_full(image: &SimulationImage) -> RunResult {
    run_scalar_with_observations(image, None, ObservationMode::Full).expect("fixture runs")
}

fn sender_rows(result: &RunResult) -> Vec<RoceSenderRecord> {
    result
        .diagnostics
        .as_ref()
        .expect("full observation")
        .mechanism_transitions
        .iter()
        .filter_map(|record| match record {
            MechanismTransitionRecord::Roce(RoceTransitionRecord::Sender(row)) => Some(*row),
            _ => None,
        })
        .collect()
}

fn resumed_from(image: &SimulationImage, prefix: &RunResult) -> SimulationImage {
    let mut resumed = image.clone();
    resumed.host_states.clone_from(&prefix.host_states);
    resumed.switch_states.clone_from(&prefix.switch_states);
    resumed.initial_packets.clone_from(&prefix.resident_packets);
    resumed.initial_events.clone_from(&prefix.pending_events);
    resumed
}

/// A minimal 2-host, 3-switch single-QP image (`edges = [[0, 1], [1, 2]]`, `hosts = [0, 2]`,
/// 1 Gbps links, 1,000 B packets, 64 B ACKs). Each direction is 4 hops (host -> sw -> sw -> sw
/// -> host), so unloaded RTT is `34_048 + 8 * propagation_ns` ns.
fn single_qp_toml(
    propagation_ns: u64,
    size_bytes: u64,
    pacing_interval_ns: u64,
    window_bytes: u64,
    rto_ns: u64,
    dcqcn_extra: Option<&str>,
) -> String {
    let (cc_block, roce_extra) = match dcqcn_extra {
        Some(extra) => (
            format!(
                r#"[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.00390625
ai_rate_gbps = 0.005
hai_rate_gbps = 0.05
pacing_interval_ns = {pacing_interval_ns}
{extra}
"#
            ),
            "",
        ),
        None => (
            format!(
                r#"[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.00390625
ai_rate_gbps = 0.005
hai_rate_gbps = 0.05
rp_timer_ns = 50000
pacing_interval_ns = {pacing_interval_ns}
"#
            ),
            "congestion_control = \"none\"\n",
        ),
    };
    let dcqcn_section = if dcqcn_extra.is_some() {
        cc_block
    } else {
        // The DCQCN block sets the pacing interval. Without ECN marks the rate stays at 1 Gbps.
        let _ = roce_extra;
        cc_block
    };
    format!(
        r#"seed = 42
edges = [[0, 1], [1, 2]]
hosts = [0, 2]
duration = 0.01

[switch]
port_rate = 1000000000
capacity = 1000
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = {propagation_ns}

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 2]]

[flow.traffic]
initial_delay = 0.0
size = {size_bytes}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}

{dcqcn_section}
[flow.traffic.roce]
retransmit_timeout_ns = {rto_ns}
window_bytes = {window_bytes}
"#
    )
}

/// In the minimal fixture and `configs/host_priority/roce_ack_first.toml`, closing sends park the
/// pacer and block the generator without scheduling a window-blocked tick.
#[test]
fn closing_send_parks_without_a_window_blocked_tick() {
    let minimal = lower_toml(
        "closing_send.toml",
        &single_qp_toml(0, 5_000, 8_000, 1_000, 0, None),
    );
    let rows = sender_rows(&run_full(&minimal));
    assert_eq!(
        rows.iter().filter(|row| row.window_blocked).count(),
        0,
        "minimal fixture must have zero window_blocked ticks"
    );
    let first = rows[0];
    assert_eq!(first.kind, RoceSenderKind::Tick);
    assert!(first.emitted.is_some(), "first tick emits PSN 0");
    assert_eq!(first.after.next_psn, 1_000);
    assert_eq!(first.after.pacer, RocePacerState::Parked);
    assert_eq!(first.after.next_tick_ns, None);
    assert_eq!(first.after.status, GeneratorStatus::Blocked);

    let ack_first = compile_config(repo_path("configs/host_priority/roce_ack_first.toml")).unwrap();
    let rows = sender_rows(&run_full(&ack_first));
    assert_eq!(
        rows.iter().filter(|row| row.window_blocked).count(),
        0,
        "roce_ack_first must have zero window_blocked ticks"
    );
    let closing_parks = rows
        .iter()
        .filter(|row| {
            row.kind == RoceSenderKind::Tick
                && row.emitted.is_some()
                && row.after.next_psn < row.total_bytes
                && row.after.next_psn - row.after.snd_una >= row.window_bytes
        })
        .collect::<Vec<_>>();
    assert!(!closing_parks.is_empty());
    for row in closing_parks {
        assert_eq!(row.after.pacer, RocePacerState::Parked, "{row:?}");
        assert_eq!(row.after.next_tick_ns, None, "{row:?}");
        assert_eq!(row.after.status, GeneratorStatus::Blocked, "{row:?}");
    }
}

/// An ACK that reopens the window before or exactly at the floor schedules the next send
/// at the floor and preserves the grid anchor.
#[test]
fn ack_before_and_at_floor_rearms_at_floor_without_reanchoring() {
    // Unloaded RTT is 34,048 ns.
    // Case A: floor = 40,000 ns -> ACK at 34,048 ns < 40,000 ns.
    let before_floor = lower_toml(
        "ack_before_floor.toml",
        &single_qp_toml(0, 4_000, 40_000, 1_000, 0, None),
    );
    let rows = sender_rows(&run_full(&before_floor));
    assert_eq!(rows.iter().filter(|row| row.window_blocked).count(), 0);
    // Row 0: tick at 0 emits PSN 0 and parks (floor = 40,000).
    assert_eq!(rows[0].key.time_ns, 0);
    assert_eq!(rows[0].after.pacer, RocePacerState::Parked);
    // Row 1: ACK at 34,048 re-arms at 40,000 without re-anchoring.
    assert_eq!(rows[1].kind, RoceSenderKind::Ack);
    assert_eq!(rows[1].key.time_ns, 34_048);
    assert_eq!(rows[1].before.pacer, RocePacerState::Parked);
    assert_eq!(rows[1].after.pacer, RocePacerState::Armed);
    assert_eq!(rows[1].after.next_tick_ns, Some(40_000));
    assert_eq!(rows[1].after.grid_anchor_ns, 0);
    // The tick at 40,000 ns sends PSN 1,000.
    assert_eq!(rows[2].kind, RoceSenderKind::Tick);
    assert_eq!(rows[2].key.time_ns, 40_000);
    assert_eq!(rows[2].emitted.unwrap().psn, 1_000);
    assert_eq!(rows[2].after.pacer, RocePacerState::Parked);

    // The ACK and the floor coincide at 34,048 ns.
    let at_floor = lower_toml(
        "ack_at_floor.toml",
        &single_qp_toml(0, 4_000, 34_048, 1_000, 0, None),
    );
    let rows = sender_rows(&run_full(&at_floor));
    assert_eq!(rows.iter().filter(|row| row.window_blocked).count(), 0);
    assert_eq!(rows[0].key.time_ns, 0);
    assert_eq!(rows[0].after.pacer, RocePacerState::Parked);
    assert_eq!(rows[1].kind, RoceSenderKind::Ack);
    assert_eq!(rows[1].key.time_ns, 34_048);
    assert_eq!(rows[1].before.pacer, RocePacerState::Parked);
    assert_eq!(rows[1].after.pacer, RocePacerState::Armed);
    assert_eq!(rows[1].after.next_tick_ns, Some(34_048));
    assert_eq!(
        rows[1].after.grid_anchor_ns, 0,
        "feedback exactly at the floor must not re-anchor the grid"
    );
    assert_eq!(rows[2].kind, RoceSenderKind::Tick);
    assert_eq!(rows[2].key.time_ns, 34_048);
    assert_eq!(rows[2].emitted.unwrap().psn, 1_000);
}

/// An ACK after the floor re-anchors the grid and schedules a tick at the ACK instant.
/// The pacer skips the blocked tick at the floor.
#[test]
fn ack_after_floor_restarts_and_reanchors_pacer() {
    // Unloaded RTT is 34,048 ns; pacing interval is 8,000 ns -> floor = 8,000 < 34,048.
    let after_floor = lower_toml(
        "ack_after_floor.toml",
        &single_qp_toml(0, 4_000, 8_000, 1_000, 0, None),
    );
    let rows = sender_rows(&run_full(&after_floor));
    assert_eq!(rows.iter().filter(|row| row.window_blocked).count(), 0);
    assert_eq!(rows[0].key.time_ns, 0);
    assert_eq!(rows[0].after.pacer, RocePacerState::Parked);
    assert_eq!(rows[1].kind, RoceSenderKind::Ack);
    assert_eq!(rows[1].key.time_ns, 34_048);
    assert_eq!(rows[1].before.pacer, RocePacerState::Parked);
    assert_eq!(rows[1].after.pacer, RocePacerState::Armed);
    assert_eq!(rows[1].after.next_tick_ns, Some(34_048));
    assert_eq!(rows[1].after.grid_anchor_ns, 34_048);
    assert_eq!(rows[2].kind, RoceSenderKind::Tick);
    assert_eq!(rows[2].key.time_ns, 34_048);
    assert_eq!(rows[2].emitted.unwrap().psn, 1_000);
    assert_eq!(rows[2].after.pacer, RocePacerState::Parked);
}

/// A timeout between a closing send and its floor restarts the pacer on the first grid
/// point strictly after the timeout, so the retransmission leaves at the floor.
#[test]
fn timeout_inside_interval_retransmits_at_floor() {
    // With a 34,048 ns RTT, the 5,000 ns timeout rewinds PSN 0 before the first ACK.
    // The pacer retransmits at 10,000 ns on the original grid.
    let image = lower_toml(
        "timeout_in_interval.toml",
        &single_qp_toml(0, 3_000, 10_000, 1_000, 5_000, None),
    );
    let rows = sender_rows(&run_full(&image));
    assert_eq!(rows[0].kind, RoceSenderKind::Tick);
    assert_eq!(rows[0].key.time_ns, 0);
    assert_eq!(rows[0].after.pacer, RocePacerState::Parked);
    assert_eq!(rows[0].after.rto_deadline_ns, Some(5_000));
    assert_eq!(rows[1].kind, RoceSenderKind::Timeout);
    assert_eq!(rows[1].key.time_ns, 5_000);
    assert_eq!(rows[1].before.pacer, RocePacerState::Parked);
    assert_eq!(rows[1].after.pacer, RocePacerState::Armed);
    assert_eq!(rows[1].after.next_tick_ns, Some(10_000));
    assert_eq!(rows[1].after.grid_anchor_ns, 0);
    assert_eq!(rows[2].kind, RoceSenderKind::Tick);
    assert_eq!(rows[2].key.time_ns, 10_000);
    let emission = rows[2].emitted.expect("retransmission at floor");
    assert_eq!(emission.psn, 0);
    assert!(emission.retransmission);
}

/// A closing send keeps the tick if the retransmission deadline equals the floor,
/// whether that send or an earlier one armed the deadline.
#[test]
fn timeout_deadline_at_floor_suppresses_park() {
    // Subcase A: the closing send itself arms the deadline at f (rto == pacing_interval == 10,000).
    let self_armed = lower_toml(
        "new_timeout_at_floor.toml",
        &single_qp_toml(0, 3_000, 10_000, 1_000, 10_000, None),
    );
    let rows = sender_rows(&run_full(&self_armed));
    assert_eq!(rows[0].key.time_ns, 0);
    assert_eq!(rows[0].after.rto_deadline_ns, Some(10_000));
    assert_eq!(
        rows[0].after.pacer,
        RocePacerState::Armed,
        "closing send whose own armed RTO equals the floor must stay armed"
    );
    assert_eq!(rows[0].after.next_tick_ns, Some(10_000));
    // Contrast: rto = 10,001 (!= floor 10,000) parks at t=0.
    let self_armed_off = lower_toml(
        "new_timeout_after_floor.toml",
        &single_qp_toml(0, 3_000, 10_000, 1_000, 10_001, None),
    );
    let off_rows = sender_rows(&run_full(&self_armed_off));
    assert_eq!(off_rows[0].after.pacer, RocePacerState::Parked);

    // Subcase B: a pre-existing deadline equals the closing send's floor.
    // The first send arms a timeout at 16,000 ns. With 10,000 ns propagation per hop
    // (RTT 114,048 ns), the send at 8,000 ns closes the 2,000 B window before any ACK
    // arrives. Its next tick coincides with the timeout.
    let pre_existing = lower_toml(
        "existing_timeout_at_floor.toml",
        &single_qp_toml(10_000, 4_000, 8_000, 2_000, 16_000, None),
    );
    let rows = sender_rows(&run_full(&pre_existing));
    assert_eq!(rows[0].key.time_ns, 0);
    assert_eq!(rows[0].after.rto_deadline_ns, Some(16_000));
    assert_eq!(rows[1].key.time_ns, 8_000);
    assert_eq!(rows[1].emitted.unwrap().psn, 1_000);
    assert_eq!(
        rows[1].after.pacer,
        RocePacerState::Armed,
        "closing send whose pre-existing RTO equals the floor must stay armed"
    );
    assert_eq!(rows[1].after.next_tick_ns, Some(16_000));
    // The timeout's smaller origin_seq makes it rewind first, so the tick at the same
    // instant retransmits PSN 0 at 16,000 ns.
    assert_eq!(rows[2].kind, RoceSenderKind::Timeout);
    assert_eq!(rows[2].key.time_ns, 16_000);
    assert_eq!(rows[3].kind, RoceSenderKind::Tick);
    assert_eq!(rows[3].key.time_ns, 16_000);
    assert_eq!(rows[3].emitted.unwrap().psn, 0);
    assert!(rows[3].emitted.unwrap().retransmission);
    // Contrast: rto = 16,001 (!= floor 16,000) parks at t=8,000.
    let pre_existing_off = lower_toml(
        "existing_timeout_after_floor.toml",
        &single_qp_toml(10_000, 4_000, 8_000, 2_000, 16_001, None),
    );
    let off_rows = sender_rows(&run_full(&pre_existing_off));
    assert_eq!(off_rows[1].after.pacer, RocePacerState::Parked);
}

/// A checkpoint between the closing send and the floor retains the parked pacer and
/// its on-grid floor without a pending `PacingTimer`. Scalar and CPU must resume exactly.
/// Validation rejects an off-grid floor.
#[test]
fn checkpoint_between_closing_send_and_floor_validates_and_resumes_exactly() {
    for (name, interval_ns, horizon_ns) in [
        ("checkpoint_ack_before_floor.toml", 40_000_u64, 1_000_u64),
        ("checkpoint_ack_after_floor.toml", 8_000_u64, 1_000_u64),
    ] {
        let image = lower_toml(name, &single_qp_toml(0, 5_000, interval_ns, 1_000, 0, None));
        let uninterrupted =
            run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
        let prefix =
            run_scalar_with_observations(&image, Some(horizon_ns), ObservationMode::Summary)
                .unwrap();
        let generator = prefix
            .host_states
            .iter()
            .flat_map(|state| &state.generators)
            .find(|generator| matches!(generator.kind, FlowGeneratorKind::Roce(_)))
            .expect("the queue pair");
        let FlowGeneratorKind::Roce(roce) = generator.kind else {
            unreachable!()
        };
        assert!(
            roce.window_parked && !roce.pacer_armed,
            "{name}: parked at closing send"
        );
        assert_eq!(generator.next_emission.departure_time_ns, interval_ns);
        assert_eq!(generator.next_emission.status, GeneratorStatus::Blocked);
        assert!(
            prefix
                .pending_events
                .iter()
                .all(|event| event.kind != EventKind::PacingTimer),
            "{name}: no pending PacingTimer while parked"
        );
        let resumed = resumed_from(&image, &prefix);
        validate(&resumed, Backend::Scalar).expect("checkpoint in (t_s, f) validates");
        let finished =
            run_scalar_with_observations(&resumed, None, ObservationMode::Summary).unwrap();
        assert_eq!(finished.host_states, uninterrupted.host_states, "{name}");
        assert_eq!(
            finished.switch_states, uninterrupted.switch_states,
            "{name}"
        );
        assert_eq!(
            finished.pending_events, uninterrupted.pending_events,
            "{name}"
        );
        for workers in [1, 2, 4] {
            let cpu = run_cpu_with_observations(
                &resumed,
                None,
                CpuConfig {
                    workers,
                    ..CpuConfig::default()
                },
                ObservationMode::Summary,
            )
            .unwrap();
            assert!(
                cpu.result == finished,
                "{name}: CPU with {workers} workers differs"
            );
        }
        // Shift the parked floor off the grid.
        let mut off_grid = resumed.clone();
        let generator = off_grid
            .host_states
            .iter_mut()
            .flat_map(|state| &mut state.generators)
            .find(|generator| matches!(generator.kind, FlowGeneratorKind::Roce(_)))
            .unwrap();
        generator.next_emission.departure_time_ns += 1;
        let error = validate(&off_grid, Backend::Scalar)
            .expect_err("off-grid floor must be rejected")
            .to_string();
        assert!(
            error.contains("grid") || error.contains("floor"),
            "{name}: unexpected validation error: {error}"
        );
    }
}

/// A PFC pause spans the floor of a window-parked pair. RESUME leaves it parked.
/// The reopening ACK arrives before the first grid point after RESUME, so the pair
/// sends at the ACK instant and moves its anchor there.
#[test]
fn pause_overlap_sends_at_reopening_ack() {
    // Two helper flows to host 0 trigger a class-3 pause on host 1. The victim's 1,000 B
    // send at 16 us fills its window and sets the floor at 51 us. Class 0 carries feedback.
    let toml = r#"seed = 42
edges = [[0, 1], [1, 2]]
hosts = [0, 1, 2]
duration = 0.01

[switch]
port_rate = 1000000000
capacity = 300
discipline = "FIFO"
drop = "TailDrop"

[link]
mode = "Pfc"
propagation_ns = 0

[link.pfc]
host_links = true
buffer_capacity = [0, 0, 0, 100000, 0, 0, 0, 0]
xoff = [0, 0, 0, 2000, 0, 0, 0, 0]
xon = [0, 0, 0, 1000, 0, 0, 0, 0]

# Helper on host 2 -> host 0: starts at t = 0 so sw1 -> sw0 is busy when host 1's packets arrive.
[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[2, 0]]

[flow.traffic]
initial_delay = 0.0
size = 6000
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
pacing_interval_ns = 8000

[flow.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 0

# Helper on host 1 -> host 0: starts at 16 us with the victim so 2,000 B queue in sw1's host-1
# ingress buffer, asserting PAUSE before the victim's floor (41 us) and releasing RESUME after it.
[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 0]]

[flow.traffic]
initial_delay = 0.000016
size = 3000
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
pacing_interval_ns = 8000

[flow.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 0

# Victim on host 1 -> host 0: closing send at t_s = 16,000 ns (window = 1,000 B), floor f = 51,000.
[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[1, 0]]

[flow.traffic]
initial_delay = 0.000016
size = 3000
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
pacing_interval_ns = 35000

[flow.traffic.roce]
retransmit_timeout_ns = 0
feedback_priority = 0
window_bytes = 1000
"#;
    let image = lower_toml("pause_across_floor.toml", toml);
    let result = run_full(&image);
    let records = &result
        .diagnostics
        .as_ref()
        .expect("full observation")
        .mechanism_transitions;
    // Identify the victim flow (the only flow with window_bytes = 1,000).
    let victim_rows = sender_rows(&result)
        .into_iter()
        .filter(|row| row.window_bytes == 1_000)
        .collect::<Vec<_>>();
    assert!(!victim_rows.is_empty());
    let victim_node = victim_rows[0].node;
    let victim_flow = victim_rows[0].flow;
    let interval = victim_rows[0].pacing_interval_ns;
    // Host-1 class-3 pause intervals: (pause_ns, resume_ns).
    let mut pauses = Vec::new();
    let mut active_start: Option<u64> = None;
    for record in records {
        if let MechanismTransitionRecord::PfcControl(control) = record {
            if control.node == victim_node && control.priority == 3 {
                match control.action {
                    PfcControlAction::Pause if active_start.is_none() => {
                        active_start = Some(control.key.time_ns);
                    }
                    PfcControlAction::Resume if control.after_controllers.is_empty() => {
                        if let Some(start) = active_start.take() {
                            pauses.push((start, control.key.time_ns));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    let first = victim_rows[0];
    let floor = first.key.time_ns + interval;
    let &(t_p, t_r) = pauses
        .iter()
        .find(|&&(p, r)| p <= floor && floor < r)
        .unwrap_or_else(|| {
            panic!("expected a host-1 class-3 pause straddling floor {floor}; pauses={pauses:?}, victim={victim_rows:#?}")
        });
    let anchor = first.before.grid_anchor_ns;
    let next_grid_time = anchor + ((t_r - anchor) / interval + 1) * interval;
    let ack = victim_rows
        .iter()
        .find(|row| row.kind == RoceSenderKind::Ack)
        .expect("reopening ACK");
    let t_a = ack.key.time_ns;
    assert!(
        t_r < t_a && t_a < next_grid_time,
        "expected pause={t_p} <= floor={floor} < resume={t_r} < ACK={t_a} < \
         next grid point={next_grid_time}, got {victim_rows:#?}"
    );
    // Only the ACK restarts the victim.
    assert!(
        victim_rows
            .iter()
            .all(|row| row.kind != RoceSenderKind::Resume),
        "window-parked victim must not be restarted by RESUME: {victim_rows:#?}"
    );
    assert_eq!(first.after.pacer, RocePacerState::Parked);
    assert_eq!(ack.before.pacer, RocePacerState::Parked);
    assert_eq!(ack.after.pacer, RocePacerState::Armed);
    assert_eq!(ack.after.next_tick_ns, Some(t_a));
    assert_eq!(ack.after.grid_anchor_ns, t_a);
    let second_send = victim_rows
        .iter()
        .find(|row| row.kind == RoceSenderKind::Tick && row.key > ack.key)
        .expect("second send");
    assert_eq!(
        second_send.key.time_ns, t_a,
        "second send must leave at ACK time {t_a}, before the next grid point {next_grid_time}"
    );
    assert_eq!(second_send.emitted.unwrap().psn, 1_000);
    // Check CPU parity with the pause spanning the floor.
    for workers in [1, 2, 4] {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap();
        assert!(
            cpu.result == result,
            "paused flow {victim_flow:?} differs from Scalar on CPU with {workers} workers"
        );
    }
}

/// A variable-window pair needs a tick at the floor if a controller update is due by then.
/// Check the deadline both at the closing send and after a CE echo changes the schedule.
#[test]
fn pacing_floor_rechecks_controller_deadline_after_feedback() {
    // Every data packet is marked. The first ACK arrives at 34,048 ns, before the 50,000 ns
    // pacing tick. Retransmission timeouts are disabled.
    let toml = r#"seed = 42
edges = [[0, 1], [1, 2]]
hosts = [0, 2]
duration = 0.01

[switch]
port_rate = 1000000000
capacity = 1000
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 1000000
ecn = { kmin_bytes = 1, kmax_bytes = 1, pmax = 1 }

[link]
propagation_ns = 0

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 2]]

[flow.traffic]
initial_delay = 0.0
size = 6000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.5
ai_rate_gbps = 0.25
hai_rate_gbps = 0.25
alpha_resume_interval_ns = 1000
rate_decrease_interval_ns = 1000
rp_timer_ns = 5000
pacing_interval_ns = 50000

[flow.traffic.roce]
retransmit_timeout_ns = 0
window_bytes = 1000
variable_window = true
"#;
    let image = lower_toml("controller_due_by_floor.toml", toml);
    let result = run_full(&image);
    let rows = sender_rows(&result);
    // The first send parks with no controller deadline. The CE echo schedules a decrease,
    // followed by rate recovery. At the second send an update is due by 100,000 ns, so
    // the pacer keeps the tick even though the 1,000 B packet fills the window.
    assert_eq!(rows[0].key.time_ns, 0);
    assert_eq!(rows[0].after.pacer, RocePacerState::Parked);
    let tick_50k = rows
        .iter()
        .find(|row| row.kind == RoceSenderKind::Tick && row.key.time_ns == 50_000)
        .expect("tick at 50,000");
    assert!(tick_50k.emitted.is_some());
    assert_eq!(
        tick_50k.after.pacer,
        RocePacerState::Armed,
        "variable-window closing send with controller instant due by floor must stay armed"
    );
    assert_eq!(tick_50k.after.next_tick_ns, Some(100_000));

    // A 20,000 ns timeout causes a retransmission at 30,000 ns. The original packet
    // crosses an empty queue below the 1,001 B marking threshold. Traffic from hosts 3
    // and 4 contends with the retransmission at switch 1, marking the second copy.
    // The original ACK advances the window before the duplicate ACK echoes CE.
    let stale_recheck_toml = r#"seed = 42
edges = [[0, 1], [1, 2], [1, 3], [1, 4]]
hosts = [0, 2, 3, 4]
duration = 0.01

[switch]
port_rate = 1000000000
capacity = 1000
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 1000000
ecn = { kmin_bytes = 1001, kmax_bytes = 1001, pmax = 1 }

[link]
propagation_ns = 0

[[flow]]
flow_type = "RoCE"
priority = 3
graph = [[0, 2]]

[flow.traffic]
initial_delay = 0.0
size = 4000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[flow.traffic.dcqcn]
rate_gbps = 1.0
min_rate_gbps = 0.01
max_rate_gbps = 1.0
g = 0.5
ai_rate_gbps = 0.25
hai_rate_gbps = 0.25
alpha_resume_interval_ns = 1000
rate_decrease_interval_ns = 1000
rp_timer_ns = 1000
pacing_interval_ns = 30000

[flow.traffic.roce]
retransmit_timeout_ns = 20000
window_bytes = 1000
variable_window = true

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[3, 2]]

[flow.traffic]
initial_delay = 0.000028
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }

[[flow]]
flow_type = "PacketDistribution"
priority = 0
graph = [[4, 2]]

[flow.traffic]
initial_delay = 0.000028
size = 1000
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 1000, high = 1000 }
"#;
    let recheck_image = lower_toml("stale_ack_rate_decrease.toml", stale_recheck_toml);
    let recheck_result = run_full(&recheck_image);
    let recheck_rows = sender_rows(&recheck_result);
    // The duplicate ACK cannot advance snd_una. Its CE echo makes a decrease due by the
    // parked floor, so the sender re-arms on the original grid after processing the echo.
    let recheck_ack = recheck_rows.iter().find(|row| {
        row.kind == RoceSenderKind::Ack
            && row.input_acknowledgment == Some(row.before.snd_una)
            && row.input_ce_echo == Some(true)
            && row.before.pacer == RocePacerState::Parked
    });
    let ack = recheck_ack.unwrap_or_else(|| {
        panic!("expected a stale CE-echoing ACK while parked: {recheck_rows:#?}")
    });
    assert_eq!(
        ack.after.pacer,
        RocePacerState::Armed,
        "post-on_feedback due-recheck must re-arm at the floor: {ack:?}"
    );
    assert_eq!(ack.after.grid_anchor_ns, ack.before.grid_anchor_ns);
    assert!(ack.after.next_tick_ns.unwrap() >= ack.key.time_ns);
    // Also verify CPU matches Scalar on both due-guard images.
    for (label, img, expected) in [
        ("due_guard", &image, &result),
        ("post_on_feedback", &recheck_image, &recheck_result),
    ] {
        for workers in [1, 2] {
            let cpu = run_cpu_with_observations(
                img,
                None,
                CpuConfig {
                    workers,
                    ..CpuConfig::default()
                },
                ObservationMode::Full,
            )
            .unwrap();
            assert!(
                cpu.result == *expected,
                "{label}: CPU with {workers} workers differs"
            );
        }
    }
}

/// With a fixed window, an early ACK that leaves the window full keeps the pacer parked
/// without scheduling a tick or moving the grid anchor.
#[test]
fn still_bound_ack_before_floor_stays_parked() {
    // Lower a 3-packet-window image, run to horizon 25,000 (PSNs 0, 1000, 2000 sent at 0, 10k,
    // 20k; ACK 1000 in flight arriving at 34,048 ns), then build a valid window-parked checkpoint
    // with window_bytes = 1,000 and floor = 40,000 ns (on the 10k grid).
    let base = lower_toml(
        "still_window_bound_base.toml",
        &single_qp_toml(0, 5_000, 10_000, 3_000, 0, None),
    );
    let prefix =
        run_scalar_with_observations(&base, Some(25_000), ObservationMode::Summary).unwrap();
    let mut checkpoint = resumed_from(&base, &prefix);
    let generator = checkpoint
        .host_states
        .iter_mut()
        .flat_map(|state| &mut state.generators)
        .find(|generator| matches!(generator.kind, FlowGeneratorKind::Roce(_)))
        .unwrap();
    let FlowGeneratorKind::Roce(mut roce) = generator.kind else {
        unreachable!()
    };
    assert_eq!((roce.next_psn, roce.snd_una), (3_000, 0));
    roce.window_bytes = 1_000;
    roce.pacer_armed = false;
    roce.window_parked = true;
    generator.next_emission.departure_time_ns = 40_000;
    generator.next_emission.status = GeneratorStatus::Blocked;
    generator.kind = FlowGeneratorKind::Roce(roce);
    checkpoint
        .initial_events
        .retain(|event| event.kind != EventKind::PacingTimer);
    validate(&checkpoint, Backend::Scalar).expect("checkpoint with a full send window validates");
    let result = run_full(&checkpoint);
    let rows = sender_rows(&result);
    // At 34,048 ns, ACK 1,000 leaves 2,000 B in flight against the 1,000 B window.
    assert_eq!(rows[0].kind, RoceSenderKind::Ack);
    assert_eq!(rows[0].key.time_ns, 34_048);
    assert_eq!(rows[0].before.pacer, RocePacerState::Parked);
    assert_eq!(rows[0].after.snd_una, 1_000);
    assert_eq!(rows[0].after.pacer, RocePacerState::Parked);
    assert_eq!(rows[0].after.next_tick_ns, None);
    assert_eq!(rows[0].after.grid_anchor_ns, 0);
    // ACK 2,000 arrives after the 40,000 ns floor and re-anchors the grid at 44,048 ns.
    assert_eq!(rows[1].kind, RoceSenderKind::Ack);
    assert_eq!(rows[1].key.time_ns, 44_048);
    assert_eq!(rows[1].after.pacer, RocePacerState::Armed);
    assert_eq!(rows[1].after.next_tick_ns, Some(44_048));
    assert_eq!(rows[1].after.grid_anchor_ns, 44_048);
    for workers in [1, 2] {
        let cpu = run_cpu_with_observations(
            &checkpoint,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap();
        assert!(
            cpu.result == result,
            "CPU with {workers} workers differs from Scalar after the early ACK"
        );
    }
}
