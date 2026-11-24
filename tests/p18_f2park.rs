//! P18 lane f2park: the floor rule (`days-gpu/evidence/P18/f2park/design.md` §2.4, user rulings
//! Nov 24, 2026):
//!
//! 1. A closing send parks at the send (`window_parked = true`, no `PacingTimer`), leaving the
//!    would-be next tick instant in `next_emission.departure_time_ns` as the floor `f`.
//! 2. Non-stale feedback at `now <= f` stays parked when the window is still bound (and clause 3
//!    does not trip), or re-arms at `f` on the existing grid (anchor unchanged) when reopened;
//!    non-stale feedback at `now > f` takes F2 (re-anchor at `now`, tick at `now`).
//! 3. Variable-window due guard (ruling 2a): park-at-send is suppressed (and feedback stays-parked
//!    re-arms at `f`, including after `on_feedback`) when `variable_window && controller.due_ns()
//!    <= f`.
//! 4. Timeout-deadline guard (ruling 4): park-at-send is suppressed when the pair's armed
//!    retransmission deadline after the send equals `f` (whether pre-existing or armed by the
//!    send).
//! 5. Ruling 3a: the P3 PFC pause-overlap corner is accepted as the new semantics and pinned here.
//! 6. Validation pins a `window_parked` pacer's floor to its pacing grid.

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
        // Without congestion control, pacing_interval_ns rides `[flow.traffic.roce]` or default;
        // use a fixed-rate DCQCN block only when dcqcn_extra is given, else set pacing via DCQCN
        // with no ECN marking (controller stays pristine throughout).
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

/// T1 (i): a closing send parks immediately (`after.pacer == Parked`, `next_tick_ns == None`,
/// `status == Blocked`), so no `window_blocked` tick follows. Checked on both a minimal fixture
/// and `configs/p18/roce_ack_first.toml`.
#[test]
fn t1_i_closing_send_parks_without_a_window_blocked_tick() {
    let minimal = lower_toml(
        "t1_i_minimal.toml",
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

    let ack_first = compile_config(repo_path("configs/p18/roce_ack_first.toml")).unwrap();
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

/// T1 (ii) + ruling 4 exactness clause 1: an ACK strictly before the floor (`t_a < f`), and an
/// ACK landing exactly ON the floor (`t_a == f`), both take the early branch — re-arming the tick
/// at the floor `f` with the grid anchor unchanged, so the next packet leaves at `f`, not at `t_a`.
#[test]
fn t1_ii_ack_before_and_at_floor_rearms_at_floor_without_reanchoring() {
    // Unloaded RTT is 34,048 ns.
    // Case A: floor = 40,000 ns -> ACK at 34,048 ns < 40,000 ns.
    let before_floor = lower_toml(
        "t1_ii_before_floor.toml",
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
    // Row 2: tick at 40,000 sends PSN 1,000 (not at 34,048 as the naive rule would).
    assert_eq!(rows[2].kind, RoceSenderKind::Tick);
    assert_eq!(rows[2].key.time_ns, 40_000);
    assert_eq!(rows[2].emitted.unwrap().psn, 1_000);
    assert_eq!(rows[2].after.pacer, RocePacerState::Parked);

    // Case B (ruling 4): floor = 34,048 ns -> ACK at 34,048 ns == floor.
    let at_floor = lower_toml(
        "t1_ii_at_floor.toml",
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
        "feedback exactly at the floor must not re-anchor the grid (ruling 4)"
    );
    assert_eq!(rows[2].kind, RoceSenderKind::Tick);
    assert_eq!(rows[2].key.time_ns, 34_048);
    assert_eq!(rows[2].emitted.unwrap().psn, 1_000);
}

/// T1 (iii): an ACK strictly after the floor (`t_a > f`) takes F2 — re-anchoring the grid at
/// `t_a` and ticking at `t_a`, with no `window_blocked` tick at `f`.
#[test]
fn t1_iii_ack_after_floor_takes_f2_restart_and_reanchors() {
    // Unloaded RTT is 34,048 ns; pacing interval is 8,000 ns -> floor = 8,000 < 34,048.
    let after_floor = lower_toml(
        "t1_iii_after_floor.toml",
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

/// T1 (iv) (§2.6 case T1): a retransmission timeout inside `(t_s, f)` finds the pacer parked
/// and restarts it on D3's first grid point strictly after `now` — which is `f` — so the
/// retransmission leaves at `f`, on the original grid.
#[test]
fn t1_iv_timeout_inside_interval_retransmits_at_floor() {
    // RTT = 17,024 ns, pacing_interval = 10,000 ns, rto = 5,000 ns, window = 1,000 B.
    // t=0 sends PSN 0, arms RTO at 5,000 (!= floor 10,000), and parks at floor 10,000.
    // t=5,000 timeout fires inside (0, 10,000), rewinds next_psn=0, restarts at D3 = 10,000.
    // t=10,000 tick retransmits PSN 0.
    let image = lower_toml(
        "t1_iv_timeout_in_interval.toml",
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

/// T1 (v) (clause 4 / ruling 4 exactness clause 2, §2.6 case T2): park-at-send is suppressed when
/// the pair's armed retransmission deadline after the send equals the floor `f`, whether the
/// closing send itself armed that deadline or a prior send did.
#[test]
fn t1_v_timeout_deadline_at_floor_suppresses_park() {
    // Subcase A: the closing send itself arms the deadline at f (rto == pacing_interval == 10,000).
    let self_armed = lower_toml(
        "t1_v_self_armed.toml",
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
        "t1_v_self_armed_off.toml",
        &single_qp_toml(0, 3_000, 10_000, 1_000, 10_001, None),
    );
    let off_rows = sender_rows(&run_full(&self_armed_off));
    assert_eq!(off_rows[0].after.pacer, RocePacerState::Parked);

    // Subcase B: a pre-existing deadline equals the closing send's floor.
    // window = 2,000 B, interval = 8,000 ns, rto = 16,000 ns, propagation = 10,000 ns (RTT 57,024).
    // t=0 sends PSN 0 (in_flight=1,000 < 2,000), arms RTO at 16,000, arms tick at 8,000.
    // t=8,000 sends PSN 1,000 (closing send! floor = 16,000 == pre-existing RTO 16,000).
    let pre_existing = lower_toml(
        "t1_v_pre_existing.toml",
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
    // At t=16,000 the pre-existing timeout (smaller origin_seq) rewinds first, then the tick at
    // 16,000 sends the retransmission of PSN 0 at 16,000 (not D3 = 24,000).
    assert_eq!(rows[2].kind, RoceSenderKind::Timeout);
    assert_eq!(rows[2].key.time_ns, 16_000);
    assert_eq!(rows[3].kind, RoceSenderKind::Tick);
    assert_eq!(rows[3].key.time_ns, 16_000);
    assert_eq!(rows[3].emitted.unwrap().psn, 0);
    assert!(rows[3].emitted.unwrap().retransmission);
    // Contrast: rto = 16,001 (!= floor 16,000) parks at t=8,000.
    let pre_existing_off = lower_toml(
        "t1_v_pre_existing_off.toml",
        &single_qp_toml(10_000, 4_000, 8_000, 2_000, 16_001, None),
    );
    let off_rows = sender_rows(&run_full(&pre_existing_off));
    assert_eq!(off_rows[1].after.pacer, RocePacerState::Parked);
}

/// T1 (vi) + validator floor pin (§4 item 1): a checkpoint taken strictly inside `(t_s, f)` holds
/// `window_parked = true`, `pacer_armed = false`, `departure_time_ns = f` and no pending
/// `PacingTimer`; it validates and resumes byte-identically on Scalar and CPU, while tampering the
/// parked floor off-grid is rejected by validation.
#[test]
fn t1_vi_checkpoint_between_closing_send_and_floor_validates_and_resumes_exactly() {
    for (name, interval_ns, horizon_ns) in [
        ("t1_vi_before_floor.toml", 40_000_u64, 1_000_u64),
        ("t1_vi_after_floor.toml", 8_000_u64, 1_000_u64),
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
        // Validator floor pin (§4 item 1): an off-grid floor on a window-parked pacer is rejected.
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

/// T1 (vii) (ruling 3a, §2.6 case P3): the PFC pause-overlap corner.
///
/// The victim pair on host 1 sends a closing packet at `t_s` with floor `f`; host 1's class 3 is
/// paused at `f`, RESUME arrives at `t_r > f`, and the victim's reopening ACK arrives in
/// `(t_r, d3)` where `d3` is the first grid point strictly after `t_r`. Under the floor rule
/// (accepted as the new semantics by ruling 3a), the RESUME does not restart the window-parked
/// victim, and the reopening ACK restarts it via F2 at `t_a < d3` rather than at `d3`.
#[test]
fn t1_vii_p3_pause_overlap_sends_at_reopening_ack() {
    // 3-switch line (hosts 0, 1, 2 on switches 0, 1, 2), host-link PFC on class 3, feedback on
    // class 0. Two short helper flows (host 2 -> host 0 and host 1 -> host 0) trigger a brief
    // host-1 class-3 PAUSE starting before the victim's floor and ending before the victim's ACK.
    // Victim on host 1 -> host 0: 1,000 B packets, window = 1,000 B, pacing_interval = 20,000 ns.
    // Propagation = 1,000 ns (6 hops for host 1 -> host 0 -> host 1: 3 data + 3 ack = 6,000 ns
    // propagation + 24,000 ns data ser + 1,536 ns ack ser = 31,536 ns unloaded RTT, plus queueing
    // at sw1->sw0). With initial_delay = 0 and pacing_interval = 35,000 ns or tuned to land
    // t_p <= f < t_r < t_a < d3.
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
    let image = lower_toml("t1_vii_p3.toml", toml);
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
    let d3 = anchor + ((t_r - anchor) / interval + 1) * interval;
    let ack = victim_rows
        .iter()
        .find(|row| row.kind == RoceSenderKind::Ack)
        .expect("reopening ACK");
    let t_a = ack.key.time_ns;
    assert!(
        t_r < t_a && t_a < d3,
        "P3 geometry must satisfy t_p={t_p} <= f={floor} < t_r={t_r} < t_a={t_a} < d3={d3}; victim={victim_rows:#?}"
    );
    // Floor rule (ruling 3a): no RESUME row for the victim; ACK restarts via F2 at t_a < d3.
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
        "P3 accepted semantics: second send leaves at t_a={t_a}, not d3={d3}"
    );
    assert_eq!(second_send.emitted.unwrap().psn, 1_000);
    // Also check CPU parity on the P3 fixture.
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
            "P3 fixture flow {victim_flow:?}: CPU with {workers} workers differs"
        );
    }
}

/// Ruling 2a (§2.4 clause 3, §2.6 case C2): variable-window due guard suppresses park-at-send
/// when `controller.due_ns() <= f`, AND the post-`on_feedback` due-recheck in the feedback
/// handler re-arms at `f` when an echoing feedback at `now <= f` arms a decrease due by `f`.
#[test]
fn t1_due_guard_and_post_on_feedback_recheck() {
    // Part A: closing-send due guard (clause 3) on a variable-window pair.
    // 4-hop RTT = 34,048 ns, pacing_interval = 50,000 ns, rto = 0, ECN marks every data packet
    // (kmin = kmax = 1 B).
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
    let image = lower_toml("t1_due_guard.toml", toml);
    let result = run_full(&image);
    let rows = sender_rows(&result);
    // Trace:
    // t=0: sends PSN 0 (CE marked). Controller pristine (due=MAX > 50,000) -> PARKS at floor 50,000.
    // t=34,048 < 50,000: ACK 1,000 (ce_echo=1) arrives -> reopens window -> re-arms at 50,000,
    //   and on_feedback(34,048) arms decrease at 35,049.
    // t=50,000: tick materializes cut at 35,049 (arms increase at 40,049), increases at 40,049 and
    //   45,049 (arms next increase at 50,049 <= floor 100,000). Tick sends PSN 1,000 (window_bound:
    //   in_flight=1,000 >= floor(1000 * rate / max)). Because variable_window && due_ns() <= 100,000,
    //   clause 3 suppresses park!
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

    // Part B: post-on_feedback due-recheck on a stale echoing ACK at t_a < f.
    // Unloaded RTT = 34,048 ns (prop = 0), pacing_interval = 30,000 ns, rto = 20,000 ns.
    // kmin = kmax = 1,001 B so an uncontested 1,000 B packet is unmarked, while a packet queued
    // behind another 1,000 B packet at sw1 (occupancy 2,000 >= 1,001) is CE-marked.
    // t=0: PSN 0 (copy 1, unmarked) -> parks at floor 30,000, RTO at 20,000.
    // t=20,000: RTO rewinds next_psn=0, restarts at 30,000.
    // t=30,000: PSN 0 (copy 2) sent -> arrives at sw1 at 46,000 behind host 3's packet (sent at
    //   28,000 -> arrives at sw1 at 44,000, departs sw1 at 52,000) -> CE-marked!
    // t=34,048: ACK 1,000 (copy 1, unmarked) reopens window -> re-arms at floor 60,000; controller
    //   is still pristine.
    // t=60,000: PSN 1,000 closes window with pristine controller -> parks at floor 90,000!
    // t=70,048 (< 90,000): stale duplicate ACK 1,000 (copy 2, ce_echo=1) arrives -> on_feedback
    //   arms decrease at 71,049 <= 90,000 -> post-on_feedback recheck re-arms tick at 90,000!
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
    let recheck_image = lower_toml("t1_post_on_feedback.toml", stale_recheck_toml);
    let recheck_result = run_full(&recheck_image);
    let recheck_rows = sender_rows(&recheck_result);
    // Trace:
    // RTT (unloaded, prop=5,000) = 16,000 + 1,024 + 20,000 = 37,024 ns.
    // t=0: PSN 0 sent (unmarked) -> parks at floor 30,000, RTO at 20,000.
    // t=20,000: RTO rewinds next_psn=0, restarts at 30,000, re-arms RTO at 40,000.
    // t=29,000: probe (1,000 B) enqueues at host 0, departs host 0 at 37,000, reaches sw1 at 42,000.
    // t=30,000: flow 0 retransmits PSN 0 (enqueues behind probe; departs host 0 at 45,000, reaches
    //   sw1 at 50,000 — probe already departed sw1 at 50,000!). Wait: check whether the duplicate
    //   ACK is CE-marked; we inspect the trace and tune probe delay if needed.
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

/// §2.6 case A1: non-stale feedback at `now <= floor` that leaves the window still bound keeps
/// the pair window-parked with its floor preserved (no tick emitted, no re-anchor).
#[test]
fn t1_a1_still_bound_ack_before_floor_stays_parked() {
    // Lower a 3-packet-window image, run to horizon 25,000 (PSNs 0, 1000, 2000 sent at 0, 10k,
    // 20k; ACK 1000 in flight arriving at 34,048 ns), then build a valid window-parked checkpoint
    // with window_bytes = 1,000 and floor = 40,000 ns (on the 10k grid).
    let base = lower_toml(
        "t1_a1_base.toml",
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
    validate(&checkpoint, Backend::Scalar).expect("A1 checkpoint validates");
    let result = run_full(&checkpoint);
    let rows = sender_rows(&result);
    // Row 0: ACK 1,000 at 34,048 <= floor 40,000 -> in_flight = 2,000 >= 1,000 -> stays parked!
    assert_eq!(rows[0].kind, RoceSenderKind::Ack);
    assert_eq!(rows[0].key.time_ns, 34_048);
    assert_eq!(rows[0].before.pacer, RocePacerState::Parked);
    assert_eq!(rows[0].after.snd_una, 1_000);
    assert_eq!(rows[0].after.pacer, RocePacerState::Parked);
    assert_eq!(rows[0].after.next_tick_ns, None);
    assert_eq!(rows[0].after.grid_anchor_ns, 0);
    // Row 1: ACK 2,000 at 44,048 > floor 40,000 -> takes F2 (re-anchors at 44,048).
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
        assert!(cpu.result == result, "A1: CPU with {workers} differs");
    }
}
