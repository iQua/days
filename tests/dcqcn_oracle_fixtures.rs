//! Compare the executor's lazy DCQCN controller with the eager oracle in
//! `executor/tests/support/dcqcn_oracle.rs`, which applies each alpha tick as it fires.
//!
//! Replay each flow in event order. Fire timers strictly before the row's bound, then apply
//! any feedback. The entire controller state must agree after feedback and at the freeze.
//! Between those points, the executor can defer alpha updates, so compare the rate state.

#[path = "../executor/tests/support/dcqcn_oracle.rs"]
mod oracle;

use std::collections::BTreeMap;
use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    DcqcnController, DcqcnTransitionKind, DcqcnTransitionRecord, FlowId, MechanismTransitionRecord,
    ObservationMode, run_scalar_with_observations,
};
use oracle::{EagerDcqcn, rate_state_matches};

/// DCQCN and queue-pair fixtures for the controller oracle.
/// A separate release-only test covers the 64-pair HPCC incast.
const FIXTURES: [&str; 31] = [
    "dcqcn/dcqcn_10s_zero_xoff.toml",
    "dcqcn/dcqcn_1s_zero_xoff.toml",
    "dcqcn/dcqcn_2s_zero_xoff.toml",
    "dcqcn/dcqcn_multi_zero_xoff.toml",
    "dcqcn/dcqcn_simple_zero_xoff.toml",
    "dcqcn/dcqcn_single_flow.toml",
    "dcqcn/dcqcn_single_flow_pfc.toml",
    "dcqcn/leanguard_dcqcn_zero_xoff.toml",
    "host_pfc/host_pfc_bidir_drr.toml",
    "host_pfc/host_pfc_bidir_wrr.toml",
    "host_pfc/host_pfc_incast_lossless.toml",
    "host_pfc/host_pfc_multi_qp_tcp.toml",
    "roce/roce_allgather_compute_lossy.toml",
    "roce/roce_allgather_lossless.toml",
    "roce/roce_cnp_under_pfc.toml",
    "roce/roce_compute_dag.toml",
    "roce/roce_feedback_priority.toml",
    "roce/roce_gbn_lossy.toml",
    "roce/roce_lossless_pfc.toml",
    "roce/roce_mixed_tcp.toml",
    "roce/roce_nack_only.toml",
    "roce/roce_ring_allreduce_lossless.toml",
    "roce/roce_ring_lossy.toml",
    "roce/roce_ring_release_paused.toml",
    "roce/roce_tcp_mixed_collectives.toml",
    "roce/roce_timeout.toml",
    "dcqcn_controller/dcqcn_mlx_coincident.toml",
    "dcqcn_controller/dcqcn_mlx_coincident_qp.toml",
    "dcqcn_controller/dcqcn_mlx_coincident_grid_qp.toml",
    "dcqcn_controller/dcqcn_mlx_coincident_pending.toml",
    "dcqcn_controller/dcqcn_mlx_window.toml",
];

#[derive(Debug, Default)]
struct Coverage {
    rows: usize,
    feedbacks: usize,
    freezes: usize,
    cuts: u64,
    increases: u64,
    /// Feedback arrivals that coincide with at least one oracle timer.
    coincident_feedbacks: usize,
    /// Count each timer separately because one arrival can coincide with several timers.
    on_alpha_tick: usize,
    on_rp_fire: usize,
    on_pending_decrease: usize,
    on_idle_decrease_grid: usize,
}

impl Coverage {
    fn add(&mut self, other: &Coverage) {
        self.rows += other.rows;
        self.feedbacks += other.feedbacks;
        self.freezes += other.freezes;
        self.cuts += other.cuts;
        self.increases += other.increases;
        self.coincident_feedbacks += other.coincident_feedbacks;
        self.on_alpha_tick += other.on_alpha_tick;
        self.on_rp_fire += other.on_rp_fire;
        self.on_pending_decrease += other.on_pending_decrease;
        self.on_idle_decrease_grid += other.on_idle_decrease_grid;
    }
}

fn rows(name: &str) -> Vec<DcqcnTransitionRecord> {
    let image = compile_config(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("configs")
            .join(name),
    )
    .unwrap_or_else(|error| panic!("{name} must lower: {error}"));
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .unwrap_or_else(|error| panic!("{name} must run: {error}"));
    result
        .diagnostics
        .expect("full observation")
        .mechanism_transitions
        .into_iter()
        .filter_map(|record| match record {
            MechanismTransitionRecord::Dcqcn(row) => Some(row),
            _ => None,
        })
        .collect()
}

fn replay(name: &str, coverage: &mut Coverage) {
    let mut flows = BTreeMap::<FlowId, Vec<DcqcnTransitionRecord>>::new();
    for row in rows(name) {
        flows.entry(row.flow).or_default().push(row);
    }
    for (flow, rows) in flows {
        let config = rows[0].before.config;
        let mut eager = EagerDcqcn::new(config);
        let mut expected_before = DcqcnController::pristine(config);
        for row in rows {
            let context = format!("{name} flow {flow:?} at {:?}", row.key);
            assert_eq!(row.before, expected_before, "{context}: continuity");
            coverage.rows += 1;
            coverage.cuts += row.advance.decrease_cuts;
            coverage.increases += row.advance.increase_fires;
            eager.advance_to(row.bound_ns);
            let eager_after = match row.kind {
                DcqcnTransitionKind::Feedback => {
                    let now = Some(row.key.time_ns);
                    let on_alpha = eager.next_alpha == now;
                    let on_rp = eager.increase_armed && eager.next_increase == now;
                    let on_check = eager.next_decrease == now;
                    coverage.coincident_feedbacks += usize::from(on_alpha || on_rp || on_check);
                    coverage.on_alpha_tick += usize::from(on_alpha);
                    coverage.on_rp_fire += usize::from(on_rp);
                    coverage.on_pending_decrease += usize::from(on_check && eager.decrease_pending);
                    coverage.on_idle_decrease_grid +=
                        usize::from(on_check && !eager.decrease_pending);
                    eager.feedback(row.key.time_ns);
                    coverage.feedbacks += 1;
                    eager.as_controller()
                }
                DcqcnTransitionKind::Tick | DcqcnTransitionKind::Advance => eager.as_controller(),
            };
            if row.kind == DcqcnTransitionKind::Feedback || row.frozen {
                coverage.freezes += usize::from(row.frozen);
                assert_eq!(row.after, eager_after, "{context}: the whole state");
            } else {
                assert!(
                    rate_state_matches(&row.after, &eager_after),
                    "{context}: rate state\nlazy  {:?}\neager {eager_after:?}",
                    row.after
                );
            }
            expected_before = row.after;
        }
    }
}

#[test]
fn the_lazy_controller_equals_the_eager_oracle_on_every_fixture() {
    let mut coverage = Coverage::default();
    for name in FIXTURES {
        replay(name, &mut coverage);
    }
    println!("record=oracle_fixtures {coverage:?}");
    assert!(coverage.feedbacks > 1_000, "{coverage:?}");
    assert!(coverage.freezes > 20, "{coverage:?}");
    assert!(
        coverage.cuts > 100 && coverage.increases > 100,
        "{coverage:?}"
    );
}

/// Feedback precedes timers at the same timestamp. In particular, feedback at an idle
/// decrease check can trigger a cut immediately. Each fixture must produce feedback and
/// a rate cut. Together they must cover ties with alpha ticks, rate increases and both
/// pending and idle decrease checks.
#[test]
fn the_coincident_fixtures_exercise_same_instant_order() {
    let mut total = Coverage::default();
    for name in [
        "dcqcn_controller/dcqcn_mlx_coincident.toml",
        "dcqcn_controller/dcqcn_mlx_coincident_qp.toml",
        "dcqcn_controller/dcqcn_mlx_coincident_grid_qp.toml",
        "dcqcn_controller/dcqcn_mlx_coincident_pending.toml",
    ] {
        let mut coverage = Coverage::default();
        replay(name, &mut coverage);
        println!("record=oracle_coincident image={name} {coverage:?}");
        assert!(
            coverage.feedbacks > 0 && coverage.cuts > 0,
            "{name}: no live feedback {coverage:?}"
        );
        total.add(&coverage);
    }
    println!("record=oracle_coincident_total {total:?}");
    for (class, count) in [
        ("an alpha tick", total.on_alpha_tick),
        ("a rate-increase fire", total.on_rp_fire),
        ("a pending decrease check", total.on_pending_decrease),
        ("an idle decrease-grid instant", total.on_idle_decrease_grid),
    ] {
        assert!(count > 0, "no feedback lands exactly on {class}: {total:?}");
    }
}

#[test]
#[ignore = "release-only: 64 queue pairs on a 390-host Dragonfly embedding"]
fn the_lazy_controller_equals_the_eager_oracle_on_the_hpcc_incast() {
    let mut coverage = Coverage::default();
    replay("roce/hpcc_incast64_dragonfly.toml", &mut coverage);
    println!("record=oracle_hpcc {coverage:?}");
    assert!(coverage.feedbacks > 1_000, "{coverage:?}");
    assert_eq!(coverage.freezes, 64, "every pair freezes at completion");
}
