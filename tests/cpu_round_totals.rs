//! Compare `CpuRunTotals` with the records of the rounds.
//!
//! With `CpuRoundRecords::PerRound`, the totals must equal the sums and maxima of the
//! records. A separate `Totals` run must have the same simulation result and the same
//! totals, except for the batches merged early, which depend on the scheduling of the
//! threads.
//!
//! Exercise 1, 2 and 4 workers in summary and full observation modes.

use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::{
    CpuConfig, CpuRoundMetrics, CpuRoundRecords, CpuRunTotals, ObservationMode, SimulationImage,
    run_cpu_with_observations,
};

const OPEN_LOOP_20MS_FIXTURE: &str =
    "configs/benchmarks/evaluation/open_loop_20ms_k32_load_30.toml";
const SMOKE_FIXTURE: &str = "configs/ci/executor_smoke.toml";

/// `totals` with every field that the records determine computed from them again.
fn fold(rounds: &[CpuRoundMetrics], totals: CpuRunTotals) -> CpuRunTotals {
    let semantic = || rounds.iter().map(|round| &round.semantic);
    let work = || semantic().flat_map(|round| &round.lp_work);
    CpuRunTotals {
        rounds: rounds.len() as u64,
        events: semantic().map(|r| u128::from(r.events_processed)).sum(),
        active_lps: semantic().map(|r| r.active_lp_count as u128).sum(),
        horizon_advance_ns: semantic().map(|r| r.horizon_advance_ns).sum(),
        max_events_per_round: semantic().map(|r| r.events_processed).max().unwrap_or(0),
        max_active_lps: semantic().map(|r| r.active_lp_count).max().unwrap_or(0),
        max_lp_events: work().map(|lp| lp.events_processed).max().unwrap_or(0),
        remote_events: semantic().map(|r| u128::from(r.messages_exchanged)).sum(),
        same_time_continuations: work()
            .map(|lp| u128::from(lp.same_time_continuations))
            .sum(),
        ..totals
    }
}

fn open_loop_20ms_k4() -> PathBuf {
    let text =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(OPEN_LOOP_20MS_FIXTURE))
            .expect("read the 20 ms open-loop fixture");
    let text = [
        ("\nk = 32\n", "\nk = 4\n"),
        ("\nhosts_per_edge = 16\n", "\nhosts_per_edge = 2\n"),
        ("\nflow_count = 8192\n", "\nflow_count = 16\n"),
    ]
    .iter()
    .fold(text, |text, (from, to)| {
        assert_eq!(text.matches(from).count(), 1, "{from:?}");
        text.replace(from, to)
    });
    let path = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("cpu_round_totals_k4_{}.toml", std::process::id()));
    fs::write(&path, text).expect("write the derived scenario");
    path
}

fn lower(path: &Path) -> SimulationImage {
    compile_config_with_route_workers(path, RouteWorkers::serial()).expect("the scenario lowers")
}

fn configurations() -> [CpuConfig; 3] {
    [1, 2, 4].map(|workers| CpuConfig {
        workers,
        ..CpuConfig::default()
    })
}

fn check(image: &SimulationImage, horizon_ns: Option<u64>, label: &str) {
    for config in configurations() {
        for observation in [ObservationMode::Summary, ObservationMode::Full] {
            let per_round = run_cpu_with_observations(
                image,
                horizon_ns,
                CpuConfig {
                    round_records: CpuRoundRecords::PerRound,
                    ..config
                },
                observation,
            )
            .expect("the PerRound run succeeds");
            assert!(
                per_round.totals.rounds > 1,
                "{label}: the run must have rounds to compare"
            );
            assert_eq!(
                per_round.totals,
                fold(per_round.rounds(), per_round.totals),
                "{label} {config:?} {observation:?}: totals against the records"
            );
            let totals = run_cpu_with_observations(
                image,
                horizon_ns,
                CpuConfig {
                    round_records: CpuRoundRecords::Totals,
                    ..config
                },
                observation,
            )
            .expect("the Totals run succeeds");
            assert_eq!(totals.result, per_round.result, "{label} {config:?}");
            let early_owner_batches_merged = per_round.totals.early_owner_batches_merged;
            assert_eq!(
                CpuRunTotals {
                    early_owner_batches_merged,
                    ..totals.totals
                },
                per_round.totals,
                "{label} {config:?} {observation:?}: totals with and without records"
            );
        }
    }
}

#[test]
fn round_totals_equal_the_records_on_the_ci_smoke_fixture() {
    let image = lower(&Path::new(env!("CARGO_MANIFEST_DIR")).join(SMOKE_FIXTURE));
    check(&image, None, "executor_smoke");
}

#[test]
fn round_totals_equal_the_records_on_a_k4_open_loop_20ms_fabric() {
    let path = open_loop_20ms_k4();
    let image = lower(&path);
    let _ = fs::remove_file(&path);
    check(&image, Some(300_000), "open_loop_20ms_k4_300us");
}

#[test]
fn per_round_records_are_refused_when_not_requested() {
    let image = lower(&Path::new(env!("CARGO_MANIFEST_DIR")).join(SMOKE_FIXTURE));
    let run =
        run_cpu_with_observations(&image, None, CpuConfig::default(), ObservationMode::Summary)
            .expect("the run succeeds");
    assert!(run.totals.rounds > 1);
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run.rounds().len()));
    assert!(
        refused.is_err(),
        "a Totals run must not hand out an empty round list"
    );
}
