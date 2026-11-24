//! P18 ackfix: the window-throttle design's F2 (`days-gpu/evidence/P18/window-throttle/design.md`
//! §3.2, user-approved Oct 13): when an ACK or NACK that moves `snd_una` finds the pacer parked by
//! the window (ruling D7), the pacer re-anchors its pacing grid at the feedback's instant and its
//! tick runs at that instant, after the feedback (a pacing timer is phase 1). Ruling D3 (the first
//! point of the old grid strictly after the instant) stays for timeouts and PFC RESUME restarts.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, FlowGeneratorKind, FlowId, MechanismTransitionRecord, ObservationMode,
    RocePacerState, RoceSenderKind, RoceSenderRecord, RoceTransitionRecord, RunResult,
    SimulationImage, roce_sender_transitions_csv, run_cpu_with_observations,
    run_scalar_with_observations, validate,
};
use tempfile::TempDir;

#[path = "support/aicb.rs"]
mod aicb;

const WINDOW: &str = "configs/p16/dcqcn_mlx_window.toml";
const ACK_FIRST: &str = "configs/p18/roce_ack_first.toml";

fn repo_path(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(relative)
}

fn lower(relative: &str) -> SimulationImage {
    compile_config(repo_path(relative))
        .unwrap_or_else(|error| panic!("{relative} must lower: {error}"))
}

fn run_full(image: &SimulationImage) -> RunResult {
    run_scalar_with_observations(image, None, ObservationMode::Full).expect("the fixture runs")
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

/// If `row` begins a window park (either a window-blocked tick or a closing send under the P18
/// f2park floor rule), returns its floor instant.
fn window_park_floor(row: &RoceSenderRecord) -> Option<u64> {
    if row.window_blocked {
        Some(row.key.time_ns)
    } else if row.kind == RoceSenderKind::Tick
        && row.emitted.is_some()
        && row.after.pacer == RocePacerState::Parked
        && row.after.next_psn < row.total_bytes
    {
        Some(row.key.time_ns + row.pacing_interval_ns)
    } else {
        None
    }
}

/// Each window park (its floor and starting row) paired with the transition that ends the park
/// (leaves `Parked` or finishes; stale and still-bound early feedback keep the park).
fn window_park_ends(rows: &[RoceSenderRecord]) -> Vec<(u64, RoceSenderRecord, RoceSenderRecord)> {
    let mut by_flow = BTreeMap::<FlowId, Vec<RoceSenderRecord>>::new();
    for row in rows {
        by_flow.entry(row.flow).or_default().push(*row);
    }
    let mut ends = Vec::new();
    for rows in by_flow.values() {
        let mut active: Option<(u64, RoceSenderRecord)> = None;
        for row in rows {
            if let Some(floor) = window_park_floor(row) {
                active = Some((floor, *row));
            } else if let Some((floor, park)) = active {
                if row.after.pacer != RocePacerState::Parked
                    || row.after.status == days_executor::GeneratorStatus::Finished
                {
                    ends.push((floor, park, *row));
                    active = None;
                }
            }
        }
    }
    ends
}

/// The first point of the pacing grid anchored at `anchor` strictly after `now` (ruling D3).
fn grid_point_after(anchor: u64, interval: u64, now: u64) -> u64 {
    if now < anchor {
        return anchor;
    }
    anchor + ((now - anchor) / interval + 1) * interval
}

/// The pacing tick that follows a restart: the pair's next tick row after `index`.
fn next_tick(rows: &[RoceSenderRecord], restart: &RoceSenderRecord) -> Option<RoceSenderRecord> {
    rows.iter()
        .filter(|row| row.flow == restart.flow && row.kind == RoceSenderKind::Tick)
        .find(|row| row.key > restart.key)
        .copied()
}

fn assert_feedback_restarts_at_its_instant(relative: &str) -> usize {
    let image = lower(relative);
    let result = run_full(&image);
    let rows = sender_rows(&result);
    let mut f2_restarted = 0;
    for (floor, park, end) in window_park_ends(&rows) {
        let feedback = matches!(end.kind, RoceSenderKind::Ack | RoceSenderKind::Nack);
        let moved = end.after.snd_una > end.before.snd_una
            || (end.kind == RoceSenderKind::Nack && end.after.next_psn < end.before.next_psn);
        if !(feedback && moved && end.after.pacer == RocePacerState::Armed) {
            continue;
        }
        let now = end.key.time_ns;
        if now > floor {
            assert_eq!(
                end.after.next_tick_ns,
                Some(now),
                "{relative}: the {:?} at {now} (> floor {floor}) reopening the window of the \
                 pacer parked at {} restarts it at its own instant (F2)",
                end.kind,
                park.key.time_ns
            );
            assert_eq!(end.after.grid_anchor_ns, now, "{relative}: {end:?}");
            let tick = next_tick(&rows, &end).expect("the restarted tick runs");
            assert_eq!(tick.key.time_ns, now, "{relative}: {tick:?}");
            assert!(tick.key > end.key, "the tick runs after the feedback");
            assert_eq!(tick.before.next_tick_ns, Some(now));
            // The grid is re-anchored there: the tick after it lies one interval later.
            if tick.after.pacer == RocePacerState::Armed {
                assert_eq!(
                    tick.after.next_tick_ns,
                    Some(now + tick.pacing_interval_ns),
                    "{relative}: {tick:?}"
                );
            }
            f2_restarted += 1;
        } else {
            // P18 f2park floor rule: feedback at or before the floor re-arms at the floor on the
            // old grid without re-anchoring.
            assert_eq!(
                end.after.next_tick_ns,
                Some(floor),
                "{relative}: the {:?} at {now} (<= floor {floor}) re-arms at the floor",
                end.kind
            );
            assert_eq!(
                end.after.grid_anchor_ns, end.before.grid_anchor_ns,
                "{relative}: {end:?}"
            );
            let tick = next_tick(&rows, &end).expect("the re-armed tick runs");
            assert_eq!(tick.key.time_ns, floor, "{relative}: {tick:?}");
        }
    }
    f2_restarted
}

#[test]
fn a_window_parked_pacer_restarts_at_the_feedback_that_reopens_its_window() {
    let window = assert_feedback_restarts_at_its_instant(WINDOW);
    assert!(
        window > 0,
        "{WINDOW}: feedback restarts window-parked pacers"
    );
    let ack_first = assert_feedback_restarts_at_its_instant(ACK_FIRST);
    assert!(
        ack_first > 0,
        "{ACK_FIRST}: feedback restarts window-parked pacers"
    );
}

/// `configs/p15/roce_gbn_lossy.toml` with an 8,000 B window on each pair and a 100 us timeout:
/// tail losses leave some window-parked pair without feedback until its timeout fires.
fn lossy_window_image() -> SimulationImage {
    let directory = TempDir::new().unwrap();
    let text = fs::read_to_string(repo_path("configs/p15/roce_gbn_lossy.toml")).unwrap();
    let windowed = text.replace(
        "retransmit_timeout_ns = 1000000\n",
        "retransmit_timeout_ns = 100000\nwindow_bytes = 8000\n",
    );
    assert_ne!(windowed, text);
    let path = directory.path().join("roce_gbn_lossy_window.toml");
    fs::write(&path, windowed).unwrap();
    compile_config(&path).expect("the windowed lossy variant lowers")
}

/// Ruling D3 stays for a timeout: a timeout that restarts a window-parked pacer restarts it on the
/// first point of its old grid strictly after the timeout, and the grid keeps its anchor.
#[test]
fn a_timeout_restarts_a_window_parked_pacer_on_its_old_grid() {
    let image = lossy_window_image();
    let result = run_full(&image);
    let rows = sender_rows(&result);
    let mut anchors = image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter_map(|generator| match generator.kind {
            FlowGeneratorKind::Roce(roce) => {
                Some((generator.flow, roce.pacer.first_pacing_time_ns))
            }
            _ => None,
        })
        .collect::<BTreeMap<_, _>>();
    let mut timeouts = 0;
    let mut feedback = 0;
    let mut parked_floor = BTreeMap::<FlowId, u64>::new();
    for row in &rows {
        let anchor = anchors[&row.flow];
        if let Some(floor) = window_park_floor(row) {
            parked_floor.insert(row.flow, floor);
            continue;
        }
        if let Some(&floor) = parked_floor.get(&row.flow) {
            if row.after.pacer == RocePacerState::Armed {
                match row.kind {
                    RoceSenderKind::Timeout => {
                        assert_eq!(
                            row.after.next_tick_ns,
                            Some(grid_point_after(
                                anchor,
                                row.pacing_interval_ns,
                                row.key.time_ns
                            )),
                            "{row:?}"
                        );
                        assert_eq!(row.after.grid_anchor_ns, anchor, "{row:?}");
                        timeouts += 1;
                    }
                    RoceSenderKind::Ack | RoceSenderKind::Nack => {
                        if row.key.time_ns > floor {
                            *anchors.get_mut(&row.flow).unwrap() = row.key.time_ns;
                            assert_eq!(row.after.grid_anchor_ns, row.key.time_ns, "{row:?}");
                        } else {
                            assert_eq!(row.after.next_tick_ns, Some(floor), "{row:?}");
                            assert_eq!(row.after.grid_anchor_ns, anchor, "{row:?}");
                        }
                        feedback += 1;
                    }
                    _ => {}
                }
            }
            if row.after.pacer != RocePacerState::Parked
                || row.after.status == days_executor::GeneratorStatus::Finished
            {
                parked_floor.remove(&row.flow);
            }
        }
    }
    assert!(timeouts > 0, "a timeout restarts a window-parked pacer");
    assert!(feedback > 0, "feedback restarts window-parked pacers");
    for workers in [1, 3] {
        let cpu = run_cpu_with_observations(
            &image,
            None,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Full,
        )
        .unwrap_or_else(|error| panic!("CPU with {workers} workers: {error}"));
        assert!(cpu.result == result, "CPU with {workers} workers differs");
    }
}

/// A checkpoint taken after feedback re-anchored a pair's grid holds the moved anchor: it
/// validates, and the resumed run equals the uninterrupted one on Scalar and CPU.
#[test]
fn a_checkpoint_after_a_reanchored_restart_resumes_exactly() {
    for relative in [WINDOW, ACK_FIRST] {
        let image = lower(relative);
        let full = run_full(&image);
        let rows = sender_rows(&full);
        let (_, _, end) = window_park_ends(&rows)
            .into_iter()
            .filter(|(floor, _, end)| {
                matches!(end.kind, RoceSenderKind::Ack | RoceSenderKind::Nack)
                    && end.after.pacer == RocePacerState::Armed
                    && end.key.time_ns > *floor
            })
            .min_by_key(|(_, _, end)| end.key)
            .expect("an F2 feedback restart");
        // Between the restart and its tick nothing else runs at the pair; the checkpoint lands
        // after both, one nanosecond past the restart instant.
        let horizon = end.key.time_ns + 1;
        let prefix = run_scalar_with_observations(&image, Some(horizon), ObservationMode::Summary)
            .expect("the prefix runs");
        let moved = prefix
            .host_states
            .iter()
            .flat_map(|state| &state.generators)
            .find(|generator| generator.flow == end.flow)
            .map(|generator| match generator.kind {
                FlowGeneratorKind::Roce(roce) => roce.pacer.first_pacing_time_ns,
                _ => unreachable!(),
            })
            .unwrap();
        assert_eq!(
            moved, end.key.time_ns,
            "{relative}: the anchor moved to the restart"
        );
        let mut resumed = image.clone();
        resumed.host_states.clone_from(&prefix.host_states);
        resumed.switch_states.clone_from(&prefix.switch_states);
        resumed.initial_packets.clone_from(&prefix.resident_packets);
        resumed.initial_events.clone_from(&prefix.pending_events);
        validate(&resumed, Backend::Scalar).expect("the checkpoint validates");
        let uninterrupted =
            run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
        let finished = run_scalar_with_observations(&resumed, None, ObservationMode::Summary)
            .expect("the checkpoint runs");
        assert_eq!(
            finished.host_states, uninterrupted.host_states,
            "{relative}"
        );
        assert_eq!(
            finished.switch_states, uninterrupted.switch_states,
            "{relative}"
        );
        assert_eq!(
            finished.pending_events, uninterrupted.pending_events,
            "{relative}"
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
            .unwrap_or_else(|error| panic!("CPU with {workers} workers: {error}"));
            assert!(
                cpu.result == finished,
                "{relative}: CPU with {workers} workers differs"
            );
        }
    }
}

/// qp-schema Amendment 8: the grid anchor is sender state. The sender CSV's
/// `first_pacing_time_ns` (column 14) is the anchor before the transition and the appended
/// `after_grid_anchor_ns` (column 47) the anchor after it; they differ exactly on the feedback
/// rows that restart a window-parked pacer, whose new anchor is the row's own instant.
#[test]
fn the_sender_csv_carries_the_grid_anchor_before_and_after_each_transition() {
    let result = run_full(&lower(WINDOW));
    let csv = roce_sender_transitions_csv(
        &result
            .diagnostics
            .as_ref()
            .expect("full observation")
            .mechanism_transitions,
    )
    .expect("sender CSV");
    let mut lines = csv.lines();
    let header = lines
        .next()
        .expect("a header")
        .split(',')
        .collect::<Vec<_>>();
    assert_eq!(header.len(), 48);
    assert_eq!(header[13], "first_pacing_time_ns");
    assert_eq!(
        header[45], "congestion_control",
        "columns 1..46 keep their places"
    );
    assert_eq!(header[46], "after_grid_anchor_ns");
    assert_eq!(header[47], "controller_due_ns");
    let column = |name: &str| header.iter().position(|column| *column == name).unwrap();
    let (time, kind, before, after, due) = (
        column("time_ns"),
        column("kind"),
        column("first_pacing_time_ns"),
        column("after_grid_anchor_ns"),
        column("controller_due_ns"),
    );
    let mut moved = 0;
    let mut finite_due = 0;
    let mut previous_after = BTreeMap::<String, String>::new();
    let flow = column("flow_id");
    for line in lines {
        let fields = line.split(',').collect::<Vec<_>>();
        assert_eq!(fields.len(), 48, "{line}");
        let due_ns = fields[due]
            .parse::<u64>()
            .unwrap_or_else(|error| panic!("controller_due_ns must be u64: {line} ({error})"));
        if due_ns < u64::MAX {
            finite_due += 1;
        }
        if let Some(anchor) = previous_after.get(fields[flow]) {
            assert_eq!(anchor, fields[before], "the anchor carries over: {line}");
        }
        if fields[before] != fields[after] {
            assert!(matches!(fields[kind], "ack" | "nack"), "{line}");
            assert_eq!(fields[after], fields[time], "{line}");
            moved += 1;
        }
        previous_after.insert(fields[flow].to_owned(), fields[after].to_owned());
    }
    assert!(moved > 0, "feedback re-anchors window-parked pacers");
    assert!(finite_due > 0, "armed controllers expose finite due_ns");
}

/// Review M1 (P18 ackfix fix 1): a deterministic guard on what F2 costs in events. After an
/// ACK-clocked restart the grid is anchored at that ACK, so the pair's next tick falls one interval
/// later, just before the next ACK: it finds the window closed and parks (ruling D7), and that ACK
/// restarts it. On the b4 trace 1 ms past its first compute segment (Scalar, Summary) the slice
/// sends the same data with and without F2, and F2 adds one window-blocked tick per ACK-clocked
/// send (MEASURED, `days-gpu/evidence/P18/ackfix/raw/m1/`):
///
/// | tree | events | data packets | per data packet | window-blocked ticks |
/// |---|---:|---:|---:|---:|
/// | base `29ecee43` | 2,291,200 | 176,768 | 12.96 | 1,024 |
/// | F1 alone | 2,291,968 | 176,896 | 12.96 | 896 |
/// | F1 and F2 | 2,418,688 | 176,896 | 13.67 | 127,616 |
/// | P18 f2park (floor rule) | 2,291,072 | 176,896 | 12.95 | 0 |
///
/// P18 f2park (ruling 6, `days-gpu/evidence/P18/f2park/design.md` §5) re-pins the guard to the
/// floor-rule values: parking at the closing send removes all 127,616 window-blocked ticks (the
/// 126,720 F2 added plus the 896 pre-F2 residual) while emitting the exact same 176,896 data
/// packets at byte-identical departure times.
#[test]
fn the_b4_slice_keeps_its_events_per_data_packet() {
    let image = lower("tests/fixtures/aicb/b4-simai.toml");
    let horizon = aicb::first_segment_end(&image) + 1_000_000;
    let run = days_executor::run_scalar_rounds(&image, Some(horizon)).expect("the slice runs");
    let events = run
        .rounds
        .iter()
        .map(|round| round.events_processed)
        .sum::<u64>();
    let data_packets = run
        .result
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter(|generator| matches!(generator.kind, FlowGeneratorKind::Roce(_)))
        .map(|generator| generator.packets_emitted)
        .sum::<u64>();
    println!(
        "record=p18_b4_events horizon_ns={horizon} events={events} data_packets={data_packets} \
         events_per_data_packet={:.4}",
        events as f64 / data_packets as f64
    );
    assert_eq!(
        (events, data_packets),
        (2_291_072, 176_896),
        "the b4 slice's events or data packets changed (pinned at P18 f2park floor rule: 12.95 \
         events per data packet; F1 and F2 13.67; F1 alone 12.96)"
    );
}
