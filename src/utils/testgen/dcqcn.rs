use std::collections::{BTreeSet, HashMap};
use std::path::Path;

use super::trace::open_csv;

/// `alpha = 1` in Q63 fixed-point (`2^63`), matching `LeanGuard.Days.Dcqcn.alphaOne`.
pub const DCQCN_ALPHA_ONE_Q63: u64 = 1_u64 << 63;

/// Summary and steering features derived from Days' 45-column `dcqcn_transitions_csv`
/// (`days_dcqcn_check` input).
#[derive(Debug, Default, Clone)]
pub struct DcqcnTraceSummary {
    pub total_rows: usize,
    pub feedback_rows: usize,
    pub tick_rows: usize,
    pub advance_rows: usize,
    pub frozen_rows: usize,
    pub armed_rows: usize,

    pub total_alpha_ticks: u64,
    pub total_increase_fires: u64,
    pub total_decrease_cuts: u64,

    pub max_time_ns: u64,
    pub first_feedback_ns: Option<u64>,
    pub min_feedback_gap_ns: Option<u64>,
    pub max_quiet_after_cut_ns: u64,

    pub min_after_alpha_q63: Option<u64>,
    pub max_after_alpha_q63: Option<u64>,
    pub min_after_rate_bps: Option<u64>,
    pub max_after_rate_bps: Option<u64>,
    pub min_after_target_rate_bps: Option<u64>,
    pub max_after_target_rate_bps: Option<u64>,

    pub initial_rate_bps: Option<u64>,
    pub minimum_rate_bps: Option<u64>,
    pub maximum_rate_bps: Option<u64>,
    pub additive_rate_bps: Option<u64>,
    pub hyper_rate_bps: Option<u64>,
    pub g_q63: Option<u64>,
    pub alpha_interval_ns: Option<u64>,
    pub decrease_interval_ns: Option<u64>,
    pub increase_interval_ns: Option<u64>,
    pub fast_recovery_steps: Option<u64>,
    pub clamp_target_rate: Option<bool>,

    pub max_stage_reached: u64,
    pub max_increase_streak: u64,
    pub ever_had_odd_current_rate: bool,
    pub ever_had_odd_target_rate: bool,

    /// Remaining increase-fire steps short of `hyper_increase` (`fast_recovery_steps + 2`
    /// consecutive increase fires after a cut). Zero once `hyper_increase` is observed.
    pub stages_short_of_hyper: u64,
    /// Minimum remaining `maximum_rate_bps - after_target_rate_bps` across armed rows
    /// (distance to `target_clamped_max`).
    pub min_target_to_max_gap_bps: Option<u64>,
    /// Minimum remaining `after_current_rate_bps - minimum_rate_bps` across armed rows
    /// (distance to `rate_clamped_min`).
    pub min_rate_to_min_gap_bps: Option<u64>,
    /// Minimum timestamp distance `|next_increase_ns - next_decrease_ns|` observed while
    /// `increase_armed` and both timers are finite (distance to `coincident_increase_decrease`).
    pub min_inc_dec_gap_ns: Option<u64>,

    /// Semantic coverpoints inferred directly from the trace rows (fallback when checker
    /// coverage JSON is absent, e.g. `--use-trace-signature`).
    pub observed_coverpoints: BTreeSet<String>,
}

impl DcqcnTraceSummary {
    pub fn coverpoints(&self) -> BTreeSet<String> {
        self.observed_coverpoints.clone()
    }
}

#[derive(Default)]
struct FlowTracker {
    last_feedback_ns: Option<u64>,
    last_cut_ns: Option<u64>,
}

fn update_min(slot: &mut Option<u64>, value: u64) {
    *slot = Some(slot.map_or(value, |cur| cur.min(value)));
}

fn update_max(slot: &mut Option<u64>, value: u64) {
    *slot = Some(slot.map_or(value, |cur| cur.max(value)));
}

/// Analyzes Days' 45-column `dcqcn_transitions_csv` (`feedback`, `tick`, `advance`) and
/// derives steering features for goal-directed DCQCN calibration.
pub fn analyze_dcqcn_trace(path: &Path) -> Result<DcqcnTraceSummary, String> {
    let (mut reader, index) = open_csv(path)?;
    let mut summary = DcqcnTraceSummary::default();
    let mut flows: HashMap<u64, FlowTracker> = HashMap::new();
    let mut hyper_hit = false;

    for result in reader.records() {
        let record = result.map_err(|e| format!("Failed to read {}: {e}", path.display()))?;
        let kind = match index.get(&record, "kind") {
            Some(value) if !value.is_empty() => value.to_ascii_lowercase(),
            _ => continue,
        };
        if !matches!(kind.as_str(), "feedback" | "tick" | "advance") {
            continue;
        }

        summary.total_rows += 1;

        let flow_id = index.get_u64(&record, "flow_id").unwrap_or(0);
        let time_ns = index.get_u64(&record, "time_ns").unwrap_or(0);
        let bound_ns = index.get_u64(&record, "bound_ns").unwrap_or(time_ns);
        let frozen = index.get_bool(&record, "frozen").unwrap_or(false);
        let alpha_ticks = index.get_u64(&record, "alpha_ticks").unwrap_or(0);
        let increase_fires = index.get_u64(&record, "increase_fires").unwrap_or(0);
        let decrease_cuts = index.get_u64(&record, "decrease_cuts").unwrap_or(0);

        summary.max_time_ns = summary.max_time_ns.max(time_ns);
        summary.total_alpha_ticks = summary.total_alpha_ticks.saturating_add(alpha_ticks);
        summary.total_increase_fires = summary.total_increase_fires.saturating_add(increase_fires);
        summary.total_decrease_cuts = summary.total_decrease_cuts.saturating_add(decrease_cuts);
        if frozen {
            summary.frozen_rows += 1;
        }

        // Capture controller config from rows.
        if summary.initial_rate_bps.is_none() {
            summary.initial_rate_bps = index.get_u64(&record, "initial_rate_bps");
            summary.minimum_rate_bps = index.get_u64(&record, "minimum_rate_bps");
            summary.maximum_rate_bps = index.get_u64(&record, "maximum_rate_bps");
            summary.additive_rate_bps = index.get_u64(&record, "additive_rate_bps");
            summary.hyper_rate_bps = index.get_u64(&record, "hyper_rate_bps");
            summary.g_q63 = index.get_u64(&record, "g_q63");
            summary.alpha_interval_ns = index.get_u64(&record, "alpha_interval_ns");
            summary.decrease_interval_ns = index.get_u64(&record, "decrease_interval_ns");
            summary.increase_interval_ns = index.get_u64(&record, "increase_interval_ns");
            summary.fast_recovery_steps = index.get_u64(&record, "fast_recovery_steps");
            summary.clamp_target_rate = index.get_bool(&record, "clamp_target_rate");
        }

        let min_rate_bps = index.get_u64(&record, "minimum_rate_bps");
        let max_rate_bps = index.get_u64(&record, "maximum_rate_bps");
        let fast_steps = index.get_u64(&record, "fast_recovery_steps").unwrap_or(1);

        let before_armed = index.get_bool(&record, "before_armed").unwrap_or(false);
        let before_stage = index.get_u64(&record, "before_stage").unwrap_or(0);
        let before_decrease_pending = index
            .get_bool(&record, "before_decrease_pending")
            .unwrap_or(false);
        let before_increase_armed = index
            .get_bool(&record, "before_increase_armed")
            .unwrap_or(false);
        let before_next_dec = index.get_u64(&record, "before_next_decrease_ns");
        let before_next_inc = index.get_u64(&record, "before_next_increase_ns");
        let before_curr = index.get_u64(&record, "before_current_rate_bps");
        let before_target = index.get_u64(&record, "before_target_rate_bps");

        let after_armed = index.get_bool(&record, "after_armed").unwrap_or(false);
        let after_stage = index.get_u64(&record, "after_stage").unwrap_or(0);
        let after_increase_armed = index
            .get_bool(&record, "after_increase_armed")
            .unwrap_or(false);
        let after_next_dec = index.get_u64(&record, "after_next_decrease_ns");
        let after_next_inc = index.get_u64(&record, "after_next_increase_ns");
        let after_alpha = index.get_u64(&record, "after_alpha_q63");
        let after_curr = index.get_u64(&record, "after_current_rate_bps");
        let after_target = index.get_u64(&record, "after_target_rate_bps");

        if let Some(alpha) = after_alpha {
            update_min(&mut summary.min_after_alpha_q63, alpha);
            update_max(&mut summary.max_after_alpha_q63, alpha);
        }
        if let Some(rate) = after_curr {
            update_min(&mut summary.min_after_rate_bps, rate);
            update_max(&mut summary.max_after_rate_bps, rate);
            if rate % 2 == 1 {
                summary.ever_had_odd_current_rate = true;
            }
            if after_armed {
                if let Some(min_r) = min_rate_bps {
                    update_min(
                        &mut summary.min_rate_to_min_gap_bps,
                        rate.saturating_sub(min_r),
                    );
                    if decrease_cuts > 0 && rate <= min_r {
                        summary
                            .observed_coverpoints
                            .insert("rate_clamped_min".to_string());
                    }
                }
            }
        }
        if let Some(target) = after_target {
            update_min(&mut summary.min_after_target_rate_bps, target);
            update_max(&mut summary.max_after_target_rate_bps, target);
            if target % 2 == 1 {
                summary.ever_had_odd_target_rate = true;
            }
            if after_armed {
                if let Some(max_r) = max_rate_bps {
                    update_min(
                        &mut summary.min_target_to_max_gap_bps,
                        max_r.saturating_sub(target),
                    );
                }
            }
        }
        if after_armed {
            summary.armed_rows += 1;
        }

        summary.max_stage_reached = summary.max_stage_reached.max(after_stage);
        let streak = if decrease_cuts == 0 {
            before_stage.saturating_add(increase_fires)
        } else {
            after_stage
        };
        summary.max_increase_streak = summary.max_increase_streak.max(streak);

        if increase_fires > 0 {
            if decrease_cuts == 0 {
                if before_stage < fast_steps {
                    summary
                        .observed_coverpoints
                        .insert("fast_recovery".to_string());
                }
                if before_stage <= fast_steps
                    && before_stage.saturating_add(increase_fires) > fast_steps
                {
                    summary
                        .observed_coverpoints
                        .insert("additive_increase".to_string());
                }
                if before_stage.saturating_add(increase_fires) > fast_steps.saturating_add(1) {
                    hyper_hit = true;
                    summary
                        .observed_coverpoints
                        .insert("hyper_increase".to_string());
                }
            }
            if let (Some(curr), Some(tgt)) = (before_curr, before_target) {
                if curr % 2 == 1 && tgt % 2 == 1 {
                    summary
                        .observed_coverpoints
                        .insert("increase_odd_average_floor".to_string());
                }
            }
            if let (Some(max_r), Some(tgt)) = (max_rate_bps, after_target) {
                if tgt >= max_r && after_stage > fast_steps {
                    summary
                        .observed_coverpoints
                        .insert("target_clamped_max".to_string());
                }
            }
        }

        // Track timer alignment distance (`|next_increase_ns - next_decrease_ns|`).
        if before_increase_armed {
            if let (Some(inc), Some(dec)) = (before_next_inc, before_next_dec) {
                if inc < u64::MAX && dec < u64::MAX {
                    let gap = inc.abs_diff(dec);
                    update_min(&mut summary.min_inc_dec_gap_ns, gap);
                    if before_decrease_pending && gap == 0 && inc < bound_ns {
                        summary
                            .observed_coverpoints
                            .insert("coincident_increase_decrease".to_string());
                    }
                }
            }
        }
        if after_increase_armed {
            if let (Some(inc), Some(dec)) = (after_next_inc, after_next_dec) {
                if inc < u64::MAX && dec < u64::MAX {
                    update_min(&mut summary.min_inc_dec_gap_ns, inc.abs_diff(dec));
                }
            }
        }

        let tracker = flows.entry(flow_id).or_default();
        if decrease_cuts > 0 {
            summary
                .observed_coverpoints
                .insert("decrease_cut".to_string());
            tracker.last_cut_ns = Some(bound_ns.saturating_sub(1));
        } else if let Some(cut_ns) = tracker.last_cut_ns {
            summary.max_quiet_after_cut_ns = summary
                .max_quiet_after_cut_ns
                .max(time_ns.saturating_sub(cut_ns));
        }

        match kind.as_str() {
            "feedback" => {
                summary.feedback_rows += 1;
                update_min(&mut summary.first_feedback_ns, time_ns);
                if let Some(prev) = tracker.last_feedback_ns {
                    update_min(
                        &mut summary.min_feedback_gap_ns,
                        time_ns.saturating_sub(prev),
                    );
                }
                tracker.last_feedback_ns = Some(time_ns);
                let cp = if !before_armed {
                    "first_feedback_arm"
                } else if before_decrease_pending && decrease_cuts == 0 {
                    "feedback_decrease_gated"
                } else {
                    "feedback_decrease_opened"
                };
                summary.observed_coverpoints.insert(cp.to_string());
            }
            "tick" => {
                summary.tick_rows += 1;
                let cp = if frozen {
                    if before_armed {
                        "freeze_armed"
                    } else {
                        "freeze_unarmed"
                    }
                } else if increase_fires > 0 || decrease_cuts > 0 {
                    "tick_rate_update"
                } else {
                    "tick_idle"
                };
                summary.observed_coverpoints.insert(cp.to_string());
            }
            "advance" => {
                summary.advance_rows += 1;
                if frozen {
                    summary.observed_coverpoints.insert(
                        if before_armed {
                            "freeze_armed"
                        } else {
                            "freeze_unarmed"
                        }
                        .to_string(),
                    );
                } else if increase_fires > 0 || decrease_cuts > 0 {
                    summary
                        .observed_coverpoints
                        .insert("advance_rate_update".to_string());
                }
            }
            _ => {}
        }
    }

    let steps_needed = summary.fast_recovery_steps.unwrap_or(1).saturating_add(2);
    summary.stages_short_of_hyper = if hyper_hit {
        0
    } else {
        steps_needed.saturating_sub(summary.max_increase_streak)
    };

    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn analyzes_days_45_column_dcqcn_csv() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let path = tmp.path().join("dcqcn_events.csv");
        let header = "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,flow_id,kind,bound_ns,frozen,alpha_ticks,increase_fires,decrease_cuts,initial_rate_bps,minimum_rate_bps,maximum_rate_bps,additive_rate_bps,hyper_rate_bps,g_q63,alpha_interval_ns,decrease_interval_ns,increase_interval_ns,fast_recovery_steps,clamp_target_rate,before_alpha_q63,before_current_rate_bps,before_target_rate_bps,before_next_alpha_ns,before_next_decrease_ns,before_next_increase_ns,before_stage,before_armed,before_alpha_pending,before_decrease_pending,before_increase_armed,after_alpha_q63,after_current_rate_bps,after_target_rate_bps,after_next_alpha_ns,after_next_decrease_ns,after_next_increase_ns,after_stage,after_armed,after_alpha_pending,after_decrease_pending,after_increase_armed\n";
        let row1 = format!(
            "1000,0,1,1,0,0,feedback,1000,0,0,0,0,10000000000,1000000000,20000000000,500000000,1000000000,4611686018427387904,1000,4000,100000,1,0,{a},10000000000,10000000000,0,0,0,0,0,0,0,0,{a},10000000000,10000000000,2000,5001,0,0,1,0,1,0\n",
            a = DCQCN_ALPHA_ONE_Q63
        );
        let row2 = format!(
            "6000,1,0,2,0,0,tick,6001,0,4,0,1,10000000000,1000000000,20000000000,500000000,1000000000,4611686018427387904,1000,4000,100000,1,0,{a},10000000000,10000000000,2000,5001,0,0,1,0,1,0,576460752303423488,9687500000,10000000000,6000,9001,105001,0,1,0,0,1\n",
            a = DCQCN_ALPHA_ONE_Q63
        );
        let row3 = "10000,0,0,3,0,0,advance,10000,1,4,0,0,10000000000,1000000000,20000000000,500000000,1000000000,4611686018427387904,1000,4000,100000,1,0,576460752303423488,9687500000,10000000000,6000,9001,105001,0,1,0,0,1,36028797018963968,9687500000,10000000000,10000,13001,105001,0,1,0,0,1\n";
        fs::write(&path, format!("{header}{row1}{row2}{row3}")).expect("write csv");

        let summary = analyze_dcqcn_trace(&path).expect("analyze");
        assert_eq!(summary.total_rows, 3);
        assert_eq!(summary.feedback_rows, 1);
        assert_eq!(summary.tick_rows, 1);
        assert_eq!(summary.advance_rows, 1);
        assert_eq!(summary.frozen_rows, 1);
        assert_eq!(summary.total_decrease_cuts, 1);
        assert_eq!(summary.min_after_alpha_q63, Some(36_028_797_018_963_968));
        assert_eq!(summary.max_after_alpha_q63, Some(DCQCN_ALPHA_ONE_Q63));
        assert_eq!(summary.min_after_rate_bps, Some(9_687_500_000));
        assert_eq!(summary.min_target_to_max_gap_bps, Some(10_000_000_000));
        assert_eq!(summary.min_rate_to_min_gap_bps, Some(8_687_500_000));
        assert_eq!(summary.min_inc_dec_gap_ns, Some(92_000));
        assert_eq!(summary.stages_short_of_hyper, 3);
        assert!(summary.observed_coverpoints.contains("first_feedback_arm"));
        assert!(summary.observed_coverpoints.contains("tick_rate_update"));
        assert!(summary.observed_coverpoints.contains("freeze_armed"));
    }
}
