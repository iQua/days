use std::collections::{BTreeSet, HashSet};
use std::path::Path;

use super::trace::open_csv;

/// Summary and steering features derived from Days' 19-column `aqm_transitions_csv`
/// (`days_aqm_check` input).
#[derive(Debug, Default, Clone)]
pub struct AqmTraceSummary {
    pub total_rows: usize,
    pub data_rows: usize,
    pub non_data_rows: usize,
    pub enqueue_rows: usize,
    pub mark_rows: usize,
    pub drop_rows: usize,

    pub capacity_bytes: Option<u64>,
    pub kmin_bytes: Option<u64>,
    pub kmax_bytes: Option<u64>,
    pub pmax_numerator: Option<u64>,
    pub pmax_denominator: Option<u64>,
    pub is_step_mode: bool,

    pub min_depth_bytes: Option<u64>,
    pub max_depth_bytes: Option<u64>,
    pub max_admitted_depth_bytes: Option<u64>,
    pub min_dropped_depth_bytes: Option<u64>,
    pub min_data_depth_bytes: Option<u64>,
    pub max_data_depth_bytes: Option<u64>,
    pub max_non_data_depth_bytes: Option<u64>,
    pub max_packet_size_bytes: u64,

    /// Distinct post-admission byte depths (`queued_bytes_before + packet_size_bytes`)
    /// observed across admitted rows, sorted ascending.
    pub observed_depths: BTreeSet<u64>,
    /// Distinct post-admission byte depths observed across admitted data rows.
    pub observed_data_depths: BTreeSet<u64>,

    pub data_rows_below_kmin: usize,
    pub data_rows_inside_ramp: usize,
    pub data_rows_at_or_above_kmax: usize,
    pub inside_ramp_mark_rows: usize,
    pub inside_ramp_pass_rows: usize,
    pub at_capacity_admit_rows: usize,
    pub at_kmin_ramp_boundary_rows: usize,
    pub at_kmax_boundary_rows: usize,

    /// Minimum `|depth - capacity_bytes|` across rows (distance to `at_capacity_admit`).
    pub min_distance_to_capacity_bytes: Option<u64>,
    /// Bytes short of exceeding `capacity_bytes`: `(capacity_bytes + 1).saturating_sub(max_depth_bytes)`
    /// (distance to `byte_cap_drop`; 0 when a drop occurred).
    pub bytes_short_of_cap_drop: Option<u64>,
    /// Minimum `|depth - kmin_bytes|` across data rows (distance to `at_kmin_ramp_boundary`).
    pub min_data_distance_to_kmin_bytes: Option<u64>,
    /// Minimum `|depth - kmax_bytes|` across data rows (distance to `at_kmax_boundary`).
    pub min_data_distance_to_kmax_bytes: Option<u64>,

    pub observed_coverpoints: BTreeSet<String>,
}

impl AqmTraceSummary {
    pub fn coverpoints(&self) -> BTreeSet<String> {
        self.observed_coverpoints.clone()
    }
}

fn is_data_packet_kind(kind: &str) -> bool {
    matches!(kind, "data" | "tcp_data" | "roce_data")
}

fn update_min(slot: &mut Option<u64>, value: u64) {
    *slot = Some(slot.map_or(value, |cur| cur.min(value)));
}

fn update_max(slot: &mut Option<u64>, value: u64) {
    *slot = Some(slot.map_or(value, |cur| cur.max(value)));
}

/// Analyzes Days' 19-column `aqm_transitions_csv` (`days_aqm_check` rows) and derives
/// depth/threshold steering features for goal-directed AQM calibration.
pub fn analyze_aqm_trace(path: &Path) -> Result<AqmTraceSummary, String> {
    let (mut reader, index) = open_csv(path)?;
    let mut summary = AqmTraceSummary::default();
    let mut seen_payloads: HashSet<u64> = HashSet::new();

    for result in reader.records() {
        let record = result.map_err(|e| format!("Failed to read {}: {e}", path.display()))?;
        let action = match index.get(&record, "action") {
            Some(value) if !value.is_empty() => value.to_ascii_lowercase(),
            _ => continue,
        };
        if !matches!(action.as_str(), "enqueue" | "mark" | "drop") {
            continue;
        }

        summary.total_rows += 1;

        let payload_id = index.get_u64(&record, "payload_id").unwrap_or(0);
        let packet_kind = index
            .get(&record, "packet_kind")
            .unwrap_or("")
            .to_ascii_lowercase();
        let is_data = is_data_packet_kind(&packet_kind);
        let queued_before = index.get_u64(&record, "queued_bytes_before").unwrap_or(0);
        let pkt_size = index.get_u64(&record, "packet_size_bytes").unwrap_or(0);
        let ecn_before = index.get_bool(&record, "ecn_before").unwrap_or(false);
        let capacity = index.get_u64(&record, "capacity_bytes").unwrap_or(0);
        let kmin = index.get_u64(&record, "kmin_bytes").unwrap_or(0);
        let kmax = index.get_u64(&record, "kmax_bytes").unwrap_or(0);
        let pmax_num = index.get_u64(&record, "pmax_numerator").unwrap_or(1);
        let pmax_den = index.get_u64(&record, "pmax_denominator").unwrap_or(1);

        if summary.capacity_bytes.is_none() && capacity > 0 {
            summary.capacity_bytes = Some(capacity);
            summary.kmin_bytes = Some(kmin);
            summary.kmax_bytes = Some(kmax);
            summary.pmax_numerator = Some(pmax_num);
            summary.pmax_denominator = Some(pmax_den);
            summary.is_step_mode = kmin == kmax;
        }

        summary.max_packet_size_bytes = summary.max_packet_size_bytes.max(pkt_size);

        if !seen_payloads.insert(payload_id) {
            summary
                .observed_coverpoints
                .insert("multihop_payload".to_string());
        }
        if ecn_before {
            summary
                .observed_coverpoints
                .insert("ce_already_set".to_string());
        }

        match action.as_str() {
            "enqueue" => summary.enqueue_rows += 1,
            "mark" => summary.mark_rows += 1,
            "drop" => summary.drop_rows += 1,
            _ => {}
        }

        if is_data {
            summary.data_rows += 1;
        } else {
            summary.non_data_rows += 1;
        }

        let Some(depth) = queued_before.checked_add(pkt_size) else {
            summary
                .observed_coverpoints
                .insert("byte_overflow_drop".to_string());
            continue;
        };

        update_min(&mut summary.min_depth_bytes, depth);
        update_max(&mut summary.max_depth_bytes, depth);

        if capacity > 0 {
            update_min(
                &mut summary.min_distance_to_capacity_bytes,
                depth.abs_diff(capacity),
            );
            let short = capacity.saturating_add(1).saturating_sub(depth);
            update_min(&mut summary.bytes_short_of_cap_drop, short);
        }

        if depth > capacity {
            update_min(&mut summary.min_dropped_depth_bytes, depth);
            summary
                .observed_coverpoints
                .insert("byte_cap_drop".to_string());
            continue;
        }

        update_max(&mut summary.max_admitted_depth_bytes, depth);
        summary.observed_depths.insert(depth);
        if depth == capacity {
            summary.at_capacity_admit_rows += 1;
            summary
                .observed_coverpoints
                .insert("at_capacity_admit".to_string());
        }

        if !is_data {
            update_max(&mut summary.max_non_data_depth_bytes, depth);
            if depth < kmin {
                summary
                    .observed_coverpoints
                    .insert("non_data_below_kmin".to_string());
            } else {
                summary
                    .observed_coverpoints
                    .insert("non_data_at_or_above_kmin".to_string());
            }
            continue;
        }

        update_min(&mut summary.min_data_depth_bytes, depth);
        update_max(&mut summary.max_data_depth_bytes, depth);
        summary.observed_data_depths.insert(depth);
        update_min(
            &mut summary.min_data_distance_to_kmin_bytes,
            depth.abs_diff(kmin),
        );
        update_min(
            &mut summary.min_data_distance_to_kmax_bytes,
            depth.abs_diff(kmax),
        );

        if depth < kmin {
            summary.data_rows_below_kmin += 1;
            summary
                .observed_coverpoints
                .insert("below_kmin".to_string());
        } else if depth >= kmax {
            summary.data_rows_at_or_above_kmax += 1;
            summary
                .observed_coverpoints
                .insert("at_or_above_kmax".to_string());
            if depth == kmax {
                summary.at_kmax_boundary_rows += 1;
                summary
                    .observed_coverpoints
                    .insert("at_kmax_boundary".to_string());
            }
        } else {
            summary.data_rows_inside_ramp += 1;
            if depth == kmin {
                summary.at_kmin_ramp_boundary_rows += 1;
                summary
                    .observed_coverpoints
                    .insert("at_kmin_ramp_boundary".to_string());
            }
            if action == "mark" {
                summary.inside_ramp_mark_rows += 1;
                summary
                    .observed_coverpoints
                    .insert("inside_ramp_mark".to_string());
            } else {
                summary.inside_ramp_pass_rows += 1;
                summary
                    .observed_coverpoints
                    .insert("inside_ramp_pass".to_string());
            }
        }
    }

    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn analyzes_days_19_column_aqm_csv() {
        let tmp = tempfile::tempdir().expect("tempdir");
        let path = tmp.path().join("aqm_events.csv");
        let header = "time_ns,event_phase,event_origin_node,event_origin_sequence,node_id,queue_id,payload_id,packet_kind,queued_bytes_before,packet_size_bytes,ecn_before,ecn_after,seed,capacity_bytes,kmin_bytes,kmax_bytes,pmax_numerator,pmax_denominator,action\n";
        let rows = [
            "100,0,1,1,3,0,10,roce_data,0,1000,0,0,16,20000,5000,15000,4,5,enqueue",
            "200,0,1,2,3,0,11,roce_data,4000,1000,0,0,16,20000,5000,15000,4,5,enqueue",
            "300,0,1,3,3,0,12,roce_data,9000,1000,0,1,16,20000,5000,15000,4,5,mark",
            "400,0,1,4,3,0,13,roce_ack,15576,64,0,0,16,20000,5000,15000,4,5,enqueue",
            "500,0,1,5,3,0,12,roce_data,14000,1000,1,1,16,20000,5000,15000,4,5,mark",
        ];
        fs::write(&path, format!("{header}{}\n", rows.join("\n"))).expect("write csv");

        let summary = analyze_aqm_trace(&path).expect("analyze");
        assert_eq!(summary.total_rows, 5);
        assert_eq!(summary.data_rows, 4);
        assert_eq!(summary.non_data_rows, 1);
        assert!(!summary.is_step_mode);
        assert_eq!(summary.capacity_bytes, Some(20_000));
        assert_eq!(summary.max_admitted_depth_bytes, Some(15_640));
        assert_eq!(summary.min_distance_to_capacity_bytes, Some(4_360));
        assert_eq!(summary.bytes_short_of_cap_drop, Some(4_361));
        assert_eq!(summary.data_rows_inside_ramp, 2);
        assert_eq!(summary.inside_ramp_mark_rows, 1);
        assert_eq!(summary.inside_ramp_pass_rows, 1);
        assert_eq!(summary.at_kmin_ramp_boundary_rows, 1);
        assert_eq!(summary.at_kmax_boundary_rows, 1);
        assert!(summary.observed_coverpoints.contains("below_kmin"));
        assert!(
            summary
                .observed_coverpoints
                .contains("at_kmin_ramp_boundary")
        );
        assert!(summary.observed_coverpoints.contains("inside_ramp_mark"));
        assert!(summary.observed_coverpoints.contains("inside_ramp_pass"));
        assert!(summary.observed_coverpoints.contains("at_kmax_boundary"));
        assert!(
            summary
                .observed_coverpoints
                .contains("non_data_at_or_above_kmin")
        );
        assert!(summary.observed_coverpoints.contains("multihop_payload"));
        assert!(summary.observed_coverpoints.contains("ce_already_set"));
        assert!(!summary.observed_coverpoints.contains("at_capacity_admit"));
    }
}
