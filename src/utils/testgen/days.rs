use rand::prelude::*;
use rand::rngs::StdRng;

use super::{
    Mutation, TargetProtocol, TrafficPath, collect_flow_paths, collect_indices, get_nested_u32,
    get_top_level_float, get_traffic_table_mut, mutate_shuffle_edges, set_nested, set_top_level,
    value_to_f64, value_to_i64,
};

const INLINE_TABLE_KEYS: &[&str] = &["arr_dist", "pkt_size_dist", "ecn"];

/// Serializes a scenario TOML value while keeping `arr_dist`, `pkt_size_dist`,
/// and `switch.ecn` as one-line inline tables (required by `scenario::compile`).
pub(super) fn format_toml_document(value: &toml::Value) -> Result<String, String> {
    let table = value
        .as_table()
        .ok_or_else(|| "Top-level TOML value must be a table".to_string())?;
    let mut out = String::new();
    write_toml_table(&mut out, table, &[])?;
    Ok(out)
}

fn is_bare_toml_key(key: &str) -> bool {
    !key.is_empty()
        && key
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn format_toml_key(key: &str) -> String {
    if is_bare_toml_key(key) {
        key.to_string()
    } else {
        toml::Value::String(key.to_string()).to_string()
    }
}

fn format_inline_value(value: &toml::Value) -> String {
    match value {
        toml::Value::Table(table) => {
            if table.is_empty() {
                return "{}".to_string();
            }
            let entries: Vec<String> = table
                .iter()
                .map(|(k, v)| format!("{} = {}", format_toml_key(k), format_inline_value(v)))
                .collect();
            format!("{{ {} }}", entries.join(", "))
        }
        toml::Value::Array(items) => {
            let entries: Vec<String> = items.iter().map(format_inline_value).collect();
            format!("[{}]", entries.join(", "))
        }
        other => other.to_string(),
    }
}

fn is_array_of_tables(value: &toml::Value) -> bool {
    matches!(value, toml::Value::Array(items) if !items.is_empty() && items.iter().all(toml::Value::is_table))
}

fn write_toml_table(
    out: &mut String,
    table: &toml::value::Table,
    prefix: &[String],
) -> Result<(), String> {
    for (key, value) in table {
        let emit_inline = match value {
            toml::Value::Table(_) => INLINE_TABLE_KEYS.contains(&key.as_str()),
            _ => !is_array_of_tables(value),
        };
        if emit_inline {
            out.push_str(&format_toml_key(key));
            out.push_str(" = ");
            out.push_str(&format_inline_value(value));
            out.push('\n');
        }
    }

    for (key, value) in table {
        if let toml::Value::Table(sub) = value {
            if INLINE_TABLE_KEYS.contains(&key.as_str()) {
                continue;
            }
            let mut sub_path = prefix.to_vec();
            sub_path.push(format_toml_key(key));
            let has_direct_entries = sub.is_empty()
                || sub.iter().any(|(k, v)| match v {
                    toml::Value::Table(_) => INLINE_TABLE_KEYS.contains(&k.as_str()),
                    _ => !is_array_of_tables(v),
                });
            if has_direct_entries {
                if !out.is_empty() {
                    out.push('\n');
                }
                out.push('[');
                out.push_str(&sub_path.join("."));
                out.push_str("]\n");
            }
            write_toml_table(out, sub, &sub_path)?;
        }
    }

    for (key, value) in table {
        if is_array_of_tables(value) {
            let mut sub_path = prefix.to_vec();
            sub_path.push(format_toml_key(key));
            let header = sub_path.join(".");
            if let toml::Value::Array(items) = value {
                for item in items {
                    let sub = item
                        .as_table()
                        .ok_or_else(|| "Expected table in array of tables".to_string())?;
                    if !out.is_empty() {
                        out.push('\n');
                    }
                    out.push_str("[[");
                    out.push_str(&header);
                    out.push_str("]]\n");
                    write_toml_table(out, sub, &sub_path)?;
                }
            }
        }
    }

    Ok(())
}

/// Quantizes a nonnegative decimal to `10^-decimal_places` so `f64::to_string`
/// formats cleanly for `scenario::compile`'s `ExactDecimal`.
fn quantize_nonneg_decimal(value: f64, decimal_places: u32) -> f64 {
    if !value.is_finite() || value <= 0.0 {
        return 0.0;
    }
    let scale = 10_f64.powi(decimal_places as i32);
    let scaled = (value * scale).round() as u64;
    format_scaled_u64(scaled, decimal_places)
        .parse::<f64>()
        .unwrap_or(0.0)
}

fn format_scaled_u64(scaled: u64, decimal_places: u32) -> String {
    if decimal_places == 0 {
        return scaled.to_string();
    }
    let divisor = 10_u64.pow(decimal_places);
    let whole = scaled / divisor;
    let frac = scaled % divisor;
    if frac == 0 {
        return format!("{whole}.0");
    }
    let width = decimal_places as usize;
    let mut frac_str = format!("{frac:0width$}");
    while frac_str.ends_with('0') {
        frac_str.pop();
    }
    format!("{whole}.{frac_str}")
}

pub(super) fn apply_days_random_mutations(
    config: &mut toml::Value,
    rng: &mut StdRng,
) -> Vec<Mutation> {
    let mut mutations = Vec::new();
    let mutators: Vec<fn(&mut toml::Value, &mut StdRng) -> Option<Mutation>> = vec![
        mutate_days_duration,
        mutate_days_flow_count,
        mutate_days_initial_delay,
        mutate_days_traffic_size,
        mutate_days_arr_dist,
        mutate_days_pkt_size_dist,
        mutate_days_switch_port_rate,
        mutate_days_switch_capacity,
        mutate_days_propagation_ns,
        mutate_shuffle_edges,
    ];

    let target = rng.random_range(1..=3);
    let mut attempts = 0;
    while mutations.len() < target && attempts < mutators.len() * 3 {
        let idx = rng.random_range(0..mutators.len());
        if let Some(mutation) = mutators[idx](config, rng) {
            mutations.push(mutation);
        }
        attempts += 1;
    }
    mutations
}

pub(super) fn apply_days_targeted_mutations(
    config: &mut toml::Value,
    rng: &mut StdRng,
    protocol: TargetProtocol,
) -> Vec<Mutation> {
    let mutators: Vec<fn(&mut toml::Value, &mut StdRng) -> Option<Mutation>> = match protocol {
        TargetProtocol::Dcqcn => vec![
            mutate_days_dcqcn_rate_and_bounds,
            mutate_days_dcqcn_g,
            mutate_days_dcqcn_ai_hai,
            mutate_days_dcqcn_alpha_interval,
            mutate_days_dcqcn_decrease_interval,
            mutate_days_dcqcn_rp_timer,
            mutate_days_dcqcn_fast_recovery_times,
            mutate_days_dcqcn_clamp_target_rate,
            mutate_days_dcqcn_cnp_interval,
            mutate_days_dcqcn_pacing_interval,
            mutate_switch_ecn_ramp,
        ],
        TargetProtocol::Aqm => vec![
            mutate_switch_ecn_ramp,
            mutate_switch_ecn_ramp,
            mutate_days_switch_port_rate,
            mutate_days_pkt_size_dist,
            mutate_days_traffic_size,
        ],
        TargetProtocol::Pfc => vec![
            mutate_pfc_thresholds,
            mutate_pfc_thresholds,
            mutate_pfc_multi_priority,
            mutate_days_pkt_size_dist,
            mutate_days_switch_port_rate,
        ],
        TargetProtocol::Drr => vec![
            mutate_switch_weights,
            mutate_drr_pkt_size,
            mutate_days_arr_dist,
        ],
        TargetProtocol::Wfq => vec![
            mutate_switch_weights,
            mutate_pfc_thresholds,
            mutate_days_pkt_size_dist,
            mutate_days_arr_dist,
        ],
        TargetProtocol::Wrr => vec![
            mutate_switch_weights,
            mutate_days_pkt_size_dist,
            mutate_days_arr_dist,
        ],
        TargetProtocol::Sp => vec![
            mutate_switch_priorities,
            mutate_pfc_thresholds,
            mutate_days_pkt_size_dist,
            mutate_days_arr_dist,
        ],
        TargetProtocol::Tcp => vec![
            mutate_tcp_cc_algorithm,
            mutate_tcp_queue_capacity,
            mutate_tcp_mss,
            mutate_days_traffic_size,
            mutate_days_propagation_ns,
        ],
        TargetProtocol::Cubic => vec![
            mutate_tcp_queue_capacity,
            mutate_tcp_mss,
            mutate_days_traffic_size,
            mutate_days_propagation_ns,
        ],
    };

    let picks = rng.random_range(1..=2).min(mutators.len());
    let mut mutations = Vec::new();
    let mut attempts = 0;
    while mutations.len() < picks && attempts < mutators.len() * 2 {
        let mutator = *mutators.choose(rng).unwrap();
        if let Some(mutation) = mutator(config, rng) {
            mutations.push(mutation);
        }
        attempts += 1;
    }
    mutations
}

fn max_initial_delay(config: &toml::Value) -> f64 {
    let mut max_delay = 0.0_f64;
    for key in ["flow", "flow_set", "collective", "collective_set"] {
        if let Some(arr) = config.get(key).and_then(toml::Value::as_array) {
            for entry in arr {
                if let Some(delay) = entry
                    .get("traffic")
                    .and_then(|t| t.get("initial_delay"))
                    .and_then(value_to_f64)
                {
                    max_delay = max_delay.max(delay);
                }
            }
        }
    }
    max_delay
}

fn max_packet_arr_interval(config: &toml::Value) -> f64 {
    let mut max_interval = 0.0_f64;
    for key in ["flow", "flow_set"] {
        if let Some(arr) = config.get(key).and_then(toml::Value::as_array) {
            for entry in arr {
                let is_pkt_dist = entry
                    .get("flow_type")
                    .and_then(toml::Value::as_str)
                    .is_some_and(|t| t == "PacketDistribution");
                if !is_pkt_dist {
                    continue;
                }
                if let Some(high) = entry
                    .get("traffic")
                    .and_then(|t| t.get("arr_dist"))
                    .and_then(|d| d.get("high"))
                    .and_then(value_to_f64)
                {
                    max_interval = max_interval.max(high);
                }
            }
        }
    }
    max_interval
}

fn config_has_tcp(config: &toml::Value) -> bool {
    for key in ["flow", "flow_set"] {
        if let Some(arr) = config.get(key).and_then(toml::Value::as_array) {
            if arr.iter().any(|entry| {
                entry
                    .get("flow_type")
                    .and_then(toml::Value::as_str)
                    .is_some_and(|t| t.eq_ignore_ascii_case("tcp"))
            }) {
                return true;
            }
        }
    }
    false
}

fn max_frame_bytes(config: &toml::Value) -> u64 {
    let mut max_bytes = 64_u64;
    for key in ["flow", "flow_set", "collective", "collective_set"] {
        if let Some(arr) = config.get(key).and_then(toml::Value::as_array) {
            for entry in arr {
                if let Some(traffic) = entry.get("traffic") {
                    if let Some(dist) = traffic.get("pkt_size_dist") {
                        for bound in ["low", "high"] {
                            if let Some(sz) = dist.get(bound).and_then(value_to_i64) {
                                if sz > 0 {
                                    max_bytes = max_bytes.max(sz as u64);
                                }
                            }
                        }
                    }
                    if let Some(ack) = traffic
                        .get("roce")
                        .and_then(|r| r.get("ack_size_bytes"))
                        .and_then(value_to_i64)
                    {
                        if ack > 0 {
                            max_bytes = max_bytes.max(ack as u64);
                        }
                    }
                }
            }
        }
    }
    max_bytes
}

fn max_propagation_ns(config: &toml::Value) -> u64 {
    let Some(link) = config.get("link").and_then(toml::Value::as_table) else {
        return 0;
    };
    if let Some(ns) = link.get("propagation_ns").and_then(value_to_i64) {
        return ns.max(0) as u64;
    }
    if let Some(tiers) = link
        .get("propagation_tiers")
        .and_then(toml::Value::as_table)
    {
        return [
            "host_to_edge_ns",
            "edge_to_aggregation_ns",
            "aggregation_to_core_ns",
        ]
        .iter()
        .filter_map(|k| tiers.get(*k).and_then(value_to_i64))
        .map(|v| v.max(0) as u64)
        .max()
        .unwrap_or(0);
    }
    0
}

fn pfc_required_headroom_for_config(config: &toml::Value) -> u64 {
    let rate_bps = config
        .get("switch")
        .and_then(|s| s.get("port_rate"))
        .and_then(value_to_i64)
        .filter(|&v| v > 0)
        .map(|v| v as u64)
        .unwrap_or(1_000_000_000);
    let prop_ns = max_propagation_ns(config);
    let max_frame = max_frame_bytes(config);
    let pause_tx_ns = (64_u128 * 8_000_000_000).div_ceil(u128::from(rate_bps)) as u64;
    let reverse_delay_ns = prop_ns.saturating_add(pause_tx_ns);
    let line_bytes =
        days_executor::pfc_line_rate_bytes(rate_bps, prop_ns, reverse_delay_ns).unwrap_or(0);
    let required = days_executor::pfc_required_headroom_bytes(max_frame, line_bytes)
        .unwrap_or(u128::from(max_frame) * 2);
    u64::try_from(required).unwrap_or(u64::MAX / 4)
}

fn has_pfc_headroom_by_rate(config: &toml::Value) -> bool {
    config
        .get("link")
        .and_then(|l| l.get("pfc"))
        .and_then(|p| p.get("headroom_by_rate"))
        .is_some()
}

fn has_ecn_by_rate(config: &toml::Value) -> bool {
    config
        .get("switch")
        .and_then(|s| s.get("ecn_by_rate"))
        .is_some()
}

fn is_rail_topology(config: &toml::Value) -> bool {
    config
        .get("topology")
        .and_then(|t| t.get("spectrum_x"))
        .is_some()
}

/// Ensures every active flat PFC priority satisfies `0 <= xon < xoff` and
/// `buffer_capacity - xoff >= required_headroom`.
fn ensure_pfc_headroom(config: &mut toml::Value) {
    let is_pfc = config
        .get("link")
        .and_then(|l| l.get("mode"))
        .and_then(toml::Value::as_str)
        .is_some_and(|m| m == "Pfc");
    if !is_pfc || has_pfc_headroom_by_rate(config) {
        return;
    }
    let required = pfc_required_headroom_for_config(config);
    let frame = max_frame_bytes(config);
    let Some(pfc) = config
        .as_table_mut()
        .and_then(|t| t.get_mut("link"))
        .and_then(toml::Value::as_table_mut)
        .and_then(|l| l.get_mut("pfc"))
        .and_then(toml::Value::as_table_mut)
    else {
        return;
    };
    if pfc.contains_key("by_tier") {
        return;
    }
    let Some(mut xoff) = read_u64_array_8(pfc.get("xoff")) else {
        return;
    };
    let Some(mut xon) = read_u64_array_8(pfc.get("xon")) else {
        return;
    };
    let Some(mut cap) = read_u64_array_8(pfc.get("buffer_capacity")) else {
        return;
    };
    let quanta = read_u64_array_8(pfc.get("pause_quanta"));

    for p in 0..8 {
        let enabled = xoff[p] > 0 && quanta.is_none_or(|q| q[p] > 0);
        if !enabled {
            continue;
        }
        if xon[p] >= xoff[p] {
            xon[p] = xoff[p] / 2;
        }
        let min_cap = xoff[p].saturating_add(required);
        if cap[p] < min_cap {
            cap[p] = min_cap.saturating_add(frame);
        }
        // Keep xoff valid as well.
        xoff[p] = xoff[p].max(1);
    }

    pfc.insert("xoff".to_string(), to_u64_toml_array(&xoff));
    pfc.insert("xon".to_string(), to_u64_toml_array(&xon));
    pfc.insert("buffer_capacity".to_string(), to_u64_toml_array(&cap));
}

fn read_u64_array_8(value: Option<&toml::Value>) -> Option<[u64; 8]> {
    let arr = value?.as_array()?;
    if arr.len() != 8 {
        return None;
    }
    let mut out = [0_u64; 8];
    for (idx, item) in arr.iter().enumerate() {
        let v = value_to_i64(item)?;
        if v < 0 {
            return None;
        }
        out[idx] = v as u64;
    }
    Some(out)
}

fn to_u64_toml_array(values: &[u64; 8]) -> toml::Value {
    toml::Value::Array(
        values
            .iter()
            .map(|&v| toml::Value::Integer(v.min(i64::MAX as u64) as i64))
            .collect(),
    )
}

fn mutate_days_duration(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let duration = get_top_level_float(config, "duration")?;
    let factors = [0.5, 0.75, 1.25, 1.5, 2.0];
    let factor = *factors.choose(rng)?;
    let floor = (max_initial_delay(config) * 2.0 + 0.000_05)
        .max(max_packet_arr_interval(config) * 4.0)
        .max(if config_has_tcp(config) {
            0.01
        } else {
            0.000_05
        });
    let ceiling = (duration * 2.0).max(floor).min(10.0_f64.max(floor));
    let new_value = quantize_nonneg_decimal((duration * factor).clamp(floor, ceiling), 9);
    if new_value <= 0.0 || (new_value - duration).abs() < 1e-12 {
        return None;
    }
    set_top_level(config, "duration", toml::Value::Float(new_value));
    Some(Mutation::TweakDuration {
        from: duration,
        to: new_value,
    })
}

fn mutate_days_flow_count(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let indices = collect_indices(config, "flow_set", "flow_count");
    let idx = *indices.choose(rng)?;
    let flow_count = get_nested_u32(config, "flow_set", idx, "flow_count")?;
    let structural = config
        .get("flow_set")
        .and_then(toml::Value::as_array)
        .and_then(|arr| arr.get(idx))
        .and_then(|fs| fs.get("pairing"))
        .and_then(toml::Value::as_str)
        .is_some_and(|p| p != "Random");

    let factors: &[f64] = if structural {
        &[0.5, 0.75]
    } else {
        &[0.5, 0.75, 1.5, 2.0]
    };
    let factor = *factors.choose(rng)?;
    let mut new_value = ((flow_count as f64) * factor).round() as u32;
    new_value = new_value.clamp(1, 64);
    if structural {
        new_value = new_value.min(flow_count);
    }
    if new_value == flow_count {
        if structural {
            if flow_count <= 1 {
                return None;
            }
            new_value = flow_count - 1;
        } else {
            new_value = (flow_count + 1).min(64);
        }
    }
    if new_value == flow_count {
        return None;
    }
    set_nested(
        config,
        "flow_set",
        idx,
        "flow_count",
        toml::Value::Integer(i64::from(new_value)),
    );
    Some(Mutation::TweakFlowCount {
        from: flow_count,
        to: new_value,
    })
}

fn mutate_days_initial_delay(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let duration = get_top_level_float(config, "duration").unwrap_or(1.0);
    let max_delay = (duration * 0.2).max(0.0);
    if max_delay < 1e-9 {
        return None;
    }
    let paths = collect_flow_paths(config);
    let path = paths.choose(rng)?.clone();
    let traffic = get_traffic_table_mut(config, &path)?;
    let current = traffic
        .get("initial_delay")
        .and_then(value_to_f64)
        .unwrap_or(0.0);

    let new_value = if current < 1e-12 {
        let fracs = [0.01, 0.02, 0.05, 0.1];
        quantize_nonneg_decimal(duration * *fracs.choose(rng)?, 9)
    } else if rng.random_bool(0.35) {
        0.0
    } else {
        let factors = [0.5, 1.5, 2.0];
        quantize_nonneg_decimal((current * *factors.choose(rng)?).min(max_delay), 9)
    };
    if (new_value - current).abs() < 1e-12 {
        return None;
    }
    traffic.insert("initial_delay".to_string(), toml::Value::Float(new_value));
    Some(Mutation::TweakInitialDelay {
        from: current,
        to: new_value,
    })
}

fn mutate_days_traffic_size(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let paths = collect_flow_paths(config);
    let path = paths.choose(rng)?.clone();
    let duration_cap = get_top_level_float(config, "duration").unwrap_or(1.0);
    let traffic = get_traffic_table_mut(config, &path)?;

    if let Some(size) = traffic.get("size").and_then(value_to_i64) {
        if size <= 0 {
            return None;
        }
        let pkt_bytes = traffic
            .get("pkt_size_dist")
            .and_then(|d| d.get("high").or_else(|| d.get("low")))
            .and_then(value_to_i64)
            .filter(|&v| v > 0)
            .unwrap_or(1000) as u64;
        let current = size as u64;
        let factors = [0.5, 0.75, 1.25, 1.5, 2.0];
        let factor = *factors.choose(rng)?;
        let min_bytes = pkt_bytes.saturating_mul(2).max(1000);
        let max_bytes = current
            .saturating_mul(2)
            .max(min_bytes)
            .min(4_000_000_u64.max(min_bytes));
        let new_size = ((current as f64) * factor).round() as u64;
        let new_size = new_size.clamp(min_bytes, max_bytes);
        if new_size == current {
            return None;
        }
        traffic.insert("size".to_string(), toml::Value::Integer(new_size as i64));
        return Some(Mutation::TweakTrafficSize {
            from: current,
            to: new_size,
        });
    }

    if let Some(flow_dur) = traffic.get("duration").and_then(value_to_f64) {
        let factors = [0.5, 0.75, 1.25, 1.5, 2.0];
        let factor = *factors.choose(rng)?;
        let new_dur = quantize_nonneg_decimal(
            (flow_dur * factor).clamp(0.000_05, duration_cap.max(0.000_05)),
            9,
        );
        if new_dur <= 0.0 || (new_dur - flow_dur).abs() < 1e-12 {
            return None;
        }
        traffic.insert("duration".to_string(), toml::Value::Float(new_dur));
        return Some(Mutation::TweakDistribution {
            field: "duration".to_string(),
            dist_type: "duration".to_string(),
            from: flow_dur.to_string(),
            to: new_dur.to_string(),
        });
    }

    None
}

fn flow_entry_type<'a>(config: &'a toml::Value, path: &TrafficPath) -> Option<&'a str> {
    let (key, idx) = path.key_and_index();
    config
        .get(key)?
        .as_array()?
        .get(idx)?
        .get("flow_type")?
        .as_str()
}

fn mutate_days_arr_dist(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let duration = get_top_level_float(config, "duration").unwrap_or(1.0);
    let paths: Vec<TrafficPath> = collect_flow_paths(config)
        .into_iter()
        .filter(|p| flow_entry_type(config, p) == Some("PacketDistribution"))
        .collect();
    let path = paths.choose(rng)?.clone();
    let traffic = get_traffic_table_mut(config, &path)?;
    let dist = traffic.get_mut("arr_dist")?.as_table_mut()?;
    let dist_type = dist.get("type")?.as_str()?.to_string();
    let factors = [0.5, 0.75, 1.25, 1.5, 2.0];
    let factor = *factors.choose(rng)?;

    match dist_type.as_str() {
        "Uniform" => {
            let low = dist.get("low").and_then(value_to_f64)?;
            let max_interval = (duration * 0.25).max(0.000_000_1);
            let new_val =
                quantize_nonneg_decimal((low * factor).clamp(0.000_000_1, max_interval), 9);
            if new_val <= 0.0 || (new_val - low).abs() < 1e-12 {
                return None;
            }
            dist.insert("low".to_string(), toml::Value::Float(new_val));
            dist.insert("high".to_string(), toml::Value::Float(new_val));
            Some(Mutation::TweakDistribution {
                field: "arr_dist".to_string(),
                dist_type,
                from: format!("low={low},high={low}"),
                to: format!("low={new_val},high={new_val}"),
            })
        }
        "DiscreteUniform" => {
            let low = dist.get("low").and_then(value_to_i64)?;
            let new_val = (((low as f64) * factor).round() as i64).max(1);
            if new_val == low {
                return None;
            }
            dist.insert("low".to_string(), toml::Value::Integer(new_val));
            dist.insert("high".to_string(), toml::Value::Integer(new_val));
            Some(Mutation::TweakDistribution {
                field: "arr_dist".to_string(),
                dist_type,
                from: format!("low={low},high={low}"),
                to: format!("low={new_val},high={new_val}"),
            })
        }
        _ => None,
    }
}

fn mutate_days_pkt_size_with_candidates(
    config: &mut toml::Value,
    rng: &mut StdRng,
    candidates: &[i64],
) -> Option<Mutation> {
    let paths = collect_flow_paths(config);
    let path = paths.choose(rng)?.clone();
    let headroom_by_rate = has_pfc_headroom_by_rate(config);
    let traffic = get_traffic_table_mut(config, &path)?;
    let size_limit = traffic
        .get("size")
        .and_then(value_to_i64)
        .filter(|&v| v > 0)
        .unwrap_or(i64::MAX);
    let dist = traffic.get_mut("pkt_size_dist")?.as_table_mut()?;
    let dist_type = dist.get("type")?.as_str()?.to_string();
    if !matches!(dist_type.as_str(), "Uniform" | "DiscreteUniform") {
        return None;
    }
    let current = dist.get("low").and_then(value_to_i64)?;
    let choices: Vec<i64> = candidates
        .iter()
        .copied()
        .filter(|&v| v >= 64 && v <= size_limit && v != current)
        .filter(|&v| !headroom_by_rate || v <= current)
        .collect();
    let new_val = *choices.choose(rng)?;
    dist.insert("low".to_string(), toml::Value::Integer(new_val));
    dist.insert("high".to_string(), toml::Value::Integer(new_val));
    ensure_pfc_headroom(config);
    Some(Mutation::TweakDistribution {
        field: "pkt_size_dist".to_string(),
        dist_type,
        from: format!("low={current},high={current}"),
        to: format!("low={new_val},high={new_val}"),
    })
}

fn mutate_days_pkt_size_dist(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    mutate_days_pkt_size_with_candidates(config, rng, &[250, 500, 750, 1000, 1200, 1500, 2000])
}

fn mutate_drr_pkt_size(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    // Includes sizes above the 1500 B base quantum to exercise `multi_wrap_grant`.
    mutate_days_pkt_size_with_candidates(config, rng, &[500, 750, 1000, 1500, 2000, 2500, 3000])
}

fn mutate_tcp_mss(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    mutate_days_pkt_size_with_candidates(config, rng, &[500, 750, 1000, 1200, 1460, 1500])
}

fn mutate_days_switch_port_rate(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    if has_ecn_by_rate(config) || has_pfc_headroom_by_rate(config) {
        return None;
    }
    let current = config
        .get("switch")
        .and_then(|s| s.get("port_rate"))
        .and_then(value_to_i64)?;
    if current <= 0 {
        return None;
    }
    let factors = [0.5, 0.75, 1.25, 1.5, 2.0];
    let factor = *factors.choose(rng)?;
    let new_value = (((current as f64) * factor).round() as i64).clamp(1_000_000, 400_000_000_000);
    if new_value == current {
        return None;
    }
    let switch = config.as_table_mut()?.get_mut("switch")?.as_table_mut()?;
    switch.insert("port_rate".to_string(), toml::Value::Integer(new_value));
    ensure_pfc_headroom(config);
    Some(Mutation::TweakSwitchPortRate {
        from: current as f64,
        to: new_value as f64,
    })
}

fn mutate_days_switch_capacity(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let switch = config.as_table_mut()?.get_mut("switch")?.as_table_mut()?;
    let current = switch.get("capacity").and_then(value_to_i64)?;
    let factors = [0.5, 0.75, 1.5, 2.0];
    let factor = *factors.choose(rng)?;
    let new_value = (((current as f64) * factor).round() as i64).clamp(2, 4096);
    if new_value == current {
        return None;
    }
    switch.insert("capacity".to_string(), toml::Value::Integer(new_value));
    Some(Mutation::TweakSwitchCapacity {
        from: current,
        to: new_value,
    })
}

fn mutate_tcp_queue_capacity(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let switch = config.as_table_mut()?.get_mut("switch")?.as_table_mut()?;
    let current = switch.get("capacity").and_then(value_to_i64)?;
    let candidates = [2_i64, 4, 6, 8, 10, 12, 16, 24, 32];
    let choices: Vec<i64> = candidates
        .iter()
        .copied()
        .filter(|&v| v != current)
        .collect();
    let new_value = *choices.choose(rng)?;
    switch.insert("capacity".to_string(), toml::Value::Integer(new_value));
    Some(Mutation::TweakSwitchCapacity {
        from: current,
        to: new_value,
    })
}

fn mutate_days_propagation_ns(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    if is_rail_topology(config)
        || has_pfc_headroom_by_rate(config)
        || config
            .get("link")
            .and_then(|l| l.get("propagation_tiers"))
            .is_some()
    {
        return None;
    }
    let current = config
        .get("link")
        .and_then(|l| l.get("propagation_ns"))
        .and_then(value_to_i64)
        .unwrap_or(0)
        .max(0) as u64;
    let candidates: &[u64] = if config_has_tcp(config) {
        &[0, 1_000, 10_000, 50_000, 100_000, 500_000]
    } else {
        &[0, 50, 100, 500, 1_000, 5_000]
    };
    let choices: Vec<u64> = candidates
        .iter()
        .copied()
        .filter(|&v| v != current)
        .collect();
    let new_value = *choices.choose(rng)?;
    let root = config.as_table_mut()?;
    let link = root
        .entry("link".to_string())
        .or_insert_with(|| toml::Value::Table(toml::value::Table::new()))
        .as_table_mut()?;
    link.insert(
        "propagation_ns".to_string(),
        toml::Value::Integer(new_value as i64),
    );
    ensure_pfc_headroom(config);
    Some(Mutation::TweakPropagationNs {
        from: current,
        to: new_value,
    })
}

/// Perturbs Days `switch.ecn` (`kmin_bytes`, `kmax_bytes`, `pmax`) and
/// `switch.ecn_capacity_bytes` while preserving `ecn_ramp_policy_check`:
/// `1 <= kmin <= kmax <= capacity`, `0 < pmax <= 1`, and `kmin == kmax => pmax == 1`.
fn mutate_switch_ecn_ramp(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    if has_ecn_by_rate(config) {
        return None;
    }
    let pkt_bytes = max_frame_bytes(config).max(64);
    let switch = config.as_table_mut()?.get_mut("switch")?.as_table_mut()?;
    let cap = switch
        .get("ecn_capacity_bytes")
        .and_then(value_to_i64)
        .filter(|&v| v >= 1)? as u64;
    let ecn = switch.get("ecn")?.as_table()?;
    let kmin = ecn
        .get("kmin_bytes")
        .and_then(value_to_i64)
        .filter(|&v| v >= 1)? as u64;
    let kmax = ecn
        .get("kmax_bytes")
        .and_then(value_to_i64)
        .filter(|&v| v >= 1)? as u64;
    let pmax = ecn.get("pmax").and_then(value_to_f64)?;
    let from = format!("cap={cap},kmin={kmin},kmax={kmax},pmax={pmax}");

    let mut new_cap = cap;
    let mut new_kmin = kmin;
    let mut new_kmax = kmax;
    let mut new_pmax = pmax;

    let pmax_choices = [0.1, 0.2, 0.25, 0.5, 0.75, 0.8, 0.9, 1.0];
    match rng.random_range(0..4) {
        0 => {
            // Adjust byte capacity (small enough to hit byte_cap_drop / at_capacity_admit).
            let factors = [0.5, 0.75, 1.5, 2.0];
            let factor = *factors.choose(rng)?;
            let cap_lo = pkt_bytes.min(cap).max(1);
            let cap_hi = 4_000_000_u64.max(cap).max(cap_lo);
            new_cap = (((cap as f64) * factor).round() as u64).clamp(cap_lo, cap_hi);
            new_kmax = new_kmax.min(new_cap).max(1);
            new_kmin = new_kmin.min(new_kmax).max(1);
        }
        1 => {
            // Probabilistic ramp: ensure kmin < kmax <= cap when cap >= 2.
            if new_cap < 2 * pkt_bytes {
                new_cap = new_cap.max(4 * pkt_bytes);
            }
            let low_frac = *[0.2, 0.3, 0.5, 0.6].choose(rng)?;
            let high_frac = *[0.6, 0.75, 0.85, 0.95, 1.0].choose(rng)?;
            let lo = ((new_cap as f64 * low_frac).round() as u64).clamp(1, new_cap - 1);
            let hi = ((new_cap as f64 * high_frac).round() as u64).clamp(lo + 1, new_cap);
            new_kmin = lo;
            new_kmax = hi;
            new_pmax = *pmax_choices.choose(rng)?;
        }
        2 => {
            // Step mode: kmin == kmax, which requires pmax == 1.
            let frac = *[0.25, 0.5, 0.75, 1.0].choose(rng)?;
            let step = ((new_cap as f64 * frac).round() as u64).clamp(1, new_cap);
            new_kmin = step;
            new_kmax = step;
            new_pmax = 1.0;
        }
        _ => {
            // Perturb pmax (separating kmin < kmax if step mode and pmax < 1).
            let chosen = *pmax_choices.choose(rng)?;
            new_pmax = chosen;
            if new_kmin == new_kmax && chosen < 1.0 {
                if new_cap < 2 {
                    new_cap = pkt_bytes.max(2);
                }
                if new_kmax < new_cap {
                    new_kmax = (new_kmax + pkt_bytes).min(new_cap);
                } else {
                    new_kmin = new_kmax.saturating_sub(pkt_bytes).max(1);
                }
                if new_kmin == new_kmax {
                    new_kmin = 1;
                    new_kmax = new_cap;
                }
            }
        }
    }

    // Enforce exact invariants before writing back.
    new_cap = new_cap.max(1);
    new_kmax = new_kmax.clamp(1, new_cap);
    new_kmin = new_kmin.clamp(1, new_kmax);
    if new_kmin == new_kmax {
        new_pmax = 1.0;
    } else {
        new_pmax = quantize_nonneg_decimal(new_pmax.clamp(0.01, 1.0), 4);
    }

    let to = format!("cap={new_cap},kmin={new_kmin},kmax={new_kmax},pmax={new_pmax}");
    if from == to {
        return None;
    }
    switch.insert(
        "ecn_capacity_bytes".to_string(),
        toml::Value::Integer(new_cap as i64),
    );
    let ecn_mut = switch.get_mut("ecn")?.as_table_mut()?;
    ecn_mut.insert(
        "kmin_bytes".to_string(),
        toml::Value::Integer(new_kmin as i64),
    );
    ecn_mut.insert(
        "kmax_bytes".to_string(),
        toml::Value::Integer(new_kmax as i64),
    );
    ecn_mut.insert("pmax".to_string(), toml::Value::Float(new_pmax));

    Some(Mutation::TweakSwitchEcnRamp { from, to })
}

fn collect_days_dcqcn_paths(config: &toml::Value) -> Vec<(TrafficPath, bool)> {
    let mut out = Vec::new();
    for path in collect_flow_paths(config) {
        let Some(flow_type) = flow_entry_type(config, &path) else {
            continue;
        };
        let is_unreliable_dcqcn = flow_type.eq_ignore_ascii_case("dcqcn");
        let is_roce = flow_type.eq_ignore_ascii_case("roce");
        if !is_unreliable_dcqcn && !is_roce {
            continue;
        }
        let (key, idx) = path.key_and_index();
        let entry = &config[key][idx];
        let has_dcqcn = entry
            .get("traffic")
            .and_then(|t| t.get("dcqcn"))
            .and_then(toml::Value::as_table)
            .is_some();
        let roce_nocc = entry
            .get("traffic")
            .and_then(|t| t.get("roce"))
            .and_then(|r| r.get("congestion_control"))
            .and_then(toml::Value::as_str)
            .is_some_and(|cc| cc.eq_ignore_ascii_case("none"));
        if has_dcqcn && !roce_nocc {
            out.push((path, is_unreliable_dcqcn));
        }
    }
    out
}

fn get_dcqcn_mut<'a>(
    config: &'a mut toml::Value,
    path: &TrafficPath,
) -> Option<&'a mut toml::value::Table> {
    get_traffic_table_mut(config, path)?
        .get_mut("dcqcn")?
        .as_table_mut()
}

fn mutate_days_dcqcn_rate_and_bounds(
    config: &mut toml::Value,
    rng: &mut StdRng,
) -> Option<Mutation> {
    let paths = collect_days_dcqcn_paths(config);
    let (path, _) = paths.choose(rng)?.clone();
    let table = get_dcqcn_mut(config, &path)?;
    let max_rate = table.get("max_rate_gbps").and_then(value_to_f64)?;
    let cur_rate = table
        .get("rate_gbps")
        .and_then(value_to_f64)
        .unwrap_or(max_rate);
    let min_rate = table
        .get("min_rate_gbps")
        .and_then(value_to_f64)
        .unwrap_or(0.1);

    match rng.random_range(0..3) {
        0 => {
            let factor = *[0.5, 0.75, 1.5, 2.0].choose(rng)?;
            let new_rate = quantize_nonneg_decimal((cur_rate * factor).clamp(0.01, 400.0), 6);
            if (new_rate - cur_rate).abs() < 1e-9 {
                return None;
            }
            table.insert("rate_gbps".to_string(), toml::Value::Float(new_rate));
            if new_rate > max_rate {
                table.insert("max_rate_gbps".to_string(), toml::Value::Float(new_rate));
            }
            if new_rate < min_rate {
                let adjusted_min = quantize_nonneg_decimal((new_rate * 0.5).max(0.001), 6);
                table.insert(
                    "min_rate_gbps".to_string(),
                    toml::Value::Float(adjusted_min),
                );
            }
            Some(Mutation::TweakDcqcnRateGbps {
                from: cur_rate,
                to: new_rate,
            })
        }
        1 => {
            let ratio = *[0.1, 0.25, 0.5, 0.8, 0.95].choose(rng)?;
            let lo = 0.001_f64.min(cur_rate);
            let new_min = quantize_nonneg_decimal((cur_rate * ratio).clamp(lo, cur_rate), 6);
            if (new_min - min_rate).abs() < 1e-9 {
                return None;
            }
            table.insert("min_rate_gbps".to_string(), toml::Value::Float(new_min));
            Some(Mutation::TweakDcqcnMinRateGbps {
                from: min_rate,
                to: new_min,
            })
        }
        _ => {
            let ratio = *[1.0, 1.1, 1.5, 2.0].choose(rng)?;
            let hi = 400.0_f64.max(cur_rate);
            let new_max = quantize_nonneg_decimal((cur_rate * ratio).clamp(cur_rate, hi), 6);
            if (new_max - max_rate).abs() < 1e-9 {
                return None;
            }
            table.insert("max_rate_gbps".to_string(), toml::Value::Float(new_max));
            Some(Mutation::TweakDcqcnMaxRateGbps {
                from: max_rate,
                to: new_max,
            })
        }
    }
}

fn mutate_days_dcqcn_g(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let paths = collect_days_dcqcn_paths(config);
    let (path, _) = paths.choose(rng)?.clone();
    let table = get_dcqcn_mut(config, &path)?;
    let current = table.get("g").and_then(value_to_f64).unwrap_or(0.00390625);
    let candidates = [0.00390625, 0.015625, 0.0625, 0.125, 0.25, 0.5, 0.75];
    let choices: Vec<f64> = candidates
        .iter()
        .copied()
        .filter(|v| (*v - current).abs() > 1e-9)
        .collect();
    let new_value = *choices.choose(rng)?;
    table.insert("g".to_string(), toml::Value::Float(new_value));
    Some(Mutation::TweakDcqcnG {
        from: current,
        to: new_value,
    })
}

fn mutate_days_dcqcn_ai_hai(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let paths = collect_days_dcqcn_paths(config);
    let (path, _) = paths.choose(rng)?.clone();
    let table = get_dcqcn_mut(config, &path)?;
    if rng.random_bool(0.5) {
        let current = table
            .get("ai_rate_gbps")
            .and_then(value_to_f64)
            .unwrap_or(0.05);
        let candidates = [0.005, 0.05, 0.1, 0.5, 1.0, 2.0];
        let choices: Vec<f64> = candidates
            .iter()
            .copied()
            .filter(|v| (*v - current).abs() > 1e-9)
            .collect();
        let new_value = *choices.choose(rng)?;
        table.insert("ai_rate_gbps".to_string(), toml::Value::Float(new_value));
        Some(Mutation::TweakDcqcnAiRateGbps {
            from: current,
            to: new_value,
        })
    } else {
        let current = table
            .get("hai_rate_gbps")
            .and_then(value_to_f64)
            .unwrap_or(0.1);
        let candidates = [0.01, 0.1, 0.5, 1.0, 2.0, 5.0];
        let choices: Vec<f64> = candidates
            .iter()
            .copied()
            .filter(|v| (*v - current).abs() > 1e-9)
            .collect();
        let new_value = *choices.choose(rng)?;
        table.insert("hai_rate_gbps".to_string(), toml::Value::Float(new_value));
        Some(Mutation::TweakDcqcnHaiRateGbps {
            from: current,
            to: new_value,
        })
    }
}

fn mutate_days_dcqcn_u64(
    config: &mut toml::Value,
    rng: &mut StdRng,
    key: &str,
    default: u64,
    candidates: &[u64],
    only_unreliable: bool,
) -> Option<(u64, u64)> {
    let paths: Vec<TrafficPath> = collect_days_dcqcn_paths(config)
        .into_iter()
        .filter(|(_, unreliable)| !only_unreliable || *unreliable)
        .map(|(path, _)| path)
        .collect();
    let path = paths.choose(rng)?.clone();
    let table = get_dcqcn_mut(config, &path)?;
    let current = table
        .get(key)
        .and_then(value_to_i64)
        .map(|v| v.max(0) as u64)
        .unwrap_or(default);
    let choices: Vec<u64> = candidates
        .iter()
        .copied()
        .filter(|&v| v != current)
        .collect();
    let new_value = *choices.choose(rng)?;
    table.insert(key.to_string(), toml::Value::Integer(new_value as i64));
    Some((current, new_value))
}

fn mutate_days_dcqcn_alpha_interval(
    config: &mut toml::Value,
    rng: &mut StdRng,
) -> Option<Mutation> {
    let (from, to) = mutate_days_dcqcn_u64(
        config,
        rng,
        "alpha_resume_interval_ns",
        1_000,
        &[500, 1_000, 2_000, 5_000, 10_000, 50_000],
        false,
    )?;
    Some(Mutation::TweakDcqcnAlphaIntervalNs { from, to })
}

fn mutate_days_dcqcn_decrease_interval(
    config: &mut toml::Value,
    rng: &mut StdRng,
) -> Option<Mutation> {
    let (from, to) = mutate_days_dcqcn_u64(
        config,
        rng,
        "rate_decrease_interval_ns",
        4_000,
        &[1_000, 2_000, 4_000, 10_000, 25_000, 50_000],
        false,
    )?;
    Some(Mutation::TweakDcqcnDecreaseIntervalNs { from, to })
}

fn mutate_days_dcqcn_rp_timer(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let (from, to) = mutate_days_dcqcn_u64(
        config,
        rng,
        "rp_timer_ns",
        900_000,
        &[4_000, 8_000, 10_000, 25_000, 50_000, 100_000, 250_000],
        false,
    )?;
    Some(Mutation::TweakDcqcnRpTimerNs { from, to })
}

fn mutate_days_dcqcn_fast_recovery_times(
    config: &mut toml::Value,
    rng: &mut StdRng,
) -> Option<Mutation> {
    let (from, to) = mutate_days_dcqcn_u64(
        config,
        rng,
        "fast_recovery_times",
        1,
        &[0, 1, 2, 3, 5],
        false,
    )?;
    Some(Mutation::TweakDcqcnFastRecoveryTimes {
        from: from as u32,
        to: to as u32,
    })
}

fn mutate_days_dcqcn_clamp_target_rate(
    config: &mut toml::Value,
    rng: &mut StdRng,
) -> Option<Mutation> {
    let paths = collect_days_dcqcn_paths(config);
    let (path, _) = paths.choose(rng)?.clone();
    let table = get_dcqcn_mut(config, &path)?;
    let current = table
        .get("clamp_target_rate")
        .and_then(toml::Value::as_bool)
        .unwrap_or(false);
    let new_value = !current;
    table.insert(
        "clamp_target_rate".to_string(),
        toml::Value::Boolean(new_value),
    );
    Some(Mutation::TweakDcqcnClampTargetRate {
        from: current,
        to: new_value,
    })
}

fn mutate_days_dcqcn_cnp_interval(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    // RoCE queue pairs forbid `cnp_interval_ns` (compile.rs); only mutate unreliable DCQCN flows.
    let (from, to) = mutate_days_dcqcn_u64(
        config,
        rng,
        "cnp_interval_ns",
        0,
        &[0, 1_000, 4_000, 10_000, 50_000],
        true,
    )?;
    Some(Mutation::TweakDcqcnCnpIntervalNs {
        from: from as f64,
        to: to as f64,
    })
}

fn mutate_days_dcqcn_pacing_interval(
    config: &mut toml::Value,
    rng: &mut StdRng,
) -> Option<Mutation> {
    // The rate of a RoCE queue pair paces it, and `pacing_interval_ns` is refused.
    let (from, to) = mutate_days_dcqcn_u64(
        config,
        rng,
        "pacing_interval_ns",
        1_000,
        &[500, 1_000, 2_000, 5_000],
        true,
    )?;
    Some(Mutation::TweakDcqcnPacingIntervalNs { from, to })
}

fn mutate_pfc_thresholds(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let is_pfc = config
        .get("link")
        .and_then(|l| l.get("mode"))
        .and_then(toml::Value::as_str)
        .is_some_and(|m| m == "Pfc");
    if !is_pfc || has_pfc_headroom_by_rate(config) {
        return None;
    }
    let required = pfc_required_headroom_for_config(config);
    let frame = max_frame_bytes(config).max(64);
    let pfc = config
        .as_table_mut()?
        .get_mut("link")?
        .as_table_mut()?
        .get_mut("pfc")?
        .as_table_mut()?;
    if pfc.contains_key("by_tier") {
        return None;
    }
    let mut xoff = read_u64_array_8(pfc.get("xoff"))?;
    let mut xon = read_u64_array_8(pfc.get("xon"))?;
    let mut cap = read_u64_array_8(pfc.get("buffer_capacity"))?;
    let quanta = read_u64_array_8(pfc.get("pause_quanta"));

    let active: Vec<usize> = (0..8)
        .filter(|&p| xoff[p] > 0 && quanta.is_none_or(|q| q[p] > 0))
        .collect();
    let p = *active.choose(rng)?;
    let from = format!("xoff={},xon={},cap={}", xoff[p], xon[p], cap[p]);

    // Mix exact frame multiples and half-multiples to cover occ_eq_xoff/xon and occ_gt/lt.
    let half_frame = (frame / 2).max(1);
    let xoff_mults = [2_u64, 3, 4, 5, 6, 8, 10];
    let new_xoff = (half_frame * *xoff_mults.choose(rng)?).max(2);
    let xon_candidates = [0_u64, half_frame, frame, frame + half_frame, 2 * frame];
    let xon_choices: Vec<u64> = xon_candidates
        .iter()
        .copied()
        .filter(|&v| v < new_xoff)
        .collect();
    let new_xon = *xon_choices.choose(rng).unwrap_or(&0);
    let min_cap = new_xoff.saturating_add(required);
    let extra = frame.saturating_mul(*[2_u64, 4, 8, 16].choose(rng)?);
    let new_cap = cap[p].max(min_cap.saturating_add(extra));

    xoff[p] = new_xoff;
    xon[p] = new_xon;
    cap[p] = new_cap;

    let to = format!("xoff={},xon={},cap={}", xoff[p], xon[p], cap[p]);
    if from == to {
        return None;
    }
    pfc.insert("xoff".to_string(), to_u64_toml_array(&xoff));
    pfc.insert("xon".to_string(), to_u64_toml_array(&xon));
    pfc.insert("buffer_capacity".to_string(), to_u64_toml_array(&cap));
    Some(Mutation::TweakPfcThresholds {
        priority: p,
        from,
        to,
    })
}

fn mutate_pfc_multi_priority(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let is_pfc = config
        .get("link")
        .and_then(|l| l.get("mode"))
        .and_then(toml::Value::as_str)
        .is_some_and(|m| m == "Pfc");
    if !is_pfc || has_pfc_headroom_by_rate(config) {
        return None;
    }
    let required = pfc_required_headroom_for_config(config);
    let frame = max_frame_bytes(config).max(64);

    // Only reassign priorities on PacketDistribution flows so RoCE feedback_priority stays untouched.
    let flows = config.get("flow")?.as_array()?;
    let pkt_flow_indices: Vec<usize> = flows
        .iter()
        .enumerate()
        .filter(|(_, f)| {
            f.get("flow_type")
                .and_then(toml::Value::as_str)
                .is_some_and(|t| t == "PacketDistribution")
        })
        .map(|(i, _)| i)
        .collect();
    if pkt_flow_indices.len() < 2 {
        return None;
    }

    let pfc_ro = config.get("link")?.get("pfc")?.as_table()?;
    if pfc_ro.contains_key("by_tier") {
        return None;
    }
    let mut xoff = read_u64_array_8(pfc_ro.get("xoff"))?;
    let mut xon = read_u64_array_8(pfc_ro.get("xon"))?;
    let mut cap = read_u64_array_8(pfc_ro.get("buffer_capacity"))?;
    let mut quanta = read_u64_array_8(pfc_ro.get("pause_quanta"));

    let active: Vec<usize> = (0..8)
        .filter(|&p| xoff[p] > 0 && quanta.is_none_or(|q| q[p] > 0))
        .collect();
    let src_prio = *active.first()?;
    let target_prio = (0..8).find(|&p| p != src_prio && xoff[p] == 0)?;

    xoff[target_prio] = xoff[src_prio];
    xon[target_prio] = xon[src_prio];
    cap[target_prio] = cap[src_prio].max(xoff[target_prio].saturating_add(required + frame));
    if let Some(ref mut q) = quanta {
        q[target_prio] = q[src_prio].max(1);
    }

    let flow_idx = *pkt_flow_indices.choose(rng)?;
    let pfc = config
        .as_table_mut()?
        .get_mut("link")?
        .as_table_mut()?
        .get_mut("pfc")?
        .as_table_mut()?;
    pfc.insert("xoff".to_string(), to_u64_toml_array(&xoff));
    pfc.insert("xon".to_string(), to_u64_toml_array(&xon));
    pfc.insert("buffer_capacity".to_string(), to_u64_toml_array(&cap));
    if let Some(q) = quanta {
        pfc.insert("pause_quanta".to_string(), to_u64_toml_array(&q));
    }

    let flow = config
        .as_table_mut()?
        .get_mut("flow")?
        .as_array_mut()?
        .get_mut(flow_idx)?
        .as_table_mut()?;
    let old_prio = flow.get("priority").and_then(value_to_i64).unwrap_or(0);
    flow.insert(
        "priority".to_string(),
        toml::Value::Integer(target_prio as i64),
    );
    Some(Mutation::TweakPfcThresholds {
        priority: target_prio,
        from: format!("flow[{flow_idx}].priority={old_prio}"),
        to: format!(
            "flow[{flow_idx}].priority={target_prio},xoff={},xon={}",
            xoff[target_prio], xon[target_prio]
        ),
    })
}

fn mutate_switch_weights(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let switch = config.as_table_mut()?.get_mut("switch")?.as_table_mut()?;
    let weights = switch.get("weights")?.as_array()?;
    if weights.is_empty() {
        return None;
    }
    let from: Vec<u64> = weights
        .iter()
        .map(|v| value_to_i64(v).filter(|&n| n >= 1).map(|n| n as u64))
        .collect::<Option<Vec<_>>>()?;
    let mut to = from.clone();
    let idx = rng.random_range(0..to.len());
    let choices: Vec<u64> = [1_u64, 2, 3, 4, 5, 6]
        .iter()
        .copied()
        .filter(|&w| w != to[idx])
        .collect();
    to[idx] = *choices.choose(rng)?;
    switch.insert(
        "weights".to_string(),
        toml::Value::Array(to.iter().map(|&w| toml::Value::Integer(w as i64)).collect()),
    );
    Some(Mutation::TweakSwitchWeights { from, to })
}

fn mutate_switch_priorities(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let switch = config.as_table_mut()?.get_mut("switch")?.as_table_mut()?;
    let from: Vec<u64> = match switch.get("priorities").and_then(toml::Value::as_array) {
        Some(arr) if !arr.is_empty() => arr
            .iter()
            .map(|v| value_to_i64(v).filter(|&n| n >= 0).map(|n| n as u64))
            .collect::<Option<Vec<_>>>()?,
        _ => vec![1, 2],
    };
    let mut to = from.clone();
    if to.len() >= 2 && rng.random_bool(0.35) {
        // Equal priorities exercise `equal_priority_fifo_tie`.
        let p = *[1_u64, 2, 3].choose(rng)?;
        to.fill(p);
    } else if to.len() >= 2 && rng.random_bool(0.35) {
        to.reverse();
    } else {
        let idx = rng.random_range(0..to.len());
        let choices: Vec<u64> = [1_u64, 2, 3, 4]
            .iter()
            .copied()
            .filter(|&p| p != to[idx])
            .collect();
        to[idx] = *choices.choose(rng)?;
    }
    if to == from {
        return None;
    }
    switch.insert(
        "priorities".to_string(),
        toml::Value::Array(to.iter().map(|&p| toml::Value::Integer(p as i64)).collect()),
    );
    Some(Mutation::TweakSwitchPriorities { from, to })
}

fn mutate_tcp_cc_algorithm(config: &mut toml::Value, rng: &mut StdRng) -> Option<Mutation> {
    let paths: Vec<TrafficPath> = collect_flow_paths(config)
        .into_iter()
        .filter(|p| flow_entry_type(config, p).is_some_and(|t| t.eq_ignore_ascii_case("tcp")))
        .collect();
    let path = paths.choose(rng)?.clone();
    let tcp = get_traffic_table_mut(config, &path)?
        .get_mut("tcp")?
        .as_table_mut()?;
    let current = tcp.get("cc_algorithm")?.as_str()?.to_string();
    let next = if current.to_ascii_lowercase().contains("cubic") {
        // Reno forbids `[flow.traffic.tcp.cubic]` (compile.rs).
        tcp.remove("cubic");
        "Reno".to_string()
    } else {
        "CUBIC".to_string()
    };
    tcp.insert(
        "cc_algorithm".to_string(),
        toml::Value::String(next.clone()),
    );
    Some(Mutation::TweakTcpCcAlgorithm {
        from: current,
        to: next,
    })
}

pub(super) fn read_days_ecn_ramp(config: &toml::Value) -> Option<(u64, u64, u64, f64)> {
    if has_ecn_by_rate(config) {
        return None;
    }
    let switch = config.get("switch")?.as_table()?;
    let cap = switch
        .get("ecn_capacity_bytes")
        .and_then(value_to_i64)
        .filter(|&v| v >= 1)? as u64;
    let ecn = switch.get("ecn")?.as_table()?;
    let kmin = ecn
        .get("kmin_bytes")
        .and_then(value_to_i64)
        .filter(|&v| v >= 1)? as u64;
    let kmax = ecn
        .get("kmax_bytes")
        .and_then(value_to_i64)
        .filter(|&v| v >= 1)? as u64;
    let pmax = ecn.get("pmax").and_then(value_to_f64)?;
    Some((cap, kmin, kmax, pmax))
}

/// Sets Days `switch.ecn_capacity_bytes` and `switch.ecn.{kmin_bytes,kmax_bytes,pmax}`
/// while enforcing `ecn_ramp_policy_check` (`1 <= kmin <= kmax <= cap`, `0 < pmax <= 1`,
/// and `kmin == kmax => pmax == 1`).
pub(super) fn set_days_ecn_ramp(
    config: &mut toml::Value,
    new_cap: u64,
    new_kmin: u64,
    new_kmax: u64,
    new_pmax: f64,
) -> Option<(Vec<Mutation>, String, String)> {
    let (cap, kmin, kmax, pmax) = read_days_ecn_ramp(config)?;
    let from = format!("cap={cap},kmin={kmin},kmax={kmax},pmax={pmax}");

    let clamped_cap = new_cap.clamp(1, i64::MAX as u64);
    let clamped_kmax = new_kmax.clamp(1, clamped_cap);
    let clamped_kmin = new_kmin.clamp(1, clamped_kmax);
    let clamped_pmax = if clamped_kmin == clamped_kmax {
        1.0
    } else {
        quantize_nonneg_decimal(new_pmax.clamp(0.01, 1.0), 4).max(0.01)
    };
    let to =
        format!("cap={clamped_cap},kmin={clamped_kmin},kmax={clamped_kmax},pmax={clamped_pmax}");
    if from == to {
        return None;
    }

    let switch = config.as_table_mut()?.get_mut("switch")?.as_table_mut()?;
    switch.insert(
        "ecn_capacity_bytes".to_string(),
        toml::Value::Integer(clamped_cap as i64),
    );
    let ecn_mut = switch.get_mut("ecn")?.as_table_mut()?;
    ecn_mut.insert(
        "kmin_bytes".to_string(),
        toml::Value::Integer(clamped_kmin as i64),
    );
    ecn_mut.insert(
        "kmax_bytes".to_string(),
        toml::Value::Integer(clamped_kmax as i64),
    );
    ecn_mut.insert("pmax".to_string(), toml::Value::Float(clamped_pmax));

    Some((
        vec![Mutation::TweakSwitchEcnRamp {
            from: from.clone(),
            to: to.clone(),
        }],
        from,
        to,
    ))
}

pub(super) fn days_max_frame_bytes(config: &toml::Value) -> u64 {
    max_frame_bytes(config)
}

pub(super) fn scale_days_switch_port_rate(
    config: &mut toml::Value,
    factor: f64,
) -> Option<(Vec<Mutation>, String, String)> {
    if has_ecn_by_rate(config) || has_pfc_headroom_by_rate(config) {
        return None;
    }
    let current = config
        .get("switch")
        .and_then(|s| s.get("port_rate"))
        .and_then(value_to_i64)
        .filter(|&v| v > 0)?;
    let new_value = (((current as f64) * factor).round() as i64).clamp(1_000_000, 400_000_000_000);
    if new_value == current {
        return None;
    }
    config
        .as_table_mut()?
        .get_mut("switch")?
        .as_table_mut()?
        .insert("port_rate".to_string(), toml::Value::Integer(new_value));
    ensure_pfc_headroom(config);
    Some((
        vec![Mutation::TweakSwitchPortRate {
            from: current as f64,
            to: new_value as f64,
        }],
        current.to_string(),
        new_value.to_string(),
    ))
}

pub(super) fn scale_days_flow_sizes(
    config: &mut toml::Value,
    factor: f64,
    min_bytes: u64,
    min_duration_s: f64,
) -> Option<(Vec<Mutation>, String, String)> {
    let mut mutations = Vec::new();
    let mut first_change: Option<(u64, u64)> = None;
    for path in collect_flow_paths(config) {
        let Some(traffic) = get_traffic_table_mut(config, &path) else {
            continue;
        };
        let Some(current) = traffic
            .get("size")
            .and_then(value_to_i64)
            .filter(|&v| v > 0)
            .map(|v| v as u64)
        else {
            continue;
        };
        let new_size = (((current as f64) * factor).round() as u64)
            .clamp(min_bytes.max(1000), 400_000_u64.max(current));
        if new_size == current {
            continue;
        }
        traffic.insert("size".to_string(), toml::Value::Integer(new_size as i64));
        first_change.get_or_insert((current, new_size));
        mutations.push(Mutation::TweakTrafficSize {
            from: current,
            to: new_size,
        });
    }
    let (from, to) = first_change?;
    if let Some(duration) = get_top_level_float(config, "duration") {
        let floor = quantize_nonneg_decimal(min_duration_s, 9);
        if duration < floor {
            set_top_level(config, "duration", toml::Value::Float(floor));
            mutations.push(Mutation::TweakDuration {
                from: duration,
                to: floor,
            });
        }
    }
    Some((mutations, from.to_string(), to.to_string()))
}

pub(super) fn set_days_dcqcn_u64(
    config: &mut toml::Value,
    key: &str,
    default: u64,
    new_value: u64,
    only_unreliable: bool,
    build_mutation: impl Fn(u64, u64) -> Mutation,
) -> Option<(Vec<Mutation>, String, String)> {
    let paths: Vec<TrafficPath> = collect_days_dcqcn_paths(config)
        .into_iter()
        .filter(|(_, unreliable)| !only_unreliable || *unreliable)
        .map(|(path, _)| path)
        .collect();
    let mut mutations = Vec::new();
    let mut first_change: Option<(u64, u64)> = None;
    for path in paths {
        let Some(table) = get_dcqcn_mut(config, &path) else {
            continue;
        };
        let current = table
            .get(key)
            .and_then(value_to_i64)
            .map(|v| v.max(0) as u64)
            .unwrap_or(default);
        if current == new_value {
            continue;
        }
        table.insert(key.to_string(), toml::Value::Integer(new_value as i64));
        first_change.get_or_insert((current, new_value));
        mutations.push(build_mutation(current, new_value));
    }
    let (from, to) = first_change?;
    Some((mutations, from.to_string(), to.to_string()))
}

pub(super) fn set_days_dcqcn_clamp_target_rate(
    config: &mut toml::Value,
    target: bool,
) -> Option<(Vec<Mutation>, String, String)> {
    let mut mutations = Vec::new();
    let mut first_change: Option<(bool, bool)> = None;
    for (path, _) in collect_days_dcqcn_paths(config) {
        let Some(table) = get_dcqcn_mut(config, &path) else {
            continue;
        };
        let current = table
            .get("clamp_target_rate")
            .and_then(toml::Value::as_bool)
            .unwrap_or(false);
        if current == target {
            continue;
        }
        table.insert(
            "clamp_target_rate".to_string(),
            toml::Value::Boolean(target),
        );
        first_change.get_or_insert((current, target));
        mutations.push(Mutation::TweakDcqcnClampTargetRate {
            from: current,
            to: target,
        });
    }
    let (from, to) = first_change?;
    Some((mutations, from.to_string(), to.to_string()))
}

pub(super) fn set_days_dcqcn_ai_hai_to_cover_max(
    config: &mut toml::Value,
) -> Option<(Vec<Mutation>, String, String)> {
    let mut mutations = Vec::new();
    let mut first_change: Option<(f64, f64)> = None;
    for (path, _) in collect_days_dcqcn_paths(config) {
        let Some(table) = get_dcqcn_mut(config, &path) else {
            continue;
        };
        let Some(max_rate) = table.get("max_rate_gbps").and_then(value_to_f64) else {
            continue;
        };
        let target_inc = quantize_nonneg_decimal(max_rate.clamp(0.01, 400.0), 6);
        for (key, default, is_ai) in [("ai_rate_gbps", 0.05, true), ("hai_rate_gbps", 0.1, false)] {
            let cur = table.get(key).and_then(value_to_f64).unwrap_or(default);
            if cur + 1e-9 < target_inc {
                table.insert(key.to_string(), toml::Value::Float(target_inc));
                first_change.get_or_insert((cur, target_inc));
                mutations.push(if is_ai {
                    Mutation::TweakDcqcnAiRateGbps {
                        from: cur,
                        to: target_inc,
                    }
                } else {
                    Mutation::TweakDcqcnHaiRateGbps {
                        from: cur,
                        to: target_inc,
                    }
                });
            }
        }
    }
    let (from, to) = first_change?;
    Some((mutations, from.to_string(), to.to_string()))
}

pub(super) fn set_days_dcqcn_min_rate_ratio(
    config: &mut toml::Value,
    target_min_gbps: Option<f64>,
    ratio_of_initial: f64,
) -> Option<(Vec<Mutation>, String, String)> {
    let mut mutations = Vec::new();
    let mut first_change: Option<(f64, f64)> = None;
    for (path, _) in collect_days_dcqcn_paths(config) {
        let Some(table) = get_dcqcn_mut(config, &path) else {
            continue;
        };
        let Some(max_rate) = table.get("max_rate_gbps").and_then(value_to_f64) else {
            continue;
        };
        let cur_rate = table
            .get("rate_gbps")
            .and_then(value_to_f64)
            .unwrap_or(max_rate);
        let cur_min = table
            .get("min_rate_gbps")
            .and_then(value_to_f64)
            .unwrap_or(0.1);
        let desired = target_min_gbps.unwrap_or(cur_rate * ratio_of_initial);
        let new_min = quantize_nonneg_decimal(desired.clamp(0.001_f64.min(cur_rate), cur_rate), 6);
        if (new_min - cur_min).abs() < 1e-9 {
            continue;
        }
        table.insert("min_rate_gbps".to_string(), toml::Value::Float(new_min));
        first_change.get_or_insert((cur_min, new_min));
        mutations.push(Mutation::TweakDcqcnMinRateGbps {
            from: cur_min,
            to: new_min,
        });
    }
    let (from, to) = first_change?;
    Some((mutations, from.to_string(), to.to_string()))
}

pub(super) fn scale_days_dcqcn_rate(
    config: &mut toml::Value,
    factor: f64,
) -> Option<(Vec<Mutation>, String, String)> {
    let mut mutations = Vec::new();
    let mut first_change: Option<(f64, f64)> = None;
    for (path, _) in collect_days_dcqcn_paths(config) {
        let Some(table) = get_dcqcn_mut(config, &path) else {
            continue;
        };
        let Some(max_rate) = table.get("max_rate_gbps").and_then(value_to_f64) else {
            continue;
        };
        let cur_rate = table
            .get("rate_gbps")
            .and_then(value_to_f64)
            .unwrap_or(max_rate);
        let cur_min = table
            .get("min_rate_gbps")
            .and_then(value_to_f64)
            .unwrap_or(0.1);
        let new_rate = quantize_nonneg_decimal((cur_rate * factor).clamp(0.01, 400.0), 6);
        if (new_rate - cur_rate).abs() < 1e-9 {
            continue;
        }
        table.insert("rate_gbps".to_string(), toml::Value::Float(new_rate));
        first_change.get_or_insert((cur_rate, new_rate));
        mutations.push(Mutation::TweakDcqcnRateGbps {
            from: cur_rate,
            to: new_rate,
        });
        if new_rate > max_rate {
            table.insert("max_rate_gbps".to_string(), toml::Value::Float(new_rate));
            mutations.push(Mutation::TweakDcqcnMaxRateGbps {
                from: max_rate,
                to: new_rate,
            });
        }
        if new_rate < cur_min {
            let new_min = quantize_nonneg_decimal((new_rate * 0.5).max(0.001), 6).min(new_rate);
            table.insert("min_rate_gbps".to_string(), toml::Value::Float(new_min));
            mutations.push(Mutation::TweakDcqcnMinRateGbps {
                from: cur_min,
                to: new_min,
            });
        }
    }
    let (from, to) = first_change?;
    Some((mutations, from.to_string(), to.to_string()))
}

pub(super) fn set_days_dcqcn_g(
    config: &mut toml::Value,
    target_g: f64,
) -> Option<(Vec<Mutation>, String, String)> {
    let target = quantize_nonneg_decimal(target_g.clamp(0.00390625, 0.75), 8);
    let mut mutations = Vec::new();
    let mut first_change: Option<(f64, f64)> = None;
    for (path, _) in collect_days_dcqcn_paths(config) {
        let Some(table) = get_dcqcn_mut(config, &path) else {
            continue;
        };
        let current = table.get("g").and_then(value_to_f64).unwrap_or(0.00390625);
        if (current - target).abs() < 1e-9 {
            continue;
        }
        table.insert("g".to_string(), toml::Value::Float(target));
        first_change.get_or_insert((current, target));
        mutations.push(Mutation::TweakDcqcnG {
            from: current,
            to: target,
        });
    }
    let (from, to) = first_change?;
    Some((mutations, from.to_string(), to.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scenario::compile_config;
    use crate::utils::testgen::{
        DAYS_PROTOCOL_REGISTRY, TestGenEngine, detect_protocol_tags_from_value,
    };
    use std::fs;
    use std::path::PathBuf;

    fn collect_days_configs() -> Vec<PathBuf> {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let mut paths = Vec::new();
        // The index seeds each mutation stream. Preserve directory order and
        // sort within each directory so a path move cannot reshuffle the seeds.
        for dir in [
            "configs/leanguard",
            "configs/dcqcn",
            "configs/pfc",
            "configs/dcqcn_controller",
            "configs/rail",
            "configs/roce_windows",
        ] {
            let start = paths.len();
            for entry in fs::read_dir(root.join(dir)).expect("read config dir") {
                let path = entry.expect("dir entry").path();
                if path.extension().and_then(|s| s.to_str()) == Some("toml")
                    && compile_config(&path).is_ok()
                {
                    paths.push(path);
                }
            }
            paths[start..].sort();
        }
        paths
    }

    #[test]
    fn toml_serializer_and_days_mutators_always_pass_lowering() {
        let configs = collect_days_configs();
        assert!(!configs.is_empty());
        let tmp = tempfile::tempdir().expect("tempdir");

        for (cfg_idx, path) in configs.iter().enumerate() {
            let content = fs::read_to_string(path).expect("read config");
            let base: toml::Value = toml::from_str(&content).expect("parse toml");

            // 1. Bare serialization round-trip must lower cleanly.
            let rendered = format_toml_document(&base).expect("format toml");
            let rt_path = tmp.path().join(format!("rt_{cfg_idx}.toml"));
            fs::write(&rt_path, &rendered).expect("write roundtrip");
            compile_config(&rt_path).unwrap_or_else(|e| {
                panic!(
                    "round-trip serialization broke lowering for {}: {e}\n{rendered}",
                    path.display()
                )
            });

            // 2. Stress-test general + matching protocol-targeted mutations.
            let tags = detect_protocol_tags_from_value(&base);
            let matching_protocols: Vec<TargetProtocol> = DAYS_PROTOCOL_REGISTRY
                .iter()
                .filter(|spec| {
                    spec.seed_tags
                        .iter()
                        .any(|tag| tags.iter().any(|t| t == tag))
                })
                .map(|spec| spec.protocol)
                .collect();

            let mut rng = StdRng::seed_from_u64(1_000 + cfg_idx as u64);
            let protocols_to_test: Vec<Option<TargetProtocol>> = if matching_protocols.is_empty() {
                vec![None]
            } else {
                matching_protocols.into_iter().map(Some).collect()
            };

            for proto in protocols_to_test {
                for iter in 0..25 {
                    let mut mutated = base.clone();
                    super::super::apply_base_overrides(
                        &mut mutated,
                        &tmp.path().join("logs"),
                        rng.next_u64(),
                        false,
                    );
                    apply_days_random_mutations(&mut mutated, &mut rng);
                    if let Some(p) = proto {
                        apply_days_targeted_mutations(&mut mutated, &mut rng, p);
                    }
                    let text = format_toml_document(&mutated).expect("format mutated toml");
                    let out_path = tmp.path().join(format!("mut_{cfg_idx}_{iter}.toml"));
                    fs::write(&out_path, &text).expect("write mutated");
                    if let Err(e) = compile_config(&out_path) {
                        panic!(
                            "mutator failed lowering on {} (proto={proto:?}, iter={iter}, engine={:?}): {e}\n{text}",
                            path.display(),
                            TestGenEngine::Days
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn days_calibration_setters_always_pass_lowering() {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let tmp = tempfile::tempdir().expect("tempdir");
        let seeds = [
            "configs/leanguard/testgen/dcqcn_single_flow.toml",
            "configs/leanguard/testgen/dcqcn_mlx_blocked.toml",
            "configs/leanguard/testgen/aqm_ecn_step.toml",
            "configs/leanguard/testgen/aqm_ecn_ramp.toml",
        ];

        for (idx, rel) in seeds.iter().enumerate() {
            let base: toml::Value =
                toml::from_str(&fs::read_to_string(root.join(rel)).expect("read seed"))
                    .expect("parse seed");
            let mut cfg = base.clone();
            let _ = set_days_ecn_ramp(&mut cfg, 12_345, 4_000, 12_345, 0.75);
            let _ = set_days_dcqcn_u64(&mut cfg, "fast_recovery_times", 1, 0, false, |f, t| {
                Mutation::TweakDcqcnFastRecoveryTimes {
                    from: f as u32,
                    to: t as u32,
                }
            });
            let _ = set_days_dcqcn_u64(&mut cfg, "rp_timer_ns", 900_000, 1_000, false, |f, t| {
                Mutation::TweakDcqcnRpTimerNs { from: f, to: t }
            });
            let _ = set_days_dcqcn_u64(
                &mut cfg,
                "rate_decrease_interval_ns",
                4_000,
                4_000,
                false,
                |f, t| Mutation::TweakDcqcnDecreaseIntervalNs { from: f, to: t },
            );
            let _ = set_days_dcqcn_u64(&mut cfg, "cnp_interval_ns", 0, 1_000, true, |f, t| {
                Mutation::TweakDcqcnCnpIntervalNs {
                    from: f as f64,
                    to: t as f64,
                }
            });
            let _ = set_days_dcqcn_clamp_target_rate(&mut cfg, true);
            let _ = set_days_dcqcn_ai_hai_to_cover_max(&mut cfg);
            let _ = set_days_dcqcn_min_rate_ratio(&mut cfg, None, 0.9);
            let _ = scale_days_dcqcn_rate(&mut cfg, 1.5);
            let _ = set_days_dcqcn_g(&mut cfg, 0.5);
            let _ = scale_days_switch_port_rate(&mut cfg, 0.5);
            let _ = scale_days_flow_sizes(&mut cfg, 2.0, 60_000, 0.002);

            let rendered = format_toml_document(&cfg).expect("format calibrated toml");
            let out_path = tmp.path().join(format!("cal_{idx}.toml"));
            fs::write(&out_path, &rendered).expect("write calibrated toml");
            compile_config(&out_path).unwrap_or_else(|e| {
                panic!("calibration setter broke lowering for {rel}: {e}\n{rendered}")
            });
        }
    }

    #[test]
    fn fixed_pfc_headroom_skips_propagation_mutation_and_keeps_lowering() {
        let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let raw = fs::read_to_string(root.join("configs/leanguard/testgen/pfc_switch.toml"))
            .expect("read pfc_switch.toml");
        let fixed_raw = raw
            .lines()
            .map(|line| {
                if line.starts_with("buffer_capacity = ") {
                    "headroom_by_rate = [{rate_bps = 8000000000, bytes = 4096}]"
                } else {
                    line
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
            + "\n";
        let base: toml::Value = toml::from_str(&fixed_raw).expect("parse fixed headroom toml");
        let mut rng = StdRng::seed_from_u64(42);
        let mut probe = base.clone();
        assert!(
            mutate_days_propagation_ns(&mut probe, &mut rng).is_none(),
            "propagation mutation must be skipped when link.pfc.headroom_by_rate is set"
        );

        let tmp = tempfile::tempdir().expect("tempdir");
        for iter in 0..25 {
            let mut mutated = base.clone();
            super::super::apply_base_overrides(
                &mut mutated,
                &tmp.path().join("logs"),
                rng.next_u64(),
                false,
            );
            apply_days_random_mutations(&mut mutated, &mut rng);
            apply_days_targeted_mutations(&mut mutated, &mut rng, TargetProtocol::Pfc);
            let rendered = format_toml_document(&mutated).expect("format mutated toml");
            let out_path = tmp.path().join(format!("fixed_pfc_{iter}.toml"));
            fs::write(&out_path, &rendered).expect("write mutated toml");
            compile_config(&out_path).unwrap_or_else(|e| {
                panic!(
                    "fixed-headroom PFC mutation failed lowering at iter {iter}: {e}\n{rendered}"
                )
            });
        }
    }
}
