//! Protective Load Balancing (R29): the table `plb` of a transport with a delay target, and the
//! channels of a flow that has it.

use days_executor::plb::{PlbConfig, config_valid};
use serde::Deserialize;

use super::{CompileError, ExactDecimal, exact_decimal_literal, q16_decimal_literal};

/// `[<parent>.swift.plb]`, for example `[flow.traffic.swift.plb]`. Its presence turns PLB on for the
/// flow. The keys are those of Falcon 1.2.0, Table 19, without their prefix.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourcePlb {
    target_delay_multiplier: Option<ExactDecimal>,
    congestion_threshold: Option<ExactDecimal>,
    attempt_threshold: Option<u64>,
}

/// The parameters of the table `[<parent>.swift.plb]`. Fractions are rounded to Q16.16.
pub(super) fn parse_plb_config(
    plb: &SourcePlb,
    parent: &str,
    scenario_text: &str,
) -> Result<PlbConfig, CompileError> {
    let default = PlbConfig::DEFAULT;
    let q16 = |value: &Option<ExactDecimal>, key: &str, default: u32, most: u32, range: &str| {
        let Some(value) = value else {
            return Ok(default);
        };
        let label = format!("`{parent}.swift.plb.{key}`");
        let literal = exact_decimal_literal(scenario_text, value, &label)?;
        let q16 = q16_decimal_literal(literal, u64::from(most), &label)?;
        // A positive value below half of 2^-16 is rounded to zero, and zero is refused.
        if q16 == 0 {
            return Err(CompileError::Invalid(format!(
                "{label} must be {range}, got {literal}"
            )));
        }
        Ok(q16 as u32)
    };
    let attempts = plb
        .attempt_threshold
        .unwrap_or(u64::from(default.attempt_threshold));
    let config = PlbConfig {
        target_multiplier_q16: q16(
            &plb.target_delay_multiplier,
            "target_delay_multiplier",
            default.target_multiplier_q16,
            u32::MAX,
            "above 0 and below 65536",
        )?,
        congestion_threshold_q16: q16(
            &plb.congestion_threshold,
            "congestion_threshold",
            default.congestion_threshold_q16,
            1 << 16,
            "above 0 and at most 1",
        )?,
        attempt_threshold: match u32::try_from(attempts) {
            Ok(rounds @ 1..) => rounds,
            _ => {
                return Err(CompileError::Invalid(format!(
                    "`{parent}.swift.plb.attempt_threshold` must be in 1..={}, got {attempts}",
                    u32::MAX
                )));
            }
        },
    };
    debug_assert!(config_valid(config));
    Ok(config)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use days_executor::plb::{PlbPair, feedback_key, label_of, path_of_label};
    use days_executor::spray::{DIR_FORWARD, flow_key};

    use super::super::spray::PairHopCache;
    use super::super::{Backend, PlbKey, RouteWorkers, compile_text};
    use super::*;

    const TREE: &str = include_str!("../../../tests/sprayed_pair.toml");
    const RAIL: &str = include_str!("../../../tests/accept/Spray.toml");

    fn parse(table: &str) -> Result<PlbConfig, CompileError> {
        let plb: SourcePlb = toml::from_str(table)?;
        parse_plb_config(&plb, "flow.traffic", table)
    }

    #[test]
    fn an_empty_table_has_the_default_values() {
        assert_eq!(parse("").unwrap(), PlbConfig::DEFAULT);
        let same = "target_delay_multiplier = 1.01\ncongestion_threshold = 0.5\n\
                    attempt_threshold = 5";
        assert_eq!(parse(same).unwrap(), PlbConfig::DEFAULT);
    }

    #[test]
    fn canonical_order_compares_all_three_settings() {
        let settings = [
            "target_delay_multiplier = 1",
            "congestion_threshold = 0.25",
            "attempt_threshold = 4",
            "",
        ];
        let keys = settings.map(|s| PlbKey(Box::new(parse(s).unwrap())));
        for (i, left) in keys.iter().enumerate() {
            for (j, right) in keys.iter().enumerate() {
                assert_eq!(left.cmp(right), i.cmp(&j));
                assert_eq!(left.partial_cmp(right), Some(i.cmp(&j)));
                assert_eq!(left == right, i == j);
            }
        }
    }

    #[test]
    fn the_ends_of_each_range_are_accepted() {
        let least = "target_delay_multiplier = 0.0000153\ncongestion_threshold = 0.0000153\n\
                     attempt_threshold = 1";
        let config = parse(least).unwrap();
        assert_eq!(
            (
                config.target_multiplier_q16,
                config.congestion_threshold_q16,
                config.attempt_threshold
            ),
            (1, 1, 1)
        );
        let most = "target_delay_multiplier = 65535.99998\ncongestion_threshold = 1\n\
                    attempt_threshold = 4294967295";
        let config = parse(most).unwrap();
        assert_eq!(
            (
                config.target_multiplier_q16,
                config.congestion_threshold_q16,
                config.attempt_threshold
            ),
            (u32::MAX, 65_536, u32::MAX)
        );
    }

    /// Each refusal names the key with the table of its transport.
    #[test]
    fn values_out_of_range_are_refused_by_name() {
        for (key, values) in [
            (
                "target_delay_multiplier",
                &["0", "0.000001", "65536", "-1.5"][..],
            ),
            ("congestion_threshold", &["0", "0.000001", "1.1", "-0.5"]),
            ("attempt_threshold", &["0", "4294967296"]),
        ] {
            for value in values {
                let error = parse(&format!("{key} = {value}")).unwrap_err().to_string();
                let name = format!("`flow.traffic.swift.plb.{key}`");
                assert!(error.contains(&name), "{value}: {error}");
            }
        }
        for table in ["attempt_threshold = 1.5", "rounds = 5"] {
            assert!(
                matches!(parse(table), Err(CompileError::Parse(_))),
                "{table}"
            );
        }
    }

    /// The hops of a flow are exactly those of the paths of its labels, in both directions.
    #[test]
    fn the_hops_of_a_flow_are_those_of_its_labels() {
        for text in [TREE, RAIL] {
            let image = compile_text(text, RouteWorkers::serial(), None, Backend::Scalar)
                .unwrap()
                .image
                .into_image();
            let fabric = &image.spray.as_deref().unwrap().fabric;
            let mut pairs = PairHopCache::new(fabric);
            let hosts = fabric.host_switch.len() as u32;
            for (src, dst) in [(0, hosts - 1), (hosts - 1, 0), (0, 1)] {
                let mut declared = BTreeSet::new();
                for (back, a, b) in [(false, src, dst), (true, dst, src)] {
                    for &(link, next) in pairs.edges((a as usize, b as usize)) {
                        declared.insert((back, link, next));
                    }
                }
                let key = |direction| flow_key(9, 4, direction, src.into(), dst.into());
                let pair = PlbPair {
                    seed: 9,
                    data_key: key(DIR_FORWARD),
                    feedback_key: feedback_key(9, 4, src.into(), dst.into()),
                    src_slot: src,
                    dst_slot: dst,
                };
                let mut used = BTreeSet::new();
                for moves in 0..500 {
                    let label = label_of(9, pair.data_key, moves);
                    for feedback in [false, true] {
                        let path = path_of_label(fabric, pair, feedback, label).unwrap();
                        let links = &path.links[..usize::from(path.len)];
                        for (index, &link) in links.iter().enumerate() {
                            used.insert((feedback, link, links.get(index + 1).copied()));
                        }
                    }
                }
                assert_eq!(declared, used, "{src} to {dst}");
            }
        }
    }
}
