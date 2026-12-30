//! Packet trimming (R31): the table `[switch.trim]`.

use days_executor::trim::{MIN_TRIM_SIZE_BYTES, TrimConfig, TrimRefusal, TrimScenario, refusal};
use serde::Deserialize;

use super::CompileError;

/// `[switch.trim]`. Its presence turns trimming on at every switch.
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceTrim {
    /// The size of a trimmed packet, 64 bytes by default.
    size_bytes: Option<u64>,
    /// What the class of small packets holds at most with a trimmed packet.
    trimmed_capacity_bytes: u64,
    /// The same with a packet without data. By default `trimmed_capacity_bytes`.
    control_capacity_bytes: Option<u64>,
}

impl SourceTrim {
    pub(super) fn size(self) -> u64 {
        self.size_bytes.unwrap_or(MIN_TRIM_SIZE_BYTES)
    }
}

/// The parameters of the table, or the first refusal of the specification. `scenario` comes from
/// `days_executor::validate::trim::facts` once the image is built.
pub(super) fn parse_trim_config(
    trim: &SourceTrim,
    scenario: &TrimScenario,
) -> Result<TrimConfig, CompileError> {
    let config = TrimConfig {
        size_bytes: trim.size(),
        trimmed_capacity_bytes: trim.trimmed_capacity_bytes,
        control_capacity_bytes: trim
            .control_capacity_bytes
            .unwrap_or(trim.trimmed_capacity_bytes),
    };
    let Some(refusal) = refusal(scenario, &config) else {
        return Ok(config);
    };
    let TrimConfig {
        size_bytes,
        trimmed_capacity_bytes,
        control_capacity_bytes,
    } = config;
    Err(CompileError::Invalid(match refusal {
        TrimRefusal::LosslessLinks => {
            "`switch.trim` needs links that lose packets: remove `link.pfc` or link credits".into()
        }
        TrimRefusal::WeightedFairQueue => {
            "`switch.trim` does not work with `switch.discipline = \"WFQ\"`".into()
        }
        TrimRefusal::NoSelectivePair => {
            "`switch.trim` needs a RoCE flow with `recovery = \"selective\"`: no other sender uses \
             a trimmed packet"
                .into()
        }
        TrimRefusal::DcqcnPair => {
            "`switch.trim` does not work with `recovery = \"selective\"` and `congestion_control = \
             \"dcqcn\"`: DCQCN does not slow down when a packet is trimmed"
                .into()
        }
        TrimRefusal::SizeTooSmall => format!(
            "`switch.trim.size_bytes` must be at least {MIN_TRIM_SIZE_BYTES}, got {size_bytes}"
        ),
        TrimRefusal::SizeNotSmaller => format!(
            "`switch.trim.size_bytes` = {size_bytes} must be below the packet size of each flow \
             with `recovery = \"selective\"`; the smallest is {}",
            scenario.smallest_trimmable_bytes.unwrap_or(0)
        ),
        TrimRefusal::UnlimitedData => {
            "`switch.trim` needs a limit for data: `switch.capacity` above 0, or an ECN ramp".into()
        }
        TrimRefusal::DataNeverFits => format!(
            "`switch.trim` needs `switch.ecn_capacity_bytes` of at least {}, the largest data \
             packet",
            scenario.largest_data_bytes
        ),
        TrimRefusal::TrimmedNeverFits => format!(
            "`switch.trim.trimmed_capacity_bytes` = {trimmed_capacity_bytes} must be at least \
             `size_bytes` = {size_bytes}"
        ),
        TrimRefusal::ControlTooSmall => format!(
            "`switch.trim.control_capacity_bytes` = {control_capacity_bytes} must be at least \
             `trimmed_capacity_bytes` = {trimmed_capacity_bytes} and the largest packet without \
             data, {} bytes",
            scenario.largest_control_bytes
        ),
    }))
}

#[cfg(test)]
mod tests {
    use days_executor::validate::trim::facts;

    use super::super::{Backend, RouteWorkers, compile_text};
    use super::*;

    const TABLE: &str = "trimmed_capacity_bytes = 20000";

    fn scenario(text: &str) -> TrimScenario {
        let compiled = compile_text(text, RouteWorkers::serial(), None, Backend::Scalar).unwrap();
        facts(&compiled.image.into_image())
    }

    /// Two hosts, one switch and one flow. `switch` and `flow` are added to their tables.
    fn text(switch: &str, flow: &str) -> String {
        format!(
            "seed = 1\nedges = [[0, 1]]\nhosts = [0, 1]\nduration = 0.0001\n\
             [switch]\nport_rate = 8000000000\ndrop = \"TailDrop\"\n{switch}\n\
             [[flow]]\nflow_type = \"RoCE\"\npriority = 0\ngraph = [[0, 1]]\n\
             [flow.traffic]\ninitial_delay = 0.0\nsize = 4000\n\
             arr_dist = {{ type = \"Uniform\", low = 0.000001, high = 0.000001 }}\n\
             pkt_size_dist = {{ type = \"DiscreteUniform\", low = 1000, high = 1000 }}\n\
             [flow.traffic.roce]\n{flow}\n"
        )
    }

    const FIFO: &str = "capacity = 100\ndiscipline = \"FIFO\"";
    const SELECTIVE: &str = "congestion_control = \"none\"\nrecovery = \"selective\"\n\
                             reorder_packets = 32\nretry_limit = 16\nretransmit_timeout_ns = 1000000";

    fn good() -> TrimScenario {
        scenario(&text(FIFO, SELECTIVE))
    }

    fn parse(table: &str, scenario: &TrimScenario) -> Result<TrimConfig, CompileError> {
        parse_trim_config(&toml::from_str(table)?, scenario)
    }

    #[track_caller]
    fn refused(table: &str, scenario: &TrimScenario, name: &str) {
        let error = parse(table, scenario).unwrap_err().to_string();
        assert!(error.contains(name), "{error}");
    }

    #[test]
    fn the_facts_of_a_scenario() {
        assert_eq!(
            good(),
            TrimScenario {
                lossless: false,
                weighted_fair: false,
                dcqcn: false,
                unlimited_data: false,
                ramp_capacity_bytes: None,
                smallest_trimmable_bytes: Some(1000),
                largest_data_bytes: 1000,
                largest_control_bytes: good().largest_control_bytes,
            }
        );
        assert!(good().largest_control_bytes >= 40);
    }

    #[test]
    fn local_notices_do_not_set_the_switch_capacity() {
        let text = include_str!("../../../tests/trim/collective.toml");
        let compiled = compile_text(text, RouteWorkers::serial(), None, Backend::Scalar).unwrap();
        let image = compiled.image.into_image();
        assert!(image.initial_packets.iter().any(|packet| {
            packet.kind == days_executor::PacketKind::StageNotify
                && packet.size_bytes == 4000
                && image.flows[packet.flow.0 as usize].route.is_empty()
        }));
        let scenario = facts(&image);
        assert_eq!(scenario.ramp_capacity_bytes, Some(1000));
        parse(TABLE, &scenario).unwrap();
        assert_eq!(scenario.largest_data_bytes, 1000);
    }

    #[test]
    fn the_defaults() {
        assert_eq!(
            parse(TABLE, &good()).unwrap(),
            TrimConfig {
                size_bytes: 64,
                trimmed_capacity_bytes: 20_000,
                control_capacity_bytes: 20_000,
            }
        );
        let all = "size_bytes = 128\ntrimmed_capacity_bytes = 200\ncontrol_capacity_bytes = 400";
        assert_eq!(
            parse(all, &good()).unwrap(),
            TrimConfig {
                size_bytes: 128,
                trimmed_capacity_bytes: 200,
                control_capacity_bytes: 400,
            }
        );
    }

    #[test]
    fn values_out_of_range_are_refused_by_name() {
        let good = good();
        for (table, name) in [
            ("size_bytes = 63", "size_bytes` must be at least 64, got 63"),
            ("size_bytes = 1000", "the smallest is 1000"),
            (
                "trimmed_capacity_bytes = 63",
                "trimmed_capacity_bytes` = 63",
            ),
            (
                "control_capacity_bytes = 19999",
                "control_capacity_bytes` = 19999",
            ),
        ] {
            let table = if table.starts_with("trimmed") {
                table.to_owned()
            } else {
                format!("{TABLE}\n{table}")
            };
            refused(&table, &good, name);
        }
        assert!(parse(&format!("{TABLE}\nsize_bytes = 999"), &good).is_ok());
        let large_ack = TrimScenario {
            largest_control_bytes: 20_001,
            ..good
        };
        refused(TABLE, &large_ack, "20001 bytes");
        for table in [
            "",
            "size_bytes = 64",
            "trimmed_capacity_bytes = -1",
            // The last refusal of the specification: a limit that is no word.
            "trimmed_capacity_bytes = 18446744073709551616",
            "trimmed_capacity_bytes = 200\nthreshold = 1",
        ] {
            assert!(
                matches!(parse(table, &good), Err(CompileError::Parse(_))),
                "{table}"
            );
        }
    }

    /// Each refusal of a scenario, from a configuration that compiles without the table.
    #[test]
    fn scenarios_are_refused_by_name() {
        let ramp = "capacity = 100\ndiscipline = \"FIFO\"\necn_capacity_bytes = 999\n\
                    ecn = { kmin_bytes = 400, kmax_bytes = 800, pmax = 0.5 }";
        let pfc = include_str!("../../../tests/accept/Selective.toml");
        let credits = include_str!("../../../tests/accept/Credits.toml");
        let dcqcn = SELECTIVE.replace("congestion_control = \"none\"\n", "")
            + "\n[flow.traffic.dcqcn]\nmax_rate_gbps = 8";
        for (text, name) in [
            (pfc.to_owned(), "link.pfc"),
            (credits.to_owned(), "link credits"),
            (
                text(
                    "capacity = 100\ndiscipline = \"WFQ\"\nweights = [1, 1]",
                    SELECTIVE,
                ),
                "WFQ",
            ),
            (
                text(
                    FIFO,
                    "congestion_control = \"none\"\nretransmit_timeout_ns = 1000000",
                ),
                "recovery = \"selective\"",
            ),
            (text(FIFO, &dcqcn), "DCQCN"),
            (
                text("capacity = 0\ndiscipline = \"FIFO\"", SELECTIVE),
                "switch.capacity",
            ),
            (text(ramp, SELECTIVE), "at least 1000"),
        ] {
            refused(TABLE, &scenario(&text), name);
        }
    }
}
