//! NSCC (R42), the congestion control of Ultra Ethernet: the table `nscc` of a queue pair with
//! `congestion_control = "nscc"`, and the configuration of its controller.

use days_executor::nscc::{
    MAX_TIME_NS, NsccConfig, NsccRefusal, admits, default_qa_threshold_ns, default_target_ns,
    max_window,
};
use serde::Deserialize;

use super::CompileError;

/// `[<parent>.nscc]`, for example `[flow.traffic.nscc]`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceNscc {
    /// The round trip of a full packet and its ACK on the longest path, without queues. Samples
    /// only lower it.
    base_rtt_ns: u64,
    target_qdelay_ns: Option<u64>,
    qa_threshold_ns: Option<u64>,
}

/// The parameters of a queue pair with NSCC that do not depend on its hosts.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct NsccTrafficKey {
    pub(super) base_rtt_ns: u64,
    pub(super) target_ns: u64,
    pub(super) qa_threshold_ns: u64,
    pub(super) feedback_priority: u8,
}

/// What `[<parent>.roce]` and its neighbours say, as far as NSCC excludes it.
#[derive(Clone, Copy, Debug)]
pub(super) struct NsccNeighbours<'a> {
    pub(super) selective: bool,
    pub(super) window_bytes: Option<u64>,
    pub(super) variable_window: Option<bool>,
    /// The name of the table of another controller, for example `dcqcn`.
    pub(super) other_table: Option<&'a str>,
}

/// Refuses options that contradict `congestion_control = "nscc"`.
pub(super) fn check_neighbours(
    parent: &str,
    neighbours: NsccNeighbours<'_>,
) -> Result<(), CompileError> {
    let refuse = |what: String, why: &str| {
        Err(CompileError::Unsupported(format!(
            "unsupported {what} with `congestion_control = \"nscc\"` in `[{parent}.roce]`: {why}"
        )))
    };
    if let Some(table) = neighbours.other_table {
        return refuse(
            format!("`[{parent}.{table}]`"),
            "remove the table of the other controller",
        );
    }
    if !neighbours.selective {
        return refuse(
            "Go-Back-N recovery".to_owned(),
            "NSCC counts single packets; set `recovery = \"selective\"`",
        );
    }
    if neighbours.window_bytes.is_some_and(|bytes| bytes != 0) {
        return refuse(
            "`window_bytes`".to_owned(),
            "NSCC has its own congestion window",
        );
    }
    if neighbours.variable_window == Some(true) {
        return refuse(
            "`variable_window = true`".to_owned(),
            "NSCC has its own congestion window",
        );
    }
    Ok(())
}

/// The refusal of `[<parent>.nscc]` on a flow with another controller.
pub(super) fn table_without_controller(parent: &str) -> CompileError {
    CompileError::Unsupported(format!(
        "unsupported `[{parent}.nscc]` without `congestion_control = \"nscc\"` in `[{parent}.roce]`"
    ))
}

/// The parameters of the table `[<parent>.nscc]`. `trimming` says whether the scenario has
/// `[switch.trim]`: then a full queue answers with a NACK, and the defaults are lower.
pub(super) fn parse_nscc_key(
    nscc: Option<&SourceNscc>,
    parent: &str,
    trimming: bool,
    feedback_priority: u8,
) -> Result<NsccTrafficKey, CompileError> {
    let Some(nscc) = nscc else {
        return Err(CompileError::Invalid(format!(
            "`congestion_control = \"nscc\"` requires `[{parent}.nscc]` with `base_rtt_ns`"
        )));
    };
    let within = |key: &str, value: u64, most: u64| {
        if value == 0 || value > most {
            return Err(CompileError::Invalid(format!(
                "`{parent}.nscc.{key}` must be in 1..={most}, got {value}"
            )));
        }
        Ok(value)
    };
    let most = u64::from(u32::MAX);
    let base_rtt_ns = within("base_rtt_ns", nscc.base_rtt_ns, most)?;
    let target_ns = nscc
        .target_qdelay_ns
        .unwrap_or(default_target_ns(base_rtt_ns, trimming));
    let qa_threshold_ns = nscc
        .qa_threshold_ns
        .unwrap_or(default_qa_threshold_ns(base_rtt_ns, trimming));
    Ok(NsccTrafficKey {
        base_rtt_ns,
        target_ns: within("target_qdelay_ns", target_ns, most)?,
        qa_threshold_ns: within("qa_threshold_ns", qa_threshold_ns, u64::MAX)?,
        feedback_priority,
    })
}

/// The controller of a queue pair. `link_bps` is the slower one of the links of its two hosts, and
/// both ends have the same `mtu_bytes`.
pub(super) fn nscc_config(
    key: NsccTrafficKey,
    link_bps: u64,
    mtu_bytes: u64,
    total_bytes: u64,
    stop_ns: u64,
) -> Result<NsccConfig, CompileError> {
    if stop_ns > MAX_TIME_NS {
        return Err(CompileError::Invalid(format!(
            "NSCC requires simulation stop time <= {MAX_TIME_NS} ns"
        )));
    }
    let config = NsccConfig::new(
        link_bps,
        mtu_bytes,
        key.base_rtt_ns,
        key.target_ns,
        key.qa_threshold_ns,
    )
    .ok_or_else(|| {
        CompileError::Invalid(format!(
            "NSCC `base_rtt_ns = {}` is too long for a link of {link_bps} bit/s and packets of {mtu_bytes} bytes: its largest window, 1.5 times the link rate times the round trip, must be below 2^32 bytes",
            key.base_rtt_ns
        ))
    })?;
    admits(&config, total_bytes).map_err(|refusal| {
        CompileError::Invalid(match refusal {
            NsccRefusal::FlowSize => format!(
                "NSCC flow of {total_bytes} bytes is too large: at most {0} packets and {0} units of 256 bytes fit its ACK",
                u32::MAX
            ),
            NsccRefusal::Products | NsccRefusal::Config => format!(
                "NSCC flow of {total_bytes} bytes is too large for a window of {} bytes: the controller counts its increase in 63 bits; use a shorter `base_rtt_ns` or `target_qdelay_ns`, or a smaller flow",
                max_window(link_bps, mtu_bytes, key.base_rtt_ns)
            ),
        })
    })?;
    Ok(config)
}

#[cfg(test)]
mod tests {
    use days_executor::nscc::QA_OFF;

    use super::*;

    const PARENT: &str = "flow.traffic";

    fn parse(table: &str, trimming: bool) -> Result<NsccTrafficKey, CompileError> {
        let nscc: SourceNscc = toml::from_str(table)?;
        parse_nscc_key(Some(&nscc), PARENT, trimming, 3)
    }

    fn values(key: NsccTrafficKey) -> (u64, u64, u64) {
        (key.base_rtt_ns, key.target_ns, key.qa_threshold_ns)
    }

    #[test]
    fn the_defaults_depend_on_trimming() {
        let table = "base_rtt_ns = 12000";
        assert_eq!(values(parse(table, true).unwrap()), (12_000, 9_000, QA_OFF));
        assert_eq!(
            values(parse(table, false).unwrap()),
            (12_000, 12_000, 48_000)
        );
        assert_eq!(parse(table, true).unwrap().feedback_priority, 3);
    }

    /// Another target does not change the default of `qa_threshold_ns`.
    #[test]
    fn a_value_replaces_its_default_only() {
        let target = "base_rtt_ns = 12000\ntarget_qdelay_ns = 5000";
        assert_eq!(
            values(parse(target, false).unwrap()),
            (12_000, 5_000, 48_000)
        );
        let threshold = "base_rtt_ns = 12000\nqa_threshold_ns = 7";
        assert_eq!(values(parse(threshold, true).unwrap()), (12_000, 9_000, 7));
    }

    #[test]
    fn the_ends_of_each_range_are_accepted() {
        let least = "base_rtt_ns = 1\ntarget_qdelay_ns = 1\nqa_threshold_ns = 1";
        assert_eq!(values(parse(least, false).unwrap()), (1, 1, 1));
        let most = "base_rtt_ns = 4294967295\ntarget_qdelay_ns = 4294967295\n\
                    qa_threshold_ns = 9223372036854775807";
        let top = u64::from(u32::MAX);
        assert_eq!(
            values(parse(most, false).unwrap()),
            (top, top, i64::MAX as u64)
        );
    }

    /// Each refusal names the key.
    #[test]
    fn values_out_of_range_are_refused_by_name() {
        for (key, value) in [
            ("base_rtt_ns", "0"),
            ("base_rtt_ns", "4294967296"),
            ("target_qdelay_ns", "0"),
            ("target_qdelay_ns", "4294967296"),
            ("qa_threshold_ns", "0"),
        ] {
            let base = if key == "base_rtt_ns" {
                ""
            } else {
                "base_rtt_ns = 12000\n"
            };
            let error = parse(&format!("{base}{key} = {value}"), true)
                .unwrap_err()
                .to_string();
            assert!(
                error.contains(&format!("`flow.traffic.nscc.{key}`")),
                "{error}"
            );
            assert!(error.contains(&format!("got {value}")), "{error}");
        }
        // Three quarters of 1 ns are no target.
        let error = parse("base_rtt_ns = 1", true).unwrap_err().to_string();
        assert!(error.contains("target_qdelay_ns"), "{error}");
        for table in [
            "",
            "base_rtt_ns = -1",
            "base_rtt_ns = 1.5",
            "base_rtt_ns = 12000\nbase_rtt = 1",
        ] {
            assert!(
                matches!(parse(table, true), Err(CompileError::Parse(_))),
                "{table}"
            );
        }
        let error = parse_nscc_key(None, "flow_set.traffic", true, 3)
            .unwrap_err()
            .to_string();
        assert!(error.contains("requires `[flow_set.traffic.nscc]` with `base_rtt_ns`"));
    }

    #[test]
    fn options_that_contradict_nscc_are_refused_by_name() {
        let fine = NsccNeighbours {
            selective: true,
            window_bytes: Some(0),
            variable_window: Some(false),
            other_table: None,
        };
        check_neighbours(PARENT, fine).unwrap();
        for (neighbours, name) in [
            (
                NsccNeighbours {
                    selective: false,
                    ..fine
                },
                "`recovery = \"selective\"`",
            ),
            (
                NsccNeighbours {
                    window_bytes: Some(1),
                    ..fine
                },
                "`window_bytes`",
            ),
            (
                NsccNeighbours {
                    variable_window: Some(true),
                    ..fine
                },
                "`variable_window = true`",
            ),
            (
                NsccNeighbours {
                    other_table: Some("swift"),
                    ..fine
                },
                "`[flow.traffic.swift]`",
            ),
        ] {
            let error = check_neighbours(PARENT, neighbours)
                .unwrap_err()
                .to_string();
            assert!(error.contains(name), "{error}");
            assert!(error.contains("`[flow.traffic.roce]`"), "{error}");
        }
        let error = table_without_controller(PARENT).to_string();
        assert!(error.contains("`[flow.traffic.nscc]`"), "{error}");
    }

    #[test]
    fn the_controller_has_the_values_of_its_table_and_its_link() {
        let key = parse("base_rtt_ns = 12000", true).unwrap();
        let config = nscc_config(key, 100_000_000_000, 4_096, 1 << 30, MAX_TIME_NS).unwrap();
        assert_eq!(
            NsccConfig::new(100_000_000_000, 4_096, 12_000, 9_000, QA_OFF),
            Some(config)
        );
    }

    #[test]
    fn a_run_that_the_words_cannot_hold_is_refused_by_name() {
        let key = parse("base_rtt_ns = 12000", true).unwrap();
        let error = |key, link, bytes, stop| {
            nscc_config(key, link, 4_096, bytes, stop)
                .unwrap_err()
                .to_string()
        };
        let link = 400_000_000_000;
        assert!(error(key, link, 1, MAX_TIME_NS + 1).contains("stop time"));
        assert!(error(key, link, 1 << 41, 1).contains("units of 256 bytes"));
        let long = parse("base_rtt_ns = 1000000000", true).unwrap();
        assert!(error(long, link, 1, 1).contains("`base_rtt_ns = 1000000000`"));
        // 50 ms at 400 Gbit/s: a window of 3.75 GB, which holds for a short flow only.
        let far = parse("base_rtt_ns = 50000000", true).unwrap();
        assert!(error(far, link, 1 << 39, 1).contains("63 bits"));
    }
}
