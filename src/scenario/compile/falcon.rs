//! Falcon (R45): the table `[flow.traffic.falcon]` of a RoCE queue pair with
//! `congestion_control = "falcon"`.

use days_executor::SwiftGenerator;
use days_executor::falcon::{
    FALCON_BITMAP_PACKETS, FALCON_MAX_RX_WINDOW, FALCON_MAX_TX_WINDOW, FalconConfig, FalconLimit,
    FalconRecovery, FalconReplyKind, check_config, reply_bytes,
};
use days_executor::swift::SWIFT_Q16;
use serde::Deserialize;

use super::plb::SourcePlb;
use super::{
    CompileError, ExactDecimal, PayloadId, SWIFT_MAX_RX_PACKETS, SWIFT_MAX_TIME_NS, SourceRoce,
    SourceRoceRecovery, SourceSwift, SwiftTrafficKey, exact_decimal_literal, q16_decimal_literal,
    swift_traffic_key,
};

const TABLE: &str = "flow.traffic.falcon";

/// The size on the wire of the smallest and of the largest reply.
pub(super) const MIN_REPLY_BYTES: u64 = reply_bytes(FalconReplyKind::Ack);
pub(super) const MAX_REPLY_BYTES: u64 = reply_bytes(FalconReplyKind::ExtendedAck);

/// `[flow.traffic.falcon]`. The keys of Swift have their names, default values and ranges, except
/// that Falcon has two first windows.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceFalcon {
    base_target_ns: Option<ExactDecimal>,
    hop_ns: Option<ExactDecimal>,
    flow_scale_ns: Option<ExactDecimal>,
    min_cwnd_packets: Option<ExactDecimal>,
    max_cwnd_packets: Option<u64>,
    ai: Option<ExactDecimal>,
    beta: Option<ExactDecimal>,
    max_cut: Option<ExactDecimal>,
    ema_alpha: Option<ExactDecimal>,
    rx_packets: Option<u64>,
    rx_bytes: Option<u64>,
    rx_service_gbps: Option<ExactDecimal>,
    rx_target: Option<u8>,
    initial_fcwnd_packets: Option<ExactDecimal>,
    initial_ncwnd_packets: Option<ExactDecimal>,
    recovery: Option<SourceFalconRecovery>,
    ooo_threshold: Option<u64>,
    rack_rtt_factor: Option<ExactDecimal>,
    tlp_rtt_factor: Option<ExactDecimal>,
    min_tlp_ns: Option<u64>,
    tx_window_packets: Option<u64>,
    rx_window_packets: Option<u64>,
    ack_request_cwnd_packets: Option<ExactDecimal>,
    ack_request_log2: Option<u64>,
    ack_timeout_ns: Option<u64>,
    max_timeouts: Option<u64>,
    max_early_retransmissions: Option<u64>,
    plb: Option<Box<SourcePlb>>,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
enum SourceFalconRecovery {
    RackTlp,
    Distance,
}

/// What two flows must share to have the same traffic.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct FalconTrafficKey {
    pub(super) swift: SwiftTrafficKey,
    /// Also the first timeout.
    pub(super) min_rto_ns: u64,
    pub(super) config: FalconConfig,
}

impl FalconTrafficKey {
    /// All parameters except those of PLB and the first timeout, which the seed mixes for every
    /// transport.
    pub(super) const fn seed_words(&self) -> [u64; 32] {
        let swift = self.swift.seed_words();
        let config = &self.config;
        let recovery = match config.recovery {
            FalconRecovery::RackTlp => 0,
            FalconRecovery::Distance => 1,
        };
        [
            0x4641_4c43_4f4e_0000,
            swift[0],
            swift[1],
            swift[2],
            swift[3],
            swift[4],
            swift[5],
            swift[6],
            swift[7],
            swift[8],
            swift[9],
            swift[10],
            swift[11],
            swift[12],
            swift[13],
            swift[14],
            config.first_fcwnd_q16,
            config.first_ncwnd_q16,
            recovery,
            config.ooo_threshold as u64,
            config.rack_factor_q16 as u64,
            config.tlp_factor_q16 as u64,
            config.min_tlp_ns,
            config.tx_window as u64,
            config.rx_window as u64,
            config.ar_threshold_q16,
            config.ar_rate as u64,
            config.ack_timeout_ns,
            config.max_timeouts as u64,
            config.max_early as u64,
            config.rx_packets,
            config.rx_bytes,
        ]
    }

    /// The congestion control of a flow at its start, for `falcon::new_sender`, which sets the
    /// windows and the timeout. A Falcon sender keeps its sequence numbers in its own window.
    pub(super) fn control(
        &self,
        mtu_bytes: u64,
        total_bytes: u64,
        forward_hops: u32,
        pacing_timer_payload: PayloadId,
    ) -> SwiftGenerator {
        let swift = &self.swift;
        SwiftGenerator {
            mtu_bytes,
            total_bytes,
            pacing_timer_payload,
            next_psn: 0,
            snd_una: 0,
            rto_ns: self.min_rto_ns,
            min_rto_ns: self.min_rto_ns,
            rto_deadline_ns: 0,
            base_target_ns: swift.base_target_ns,
            hop_ns: swift.hop_ns,
            flow_scale_ns: swift.flow_scale_ns,
            smoothed_rtt_ns: 0,
            smoothed_delay_ns: 0,
            fcwnd_q16: self.config.first_fcwnd_q16,
            ncwnd_q16: self.config.first_ncwnd_q16,
            fabric_marker_ns: 0,
            nic_marker_ns: 0,
            inter_packet_gap_ns: 0,
            last_send_ns: 0,
            min_cwnd_q16: swift.min_cwnd_q16,
            max_cwnd_packets: u64::from(swift.max_cwnd_packets),
            ai_q16: swift.ai_q16,
            beta_q16: swift.beta_q16,
            max_cut_q16: swift.max_cut_q16,
            ema_q16: swift.ema_q16,
            retransmit_count: 0,
            forward_hops,
            rx_target: swift.rx_target,
            ncwnd_direction: 0,
            has_sample: false,
            has_sent: false,
            in_retransmit: false,
            pacer_armed: false,
        }
    }
}

/// The parameters of a Falcon flow.
pub(super) fn falcon_traffic_key(
    falcon: &SourceFalcon,
    roce: &SourceRoce,
    mtu_bytes: u64,
    total_bytes: u64,
    feedback_priority: u8,
    scenario_text: &str,
    parent: &str,
) -> Result<FalconTrafficKey, CompileError> {
    refuse_roce_keys(roce)?;
    let min_rto_ns = roce.retransmit_timeout_ns.ok_or_else(|| {
        CompileError::Invalid(
            "`retransmit_timeout_ns` is required in `[flow.traffic.roce]` with `congestion_control = \"falcon\"`"
                .to_owned(),
        )
    })?;
    let swift = swift_traffic_key(
        &swift_keys(falcon),
        mtu_bytes,
        total_bytes,
        feedback_priority,
        scenario_text,
        parent,
    )
    .map_err(name_falcon)?;
    let default = FalconConfig::default_for(mtu_bytes);
    // The largest window is below 2^32 packets, so no value of `check_config` is cut off.
    let q16 = |value: &Option<ExactDecimal>, key: &str, default: u64, most: u64| {
        let Some(value) = value else {
            return Ok(default);
        };
        let label = format!("`{TABLE}.{key}`");
        q16_decimal_literal(
            exact_decimal_literal(scenario_text, value, &label)?,
            most,
            &label,
        )
    };
    let narrow = |value: Option<u64>, key: &str, default: u32| {
        let value = value.unwrap_or(u64::from(default));
        u32::try_from(value).map_err(|_| {
            CompileError::Invalid(format!(
                "`{TABLE}.{key}` must be at most {}, got {value}",
                u32::MAX
            ))
        })
    };
    let factor = u64::from(u32::MAX);
    let most = u64::from(swift.max_cwnd_packets) * SWIFT_Q16;
    let config = FalconConfig {
        first_fcwnd_q16: q16(
            &falcon.initial_fcwnd_packets,
            "initial_fcwnd_packets",
            default.first_fcwnd_q16,
            u64::MAX,
        )?,
        first_ncwnd_q16: q16(
            &falcon.initial_ncwnd_packets,
            "initial_ncwnd_packets",
            default.first_ncwnd_q16,
            u64::MAX,
        )?,
        recovery: match falcon.recovery {
            None | Some(SourceFalconRecovery::RackTlp) => FalconRecovery::RackTlp,
            Some(SourceFalconRecovery::Distance) => FalconRecovery::Distance,
        },
        ooo_threshold: narrow(falcon.ooo_threshold, "ooo_threshold", default.ooo_threshold)?,
        rack_factor_q16: q16(
            &falcon.rack_rtt_factor,
            "rack_rtt_factor",
            u64::from(default.rack_factor_q16),
            factor,
        )? as u32,
        tlp_factor_q16: q16(
            &falcon.tlp_rtt_factor,
            "tlp_rtt_factor",
            u64::from(default.tlp_factor_q16),
            factor,
        )? as u32,
        min_tlp_ns: falcon.min_tlp_ns.unwrap_or(default.min_tlp_ns),
        tx_window: narrow(
            falcon.tx_window_packets,
            "tx_window_packets",
            default.tx_window,
        )?,
        rx_window: narrow(
            falcon.rx_window_packets,
            "rx_window_packets",
            default.rx_window,
        )?,
        ar_threshold_q16: q16(
            &falcon.ack_request_cwnd_packets,
            "ack_request_cwnd_packets",
            // A flow whose windows are smaller than the default asks with each packet.
            default.ar_threshold_q16.min(most),
            u64::MAX,
        )?,
        ar_rate: narrow(falcon.ack_request_log2, "ack_request_log2", default.ar_rate)?,
        ack_timeout_ns: falcon.ack_timeout_ns.unwrap_or(default.ack_timeout_ns),
        max_timeouts: narrow(falcon.max_timeouts, "max_timeouts", default.max_timeouts)?,
        max_early: narrow(
            falcon.max_early_retransmissions,
            "max_early_retransmissions",
            default.max_early,
        )?,
        rx_packets: swift.rx_packets,
        rx_bytes: swift.rx_bytes,
        rx_service_bps: swift.rx_service_bps,
    };
    let key = FalconTrafficKey {
        swift,
        min_rto_ns,
        config,
    };
    let control = key.control(mtu_bytes, total_bytes, 0, PayloadId(0));
    check_config(&control, &config).map_err(|limit| CompileError::Invalid(out_of_range(limit)))?;
    Ok(key)
}

/// The keys that Falcon shares with Swift. Swift has one first window, which it checks; its least
/// one always passes.
fn swift_keys(falcon: &SourceFalcon) -> SourceSwift {
    let falcon = falcon.clone();
    SourceSwift {
        base_target_ns: falcon.base_target_ns,
        hop_ns: falcon.hop_ns,
        flow_scale_ns: falcon.flow_scale_ns,
        initial_cwnd_packets: falcon.min_cwnd_packets.clone(),
        min_cwnd_packets: falcon.min_cwnd_packets,
        max_cwnd_packets: falcon.max_cwnd_packets,
        ai: falcon.ai,
        beta: falcon.beta,
        max_cut: falcon.max_cut,
        ema_alpha: falcon.ema_alpha,
        rx_packets: falcon.rx_packets.unwrap_or_else(super::swift_rx_packets),
        plb: falcon.plb,
        rx_bytes: falcon.rx_bytes,
        rx_service_gbps: falcon.rx_service_gbps,
        rx_target: falcon.rx_target,
    }
}

/// The messages of Swift, for the user of Falcon.
fn name_falcon(error: CompileError) -> CompileError {
    match error {
        CompileError::Invalid(text) => CompileError::Invalid(
            text.replace("Swift", "Falcon")
                .replace(".swift.plb", ".falcon.plb"),
        ),
        other => other,
    }
}

/// The key and its range.
fn out_of_range(limit: FalconLimit) -> String {
    let (key, range) = match limit {
        FalconLimit::MinRto => {
            return "`retransmit_timeout_ns` in `[flow.traffic.roce]` must be positive with `congestion_control = \"falcon\"`"
                .to_owned();
        }
        FalconLimit::Packets => {
            return format!(
                "a Falcon flow has at most {} packets; use a smaller `size`",
                u32::MAX
            );
        }
        FalconLimit::FirstFcwnd => (
            "initial_fcwnd_packets",
            "from `min_cwnd_packets` to `max_cwnd_packets`".to_owned(),
        ),
        FalconLimit::FirstNcwnd => (
            "initial_ncwnd_packets",
            "from 1 to `max_cwnd_packets`".to_owned(),
        ),
        FalconLimit::OooThreshold => (
            "ooo_threshold",
            format!("in 0..={}", FALCON_BITMAP_PACKETS - 1),
        ),
        FalconLimit::RackFactor => ("rack_rtt_factor", "above 0 and below 65536".to_owned()),
        FalconLimit::TlpFactor => ("tlp_rtt_factor", "above 0 and below 65536".to_owned()),
        FalconLimit::MinTlp => ("min_tlp_ns", "positive".to_owned()),
        FalconLimit::TxWindow => (
            "tx_window_packets",
            format!("in 1..={FALCON_MAX_TX_WINDOW}"),
        ),
        FalconLimit::RxWindow => (
            "rx_window_packets",
            format!("in 1..={FALCON_MAX_RX_WINDOW}"),
        ),
        FalconLimit::ArThreshold => (
            "ack_request_cwnd_packets",
            "at most `max_cwnd_packets`".to_owned(),
        ),
        FalconLimit::ArRate => ("ack_request_log2", "in 0..=15".to_owned()),
        FalconLimit::AckTimeout => ("ack_timeout_ns", "positive".to_owned()),
        FalconLimit::MaxTimeouts => ("max_timeouts", "positive".to_owned()),
        FalconLimit::MaxEarly => ("max_early_retransmissions", "positive".to_owned()),
        FalconLimit::RxPackets => ("rx_packets", format!("in 1..={SWIFT_MAX_RX_PACKETS}")),
        FalconLimit::RxBytes => ("rx_bytes", "at least one packet".to_owned()),
        FalconLimit::RxService => ("rx_service_gbps", "positive".to_owned()),
        FalconLimit::RxTime => (
            "rx_service_gbps",
            "large enough to empty the receive buffer within 2^62 ns".to_owned(),
        ),
    };
    format!("`{TABLE}.{key}` must be {range}")
}

/// The keys of `[flow.traffic.roce]` that belong to the other ways to repair a loss.
fn refuse_roce_keys(roce: &SourceRoce) -> Result<(), CompileError> {
    let refuse = |key: &str, why: &str| {
        Err(CompileError::Unsupported(format!(
            "unsupported `{key}` with `congestion_control = \"falcon\"` in `[flow.traffic.roce]`: {why}"
        )))
    };
    if let Some(recovery) = roce.recovery {
        return refuse(
            match recovery {
                SourceRoceRecovery::GoBackN => "recovery = \"go_back_n\"",
                SourceRoceRecovery::Selective => "recovery = \"selective\"",
            },
            "Falcon repairs single packets by its own rules; choose them with `[flow.traffic.falcon] recovery`",
        );
    }
    for (is_set, key, why) in [
        (
            roce.window_bytes.is_some_and(|window| window != 0),
            "window_bytes",
            "Falcon has its own windows",
        ),
        (
            roce.variable_window == Some(true),
            "variable_window = true",
            "Falcon has its own windows",
        ),
        (
            roce.reorder_packets.is_some(),
            "reorder_packets",
            "use `[flow.traffic.falcon] rx_window_packets`",
        ),
        (
            roce.retry_limit.is_some(),
            "retry_limit",
            "use `[flow.traffic.falcon] max_timeouts`",
        ),
        (
            roce.ack_every_packets.is_some(),
            "ack_every_packets",
            "use `[flow.traffic.falcon] ack_request_log2`",
        ),
        (
            roce.nack_interval_ns.is_some(),
            "nack_interval_ns",
            "Falcon answers each packet that finds its receive buffer full",
        ),
        (
            roce.duplicate_ack.is_some(),
            "duplicate_ack",
            "Falcon answers a duplicate by its own rule",
        ),
        (
            roce.ack_size_bytes.is_some(),
            "ack_size_bytes",
            "the replies of Falcon have the sizes of its specification",
        ),
    ] {
        if is_set {
            return refuse(key, why);
        }
    }
    Ok(())
}

/// What else a scenario has that a Falcon flow cannot share a run with.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct FalconRun {
    pub(super) hpcc: bool,
    pub(super) spraying: bool,
    pub(super) credits: bool,
}

pub(super) fn refuse_run(run: FalconRun) -> Result<(), CompileError> {
    for (is_set, what) in [
        (
            run.hpcc,
            "unsupported Falcon flows together with HPCC queue pairs",
        ),
        (
            run.spraying,
            "unsupported packet spraying on a Falcon flow; `[flow.traffic.falcon.plb]` moves a flow to another path",
        ),
        (
            run.credits,
            "unsupported Falcon flows together with link credits",
        ),
    ] {
        if is_set {
            return Err(CompileError::Unsupported(what.to_owned()));
        }
    }
    Ok(())
}

/// The table `[<parent>.falcon]`, without which every key has its default value. `other` is the name
/// of the table of another controller.
pub(super) fn table<'a>(
    falcon: Option<&'a SourceFalcon>,
    other: Option<&str>,
    parent: &str,
) -> Result<&'a SourceFalcon, CompileError> {
    if let Some(other) = other {
        return Err(CompileError::Unsupported(format!(
            "unsupported `[{parent}.{other}]` with `congestion_control = \"falcon\"` in `[{parent}.roce]`: remove the table of the other controller"
        )));
    }
    falcon.ok_or_else(|| {
        CompileError::Invalid(format!(
            "`congestion_control = \"falcon\"` requires `[{parent}.falcon]`, which may be empty"
        ))
    })
}

/// The refusal of `[<parent>.falcon]` on a flow with another controller.
pub(super) fn table_without_controller(parent: &str) -> CompileError {
    CompileError::Unsupported(format!(
        "unsupported `[{parent}.falcon]` without `flow_type = \"RoCE\"` and `congestion_control = \"falcon\"` in `[{parent}.roce]`"
    ))
}

/// The congestion control of a flow on its route. `latest_ns` is the later one of its start and the
/// end of the run.
pub(super) fn lowered_control(
    key: &FalconTrafficKey,
    mtu_bytes: u64,
    total_bytes: u64,
    hops: usize,
    latest_ns: u64,
) -> Result<SwiftGenerator, CompileError> {
    if latest_ns > SWIFT_MAX_TIME_NS {
        return Err(CompileError::Invalid(format!(
            "a Falcon flow and its run must start and stop within {SWIFT_MAX_TIME_NS} ns"
        )));
    }
    let forward_hops = u32::try_from(hops)
        .map_err(|_| CompileError::Invalid("Falcon forward route length exceeds u32".to_owned()))?;
    let swift = &key.swift;
    // The largest target delay.
    swift
        .hop_ns
        .checked_mul(u64::from(forward_hops))
        .and_then(|hops| hops.checked_add(swift.base_target_ns))
        .and_then(|target| target.checked_add(swift.flow_scale_ns))
        .ok_or_else(|| {
            CompileError::Invalid(
                "Falcon `base_target_ns + hop_ns * forward_hops + flow_scale_ns` exceeds u64"
                    .to_owned(),
            )
        })?;
    // The caller sets the payload of the pacing timer.
    Ok(key.control(mtu_bytes, total_bytes, forward_hops, PayloadId(0)))
}

#[cfg(test)]
mod tests {
    use super::*;

    const MTU: u64 = 4096;

    #[derive(Deserialize)]
    struct Tables {
        roce: SourceRoce,
        falcon: SourceFalcon,
    }

    fn with_roce(roce: &str, falcon: &str) -> Result<FalconTrafficKey, CompileError> {
        let text = format!("[roce]\n{roce}\n[falcon]\n{falcon}\n");
        let tables: Tables = toml::from_str(&text)?;
        falcon_traffic_key(
            &tables.falcon,
            &tables.roce,
            MTU,
            1 << 20,
            3,
            &text,
            "flow.traffic",
        )
    }

    fn parse(falcon: &str) -> Result<FalconTrafficKey, CompileError> {
        with_roce("retransmit_timeout_ns = 500000", falcon)
    }

    #[test]
    fn an_empty_table_has_the_default_values() {
        let key = parse("").unwrap();
        assert_eq!(key.config, FalconConfig::default_for(MTU));
        assert_eq!(key.min_rto_ns, 500_000);
        assert_eq!(key.swift.feedback_priority, 3);
        let same = "initial_fcwnd_packets = 32\ninitial_ncwnd_packets = 64\n\
                    recovery = \"rack_tlp\"\nooo_threshold = 2\nrack_rtt_factor = 0.25\n\
                    tlp_rtt_factor = 2\nmin_tlp_ns = 50000\ntx_window_packets = 512\n\
                    rx_window_packets = 512\nack_request_cwnd_packets = 2\n\
                    ack_request_log2 = 4\nack_timeout_ns = 8000\nmax_timeouts = 4294967295\n\
                    max_early_retransmissions = 4294967295\nrx_packets = 64\n\
                    rx_bytes = 262144\nrx_service_gbps = 100";
        assert_eq!(parse(same).unwrap(), key);
    }

    /// The keys of Swift mean the same in both tables.
    #[test]
    fn the_keys_of_swift_have_its_values() {
        let shared = "base_target_ns = 9000\nhop_ns = 700\nflow_scale_ns = 100\n\
                      min_cwnd_packets = 0.5\nmax_cwnd_packets = 256\nai = 2\nbeta = 0.5\n\
                      max_cut = 0.25\nema_alpha = 1\nrx_packets = 32\nrx_bytes = 65536\n\
                      rx_service_gbps = 400\nrx_target = 8\n";
        let text = format!("initial_cwnd_packets = 0.5\n{shared}");
        let source: SourceSwift = toml::from_str(&text).unwrap();
        let swift = swift_traffic_key(&source, MTU, 1 << 20, 3, &text, "flow.traffic").unwrap();
        let key = parse(shared).unwrap();
        assert_eq!(key.swift, swift);
        let control = key.control(MTU, 1 << 20, 5, PayloadId(7));
        assert_eq!(control.max_cwnd_packets, 256);
        assert_eq!(control.min_rto_ns, 500_000);
        assert_eq!(control.fcwnd_q16, 32 << 16);
        assert_eq!(control.forward_hops, 5);
    }

    #[test]
    fn the_ends_of_each_range_are_accepted() {
        let least = "min_cwnd_packets = 0.5\ninitial_fcwnd_packets = 0.5\n\
                     initial_ncwnd_packets = 1\nrecovery = \"distance\"\nooo_threshold = 0\n\
                     rack_rtt_factor = 0.0000153\ntlp_rtt_factor = 0.0000153\nmin_tlp_ns = 1\n\
                     tx_window_packets = 1\nrx_window_packets = 1\n\
                     ack_request_cwnd_packets = 0\nack_request_log2 = 0\nack_timeout_ns = 1\n\
                     max_timeouts = 1\nmax_early_retransmissions = 1\nrx_packets = 1\n\
                     rx_bytes = 4096";
        let config = parse(least).unwrap().config;
        assert_eq!(config.first_fcwnd_q16, 32_768);
        assert_eq!(config.recovery, FalconRecovery::Distance);
        assert_eq!((config.rack_factor_q16, config.tlp_factor_q16), (1, 1));
        let most = "max_cwnd_packets = 65536\ninitial_fcwnd_packets = 65536\n\
                    initial_ncwnd_packets = 65536\nooo_threshold = 127\n\
                    rack_rtt_factor = 65535.99998\ntlp_rtt_factor = 65535.99998\n\
                    tx_window_packets = 1024\nrx_window_packets = 512\n\
                    ack_request_cwnd_packets = 65536\nack_request_log2 = 15\nrx_packets = 4096";
        let config = parse(most).unwrap().config;
        assert_eq!(config.first_ncwnd_q16, 1 << 32);
        assert_eq!(config.rack_factor_q16, u32::MAX);
        assert_eq!((config.tx_window, config.rx_window), (1024, 512));
    }

    #[track_caller]
    fn refused(error: Result<FalconTrafficKey, CompileError>, name: &str) {
        let error = error.unwrap_err().to_string();
        assert!(error.contains(name), "{name}: {error}");
        assert!(!error.contains("Swift"), "{error}");
    }

    #[test]
    fn values_out_of_range_are_refused_by_name() {
        for (key, values) in [
            ("initial_fcwnd_packets", &["0", "0.0001", "1001", "-1"][..]),
            ("initial_ncwnd_packets", &["0", "0.99", "1001"]),
            ("ooo_threshold", &["128", "4294967296"]),
            ("rack_rtt_factor", &["0", "0.000001", "65536", "-1"]),
            ("tlp_rtt_factor", &["0", "65536"]),
            ("min_tlp_ns", &["0"]),
            ("tx_window_packets", &["0", "1025"]),
            ("rx_window_packets", &["0", "513"]),
            ("ack_request_cwnd_packets", &["1001", "-1"]),
            ("ack_request_log2", &["16"]),
            ("ack_timeout_ns", &["0"]),
            ("max_timeouts", &["0", "4294967296"]),
            ("max_early_retransmissions", &["0", "4294967296"]),
            ("rx_packets", &["0", "4097"]),
            ("rx_bytes", &["0", "4095"]),
            ("rx_service_gbps", &["0"]),
            ("rx_target", &["0", "32"]),
            ("max_cwnd_packets", &["0", "65537"]),
            ("ai", &["0"]),
            ("ema_alpha", &["0"]),
        ] {
            for value in values {
                refused(parse(&format!("{key} = {value}")), key);
            }
        }
        for table in ["recovery = \"selective\"", "initial_cwnd_packets = 1"] {
            assert!(
                matches!(parse(table), Err(CompileError::Parse(_))),
                "{table}"
            );
        }
        refused(with_roce("", ""), "retransmit_timeout_ns");
        refused(
            with_roce("retransmit_timeout_ns = 0", ""),
            "retransmit_timeout_ns",
        );
        let text = "[roce]\nretransmit_timeout_ns = 1\n[falcon]\n";
        let tables: Tables = toml::from_str(text).unwrap();
        let long = falcon_traffic_key(
            &tables.falcon,
            &tables.roce,
            1,
            1 << 32,
            3,
            text,
            "flow.traffic",
        );
        refused(long, "at most 4294967295 packets");
    }

    #[test]
    fn small_windows_keep_a_valid_threshold() {
        let small = "max_cwnd_packets = 1\ninitial_fcwnd_packets = 1\ninitial_ncwnd_packets = 1";
        assert_eq!(parse(small).unwrap().config.ar_threshold_q16, SWIFT_Q16);
    }

    #[test]
    fn keys_of_other_transports_are_refused_by_name() {
        for key in [
            "recovery = \"selective\"",
            "recovery = \"go_back_n\"",
            "window_bytes = 4096",
            "variable_window = true",
            "reorder_packets = 64",
            "retry_limit = 7",
            "ack_every_packets = 2",
            "nack_interval_ns = 5",
            "duplicate_ack = true",
            "ack_size_bytes = 64",
        ] {
            let roce = format!("retransmit_timeout_ns = 500000\n{key}");
            refused(with_roce(&roce, ""), key.split(' ').next().unwrap());
        }
        let same = "retransmit_timeout_ns = 500000\nwindow_bytes = 0";
        assert!(with_roce(same, "").is_ok());
    }

    #[test]
    fn runs_without_support_are_refused_by_name() {
        let ok = FalconRun::default();
        assert!(refuse_run(ok).is_ok());
        for (run, name) in [
            (FalconRun { hpcc: true, ..ok }, "HPCC"),
            (
                FalconRun {
                    spraying: true,
                    ..ok
                },
                "spraying",
            ),
            (
                FalconRun {
                    credits: true,
                    ..ok
                },
                "credits",
            ),
        ] {
            let error = refuse_run(run).unwrap_err().to_string();
            assert!(error.contains(name), "{error}");
        }
    }
}
