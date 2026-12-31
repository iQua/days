//! BBR version 3 (R44): the settings of a TCP flow that uses it.

use days_executor::PayloadId;
use days_executor::bbr::{BbrRefusal, accept};
use days_executor::sack::bbr::BbrSender;
use days_executor::spray::{DIR_FORWARD, flow_key};

use super::{CompileError, FlowInput, TcpAlgorithm, TrafficKey, TrafficKind};

/// What a TCP table says that matters for BBR.
#[derive(Clone, Copy, Debug)]
pub(super) struct TcpSettings<'a> {
    /// The table around it, for example `flow.traffic`.
    pub(super) parent: &'a str,
    /// The name of the congestion control.
    pub(super) controller: &'a str,
    /// Selective acknowledgements are on.
    pub(super) sack: bool,
    pub(super) ecn: Option<bool>,
    /// It has a table with the parameters of CUBIC.
    pub(super) cubic: bool,
    /// The RTT that a handshake would have measured, in nanoseconds.
    pub(super) initial_rtt_ns: Option<u64>,
}

fn is_bbr(controller: &str) -> bool {
    matches!(controller, "BBR" | "Bbr" | "bbr")
}

/// Whether the flow uses BBR. Its settings are refused if they do not fit together. `smss` is the
/// payload of a packet, and `size` that of the flow.
pub(super) fn uses_bbr(
    settings: TcpSettings<'_>,
    smss: u64,
    size: u64,
) -> Result<bool, CompileError> {
    let parent = settings.parent;
    if !is_bbr(settings.controller) {
        if settings.initial_rtt_ns.is_some() {
            return Err(CompileError::Unsupported(format!(
                "unsupported `{parent}.tcp.initial_rtt_ns` with `{}`; only BBR uses it",
                settings.controller
            )));
        }
        return Ok(false);
    }
    if !settings.sack {
        return Err(CompileError::Unsupported(format!(
            "BBR needs selective acknowledgements; set `{parent}.tcp.sack = true`"
        )));
    }
    if settings.ecn.is_some() {
        return Err(CompileError::Unsupported(format!(
            "unsupported `{parent}.tcp.ecn` on a BBR flow: BBR has no response to marks"
        )));
    }
    if settings.cubic {
        return Err(CompileError::Unsupported(
            "unsupported CUBIC parameters on a BBR flow".to_owned(),
        ));
    }
    match accept(smss, size, settings.initial_rtt_ns) {
        Ok(()) => Ok(true),
        Err(BbrRefusal::InitialRtt) => Err(CompileError::Invalid(format!(
            "`{parent}.tcp.initial_rtt_ns` must be at least 1 ns and at most 2^43 ns"
        ))),
        Err(BbrRefusal::PacketSize) => Err(CompileError::Unsupported(format!(
            "unsupported packet payload of {smss} bytes on a BBR flow; it must be 1 to 2^24"
        ))),
        Err(BbrRefusal::FlowSize) => Err(CompileError::Unsupported(format!(
            "unsupported size of {size} bytes of a BBR flow; it must be at most 2^52"
        ))),
    }
}

pub(super) fn is_bbr_flow(traffic: &TrafficKey) -> bool {
    matches!(traffic.kind, TrafficKind::Tcp(TcpAlgorithm::Bbr, _))
}

/// What the sender of `flow` keeps for BBR. The key of its random waits follows from the seed of
/// the scenario, that of the flow and its two hosts.
pub(super) fn sender(seed: u64, flow_seed: u64, flow: &FlowInput, token: PayloadId) -> BbrSender {
    let initial_rtt_ns = match flow.traffic.interval_ns {
        0 => None,
        rtt_ns => Some(rtt_ns),
    };
    BbrSender::new(
        seed,
        flow_key(seed, flow_seed, DIR_FORWARD, flow.source, flow.target),
        flow.traffic.packet_size_bytes,
        initial_rtt_ns,
        token,
    )
}

/// The switches would spray the packets of a BBR flow.
pub(super) fn sprayed() -> CompileError {
    CompileError::Unsupported(
        "unsupported packet spraying of a BBR flow: BBR takes packets that arrive out of order \
         for lost"
            .to_owned(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    const BBR: TcpSettings<'static> = TcpSettings {
        parent: "flow_set.traffic",
        controller: "bbr",
        sack: true,
        ecn: None,
        cubic: false,
        initial_rtt_ns: None,
    };

    fn check(settings: TcpSettings<'_>) -> Result<bool, String> {
        uses_bbr(settings, 4096, 1_000_000).map_err(|error| error.to_string())
    }

    #[test]
    fn bbr_with_sack_is_accepted() {
        for controller in ["BBR", "Bbr", "bbr"] {
            assert_eq!(check(TcpSettings { controller, ..BBR }), Ok(true));
        }
        for initial_rtt_ns in [1, 10_000, 1 << 43] {
            let settings = TcpSettings {
                initial_rtt_ns: Some(initial_rtt_ns),
                ..BBR
            };
            assert_eq!(check(settings), Ok(true));
        }
    }

    #[test]
    fn other_controllers_are_left_alone() {
        let reno = TcpSettings {
            controller: "Reno",
            sack: false,
            ecn: Some(false),
            ..BBR
        };
        assert_eq!(check(reno), Ok(false));
        let bbr1 = TcpSettings {
            controller: "bbr1",
            ..BBR
        };
        assert_eq!(check(bbr1), Ok(false));
    }

    /// Each refusal names the key with its table.
    #[test]
    fn settings_that_do_not_fit_are_refused() {
        let cases = [
            (TcpSettings { sack: false, ..BBR }, ".sack = true`"),
            (
                TcpSettings {
                    ecn: Some(true),
                    ..BBR
                },
                ".ecn` on a BBR flow",
            ),
            (
                TcpSettings {
                    ecn: Some(false),
                    ..BBR
                },
                ".ecn` on a BBR flow",
            ),
            (
                TcpSettings {
                    controller: "Reno",
                    initial_rtt_ns: Some(10_000),
                    ..BBR
                },
                ".initial_rtt_ns` with `Reno`",
            ),
            (
                TcpSettings {
                    initial_rtt_ns: Some(0),
                    ..BBR
                },
                ".initial_rtt_ns` must be at least 1 ns",
            ),
            (
                TcpSettings {
                    initial_rtt_ns: Some((1 << 43) + 1),
                    ..BBR
                },
                ".initial_rtt_ns` must be at least 1 ns",
            ),
        ];
        for (settings, text) in cases {
            let error = check(settings).unwrap_err();
            let named = format!("`flow_set.traffic.tcp{text}");
            assert!(error.contains(&named), "{error}");
        }
        let cubic = TcpSettings { cubic: true, ..BBR };
        assert!(check(cubic).unwrap_err().contains("CUBIC parameters"));
    }

    #[test]
    fn sizes_beyond_the_words_are_refused() {
        for (smss, size, text) in [
            (0, 1, "packet payload"),
            ((1 << 24) + 1, 1, "packet payload"),
            (4096, (1 << 52) + 1, "bytes of a BBR flow"),
        ] {
            let error = uses_bbr(BBR, smss, size).unwrap_err().to_string();
            assert!(error.contains(text), "{error}");
        }
        assert!(uses_bbr(BBR, 1 << 24, 1 << 52).unwrap());
    }
}
