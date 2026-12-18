//! The 20 us and 20 ms open-loop fixtures use identical pacing at each load.
//! Both emit at time zero, so the measured load over a finite window depends on its length.

use days_executor::{
    ConstantGenerator, FlowGeneratorKind, GeneratorTermination, RunSummary, SimulationImage,
};

pub struct Traffic {
    pub horizon_ns: u64,
    pub interval_ns: u64,
    pub packets_per_flow: u64,
    pub hosts: u64,
    wire_bytes: u64,
    rate_bps: u64,
}

impl Traffic {
    pub fn read(name: &str) -> Self {
        let config = super::fixture_table(name);
        let sets = config["flow_set"].as_array().unwrap();
        assert_eq!(sets.len(), 1, "{name}");
        let set = &sets[0];
        let traffic = &set["traffic"];
        assert_eq!(traffic["initial_delay"].as_float(), Some(0.0), "{name}");
        for key in ["pkt_size_dist", "arr_dist"] {
            assert_eq!(traffic[key]["low"], traffic[key]["high"], "{name} {key}");
        }
        let integer = |v: &toml::Value| u64::try_from(v.as_integer().unwrap()).unwrap();
        let ns = |v: &toml::Value| {
            let seconds = v.as_float().unwrap();
            let nanos = (seconds * 1e9).round() as u64;
            assert_eq!(seconds, nanos as f64 / 1e9, "{name} whole nanoseconds");
            nanos
        };
        let wire_bytes = integer(&traffic["pkt_size_dist"]["low"]);
        let budget = integer(&traffic["size"]);
        let hosts = integer(&set["flow_count"]);
        let rate_bps = integer(&config["switch"]["port_rate"]);
        assert_eq!(
            (hosts, wire_bytes, rate_bps),
            (8192, 1540, 100_000_000_000),
            "{name}"
        );
        assert_eq!(budget % wire_bytes, 0, "{name} partial packet");
        Self {
            horizon_ns: ns(&config["duration"]),
            interval_ns: ns(&traffic["arr_dist"]["low"]),
            packets_per_flow: budget / wire_bytes,
            hosts,
            wire_bytes,
            rate_bps,
        }
    }

    fn pacing_percent(&self) -> f64 {
        self.wire_bytes as f64 * 8.0 * 100.0
            / (self.interval_ns as f64 * 1e-9 * self.rate_bps as f64)
    }

    pub fn check_window(
        &self,
        image: &SimulationImage,
        summary: RunSummary,
        span_ns: u64,
        expected_percent: f64,
    ) {
        assert_eq!(image.stop_time_ns, self.horizon_ns);
        assert_eq!(image.host_states.len() as u64, self.hosts);
        let source = FlowGeneratorKind::Constant(ConstantGenerator {
            first_departure_ns: 0,
            interval_ns: self.interval_ns,
            packet_size_bytes: self.wire_bytes,
            termination: GeneratorTermination::Bytes(self.packets_per_flow * self.wire_bytes),
        });
        for host in &image.host_states {
            assert_eq!(host.generators.len(), 1);
            assert_eq!(host.generators[0].kind, source);
            assert_eq!(
                image.links[host.egress_link.0 as usize].rate_bps,
                self.rate_bps
            );
        }
        assert!(span_ns <= self.horizon_ns);
        assert_eq!(
            summary.sourced_bytes,
            summary.sourced_packets * u128::from(self.wire_bytes)
        );
        let host_seconds = image.host_states.len() as f64 * span_ns as f64 * 1e-9;
        let measured =
            summary.sourced_bytes as f64 * 8.0 * 100.0 / (host_seconds * self.rate_bps as f64);
        assert!(
            (measured - expected_percent).abs() < 1e-8,
            "{span_ns} ns: measured {measured}% from {} sourced bytes, expected {expected_percent}%",
            summary.sourced_bytes
        );
    }
}

// The default gate runs all 8,192 senders for 2 us on both families.
// 2, 5, 10 and 15 packets per host include the first emission at zero.
// The explicit anchors check their longer windows separately.
pub fn check_load(name: &str, nominal: u32, horizon_ns: u64, budget_packets: u64) {
    let traffic = Traffic::read(name);
    assert_eq!(traffic.horizon_ns, horizon_ns, "{name}");
    assert_eq!(traffic.packets_per_flow, budget_packets, "{name}");
    let (interval, disclosed, prefix_percent) = match nominal {
        10 => (1_232, 10.000_000_0, 12.32),
        30 => (411, 29.975_669_1, 30.8),
        60 => (205, 60.097_561_0, 61.6),
        90 => (137, 89.927_007_3, 92.4),
        _ => panic!("unknown open-loop load {nominal}%"),
    };
    assert_eq!(traffic.interval_ns, interval, "{name}");
    let paced = traffic.pacing_percent();
    assert!((paced - disclosed).abs() < 1e-6, "{name} paced {paced}%");
    assert!((paced - f64::from(nominal)).abs() <= 0.10, "{name}");
    let image = super::lower(name);
    let run = super::scalar_run(&image, Some(2_000));
    traffic.check_window(&image, run.summary, 2_000, prefix_percent);
}
