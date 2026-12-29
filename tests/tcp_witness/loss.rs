//! Preserve complete histories of the flows that exercise the loss rules.

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, ObservationMode, TcpTransitionRecord, run_cpu_with_observations,
    run_scalar_with_observations,
};

pub fn histories() -> impl Iterator<Item = (&'static str, Vec<TcpTransitionRecord>)> {
    // Fixture name, algorithm, link delay (ns), queue (packets), bytes per flow, flow IDs.
    [
        ("reno-expiry", "TCPReno", 150, 4, 114688, &[7][..]),
        ("reno-repeat", "TCPReno", 150, 3, 49152, &[6]),
        ("reno-fast", "TCPReno", 50, 10, 131072, &[1]),
        ("reno-flight", "TCPReno", 2000, 21, 73728, &[3]),
        ("cubic-expiry", "TCPCubic", 25, 5, 57344, &[6]),
        ("cubic-flight", "TCPCubic", 10, 21, 65536, &[1, 2]),
    ]
    .into_iter()
    .map(|(name, algorithm, delay, queue, bytes, flows)| {
        let source = include_str!("../fixtures/leanguard_tcp_timeout.toml")
            .replace("TCPReno", algorithm)
            .replace(
                "propagation_ns = 1000",
                &format!("propagation_ns = {delay}"),
            )
            .replace("capacity = 12", &format!("capacity = {queue}"))
            .replace("size = 32768", &format!("size = {bytes}"));
        let config = tempfile::NamedTempFile::with_suffix(".toml").unwrap();
        std::fs::write(config.path(), source).unwrap();
        let image = compile_config(config.path()).unwrap();
        let mode = ObservationMode::Full;
        let mut scalar = run_scalar_with_observations(&image, None, mode).unwrap();
        let cpu = CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        };
        let parallel = run_cpu_with_observations(&image, None, cpu, mode).unwrap();
        let mut records = scalar.diagnostics.take().unwrap().tcp_transitions;
        let mut other = parallel.result.diagnostics.unwrap().tcp_transitions;
        records.sort_by_key(|r| r.key);
        other.sort_by_key(|r| r.key);
        assert_eq!(records, other, "{name}");
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        assert_eq!(
            days_executor::run_metal_with_observations(&image, None, Default::default(), mode)
                .unwrap()
                .result,
            scalar,
            "{name}"
        );
        #[cfg(feature = "cuda")]
        assert_eq!(
            days_executor::run_cuda_with_observations(&image, None, Default::default(), mode)
                .unwrap()
                .result,
            scalar,
            "{name}"
        );
        records.retain(|r| flows.contains(&r.flow.0));
        (name, records)
    })
}
