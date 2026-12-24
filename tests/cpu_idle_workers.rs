//! With more workers than processes, some workers have none. They run the same variant of the
//! handlers as the others, and the result is that of Scalar.

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, ObservationMode, StaticPartitionPolicy, run_cpu_with_observations,
    run_scalar_with_observations,
};

fn idle_workers_change_nothing(config: &str) {
    let image = compile_config(Path::new(env!("CARGO_MANIFEST_DIR")).join(config))
        .expect("the scenario lowers");
    let expected = run_scalar_with_observations(&image, None, ObservationMode::Full)
        .expect("Scalar runs the scenario");
    for static_partition in [
        StaticPartitionPolicy::Modulo,
        StaticPartitionPolicy::RouteLoad,
    ] {
        let config = CpuConfig {
            workers: image.nodes.len() + 3,
            static_partition,
            ..CpuConfig::default()
        };
        let run = run_cpu_with_observations(&image, None, config, ObservationMode::Full)
            .expect("the multicore engine runs the scenario");
        assert_eq!(run.result, expected, "{static_partition:?}");
    }
}

#[test]
fn a_sprayed_run_has_idle_workers() {
    idle_workers_change_nothing("tests/accept/SprayTcp.toml");
}

#[test]
fn an_hpcc_run_has_idle_workers() {
    idle_workers_change_nothing("tests/accept/Hpcc.toml");
}
