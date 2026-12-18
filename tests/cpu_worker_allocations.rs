//! Static CPU workers return batch buffers to their senders even on one-way routes.
//!
//! Each sender and owner can have buffers being filled, in flight and on the way
//! back. Requiring reverse traffic to return a buffer would force a fresh allocation
//! each round on a one-way route. Count fresh allocations and dropped returns across
//! the worker pool, allowing at most `4 * workers * workers` of each per run.
//!
//! Compare exclusive horizons of 1 ms and 2 ms, about 1,000 rounds apart. Two
//! workers handle bidirectional traffic on a k = 4 fat tree. Four workers with
//! modulo placement handle the one-way chain from host 0 through a switch to host 2.
//!
//! Run `cargo test -p days --features test --test cpu_worker_allocations`.
#![cfg(feature = "test")]

use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config_with_route_workers;
use days::topos::route::RouteWorkers;
use days_executor::{
    CpuConfig, SimulationImage, StaticPartitionPolicy, run_cpu,
    take_cpu_batch_buffer_counts_for_testing,
};

const OPEN_LOOP_20MS_FIXTURE: &str =
    "configs/benchmarks/evaluation/open_loop_20ms_k32_load_30.toml";

const ONE_WAY_CHAIN: &str = r#"
seed = 18
edges = [[0, 1], [1, 2]]
hosts = [0, 2]
duration = 0.004
threading = "single"
log_path = "logs/cpu/one_way_chain"

[switch]
port_rate = 10000000000
capacity = 1000
weights = [1]
discipline = "FIFO"
drop = "TailDrop"

[link]
propagation_ns = 1000

[[flow]]
flow_type = "PacketDistribution"
graph = [[0, 2]]

[flow.traffic]
initial_delay = 0.0
size = 100000000
arr_dist = { type = "Uniform", low = 0.000001, high = 0.000001 }
pkt_size_dist = { type = "DiscreteUniform", low = 512, high = 512 }
"#;

fn write_scenario(name: &str, text: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "cpu_worker_allocations_{name}_{}.toml",
        std::process::id()
    ));
    fs::write(&path, text).expect("write the scenario");
    path
}

fn lower(name: &str, text: &str) -> SimulationImage {
    let path = write_scenario(name, text);
    let image = compile_config_with_route_workers(&path, RouteWorkers::serial())
        .expect("the scenario lowers");
    let _ = fs::remove_file(&path);
    image
}

fn open_loop_20ms_k4() -> SimulationImage {
    let text =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(OPEN_LOOP_20MS_FIXTURE))
            .expect("read the 20 ms open-loop fixture");
    let text = [
        ("\nk = 32\n", "\nk = 4\n"),
        ("\nhosts_per_edge = 16\n", "\nhosts_per_edge = 2\n"),
        ("\nflow_count = 8192\n", "\nflow_count = 16\n"),
    ]
    .iter()
    .fold(text, |text, (from, to)| {
        assert_eq!(text.matches(from).count(), 1, "{from:?}");
        text.replace(from, to)
    });
    lower("open_loop_20ms_k4", &text)
}

/// Apply separate pool-wide limits to fresh and dropped buffers at each horizon.
fn check(label: &str, image: &SimulationImage, config: CpuConfig, short_ns: u64) {
    let cap = 4 * (config.workers * config.workers) as u64;
    for horizon_ns in [short_ns, short_ns + 1_000_000] {
        let _ = take_cpu_batch_buffer_counts_for_testing();
        run_cpu(image, Some(horizon_ns), config).expect("the CPU run succeeds");
        let (fresh, dropped) = take_cpu_batch_buffer_counts_for_testing();
        println!("{label} to {horizon_ns} ns: fresh batch buffers {fresh}, dropped {dropped}");
        assert!(
            fresh <= cap && dropped <= cap,
            "{label} to {horizon_ns} ns: {fresh} fresh and {dropped} dropped batch buffers, cap {cap}"
        );
    }
}

#[test]
fn batch_buffers_come_back_to_their_senders() {
    check(
        "20 ms open-loop k4, 2 workers",
        &open_loop_20ms_k4(),
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        1_000_000,
    );
    check(
        "one-way chain, 4 workers",
        &lower("one_way_chain", ONE_WAY_CHAIN),
        CpuConfig {
            workers: 4,
            static_partition: StaticPartitionPolicy::Modulo,
            ..CpuConfig::default()
        },
        1_000_000,
    );
}
