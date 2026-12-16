//! Human-readable diagnostics. Machine records always go to stdout.
use std::collections::BTreeSet;
use std::time::Duration;

use days_executor::{
    FlowGeneratorKind, RoceCongestionControl, RunResult, SimulationImage, TcpCongestionControl,
};

use super::{Cli, DEFAULT_METAL_ROUND_THREADS, Engine, Fingerprint, effective_round_threads};

pub(super) fn describe(cli: &Cli, image: &SimulationImage, lookahead: Option<u64>) {
    // Switch state is per egress port. Count each physical switch once.
    let mut switches = BTreeSet::new();
    for state in &image.switch_states {
        switches.insert(state.physical_switch);
    }
    let mut transports = BTreeSet::new();
    for generator in image.host_states.iter().flat_map(|host| &host.generators) {
        transports.insert(match &generator.kind {
            FlowGeneratorKind::Constant(_) => "PacketDistribution",
            FlowGeneratorKind::Rate(_) => "paced traffic",
            FlowGeneratorKind::Tcp(tcp) => match tcp.control {
                TcpCongestionControl::Reno(_) => "TCP Reno",
                TcpCongestionControl::Cubic(_) => "TCP CUBIC",
            },
            FlowGeneratorKind::Dcqcn(_) => "DCQCN",
            FlowGeneratorKind::Roce(qp) => match qp.congestion_control {
                RoceCongestionControl::Dcqcn => "RoCE with DCQCN",
                RoceCongestionControl::None => "RoCE",
            },
        });
    }
    let transports = if transports.is_empty() {
        "no transports".to_owned()
    } else {
        transports.into_iter().collect::<Vec<_>>().join(", ")
    };
    eprintln!(
        "Lowered {} hosts, {} switches, {} directed links, {} flows ({transports})",
        image.host_states.len(),
        switches.len(),
        image.links.len(),
        image.flows.len()
    );
    match lookahead {
        Some(ns) => eprintln!("Validated with certified lookahead {ns} ns"),
        None => eprintln!("Validated without remote channels"),
    }
    match cli.engine {
        Engine::Scalar => eprintln!("Scalar · 1 thread"),
        Engine::Cpu => {} // Printed with the effective CPU configuration.
        Engine::Metal => eprintln!(
            "Metal · default device · 1 partition · {} threads per group",
            effective_round_threads(cli, DEFAULT_METAL_ROUND_THREADS)
        ),
        Engine::Cuda => eprintln!(
            "CUDA · device {} · 1 partition · {} threads per block",
            cli.cuda_device(),
            effective_round_threads(
                cli,
                days_executor::device_sizing::DEFAULT_CUDA_ROUND_THREADS_PER_BLOCK
            )
        ),
    }
}

pub(super) fn running(cli: &Cli, image: &SimulationImage, repetition: usize) -> u64 {
    let stop = cli
        .exclusive_horizon_ns
        .unwrap_or(u64::MAX)
        .min(image.stop_time_ns);
    if !cli.quiet {
        let end = Duration::from_nanos(stop);
        match cli.repetitions {
            Some(n) if n > 1 => eprintln!("Running {}/{n} to {end:?}", repetition + 1),
            _ => eprintln!("Running to {end:?}"),
        }
    }
    stop
}

pub(super) fn summary(
    result: &RunResult,
    events: u128,
    simulated_ns: u64,
    lowering_ns: u128,
    run_ns: u128,
    fingerprint: Fingerprint,
) {
    let s = result.summary;
    eprintln!(
        "Completed {events} events, {} pending",
        result.pending_events.len()
    );
    eprintln!(
        "  Sourced   {} packets, {} bytes",
        s.sourced_packets, s.sourced_bytes
    );
    eprintln!(
        "  Received  {} packets, {} bytes",
        s.received_packets, s.received_bytes
    );
    eprintln!(
        "  Dropped   {} packets, {} bytes",
        s.dropped_packets, s.dropped_bytes
    );
    eprintln!(
        "Lowering {:.3?}, run {:.3?} ({:.6} simulated s/wall s)",
        Duration::from_nanos(lowering_ns as u64),
        Duration::from_nanos(run_ns as u64),
        simulated_ns as f64 / run_ns.max(1) as f64
    );
    eprintln!(
        "Complete state {} bytes, FNV-1a 0x{:016x}",
        fingerprint.bytes, fingerprint.fnv1a64
    );
}
