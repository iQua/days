//! Human-readable diagnostics. Machine records always go to stdout.
use std::collections::BTreeSet;
use std::io::IsTerminal;
use std::time::{Duration, Instant};

use days_executor::Progress;
use indicatif::{ProgressBar, ProgressStyle};

use days_executor::{
    FlowGeneratorKind, RoceCongestionControl, RunResult, SimulationImage, TcpCongestionControl,
};

use super::{Cli, DEFAULT_METAL_ROUND_THREADS, Engine, effective_round_threads};

pub(super) fn describe(cli: &Cli, image: &SimulationImage, lookahead: Option<u64>) {
    // Switch state is per egress port. Count each physical switch once.
    let mut switches = BTreeSet::new();
    for state in &image.switch_states {
        switches.insert(state.physical_switch);
    }
    let mut transports = BTreeSet::new();
    for generator in image.host_states.iter().flat_map(|host| &host.generators) {
        transports.insert(match &generator.kind {
            // Compute timers and delay-only notifications have no packet route.
            FlowGeneratorKind::Constant(_)
                if image.flows[generator.flow.0 as usize].route.is_empty() =>
            {
                continue;
            }
            FlowGeneratorKind::Constant(_) => "PacketDistribution",
            FlowGeneratorKind::Tcp(_) if image.bbr_sender(generator.flow).is_some() => "TCP BBR",
            FlowGeneratorKind::Tcp(tcp) => match tcp.control {
                TcpCongestionControl::Reno(_) => "TCP Reno",
                TcpCongestionControl::Cubic(_) => "TCP CUBIC",
                TcpCongestionControl::Dctcp(..) => "DCTCP",
            },
            FlowGeneratorKind::Roce(qp) => match qp.congestion_control {
                RoceCongestionControl::Dcqcn => "RoCE with DCQCN",
                RoceCongestionControl::None => "RoCE",
                RoceCongestionControl::Nscc => "RoCE with NSCC",
            },
            FlowGeneratorKind::Swift(_) => "RoCE with Swift",
            FlowGeneratorKind::Falcon(_) => "RoCE with Falcon",
            FlowGeneratorKind::Hpcc(_) => "RoCE with HPCC",
        });
    }
    let transports = if transports.is_empty() {
        "no transports".to_owned()
    } else {
        transports.into_iter().collect::<Vec<_>>().join(", ")
    };
    eprintln!(
        "Compiled {} hosts, {} switches, {} directed links, {} flows ({transports})",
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
        Engine::Scalar => eprintln!("Serial · 1 thread"),
        Engine::Cpu => {} // Printed with the effective CPU configuration.
        Engine::Metal => eprintln!(
            "Metal · default device · 1 partition · {} threads per group",
            effective_round_threads(cli, DEFAULT_METAL_ROUND_THREADS)
        ),
        Engine::Cuda => eprintln!(
            "CUDA · device {} · {} · {} threads per block",
            cli.cuda_device_list(),
            match cli.cuda_devices().len() {
                1 => "1 partition".to_owned(),
                cards => format!("{cards} partitions"),
            },
            effective_round_threads(
                cli,
                days_executor::device_sizing::DEFAULT_CUDA_ROUND_THREADS_PER_BLOCK
            )
        ),
    }
}

pub(super) struct Running {
    stop_ns: u64,
    bar: Option<Bar>,
}

pub(super) fn running(cli: &Cli, image: &SimulationImage, repetition: usize) -> Running {
    let stop = cli.stop_ns(image);
    if !cli.quiet {
        let end = Duration::from_nanos(stop);
        match cli.repetitions {
            Some(n) if n > 1 => eprintln!("Running {}/{n} to {end:?}", repetition + 1),
            _ => eprintln!("Running to {end:?}"),
        }
    }
    Running {
        stop_ns: stop,
        bar: (!cli.quiet && std::io::stderr().is_terminal()).then(|| Bar::new(stop)),
    }
}

impl Running {
    pub fn sink(&mut self) -> Option<&mut dyn Progress> {
        self.bar.as_mut().map(|bar| bar as &mut dyn Progress)
    }

    pub fn finish(self, events: u128) -> u64 {
        if let Some(bar) = self.bar {
            bar.display
                .finish_with_message(bar.message(self.stop_ns, events));
            eprintln!();
        }
        self.stop_ns
    }
}

struct Bar {
    display: ProgressBar,
    last_draw: Instant,
}

impl Bar {
    fn new(stop_ns: u64) -> Self {
        let style =
            ProgressStyle::with_template("{wide_bar:.magenta/blue} {percent:>3}% {msg} ETA {eta}")
                .expect("valid progress template");
        let display = ProgressBar::new(stop_ns).with_style(style);
        display.set_message("sim 0ns  — s/s  — events/s");
        Self {
            display,
            last_draw: Instant::now(),
        }
    }

    fn message(&self, simulated_ns: u64, events: u128) -> String {
        let wall_s = self.display.elapsed().as_secs_f64().max(1e-9);
        let sim = Duration::from_nanos(simulated_ns);
        format!(
            "sim {sim:.3?}  {:.6} s/s  {:.0} events/s",
            sim.as_secs_f64() / wall_s,
            events as f64 / wall_s
        )
    }
}

impl Progress for Bar {
    fn ready(&self) -> bool {
        self.last_draw.elapsed() >= Duration::from_millis(150)
    }

    fn update(&mut self, simulated_ns: u64, events: u128) {
        // A device capacity retry starts a fresh attempt.
        if simulated_ns < self.display.position() {
            self.display.reset_eta();
        }
        // Set the position without drawing, then refresh both values together.
        self.display
            .clone()
            .with_position(simulated_ns)
            .set_message(self.message(simulated_ns, events));
        self.last_draw = Instant::now();
    }
}

pub(super) fn summary(
    result: &RunResult,
    events: u128,
    simulated_ns: u64,
    lowering_ns: u128,
    run_ns: u128,
    state: &[String],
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
        "Compiled in {:.3?}, ran in {:.3?} ({:.6} simulated s/wall s)",
        Duration::from_nanos(lowering_ns as u64),
        Duration::from_nanos(run_ns as u64),
        simulated_ns as f64 / run_ns.max(1) as f64
    );
    for line in state {
        eprintln!("{line}");
    }
}
