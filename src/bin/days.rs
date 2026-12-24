//! `days`: compile one scenario and run it on one engine.
//!
//! `--engine scalar` runs the global Scalar oracle, `--engine cpu` the round-structured CPU
//! executor (`--workers 1` is its serial path), and `--engine metal` / `--engine cuda` the device
//! executors. Every engine ends with a `record=days_result` line carrying the complete-state
//! fingerprint, so results from different engines compare directly: equal `result_bytes` and
//! `result_fnv1a64` mean byte-identical complete state.
//!
//! A device engine that this binary was not built for is an explicit error naming the missing
//! feature; the engine is never chosen automatically.

#[path = "days/observations.rs"]
mod observations;
#[path = "days/output.rs"]
mod output;
#[path = "days/ui.rs"]
mod ui;
use output::Output;
#[cfg(test)]
use output::fingerprint;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use clap::{Parser, ValueEnum};
use days::scenario::compile_config_with_source;
use days::topos::route::RouteWorkers;
#[cfg(any(
    test,
    all(feature = "metal", target_vendor = "apple"),
    feature = "cuda"
))]
use days_executor::CapacityRetryRecord;
use days_executor::{
    Backend, CpuConfig, CpuRunTotals, DeviceCapacityCaps, ObservationMode, RunResult,
    SimulationImage, StaticPartitionPolicy, ValidatedImage, cpu::run_cpu_with_progress,
    scalar::run_scalar_with_progress,
};

const FNV1A64_OFFSET_BASIS: u64 = 0xcbf29ce484222325;
const FNV1A64_PRIME: u64 = 0x0000_0100_0000_01b3;

/// Stock device capacity caps; `--channel-events-per-stream` overrides one lane.
const CAPACITY_CAPS: DeviceCapacityCaps = days::STOCK_CAPACITY_CAPS;

const DEFAULT_MAX_CAPACITY_RETRIES: usize = 16;
const DEFAULT_METAL_ROUND_THREADS: usize = 256;

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
enum Engine {
    Scalar,
    Cpu,
    Metal,
    Cuda,
}

#[derive(Clone, Copy, Debug, ValueEnum)]
enum Observe {
    Full,
}

/// How the result record identifies the complete state.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, ValueEnum)]
enum Digest {
    /// The byte count and FNV-1a hash of the state's text form, on one core.
    #[default]
    Text,
    /// One hash per host, switch, packet and event and a hash over them, on all cores.
    Parallel,
    Both,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, ValueEnum)]
enum StaticPartition {
    Modulo,
    RouteLoad,
}

#[derive(Debug, Parser)]
#[command(
    name = "days",
    about = "Compile one Days scenario and run it on one engine",
    long_about = None
)]
struct Cli {
    /// Scenario TOML.
    config: PathBuf,
    /// Engine to run: the Scalar oracle, the CPU executor, or a device executor.
    #[arg(long, value_enum)]
    engine: Engine,
    /// Suppress phases, progress and the human summary on stderr.
    #[arg(short, long)]
    quiet: bool,
    /// Save state.txt and summary.json. Complete states can be very large.
    #[arg(long, value_name = "DIR")]
    output: Option<PathBuf>,
    /// Export packet and transition CSVs to --output. Full retains every record in
    /// memory until the run ends. Use only for small and medium runs.
    #[arg(long, value_enum, requires = "output")]
    observe: Option<Observe>,
    /// Allow replacing results in a non-empty output directory.
    #[arg(long, requires = "output")]
    force: bool,
    /// Hash of the complete state to print: of its text form (slow for large networks), the
    /// parallel digest, or both. Compare runs that used the same one.
    #[arg(long, value_enum, default_value_t)]
    digest: Digest,
    /// Optional exclusive endpoint for a shorter partial run (every engine).
    #[arg(long)]
    exclusive_horizon_ns: Option<u64>,

    /// CPU: worker threads (N >= 1; `--workers 1` is the serial round path). Required.
    #[arg(long, help_heading = "CPU engine")]
    workers: Option<usize>,
    /// CPU: spin iterations before a worker parks.
    #[arg(long, help_heading = "CPU engine")]
    spin_before_park: Option<u32>,
    /// CPU: static partition policy.
    #[arg(long, value_enum, help_heading = "CPU engine")]
    static_partition: Option<StaticPartition>,
    /// CPU: number of repetitions, each printing one record pair.
    #[arg(long, help_heading = "CPU engine")]
    repetitions: Option<usize>,

    /// Device: capacity retry budget; zero selects strict single-shot execution. Default 16.
    #[arg(long, help_heading = "Metal and CUDA engines")]
    max_capacity_retries: Option<usize>,
    /// Device: plan the first attempt from a snapshot written by `--dump-capacity-warm-start` for
    /// the same fixture.
    ///
    /// This is a host sizing hint, not an image or kernel cache: device capacity is refuse-or-run
    /// and never semantics, so the complete-state fingerprint is identical with and without it.
    #[arg(long, help_heading = "Metal and CUDA engines")]
    capacity_warm_start: Option<PathBuf>,
    /// Device: write the capacity this run converged on, for a later `--capacity-warm-start`.
    #[arg(long, help_heading = "Metal and CUDA engines")]
    dump_capacity_warm_start: Option<PathBuf>,
    /// Device: override the plane-wide channel-stream starting cap.
    #[arg(long, help_heading = "Metal and CUDA engines")]
    channel_events_per_stream: Option<usize>,
    /// Device: override the round/exchange launch width. Default 256.
    #[arg(long, help_heading = "Metal and CUDA engines")]
    round_threads_per_block: Option<usize>,

    /// CUDA: device ordinal to run on. Default 0.
    #[arg(long, help_heading = "CUDA engine")]
    cuda_device: Option<usize>,
    /// CUDA: comma-separated device ordinals of one run, for example `0,1,2,3`. Several cards
    /// share the network by leaf switches; the result does not depend on their number.
    #[arg(
        long,
        value_delimiter = ',',
        value_name = "LIST",
        help_heading = "CUDA engine"
    )]
    cuda_devices: Option<Vec<usize>>,
    /// CUDA: print the memory plan of each card and the memory it has free, then stop. Exits 1
    /// if a plan does not fit.
    #[arg(long, help_heading = "CUDA engine")]
    plan_only: bool,

    /// Test hook: run this `days_round` build instead of the one the image selects. The plain
    /// build fails closed on an image with DCQCN or PFC state; the mechanisms build runs every
    /// image.
    #[cfg(any(feature = "metal-test-hooks", feature = "cuda-test-hooks"))]
    #[arg(long, value_enum, hide = true)]
    round_kernel: Option<RoundKernelArg>,
}

/// The `--round-kernel` test-hook values.
#[cfg(any(feature = "metal-test-hooks", feature = "cuda-test-hooks"))]
#[derive(Clone, Copy, Debug, Eq, PartialEq, clap::ValueEnum)]
enum RoundKernelArg {
    Plain,
    Mechanisms,
}

#[cfg(any(feature = "metal-test-hooks", feature = "cuda-test-hooks"))]
impl From<RoundKernelArg> for days_executor::RoundKernel {
    fn from(value: RoundKernelArg) -> Self {
        match value {
            RoundKernelArg::Plain => Self::Plain,
            RoundKernelArg::Mechanisms => Self::Mechanisms,
        }
    }
}

/// The `round_kernel` value of a `record=days_device` line.
#[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
fn round_kernel_name(round_kernel: days_executor::RoundKernel) -> &'static str {
    match round_kernel {
        days_executor::RoundKernel::Plain => "plain",
        days_executor::RoundKernel::Mechanisms => "mechanisms",
    }
}

impl Cli {
    fn observation_mode(&self) -> ObservationMode {
        match self.observe {
            None => ObservationMode::Summary,
            Some(Observe::Full) => ObservationMode::Full,
        }
    }

    fn stop_ns(&self, image: &SimulationImage) -> u64 {
        self.exclusive_horizon_ns
            .unwrap_or(u64::MAX)
            .min(image.stop_time_ns)
    }

    fn cpu_options(&self) -> [(&'static str, bool); 4] {
        [
            ("--workers", self.workers.is_some()),
            ("--spin-before-park", self.spin_before_park.is_some()),
            ("--static-partition", self.static_partition.is_some()),
            ("--repetitions", self.repetitions.is_some()),
        ]
    }

    fn device_options(&self) -> [(&'static str, bool); 5] {
        [
            (
                "--max-capacity-retries",
                self.max_capacity_retries.is_some(),
            ),
            ("--capacity-warm-start", self.capacity_warm_start.is_some()),
            (
                "--dump-capacity-warm-start",
                self.dump_capacity_warm_start.is_some(),
            ),
            (
                "--channel-events-per-stream",
                self.channel_events_per_stream.is_some(),
            ),
            (
                "--round-threads-per-block",
                self.round_threads_per_block.is_some(),
            ),
        ]
    }

    fn cuda_options(&self) -> [(&'static str, bool); 3] {
        [
            ("--cuda-device", self.cuda_device.is_some()),
            ("--cuda-devices", self.cuda_devices.is_some()),
            ("--plan-only", self.plan_only),
        ]
    }

    /// The CUDA devices of the run, in the order of its partitions.
    fn cuda_devices(&self) -> Vec<usize> {
        self.cuda_devices
            .clone()
            .unwrap_or_else(|| vec![self.cuda_device.unwrap_or(0)])
    }

    /// The device list as the protocol record prints it.
    fn cuda_device_list(&self) -> String {
        let devices = self.cuda_devices();
        let names: Vec<_> = devices.iter().map(usize::to_string).collect();
        names.join(",")
    }

    /// Refuses a wrong device list, and the options a run on several cards does not have.
    fn check_cuda_devices(&self) -> Result<(), String> {
        if self.cuda_device.is_some() && self.cuda_devices.is_some() {
            return Err("--cuda-devices and --cuda-device exclude each other".to_owned());
        }
        let devices = self.cuda_devices();
        if let Some(twice) =
            (1..devices.len()).find(|&index| devices[..index].contains(&devices[index]))
        {
            return Err(format!(
                "--cuda-devices names device {} twice",
                devices[twice]
            ));
        }
        if self.plan_only && self.output.is_some() {
            return Err("--plan-only writes no results: remove --output".to_owned());
        }
        if devices.len() > 1 {
            let one_card = [
                ("--capacity-warm-start", self.capacity_warm_start.is_some()),
                (
                    "--dump-capacity-warm-start",
                    self.dump_capacity_warm_start.is_some(),
                ),
                ("--observe", self.observe.is_some()),
                #[cfg(any(feature = "metal-test-hooks", feature = "cuda-test-hooks"))]
                ("--round-kernel", self.round_kernel.is_some()),
            ];
            if let Some((flag, _)) = one_card.iter().find(|(_, given)| *given) {
                return Err(format!("{flag} needs a run on one card"));
            }
        }
        Ok(())
    }

    /// Refuses options that do not apply to the selected engine, rather than ignoring them.
    fn check_options(&self) -> Result<(), String> {
        let refuse = |options: &[(&'static str, bool)], family: &str| match options
            .iter()
            .find(|(_, given)| *given)
        {
            Some((flag, _)) => Err(format!(
                "{flag} is a {family} option and does not apply to --engine {}",
                self.engine_name()
            )),
            None => Ok(()),
        };
        if self.digest == Digest::Parallel && self.output.is_some() {
            return Err(
                "--output saves the text form of the state: use --digest text or both".to_owned(),
            );
        }
        match self.engine {
            Engine::Scalar => {
                refuse(&self.cpu_options(), "CPU-engine")?;
                refuse(&self.device_options(), "device-engine")?;
                refuse(&self.cuda_options(), "CUDA-engine")
            }
            Engine::Cpu => {
                refuse(&self.device_options(), "device-engine")?;
                refuse(&self.cuda_options(), "CUDA-engine")?;
                match self.workers {
                    None => return Err("--engine cpu requires --workers N (N >= 1)".to_owned()),
                    Some(0) => return Err("--workers must be at least 1".to_owned()),
                    Some(_) => {}
                }
                match self.repetitions {
                    Some(0) => Err("--repetitions must be at least 1".to_owned()),
                    _ => Ok(()),
                }
            }
            Engine::Metal => {
                refuse(&self.cpu_options(), "CPU-engine")?;
                refuse(&self.cuda_options(), "CUDA-engine")
            }
            Engine::Cuda => {
                refuse(&self.cpu_options(), "CPU-engine")?;
                self.check_cuda_devices()
            }
        }
    }

    fn engine_name(&self) -> &'static str {
        match self.engine {
            Engine::Scalar => "scalar",
            Engine::Cpu => "cpu",
            Engine::Metal => "metal",
            Engine::Cuda => "cuda",
        }
    }

    fn cpu_config(&self) -> CpuConfig {
        let default = CpuConfig::default();
        CpuConfig {
            workers: self.workers.unwrap_or(default.workers),
            static_partition: match self.static_partition {
                None => default.static_partition,
                Some(StaticPartition::Modulo) => StaticPartitionPolicy::Modulo,
                Some(StaticPartition::RouteLoad) => StaticPartitionPolicy::RouteLoad,
            },
            spin_before_park: self.spin_before_park.unwrap_or(default.spin_before_park),
            ..default
        }
    }

    fn max_capacity_retries(&self) -> usize {
        self.max_capacity_retries
            .unwrap_or(DEFAULT_MAX_CAPACITY_RETRIES)
    }
}

fn effective_caps(cli: &Cli) -> DeviceCapacityCaps {
    let mut caps = CAPACITY_CAPS;
    if let Some(cap) = cli.channel_events_per_stream {
        caps.channel_events_per_stream = Some(cap);
    }
    caps
}

fn effective_round_threads(cli: &Cli, default: usize) -> usize {
    cli.round_threads_per_block.unwrap_or(default)
}

/// The `--capacity-warm-start` / `--dump-capacity-warm-start` snapshot file format.
///
/// The executor owns the semantics; this module owns exactly one canonical textual form for them,
/// so a snapshot round-trips and two runs of the same fixture write the same bytes.
#[cfg(any(
    test,
    all(feature = "metal", target_vendor = "apple"),
    feature = "cuda"
))]
mod warm_start {
    use days_executor::{CapacityWarmStart, DeviceCapacityFloors};

    /// The eleven plane-wide floor lanes, in the fixed order the format writes them.
    pub(super) const FLOOR_LANES: [&str; 11] = [
        "fallback_fel_events_per_lp",
        "queue_packets_per_lp",
        "channel_events_per_stream",
        "service_events_per_stream",
        "generator_events_per_stream",
        "remote_staging_events_per_lp",
        "outbox_events_total",
        "tcp_receiver_ranges_per_flow",
        "tcp_ledger_segments_per_flow",
        "observation_events",
        "worklist_entries_total",
    ];

    /// Format version.
    ///
    /// `v1` had no terminator, so a truncated snapshot parsed as a silently downgraded partial
    /// hint, and no capacity ceiling, so an in-format magnitude aborted the allocator inside the
    /// planner. Both are fixed by shape changes to the file, so the version is bumped rather than
    /// mutated in place: every `v1` snapshot on disk is refused by its header, which is the
    /// correct outcome for a file that cannot be validated.
    pub(super) const HEADER: &str = "days-capacity-warm-start v2";

    /// Terminator keyword: the number of association records the snapshot carries.
    ///
    /// The three association lists have no declared length, and the floor block is written first,
    /// so without this a snapshot truncated anywhere after the floors parses *successfully* as a
    /// partial hint — exactly the silent downgrade this format claims to refuse.
    const RECORD_COUNT: &str = "records";

    /// The largest capacity, in records, a snapshot file may name.
    ///
    /// A capacity is a record count that the planner multiplies by a record width — the narrowest
    /// is `TCP_RANGE_WORDS = 2` u64 words — and sums into one plan. At this ceiling a **single**
    /// entity already claims `2 * 8 * 2^32 = 68.7 GB`, more than any device in the fleet. No value
    /// at or above it can be a capacity any device attempt converged on, so a file naming one is
    /// corrupt and is refused **here**, before anything is allocated, instead of as an allocator
    /// abort inside the planner.
    ///
    /// This bounds the **file**, which is the untrusted surface this flag adds. A
    /// `CapacityWarmStart` constructed in process has exactly the standing `DeviceCapacityFloors`
    /// and the `max_*` overrides already have — its magnitudes are the caller's responsibility.
    const MAX_CAPACITY: u64 = 1 << 32;

    fn floor_values(floors: DeviceCapacityFloors) -> [usize; FLOOR_LANES.len()] {
        [
            floors.fallback_fel_events_per_lp,
            floors.queue_packets_per_lp,
            floors.channel_events_per_stream,
            floors.service_events_per_stream,
            floors.generator_events_per_stream,
            floors.remote_staging_events_per_lp,
            floors.outbox_events_total,
            floors.tcp_receiver_ranges_per_flow,
            floors.tcp_ledger_segments_per_flow,
            floors.observation_events,
            floors.worklist_entries_total,
        ]
    }

    fn floors_from(values: [usize; FLOOR_LANES.len()]) -> DeviceCapacityFloors {
        DeviceCapacityFloors {
            fallback_fel_events_per_lp: values[0],
            queue_packets_per_lp: values[1],
            channel_events_per_stream: values[2],
            service_events_per_stream: values[3],
            generator_events_per_stream: values[4],
            remote_staging_events_per_lp: values[5],
            outbox_events_total: values[6],
            tcp_receiver_ranges_per_flow: values[7],
            tcp_ledger_segments_per_flow: values[8],
            observation_events: values[9],
            worklist_entries_total: values[10],
        }
    }

    /// Renders a snapshot in the one canonical textual form.
    ///
    /// Every floor lane is written, in a fixed order, even at zero, so a snapshot's meaning does
    /// not depend on which lanes happen to be present. The three association lists arrive already
    /// sorted and deduplicated from the executor, so the same run always writes the same bytes.
    /// The trailing [`RECORD_COUNT`] line closes the file: without it truncation is undetectable.
    pub(super) fn encode(warm_start: &CapacityWarmStart) -> String {
        let mut text = String::from(HEADER);
        text.push('\n');
        for (lane, value) in FLOOR_LANES.iter().zip(floor_values(warm_start.floors)) {
            text.push_str(&format!("floor {lane} {value}\n"));
        }
        let mut records = 0_usize;
        for (key, list) in [
            ("channel", &warm_start.channel_events_by_stream),
            ("tcp-receiver", &warm_start.tcp_receiver_ranges_by_base),
            ("tcp-ledger", &warm_start.tcp_ledger_segments_by_flow),
        ] {
            for (entity, capacity) in list {
                text.push_str(&format!("{key} {entity} {capacity}\n"));
                records += 1;
            }
        }
        text.push_str(&format!("{RECORD_COUNT} {records}\n"));
        text
    }

    /// Parses the canonical form, strictly.
    ///
    /// A snapshot that cannot be read exactly is refused rather than silently downgraded to a
    /// partial hint, because a partial hint would quietly reintroduce the discarded attempts the
    /// flag exists to remove. Concretely: every floor lane must appear exactly once, the
    /// [`RECORD_COUNT`] terminator must be present and must match the association records actually
    /// read (which is what makes truncation detectable), and no capacity may exceed
    /// [`MAX_CAPACITY`] (which turns a corrupt magnitude into a typed refusal here instead of an
    /// allocator abort later, inside the planner).
    pub(super) fn decode(text: &str) -> Result<CapacityWarmStart, String> {
        let mut lines = text.lines().filter(|line| !line.trim().is_empty());
        match lines.next() {
            Some(header) if header.trim() == HEADER => {}
            other => return Err(format!("expected the header `{HEADER}`, found {other:?}")),
        }

        let mut floors = [0_usize; FLOOR_LANES.len()];
        let mut seen = [false; FLOOR_LANES.len()];
        let mut channel_events_by_stream = Vec::new();
        let mut tcp_receiver_ranges_by_base = Vec::new();
        let mut tcp_ledger_segments_by_flow = Vec::new();
        let mut declared_records = None;
        for line in lines {
            let fields = line.split_whitespace().collect::<Vec<_>>();
            if let [RECORD_COUNT, declared] = fields.as_slice() {
                let declared = declared
                    .parse::<usize>()
                    .map_err(|error| format!("`{line}` has an unreadable record count: {error}"))?;
                if declared_records.replace(declared).is_some() {
                    return Err(format!("`{line}` repeats the record count"));
                }
                continue;
            }
            let [key, entity, value] = fields.as_slice() else {
                return Err(format!(
                    "expected three whitespace-separated fields, got `{line}`"
                ));
            };
            let value = bounded_capacity(value, line)?;
            match *key {
                "floor" => {
                    let lane = FLOOR_LANES
                        .iter()
                        .position(|lane| lane == entity)
                        .ok_or_else(|| format!("`{line}` names an unknown floor lane"))?;
                    if std::mem::replace(&mut seen[lane], true) {
                        return Err(format!("`{line}` repeats a floor lane"));
                    }
                    floors[lane] = value;
                }
                "channel" | "tcp-receiver" | "tcp-ledger" => {
                    let entity = entity
                        .parse::<usize>()
                        .map_err(|error| format!("`{line}` has an unreadable entity: {error}"))?;
                    match *key {
                        "channel" => channel_events_by_stream.push((entity, value)),
                        "tcp-receiver" => tcp_receiver_ranges_by_base.push((entity, value)),
                        _ => tcp_ledger_segments_by_flow.push((entity, value)),
                    }
                }
                _ => return Err(format!("`{line}` names an unknown record kind")),
            }
        }
        if let Some(lane) = seen.iter().position(|seen| !seen) {
            return Err(format!("the floor lane `{}` is missing", FLOOR_LANES[lane]));
        }
        let records = channel_events_by_stream.len()
            + tcp_receiver_ranges_by_base.len()
            + tcp_ledger_segments_by_flow.len();
        match declared_records {
            None => {
                return Err(format!(
                    "the `{RECORD_COUNT}` terminator is missing; the snapshot is truncated or was \
                     not written by this tool"
                ));
            }
            Some(declared) if declared != records => {
                return Err(format!(
                    "the snapshot declares {declared} records but carries {records}; it is \
                     truncated or corrupt"
                ));
            }
            Some(_) => {}
        }

        Ok(CapacityWarmStart {
            floors: floors_from(floors),
            channel_events_by_stream,
            tcp_receiver_ranges_by_base,
            tcp_ledger_segments_by_flow,
        })
    }

    /// Reads one capacity and refuses it if no device in the fleet could hold it.
    fn bounded_capacity(value: &str, line: &str) -> Result<usize, String> {
        let value = value
            .parse::<u64>()
            .map_err(|error| format!("`{line}` has an unreadable capacity: {error}"))?;
        if value > MAX_CAPACITY {
            return Err(format!(
                "`{line}` names {value} records, above the {MAX_CAPACITY}-record ceiling: a single \
                 entity at that capacity claims more device memory than any machine in the fleet \
                 has, so the snapshot is corrupt"
            ));
        }
        usize::try_from(value)
            .map_err(|_| format!("`{line}` names a capacity that does not fit this target's usize"))
    }

    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    pub(super) fn load(path: &std::path::Path) -> Result<CapacityWarmStart, String> {
        let text = std::fs::read_to_string(path)
            .map_err(|error| format!("failed to read {}: {error}", path.display()))?;
        decode(&text).map_err(|error| format!("failed to parse {}: {error}", path.display()))
    }

    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    pub(super) fn dump(
        output: &mut super::Output,
        path: &std::path::Path,
        warm_start: &CapacityWarmStart,
    ) -> Result<(), String> {
        output.check_snapshot(path)?;
        std::fs::write(path, encode(warm_start))
            .map_err(|error| format!("failed to write {}: {error}", path.display()))?;
        output.record(format_args!(
            "record=days_capacity_warm_start path={} channels={} \
             tcp_receiver_classes={} tcp_ledger_flows={}",
            path.display(),
            warm_start.channel_events_by_stream.len(),
            warm_start.tcp_receiver_ranges_by_base.len(),
            warm_start.tcp_ledger_segments_by_flow.len(),
        ));
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Fingerprint {
    bytes: u64,
    fnv1a64: u64,
}

fn print_result(
    output: &mut Output,
    result: &RunResult,
    events: u128,
    simulated_ns: u64,
    lowering_ns: u128,
    run_ns: u128,
) -> Result<(), String> {
    let engine = output.cli.engine_name();
    let (mut hashes, mut state) = (Vec::new(), Vec::new());
    if output.cli.digest != Digest::Parallel {
        let text = output.fingerprint(result)?;
        hashes.push(format!(
            "result_bytes={} result_fnv1a64={:016x}",
            text.bytes, text.fnv1a64
        ));
        state.push(format!(
            "Complete state {} bytes, FNV-1a 0x{:016x}",
            text.bytes, text.fnv1a64
        ));
    }
    if output.cli.digest != Digest::Text {
        let threads = std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN);
        let started = Instant::now();
        let digest = days_executor::state_digest(result, threads);
        hashes.push(format!(
            "state_digest={digest:016x} digest_ns={}",
            started.elapsed().as_nanos()
        ));
        state.push(format!("Complete state digest 0x{digest:016x}"));
    }
    let hashes = hashes.join(" ");
    output.record(format_args!(
        "record=days_result engine={engine} lowering_ns={lowering_ns} \
         run_ns={run_ns} {hashes} pending_events={} \
         resident_packets={} sourced_packets={} departed_packets={} received_packets={} \
         dropped_packets={}",
        result.pending_events.len(),
        result.resident_packets.len(),
        result.summary.sourced_packets,
        result.summary.departed_packets,
        result.summary.received_packets,
        result.summary.dropped_packets,
    ));
    if !output.cli.quiet {
        ui::summary(result, events, simulated_ns, lowering_ns, run_ns, &state);
    }
    Ok(())
}

/// Exit status for an argument or availability error, the code clap uses for its own argument
/// errors. A failure while lowering or running exits 1.
const EXIT_ARGUMENT_ERROR: u8 = 2;

fn main() -> ExitCode {
    let cli = Cli::parse();
    // Refuse a wrong invocation, including an unbuilt device engine, before doing any work.
    if let Err(error) = cli.check_options().and_then(|()| engine_available(&cli)) {
        eprintln!("error: {error}");
        return ExitCode::from(EXIT_ARGUMENT_ERROR);
    }
    match run(&cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}

fn engine_available(cli: &Cli) -> Result<(), String> {
    match cli.engine {
        Engine::Metal => metal_available(),
        Engine::Cuda => cuda_available().and_then(|()| cuda_devices_exist(cli)),
        Engine::Scalar | Engine::Cpu => Ok(()),
    }
}

fn run(cli: &Cli) -> Result<(), String> {
    let mut output = Output::new(cli)?;
    if !cli.quiet {
        eprintln!("Reading {}", cli.config.display());
    }
    let lowering_started = Instant::now();
    // Both host engines use Scalar validation. For Metal and CUDA, lowering also
    // validates the image for the selected device so the executor can reuse it.
    let backend = match cli.engine {
        Engine::Metal => Backend::Metal,
        Engine::Cuda => Backend::Cuda,
        Engine::Scalar | Engine::Cpu => Backend::Scalar,
    };
    let (scenario, source) =
        compile_config_with_source(&cli.config, RouteWorkers::available(), backend)
            .map_err(|error| format!("failed to lower {}: {error}", cli.config.display()))?;
    let lowering_ns = lowering_started.elapsed().as_nanos();
    let sha256 = cli
        .output
        .as_ref()
        .map(|_| days::utils::sha256::sha256_hex(source.as_bytes()));
    drop(source);
    let (image, manifest) = (scenario.image, scenario.manifest);
    drop(scenario.nodes);
    let stop = cli.stop_ns(&image);
    let lookahead = if !cli.quiet || cli.engine == Engine::Scalar {
        image.channels.iter().map(|c| c.min_delay_ns).min()
    } else {
        None
    };
    if !cli.quiet {
        ui::describe(cli, &image, lookahead);
    }
    // Emit the workload manifest before the engine's run records.
    if let Some(manifest) = manifest {
        output.record(format_args!("{manifest}"));
    }
    match cli.engine {
        Engine::Scalar => run_scalar_engine(&mut output, cli, &image, lowering_ns, lookahead),
        Engine::Cpu => run_cpu_engine(&mut output, cli, &image, lowering_ns),
        Engine::Metal | Engine::Cuda => {
            output.record(format_args!("{}", protocol_record(cli)));
            match cli.engine {
                Engine::Metal => run_metal(&mut output, cli, image, lowering_ns),
                _ => run_cuda(&mut output, cli, image, lowering_ns),
            }
        }
    }?;
    output
        .finish(sha256, stop)
        .map_err(|e| format!("failed to save results: {e}"))?;
    if !cli.quiet {
        match &cli.output {
            Some(dir) => eprintln!(
                "Saved results in {} · https://days.sh/docs/reference/output-files",
                dir.display()
            ),
            None => eprintln!("add --output DIR to save the complete state and a summary"),
        }
    }
    Ok(())
}

fn run_scalar_engine(
    output: &mut Output,
    cli: &Cli,
    image: &SimulationImage,
    lowering_ns: u128,
    lookahead: Option<u64>,
) -> Result<(), String> {
    let mut running = ui::running(cli, image, 0);
    let timer = Instant::now();
    let (mut result, events) = run_scalar_with_progress(
        image,
        cli.exclusive_horizon_ns,
        cli.observation_mode(),
        running.sink(),
    )
    .map_err(|error| format!("scalar run failed: {error:?}"))?;
    let elapsed = timer.elapsed();
    let stop = running.finish(events);
    if cli.observe.is_some() {
        observations::host(output, image, &mut result)?;
    }

    let summary = result.summary;
    output.record(format_args!(
        "record=days_scalar config={} stop_time_ns={} next_pending_ns={:?} pending_events={} \
         certified_lookahead_ns={:?} events={} \
         sourced_packets={} sourced_bytes={} \
         received_packets={} received_bytes={} \
         dropped_packets={} dropped_bytes={} wall_ns={}",
        cli.config.display(),
        image.stop_time_ns,
        result.pending_events.first().map(|event| event.key.time_ns),
        result.pending_events.len(),
        lookahead,
        events,
        summary.sourced_packets,
        summary.sourced_bytes,
        summary.received_packets,
        summary.received_bytes,
        summary.dropped_packets,
        summary.dropped_bytes,
        elapsed.as_nanos(),
    ));
    print_result(
        output,
        &result,
        events,
        stop,
        lowering_ns,
        elapsed.as_nanos(),
    )
}

fn run_cpu_engine(
    output: &mut Output,
    cli: &Cli,
    image: &SimulationImage,
    lowering_ns: u128,
) -> Result<(), String> {
    let config = cli.cpu_config();
    let static_partition = match config.static_partition {
        StaticPartitionPolicy::Modulo => "modulo",
        StaticPartitionPolicy::RouteLoad => "route-load",
    };
    if !cli.quiet {
        let workers = config.workers;
        let unit = if workers == 1 { "worker" } else { "workers" };
        eprintln!("CPU · {workers} {unit} · static {static_partition} partition");
    }
    for repetition in 0..cli.repetitions.unwrap_or(1) {
        let mut running = ui::running(cli, image, repetition);
        let timer = Instant::now();
        let mut run = run_cpu_with_progress(
            image,
            cli.exclusive_horizon_ns,
            config,
            cli.observation_mode(),
            running.sink(),
        )
        .map_err(|error| format!("CPU run failed: {error:?}"))?;
        let wall_ns = timer.elapsed().as_nanos();
        let stop = running.finish(run.totals.events);
        if cli.observe.is_some() {
            observations::host(output, image, &mut run.result)?;
        }
        print_cpu_record(
            output,
            &cli.config,
            repetition,
            config.workers,
            static_partition,
            config.spin_before_park,
            wall_ns,
            &run.totals,
            run.result.summary,
        );
        print_result(
            output,
            &run.result,
            run.totals.events,
            stop,
            lowering_ns,
            wall_ns,
        )?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn print_cpu_record(
    output: &mut Output,
    path: &Path,
    repetition: usize,
    workers: usize,
    static_partition: &str,
    spin_before_park: u32,
    wall_ns: u128,
    totals: &CpuRunTotals,
    summary: days_executor::RunSummary,
) {
    let path = path.display();
    let round_count = totals.rounds;
    let total_events = totals.events;
    let total_active_lps = totals.active_lps;
    let total_horizon_advance = totals.horizon_advance_ns;
    let maximum_events = totals.max_events_per_round;
    let maximum_active_lps = totals.max_active_lps;
    let maximum_lp_events = totals.max_lp_events;
    let mean_efficiency = mean(totals.parallel_efficiency_sum, round_count);
    let minimum_efficiency = totals.min_parallel_efficiency.unwrap_or(1.0);
    let remote_events = totals.remote_events;
    let same_time_continuations = totals.same_time_continuations;
    let physical_lp_probes = totals.physical_lp_probes;
    let round_divisor = u128::from(round_count.max(1));
    let cpu_fields = if round_count == 0 {
        String::new()
    } else {
        let mean_lp_time_efficiency = mean(totals.lp_time_parallel_efficiency_sum, round_count);
        let mean_worker_efficiency = mean(totals.worker_parallel_efficiency_sum, round_count);
        let mean_worker_utilization = mean(totals.worker_utilization_sum, round_count);
        let owner_batches = totals.owner_batch_messages;
        let worker_wakes = totals.worker_wake_messages;
        let worker_completions = totals.worker_completion_messages;
        let owner_deliveries = totals.owner_delivery_messages;
        let owner_batches_merged = totals.owner_batches_merged;
        let early_owner_batches_merged = totals.early_owner_batches_merged;
        let owner_merge_ns = totals.owner_merge_ns;
        let early_owner_merge_ns = totals.early_owner_merge_ns;
        let pool_messages = totals.pool_messages;
        let worker_busy_ns = totals.worker_busy_ns;
        let worker_idle_ns = totals.worker_idle_ns;
        let timed_active_lps = totals.timed_active_lps;
        let timed_physical_lp_probes = totals.timed_physical_lp_probes;
        let timed_worker_busy_ns = totals.timed_worker_busy_ns;
        let lp_busy_ns = totals.lp_busy_ns;
        let worker_machinery_ns = timed_worker_busy_ns.saturating_sub(lp_busy_ns);
        let coordinator_partition_ns = totals.coordinator_partition_ns;
        let worker_wait_ns = totals.worker_wait_ns;
        let coordinator_exchange_ns = totals.coordinator_exchange_ns;
        let legacy_protocol_messages_estimate = 4_u128
            .saturating_mul(workers as u128)
            .saturating_mul(u128::from(round_count))
            .saturating_add(owner_batches);
        format!(
            " spin_before_park={spin_before_park} mean_lp_time_efficiency={mean_lp_time_efficiency:.6} \
             mean_worker_efficiency={mean_worker_efficiency:.6} \
             mean_worker_utilization={mean_worker_utilization:.6} \
             owner_batches={owner_batches} worker_wakes={worker_wakes} \
             worker_completions={worker_completions} \
             owner_deliveries={owner_deliveries} owner_batches_merged={owner_batches_merged} \
             early_owner_batches_merged={early_owner_batches_merged} \
             owner_merge_ns={owner_merge_ns} early_owner_merge_ns={early_owner_merge_ns} \
             legacy_protocol_messages_estimate={legacy_protocol_messages_estimate} \
             pool_messages_actual={pool_messages} \
             mean_pool_messages_per_round={:.3} \
             timed_rounds={} lp_busy_ns={lp_busy_ns} \
             worker_machinery_ns={worker_machinery_ns} \
             lp_busy_ns_per_timed_active_lp={:.3} \
             machinery_ns_per_timed_physical_probe={:.3} \
             wall_ns_per_physical_probe={:.3} \
             worker_busy_ns={worker_busy_ns} worker_idle_ns={worker_idle_ns} \
             coordinator_partition_ns={coordinator_partition_ns} \
             worker_wait_ns={worker_wait_ns} coordinator_exchange_ns={coordinator_exchange_ns} \
             mean_coordinator_partition_ns={:.3} mean_worker_wait_ns={:.3} \
             mean_coordinator_exchange_ns={:.3}",
            pool_messages as f64 / round_divisor as f64,
            totals.timed_rounds,
            lp_busy_ns as f64 / timed_active_lps.max(1) as f64,
            worker_machinery_ns as f64 / timed_physical_lp_probes.max(1) as f64,
            wall_ns as f64 / physical_lp_probes.max(1) as f64,
            coordinator_partition_ns as f64 / round_divisor as f64,
            worker_wait_ns as f64 / round_divisor as f64,
            coordinator_exchange_ns as f64 / round_divisor as f64,
        )
    };

    output.record(format_args!(
        "record=days_cpu config={path} repetition={repetition} mode=cpu workers={workers} \
         static_partition={static_partition} \
         rounds={round_count} events={total_events} \
         mean_events_per_round={:.3} max_events_per_round={maximum_events} \
         mean_active_lps={:.3} max_active_lps={maximum_active_lps} \
         max_lp_events={maximum_lp_events} \
         mean_horizon_advance_ns={:.3} mean_parallel_efficiency={mean_efficiency:.6} \
         min_parallel_efficiency={minimum_efficiency:.6} \
         remote_events={remote_events} same_time_continuations={same_time_continuations} \
         physical_lp_probes={physical_lp_probes} \
         {cpu_fields} \
         sourced_packets={} received_packets={} dropped_packets={} wall_ns={wall_ns}",
        total_events as f64 / round_divisor as f64,
        total_active_lps as f64 / round_divisor as f64,
        total_horizon_advance as f64 / round_divisor as f64,
        summary.sourced_packets,
        summary.received_packets,
        summary.dropped_packets,
    ));
}

/// The mean of `count` values whose round-ordered sum is `sum`; 1.0 for no values.
fn mean(sum: f64, count: u64) -> f64 {
    if count == 0 { 1.0 } else { sum / count as f64 }
}

/// The `record=days_protocol` line for a device engine. `cuda_device` names the CUDA ordinals
/// the run uses, and `none` on Metal.
fn protocol_record(cli: &Cli) -> String {
    let (cuda_device, default_threads) = match cli.engine {
        Engine::Cuda => (
            cli.cuda_device_list(),
            days_executor::device_sizing::DEFAULT_CUDA_ROUND_THREADS_PER_BLOCK,
        ),
        Engine::Scalar | Engine::Cpu | Engine::Metal => {
            ("none".to_owned(), DEFAULT_METAL_ROUND_THREADS)
        }
    };
    format!(
        "record=days_protocol fixture={} engine={} \
         exclusive_horizon_ns={:?} observation_mode={:?} capacity_caps={:?} \
         max_capacity_retries={} capacity_warm_start={} dump_capacity_warm_start={} \
         channel_events_per_stream_override={:?} round_threads_per_block={} cuda_device={cuda_device}",
        cli.config.display(),
        cli.engine_name(),
        cli.exclusive_horizon_ns,
        cli.observation_mode(),
        effective_caps(cli),
        cli.max_capacity_retries(),
        cli.capacity_warm_start
            .as_ref()
            .map_or_else(|| "none".to_owned(), |path| path.display().to_string()),
        cli.dump_capacity_warm_start
            .as_ref()
            .map_or_else(|| "none".to_owned(), |path| path.display().to_string()),
        cli.channel_events_per_stream,
        effective_round_threads(cli, default_threads),
    )
}

#[cfg(any(
    test,
    all(feature = "metal", target_vendor = "apple"),
    feature = "cuda"
))]
fn capacity_retry_counts<A>(trace: &[CapacityRetryRecord<A>]) -> (usize, usize) {
    let grown_stream_count = trace
        .iter()
        .filter_map(|record| record.stream)
        .collect::<std::collections::BTreeSet<_>>()
        .len();
    (trace.len(), grown_stream_count)
}

#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
fn channel_capacity_distribution(levels: &[days_executor::ChannelStreamCapacityLevel]) -> String {
    levels
        .iter()
        .map(|level| format!("{}:{}", level.capacity, level.stream_count))
        .collect::<Vec<_>>()
        .join(",")
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
fn metal_available() -> Result<(), String> {
    Ok(())
}

#[cfg(not(all(feature = "metal", target_vendor = "apple")))]
fn metal_available() -> Result<(), String> {
    Err(
        "--engine metal requires a build with `--features metal` on an Apple target; this binary \
         was built without it"
            .to_owned(),
    )
}

#[cfg(feature = "cuda")]
fn cuda_available() -> Result<(), String> {
    Ok(())
}

/// Checks a `--cuda-devices` list before the scenario is compiled. `--cuda-device` keeps its own
/// error from the device's context.
#[cfg(feature = "cuda")]
fn cuda_devices_exist(cli: &Cli) -> Result<(), String> {
    let Some(devices) = &cli.cuda_devices else {
        return Ok(());
    };
    let count = days_executor::cuda_device_count().map_err(|error| error.to_string())?;
    match devices.iter().find(|&&device| device >= count) {
        Some(device) => Err(format!(
            "--cuda-devices names device {device}, but the driver reports {count} devices \
             (numbered from 0)"
        )),
        None => Ok(()),
    }
}

#[cfg(not(feature = "cuda"))]
fn cuda_devices_exist(_cli: &Cli) -> Result<(), String> {
    Ok(())
}

#[cfg(not(feature = "cuda"))]
fn cuda_available() -> Result<(), String> {
    Err(
        "--engine cuda requires a build with `--features cuda`; this binary was built without it"
            .to_owned(),
    )
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
fn run_metal(
    output: &mut Output,
    cli: &Cli,
    image: ValidatedImage,
    lowering_ns: u128,
) -> Result<(), String> {
    use days_executor::{MetalConfig, MetalExecutor};

    let executor = MetalExecutor::for_image(&image)
        .map_err(|error| format!("Metal executor failed: {error:?}"))?;
    let warm_start = cli
        .capacity_warm_start
        .as_deref()
        .map(warm_start::load)
        .transpose()?;
    let mut config = MetalConfig {
        capacity_caps: effective_caps(cli),
        max_capacity_retries: cli.max_capacity_retries(),
        ..MetalConfig::default()
    };
    config.round_threads_per_threadgroup =
        effective_round_threads(cli, config.round_threads_per_threadgroup);
    #[cfg(feature = "metal-test-hooks")]
    {
        config.round_kernel_override = cli.round_kernel.map(Into::into);
    }
    // Device execution consumes the image. Full export needs only its routing tables.
    let routes = cli.observe.map(|_| {
        let spray = image.spray.clone().map(|spray| (image.seed, spray));
        (image.flows.clone(), image.links.clone(), spray)
    });
    let mut running = ui::running(cli, &image, 0);
    let started = Instant::now();
    let run = executor
        .run_with_progress(
            image,
            cli.exclusive_horizon_ns,
            config,
            cli.observation_mode(),
            &warm_start.unwrap_or_default(),
            running.sink(),
        )
        .map_err(|error| format!("Metal run failed: {error:?}"))?;
    let run_ns = started.elapsed().as_nanos();
    let stop = running.finish(u128::from(run.transitions));
    if let Some((flows, links, spray)) = routes {
        let spray = spray.as_ref().map(|(seed, spray)| (*seed, &**spray));
        observations::packets(output, &flows, &links, spray, &run.result)?;
    }
    if let Some(path) = cli.dump_capacity_warm_start.as_deref() {
        warm_start::dump(output, path, &run.capacity_warm_start)?;
    }
    let (retry_count, grown_stream_count) = capacity_retry_counts(&run.capacity_retry_trace);
    let channel_capacity_distribution =
        channel_capacity_distribution(&run.channel_stream_capacity_distribution);
    output.record(format_args!(
        "record=days_device engine=metal wall_ns={} device_ns={} rounds={} \
         transitions={} continuation_relaunches={} retry_count={retry_count} \
         grown_stream_count={grown_stream_count} \
         channel_capacity_distribution={channel_capacity_distribution} retry_trace={:?} \
         same_time_continuations={} round_kernel={}",
        run.wall_ns,
        run.device_ns,
        run.rounds,
        run.transitions,
        run.continuation_relaunches,
        run.capacity_retry_trace,
        run.same_time_continuations,
        round_kernel_name(run.round_kernel),
    ));
    print_result(
        output,
        &run.result,
        u128::from(run.transitions),
        stop,
        lowering_ns,
        run_ns,
    )
}

#[cfg(not(all(feature = "metal", target_vendor = "apple")))]
fn run_metal(
    _output: &mut Output,
    _cli: &Cli,
    _image: ValidatedImage,
    _lowering_ns: u128,
) -> Result<(), String> {
    metal_available()
}

#[cfg(feature = "cuda")]
fn run_cuda(
    output: &mut Output,
    cli: &Cli,
    image: ValidatedImage,
    lowering_ns: u128,
) -> Result<(), String> {
    use days_executor::{CudaConfig, CudaExecutor};

    let devices = cli.cuda_devices();
    if cli.plan_only || devices.len() > 1 {
        return run_cuda_cards(output, cli, image, lowering_ns, &devices);
    }
    let executor = CudaExecutor::on_device(devices[0])
        .map_err(|error| format!("CUDA executor failed: {error:?}"))?;
    let warm_start = cli
        .capacity_warm_start
        .as_deref()
        .map(warm_start::load)
        .transpose()?;
    let mut config = CudaConfig {
        device_index: devices[0],
        capacity_caps: effective_caps(cli),
        max_capacity_retries: cli.max_capacity_retries(),
        ..CudaConfig::default()
    };
    config.round_threads_per_block = effective_round_threads(cli, config.round_threads_per_block);
    #[cfg(feature = "cuda-test-hooks")]
    {
        config.round_kernel_override = cli.round_kernel.map(Into::into);
    }
    // Device execution consumes the image. Full export needs only its routing tables.
    let routes = cli.observe.map(|_| {
        let spray = image.spray.clone().map(|spray| (image.seed, spray));
        (image.flows.clone(), image.links.clone(), spray)
    });
    let mut running = ui::running(cli, &image, 0);
    let started = Instant::now();
    let run = executor
        .run_with_progress(
            image,
            cli.exclusive_horizon_ns,
            config,
            cli.observation_mode(),
            &warm_start.unwrap_or_default(),
            running.sink(),
        )
        .map_err(|error| format!("CUDA run failed: {error:?}"))?;
    let run_ns = started.elapsed().as_nanos();
    let stop = running.finish(u128::from(run.transitions));
    if let Some((flows, links, spray)) = routes {
        let spray = spray.as_ref().map(|(seed, spray)| (*seed, &**spray));
        observations::packets(output, &flows, &links, spray, &run.result)?;
    }
    if let Some(path) = cli.dump_capacity_warm_start.as_deref() {
        warm_start::dump(output, path, &run.capacity_warm_start)?;
    }
    let (retry_count, grown_stream_count) = capacity_retry_counts(&run.capacity_retry_trace);
    let channel_capacity_distribution =
        channel_capacity_distribution(&run.channel_stream_capacity_distribution);
    output.record(format_args!(
        "record=days_device engine=cuda wall_ns={} device_ns={} rounds={} \
         transitions={} continuation_relaunches={} retry_count={retry_count} \
         grown_stream_count={grown_stream_count} \
         channel_capacity_distribution={channel_capacity_distribution} retry_trace={:?} \
         same_time_continuations={} round_kernel={}",
        run.wall_ns,
        run.device_ns,
        run.rounds,
        run.transitions,
        run.continuation_relaunches,
        run.capacity_retry_trace,
        run.same_time_continuations,
        round_kernel_name(run.round_kernel),
    ));
    print_result(
        output,
        &run.result,
        u128::from(run.transitions),
        stop,
        lowering_ns,
        run_ns,
    )
}

/// `--plan-only`, and a run whose network several cards share by leaf switches: partition `i`
/// runs on `devices[i]`.
#[cfg(feature = "cuda")]
fn run_cuda_cards(
    output: &mut Output,
    cli: &Cli,
    image: ValidatedImage,
    lowering_ns: u128,
    devices: &[usize],
) -> Result<(), String> {
    use days_executor::CudaConfig;
    use days_executor::partition::{
        PartitionError, PartitionKind, PartitionMap, PartitionPolicy, PartitionedConfig,
        run_partitioned,
    };

    let cards = devices.len();
    let mut config = CudaConfig {
        capacity_caps: effective_caps(cli),
        max_capacity_retries: cli.max_capacity_retries(),
        ..CudaConfig::default()
    };
    config.round_threads_per_block = effective_round_threads(cli, config.round_threads_per_block);
    let policy = PartitionPolicy::RailAligned;
    if cli.plan_only {
        let map = PartitionMap::compute(&image, cards, policy, None)
            .map_err(|error| format!("cannot divide the network: {error}"))?;
        let plans = days_executor::cuda_device_plans(
            &image,
            cli.exclusive_horizon_ns,
            config,
            cli.observation_mode(),
            &map,
            devices,
        )
        .map_err(|error| format!("planning failed: {error}"))?;
        for plan in &plans {
            output.record(format_args!(
                "record=days_plan device={} lps={} planned_bytes={} free_bytes={} fits={}",
                plan.device,
                plan.lps,
                plan.planned_bytes,
                plan.available_bytes,
                plan.fits()
            ));
        }
        return match plans.iter().find(|plan| !plan.fits()) {
            None => Ok(()),
            Some(plan) => Err(PartitionError::DeviceMemory {
                device: plan.device,
                planned_bytes: plan.planned_bytes,
                limit_bytes: plan.available_bytes,
                restarts: Vec::new(),
            }
            .to_string()),
        };
    }
    let config = PartitionedConfig {
        kinds: devices
            .iter()
            .map(|&device_index| PartitionKind::Cuda {
                config: CudaConfig {
                    device_index,
                    ..config
                },
            })
            .collect(),
        policy,
        hint: None,
        round_records: false,
        timing: true,
        cross_channel_capacity: None,
    };
    // The partitioned runner reports no progress, so the bar would stand still.
    let stop = cli.stop_ns(&image);
    if !cli.quiet {
        eprintln!("Running to {:?}", std::time::Duration::from_nanos(stop));
    }
    let started = Instant::now();
    let run = run_partitioned(
        &image,
        cli.exclusive_horizon_ns,
        &config,
        cli.observation_mode(),
    )
    .map_err(|error| format!("CUDA run failed: {error}"))?;
    let run_ns = started.elapsed().as_nanos();
    let totals = &run.totals;
    for (partition, device) in devices.iter().enumerate() {
        let clock = totals.partition_clocks[partition];
        let memory = totals.partition_memory[partition];
        output.record(format_args!(
            "record=days_card device={device} lps={} planned_bytes={} device_ns={} loop_ns={} \
             wait_ns={} copy_ns={} exchange_ns={} \
             heap_peak={}/{} channel_peak={}/{} channel_peaks={}",
            run.map.owned_count(partition),
            memory.planned_bytes,
            clock.graph_device_ns.unwrap_or(0),
            clock.loop_wall_ns,
            clock.exchange_wait_ns,
            clock.frame_copy_ns.unwrap_or(0),
            clock.exchange_host_ns,
            memory.heap_peak,
            memory.heap_capacity,
            memory.channel_peak,
            memory.channel_capacity,
            days_executor::partition::CHANNEL_KINDS
                .iter()
                .zip(memory.channel_peaks)
                .map(|(kind, peak)| format!("{kind}:{peak}"))
                .collect::<Vec<_>>()
                .join(","),
        ));
    }
    output.record(format_args!(
        "record=days_cards engine=cuda cards={cards} wall_ns={run_ns} rounds={} transitions={} \
         cross_records={} continuation_relaunches={} retry_count={} retry_trace={:?}",
        totals.rounds,
        totals.events,
        totals.cross_records,
        totals.relaunches,
        totals.capacity_restarts,
        run.device_retry_trace,
    ));
    let events = totals.events;
    let result = run
        .result
        .into_run_result(&image)
        .map_err(|error| format!("cannot join the results of the cards: {error}"))?;
    drop(image);
    print_result(output, &result, events, stop, lowering_ns, run_ns)
}

#[cfg(not(feature = "cuda"))]
fn run_cuda(
    _output: &mut Output,
    _cli: &Cli,
    _image: ValidatedImage,
    _lowering_ns: u128,
) -> Result<(), String> {
    cuda_available()
}

#[cfg(test)]
mod tests {
    use clap::Parser;
    use days_executor::scalar::run_scalar_with_event_count;
    use days_executor::{
        CapacityRetryRecord, CapacityWarmStart, DeviceCapacityFloors, StaticPartitionPolicy,
    };

    use super::{
        CAPACITY_CAPS, Cli, capacity_retry_counts, effective_caps, effective_round_threads,
        fingerprint, protocol_record, warm_start,
    };

    fn parse(arguments: &[&str]) -> Cli {
        let mut argv = vec!["days", "fixture.toml"];
        argv.extend_from_slice(arguments);
        Cli::try_parse_from(argv).expect("the CLI must parse")
    }

    fn retry_record(retry: usize, stream: Option<usize>) -> CapacityRetryRecord<&'static str> {
        CapacityRetryRecord {
            retry,
            arena: "test",
            node: None,
            flow: None,
            stream,
            capacity: 1,
            demand: 2,
            grown_capacity: 4,
        }
    }

    #[test]
    fn scalar_dispatch_count_respects_the_exclusive_cut() {
        let image = days::scenario::compile_config("configs/leanguard/tcp_reno.toml").unwrap();
        let (untouched, count) = run_scalar_with_event_count(&image, Some(0)).unwrap();
        assert_eq!(count, 0);
        assert_eq!(untouched.pending_events, image.initial_events);
        for end in [Some(1), Some(100_000), None] {
            let (result, count) = run_scalar_with_event_count(&image, end).unwrap();
            let rounds = days_executor::run_scalar_rounds(&image, end).unwrap();
            assert_eq!(result, rounds.result);
            assert_eq!(
                count,
                rounds
                    .rounds
                    .iter()
                    .map(|r| u128::from(r.events_processed))
                    .sum::<u128>()
            );
        }
    }

    #[test]
    fn streaming_fingerprint_is_deterministic() {
        let value = vec![1_u64, 2, 3];
        // Independent FNV-1a64 over `format!("{value:#?}")` ("[\n    1,\n    2,\n    3,\n]", 24 B).
        assert_eq!(
            fingerprint(&value),
            super::Fingerprint {
                bytes: 24,
                fnv1a64: 0x11d1_ee2a_8792_4525,
            }
        );
        assert_eq!(fingerprint(&value), fingerprint(&value));
        assert_ne!(fingerprint(&value), fingerprint(&vec![3_u64, 2, 1]));
    }

    #[test]
    fn the_parallel_digest_is_an_option_and_saves_no_text() {
        assert_eq!(parse(&["--engine", "scalar"]).digest, super::Digest::Text);
        let parallel = ["--engine", "scalar", "--digest", "parallel"];
        assert_eq!(parse(&parallel).check_options(), Ok(()));
        let mut saving = parallel.to_vec();
        saving.extend(["--output", "o"]);
        assert_eq!(
            parse(&saving).check_options().unwrap_err(),
            "--output saves the text form of the state: use --digest text or both"
        );
        saving[3] = "both";
        assert_eq!(parse(&saving).check_options(), Ok(()));
    }

    #[test]
    fn measurement_overrides_are_exact() {
        for engine in ["metal", "cuda"] {
            let default = parse(&["--engine", engine]);
            assert_eq!(effective_caps(&default), CAPACITY_CAPS);
            assert_eq!(effective_round_threads(&default, 256), 256);
            assert_eq!(default.max_capacity_retries(), 16);
            assert_eq!(default.check_options(), Ok(()));

            let overridden = parse(&[
                "--engine",
                engine,
                "--channel-events-per-stream",
                "256",
                "--round-threads-per-block",
                "64",
                "--max-capacity-retries",
                "0",
            ]);
            let mut expected_caps = CAPACITY_CAPS;
            expected_caps.channel_events_per_stream = Some(256);
            assert_eq!(effective_caps(&overridden), expected_caps);
            assert_eq!(effective_round_threads(&overridden, 256), 64);
            assert_eq!(overridden.max_capacity_retries(), 0);
            assert_eq!(overridden.check_options(), Ok(()));
        }
    }

    #[test]
    fn cpu_options_map_onto_the_cpu_configuration() {
        let stock = parse(&["--engine", "cpu", "--workers", "3"]);
        assert_eq!(stock.check_options(), Ok(()));
        let config = stock.cpu_config();
        assert_eq!(config.workers, 3);
        assert_eq!(config.static_partition, StaticPartitionPolicy::RouteLoad);
        assert_eq!(config.spin_before_park, 4_096);

        let tuned = parse(&[
            "--engine",
            "cpu",
            "--workers",
            "4",
            "--spin-before-park",
            "0",
            "--static-partition",
            "modulo",
            "--repetitions",
            "3",
        ]);
        assert_eq!(tuned.check_options(), Ok(()));
        let config = tuned.cpu_config();
        assert_eq!(config.spin_before_park, 0);
        assert_eq!(config.static_partition, StaticPartitionPolicy::Modulo);
        assert_eq!(tuned.repetitions, Some(3));
    }

    #[test]
    fn the_cpu_engine_requires_at_least_one_worker() {
        assert!(
            parse(&["--engine", "cpu", "--workers", "1", "--repetitions", "0"])
                .check_options()
                .is_err(),
            "zero repetitions would run nothing and exit successfully"
        );
        assert!(parse(&["--engine", "cpu"]).check_options().is_err());
        assert!(
            parse(&["--engine", "cpu", "--workers", "0"])
                .check_options()
                .is_err()
        );
    }

    /// An option that does not apply to the selected engine is refused, never silently ignored.
    #[test]
    fn inapplicable_options_are_refused() {
        let error = parse(&["--engine", "scalar", "--workers", "2"])
            .check_options()
            .unwrap_err();
        assert!(error.contains("--workers"), "{error}");
        assert!(
            parse(&["--engine", "scalar", "--round-threads-per-block", "64"])
                .check_options()
                .is_err()
        );
        assert!(
            parse(&[
                "--engine",
                "cpu",
                "--workers",
                "2",
                "--max-capacity-retries",
                "0"
            ])
            .check_options()
            .is_err()
        );
        assert!(
            parse(&["--engine", "metal", "--repetitions", "2"])
                .check_options()
                .is_err()
        );
        assert!(
            parse(&["--engine", "cuda", "--workers", "2"])
                .check_options()
                .is_err()
        );
        assert_eq!(
            parse(&["--engine", "scalar", "--exclusive-horizon-ns", "5"]).check_options(),
            Ok(())
        );
        assert!(Cli::try_parse_from(["days", "f.toml", "--engine", "device"]).is_err());
        assert!(Cli::try_parse_from(["days", "f.toml"]).is_err());
    }

    /// `--cuda-device` selects a CUDA device, defaults to 0, and is refused for every other
    /// engine; the protocol record names it on both device engines (`none` on Metal).
    /// `--cuda-devices` takes distinct ordinals, on CUDA only, and refuses what a run on several
    /// cards does not have.
    #[test]
    fn the_cuda_devices_option_refuses_wrong_lists() {
        for list in ["", ",", "0,", "0,x", "-1,2", "0;1"] {
            let argv = ["days", "f.toml", "--engine", "cuda", "--cuda-devices", list];
            assert!(Cli::try_parse_from(argv).is_err(), "{list:?}");
        }
        let refused = |arguments: &[&str]| {
            let mut argv = vec!["--engine", "cuda"];
            argv.extend_from_slice(arguments);
            parse(&argv).check_options().unwrap_err()
        };
        assert_eq!(
            refused(&["--cuda-devices", "0,1,0"]),
            "--cuda-devices names device 0 twice"
        );
        assert_eq!(
            refused(&["--plan-only", "--output", "o"]),
            "--plan-only writes no results: remove --output"
        );
        assert_eq!(
            refused(&["--cuda-devices", "0,1", "--cuda-device", "0"]),
            "--cuda-devices and --cuda-device exclude each other"
        );
        for option in [
            &["--capacity-warm-start", "w"][..],
            &["--dump-capacity-warm-start", "w"],
            &["--observe", "full", "--output", "o"],
        ] {
            let mut arguments = vec!["--cuda-devices", "0,1"];
            arguments.extend_from_slice(option);
            assert_eq!(
                refused(&arguments),
                format!("{} needs a run on one card", option[0])
            );
        }
        for engine in ["scalar", "metal"] {
            for option in [&["--cuda-devices", "0,1"][..], &["--plan-only"]] {
                let mut argv = vec!["--engine", engine];
                argv.extend_from_slice(option);
                assert_eq!(
                    parse(&argv).check_options().unwrap_err(),
                    format!(
                        "{} is a CUDA-engine option and does not apply to --engine {engine}",
                        option[0]
                    )
                );
            }
        }
        let several = parse(&["--engine", "cuda", "--cuda-devices", "2,0,1"]);
        assert_eq!(several.check_options(), Ok(()));
        assert_eq!(several.cuda_devices(), [2, 0, 1]);
        assert!(protocol_record(&several).ends_with(" cuda_device=2,0,1"));
        // A list of one card is that card.
        let one = parse(&["--engine", "cuda", "--cuda-devices", "2"]);
        assert_eq!(one.cuda_devices(), [2]);
        assert_eq!(
            protocol_record(&one),
            protocol_record(&parse(&["--engine", "cuda", "--cuda-device", "2"]))
        );
    }

    #[test]
    fn the_cuda_device_option_is_cuda_only_and_is_printed_in_the_protocol_record() {
        let default = parse(&["--engine", "cuda"]);
        assert_eq!(default.check_options(), Ok(()));
        assert_eq!(default.cuda_devices(), [0]);
        assert!(
            protocol_record(&default).ends_with(" round_threads_per_block=64 cuda_device=0"),
            "{}",
            protocol_record(&default)
        );

        let second = parse(&["--engine", "cuda", "--cuda-device", "2"]);
        assert_eq!(second.check_options(), Ok(()));
        assert_eq!(second.cuda_devices(), [2]);
        assert!(protocol_record(&second).ends_with(" cuda_device=2"));

        let metal = parse(&["--engine", "metal"]);
        assert!(protocol_record(&metal).ends_with(" round_threads_per_block=256 cuda_device=none"));

        for engine in ["scalar", "metal"] {
            let error = parse(&["--engine", engine, "--cuda-device", "1"])
                .check_options()
                .unwrap_err();
            assert_eq!(
                error,
                format!(
                    "--cuda-device is a CUDA-engine option and does not apply to --engine {engine}"
                )
            );
        }
        let error = parse(&["--engine", "cpu", "--workers", "1", "--cuda-device", "0"])
            .check_options()
            .unwrap_err();
        assert!(
            error.starts_with("--cuda-device is a CUDA-engine option"),
            "{error}"
        );
    }

    /// Without the feature, the device engine is an explicit error that names the feature.
    #[test]
    fn an_unbuilt_device_engine_names_its_missing_feature() {
        #[cfg(not(all(feature = "metal", target_vendor = "apple")))]
        {
            let error = super::metal_available().unwrap_err();
            assert!(error.contains("--features metal"), "{error}");
        }
        #[cfg(not(feature = "cuda"))]
        {
            let error = super::cuda_available().unwrap_err();
            assert!(error.contains("--features cuda"), "{error}");
        }
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        assert_eq!(super::metal_available(), Ok(()));
        #[cfg(feature = "cuda")]
        assert_eq!(super::cuda_available(), Ok(()));
    }

    fn sample_warm_start() -> CapacityWarmStart {
        CapacityWarmStart {
            floors: DeviceCapacityFloors {
                queue_packets_per_lp: 2_048,
                worklist_entries_total: 90_001,
                ..DeviceCapacityFloors::default()
            },
            channel_events_by_stream: vec![(3, 512), (11, 4_096)],
            tcp_receiver_ranges_by_base: vec![(64, 129)],
            tcp_ledger_segments_by_flow: vec![(0, 24), (1, 88_472), (262_143, 4_168)],
        }
    }

    #[test]
    fn the_capacity_warm_start_snapshot_round_trips_through_its_text_form() {
        let warm_start = sample_warm_start();
        let text = warm_start::encode(&warm_start);
        assert_eq!(
            warm_start::decode(&text).expect("the canonical form must parse"),
            warm_start
        );
        // One canonical form: the same snapshot always renders the same bytes.
        assert_eq!(warm_start::encode(&warm_start), text);
        assert!(text.starts_with("days-capacity-warm-start v2\n"));
        assert_eq!(
            text.lines()
                .filter(|line| line.starts_with("floor "))
                .count(),
            warm_start::FLOOR_LANES.len(),
            "every floor lane is written even at zero, so a snapshot's meaning never depends on \
             which lanes happen to be present"
        );

        let empty = CapacityWarmStart::default();
        assert_eq!(
            warm_start::decode(&warm_start::encode(&empty)).expect("an empty snapshot must parse"),
            empty
        );
    }

    /// A snapshot that cannot be read exactly is refused, never silently downgraded: a partial
    /// hint would quietly reintroduce the discarded attempts the flag exists to remove.
    #[test]
    fn a_malformed_capacity_warm_start_is_refused_rather_than_downgraded() {
        let text = warm_start::encode(&sample_warm_start());
        assert!(warm_start::decode("").is_err());
        // A `v1` snapshot — the shape written before the terminator and the ceiling existed —
        // is refused by its header rather than read as if it had been validated.
        assert!(warm_start::decode("days-capacity-warm-start v1").is_err());
        assert!(warm_start::decode("days-capacity-warm-start v3").is_err());
        assert!(
            warm_start::decode(&text.replace("floor queue_packets_per_lp 2048\n", "")).is_err()
        );
        assert!(
            warm_start::decode(&text.replace("queue_packets_per_lp", "queue_packets")).is_err()
        );
        assert!(warm_start::decode(&format!("{text}channel 4\n")).is_err());
        assert!(warm_start::decode(&format!("{text}channel 4 nine\n")).is_err());
        assert!(warm_start::decode(&format!("{text}sockets 4 9\n")).is_err());
        assert!(
            warm_start::decode(&format!("{text}floor queue_packets_per_lp 5\n")).is_err(),
            "a repeated floor lane is ambiguous and must be refused, not last-write-wins"
        );
        // A two-field line whose keyword is not the terminator is not a record count.
        assert!(warm_start::decode(&format!("{text}sockets 9\n")).is_err());
        assert!(warm_start::decode(&format!("{text}records 3\n")).is_err());
    }

    /// Truncation, which the format could not detect until it grew a terminator.
    ///
    /// The three association lists have no declared length and the floor block is written first,
    /// so a snapshot cut anywhere after the floors used to parse **successfully** as a partial
    /// hint — exactly the silent downgrade the format claims to refuse.
    #[test]
    fn a_truncated_capacity_warm_start_is_refused_rather_than_read_as_a_partial_hint() {
        let text = warm_start::encode(&sample_warm_start());
        let lines = text.lines().collect::<Vec<_>>();
        for cut in 1..lines.len() {
            let truncated = format!("{}\n", lines[..cut].join("\n"));
            assert!(
                warm_start::decode(&truncated).is_err(),
                "a snapshot cut to {cut} of {} lines must be refused, not read as a partial hint",
                lines.len()
            );
        }
        assert!(warm_start::decode(&text).is_ok());
        // A terminator that disagrees with the body is corruption, not truncation, and is refused
        // by the same check.
        assert!(warm_start::decode(&text.replace("records 6", "records 7")).is_err());
    }

    /// A capacity no device in the fleet could hold is refused BEFORE anything is allocated.
    #[test]
    fn a_capacity_beyond_the_fleet_ceiling_is_refused_before_anything_is_allocated() {
        let text = warm_start::encode(&sample_warm_start());
        assert!(
            warm_start::decode(&text.replace("tcp-ledger 0 24", "tcp-ledger 0 9999999999999"))
                .is_err()
        );
        assert!(
            warm_start::decode(&text.replace(
                "floor worklist_entries_total 90001",
                "floor worklist_entries_total 18446744073709551615"
            ))
            .is_err()
        );
        assert!(
            warm_start::decode(&text.replace("channel 3 512", "channel 3 4294967297")).is_err(),
            "the ceiling applies to every lane, not only the per-flow one the clamp names"
        );
        assert!(
            warm_start::decode(&text.replace("tcp-receiver 64 129", "tcp-receiver 64 4294967297"))
                .is_err()
        );
        // The ceiling itself is accepted: the refusal is a bound, not a smaller cap in disguise.
        assert!(warm_start::decode(&text.replace("channel 3 512", "channel 3 4294967296")).is_ok());
    }

    #[test]
    fn retry_counts_distinguish_attempts_from_distinct_grown_streams() {
        let trace = [
            retry_record(1, Some(7)),
            retry_record(2, None),
            retry_record(3, Some(7)),
            retry_record(4, Some(9)),
        ];

        assert_eq!(capacity_retry_counts(&trace), (4, 2));
        assert_eq!(capacity_retry_counts::<&str>(&[]), (0, 0));
    }
}

#[cfg(test)]
mod producer_checkpoints {
    use days::scenario::compile_config;
    use days_executor::{
        Backend, CpuConfig, GeneratorStatus, MechanismTransitionRecord, ObservationMode::Full,
        RunImage, RunResult, SchedulerKind, SimulationImage, ValidatedImage,
        run_cpu_with_observations, run_scalar_with_observations, validate,
    };
    use std::collections::BTreeMap;

    fn compile(text: &str) -> SimulationImage {
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), text).unwrap();
        compile_config(file.path()).unwrap()
    }

    fn marked_flow(kind: &str, size: u64, packet: u64, options: &str) -> SimulationImage {
        compile(&format!(
            r#"
seed = 7
duration = 0.01
edges = [[0, 1]]
hosts = [0, 1]
[switch]
port_rate = 8000000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 100000
ecn = {{ kmin_bytes = 1, kmax_bytes = 1, pmax = 1 }}
[[flow]]
flow_type = "{kind}"
graph = [[0, 1]]
[flow.traffic]
size = {size}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {packet}, high = {packet} }}
{options}
"#
        ))
    }

    const BACKENDS: [Backend; 5] = [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ];

    fn has_wfq(image: &SimulationImage) -> bool {
        image
            .switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .any(|q| matches!(q.scheduler, SchedulerKind::WeightedFairQueue(_)))
    }

    fn checked_backends(image: &SimulationImage) -> &'static [Backend] {
        if has_wfq(image) {
            for backend in [Backend::Metal, Backend::Cuda] {
                let error = validate(image, backend).unwrap_err();
                assert!(
                    error
                        .to_string()
                        .contains("WFQ requires exact unbounded arithmetic")
                );
            }
            &BACKENDS[..3]
        } else {
            &BACKENDS
        }
    }

    fn reject(image: &SimulationImage, reason: &str) {
        for &backend in checked_backends(image) {
            let error = validate(image, backend).unwrap_err();
            assert!(error.to_string().contains(reason), "{backend:?}: {error}");
            assert_eq!(
                ValidatedImage::new(image.clone(), backend).unwrap_err(),
                error
            );
        }
    }

    fn checkpoint(image: &SimulationImage, result: &RunResult) -> SimulationImage {
        let mut next = image.clone();
        next.host_states.clone_from(&result.host_states);
        next.switch_states.clone_from(&result.switch_states);
        next.initial_packets.clone_from(&result.resident_packets);
        next.initial_events.clone_from(&result.pending_events);
        for &backend in checked_backends(&next) {
            validate(&next, backend).unwrap();
            let cached = RunImage::from(ValidatedImage::new(next.clone(), backend).unwrap());
            cached.validate_for(backend).unwrap();
        }
        next
    }

    // All accepting backends must return the same state, pending events and packet observations.
    // Host-only diagnostic planes are checked independently.
    fn full(image: &SimulationImage, end: Option<u64>) -> RunResult {
        let mut expected = run_scalar_with_observations(image, end, Full).unwrap();
        let diagnostics = expected.diagnostics.take().unwrap();
        for workers in [1, 2] {
            let config = CpuConfig {
                workers,
                ..CpuConfig::default()
            };
            let mut actual = run_cpu_with_observations(image, end, config, Full)
                .unwrap()
                .result;
            assert_eq!(actual.diagnostics.take().as_ref(), Some(&diagnostics));
            assert_eq!(actual, expected);
        }
        if !has_wfq(image) {
            #[cfg(all(feature = "metal", target_vendor = "apple"))]
            assert_eq!(
                days_executor::run_metal_with_observations(image, end, Default::default(), Full)
                    .unwrap()
                    .result,
                expected
            );
            #[cfg(feature = "cuda")]
            assert_eq!(
                days_executor::run_cuda_with_observations(image, end, Default::default(), Full)
                    .unwrap()
                    .result,
                expected
            );
        }
        expected.diagnostics = Some(diagnostics);
        expected
    }

    // Restore the prefix's counters and observations. A later observation of a descriptor
    // supersedes the earlier one, including a CE mark acquired on the wire.
    fn stitch(prefix: &RunResult, mut suffix: RunResult) -> RunResult {
        let summary = &mut suffix.summary;
        summary.sourced_packets += prefix.summary.sourced_packets;
        summary.sourced_bytes += prefix.summary.sourced_bytes;
        summary.departed_packets += prefix.summary.departed_packets;
        summary.departed_bytes += prefix.summary.departed_bytes;
        summary.admitted_packets += prefix.summary.admitted_packets;
        summary.admitted_bytes += prefix.summary.admitted_bytes;
        summary.received_packets += prefix.summary.received_packets;
        summary.received_bytes += prefix.summary.received_bytes;
        summary.dropped_packets += prefix.summary.dropped_packets;
        summary.dropped_bytes += prefix.summary.dropped_bytes;
        summary.feedback_packets += prefix.summary.feedback_packets;
        summary.feedback_bytes += prefix.summary.feedback_bytes;
        suffix.observed_packets = prefix
            .observed_packets
            .iter()
            .chain(&suffix.observed_packets)
            .map(|packet| (packet.id, *packet))
            .collect::<BTreeMap<_, _>>()
            .into_values()
            .collect();
        suffix
            .departures
            .splice(..0, prefix.departures.iter().copied());
        suffix.arrivals.splice(..0, prefix.arrivals.iter().copied());
        let first = prefix.diagnostics.as_ref().unwrap();
        let last = suffix.diagnostics.as_mut().unwrap();
        last.tcp_transitions
            .splice(..0, first.tcp_transitions.iter().copied());
        last.aqm_transitions
            .splice(..0, first.aqm_transitions.iter().copied());
        last.mechanism_transitions
            .splice(..0, first.mechanism_transitions.iter().cloned());
        suffix
    }

    fn split(image: &SimulationImage, cut: u64, ends: &[Option<u64>]) -> SimulationImage {
        let prefix = full(image, Some(cut));
        let next = checkpoint(image, &prefix);
        for &end in ends {
            let whole = full(image, end);
            let suffix = full(&next, end);
            assert_eq!(
                stitch(&prefix, suffix),
                whole,
                "split at {cut}, end {end:?}"
            );
            checkpoint(image, &whole);
            if end.is_none() {
                assert!(whole.pending_events.is_empty());
            }
        }
        next
    }

    #[test]
    fn marked_tcp_in_flight_matches_continuous_execution_through_ack() {
        let image = marked_flow(
            "TCP",
            512,
            512,
            "[flow.traffic.tcp]\ncc_algorithm = \"Reno\"",
        );
        let next = split(
            &image,
            1025,
            &[Some(1025), Some(1530), Some(1550), Some(1657), None],
        );
        split(&image, 1550, &[None]);
        let wire = next.initial_packets.iter().find(|p| p.ecn_marked).unwrap();
        let delivered = full(&next, Some(1550));
        assert!(delivered.observed_packets.contains(wire));
        assert!(
            delivered
                .resident_packets
                .contains(&days_executor::PacketDescriptor {
                    ecn_marked: false,
                    ..*wire
                })
        );

        // An imported PacketArrival may itself be marked. Dispatch must not
        // overwrite the canonical sender seed with the marked descriptor.
        let mut marked = image;
        marked.initial_packets[0].ecn_marked = true;
        for backend in BACKENDS {
            validate(&marked, backend).unwrap();
        }
        split(&marked, 1025, &[Some(1550)]);
    }

    #[test]
    fn cnp_refreshes_the_pending_tick_without_moving_it() {
        for (size, status) in [
            (10_000, GeneratorStatus::Blocked),
            (5500, GeneratorStatus::Scheduled),
            (5501, GeneratorStatus::Blocked),
        ] {
            let image = marked_flow(
                "DCQCN",
                size,
                1000,
                "[flow.traffic.dcqcn]\nmax_rate_gbps = 8\npacing_interval_ns = 1000\nrate_decrease_interval_ns = 900\ng = 0",
            );
            let before = full(&image, Some(4192));
            checkpoint(&image, &before);
            let mut tick = before.host_states[0].generators[0].next_emission;
            assert_eq!(tick.status, GeneratorStatus::Scheduled);
            let pending = before
                .pending_events
                .iter()
                .find(|event| {
                    event.payload == tick.payload && event.key.time_ns == tick.departure_time_ns
                })
                .unwrap();
            tick.status = status;
            let mut next = split(&image, 4200, &[Some(5000), Some(5001), None]);
            assert!(next.initial_events.contains(pending));
            let actual = &mut next.host_states[0].generators[0].next_emission;
            assert_eq!(*actual, tick);
            actual.status = if status == GeneratorStatus::Blocked {
                GeneratorStatus::Scheduled
            } else {
                GeneratorStatus::Blocked
            };
            reject(&next, "next-tick credit");
        }
    }

    #[test]
    fn wfq_history_survives_bypass_and_bounds_in_service_tags() {
        let image = compile(
            &std::fs::read_to_string("configs/leanguard/fifo_pfc.toml")
                .unwrap()
                .replace(
                    "discipline = \"FIFO\"",
                    "discipline = \"WFQ\"\nweights = [1]",
                )
                .replace("size = 16000", "size = 6000"),
        );
        // The bypasser is in service at 12001 and gone at 13001. At 15001
        // the older packet has resumed with its original, smaller tag.
        let mut next = split(
            &image,
            12001,
            &[Some(12001), Some(13001), Some(15001), None],
        );
        let departed = split(&image, 13001, &[Some(15001), None]);
        split(&image, 15001, &[None]);
        // Move the bypasser to the paused priority too. Account for all five
        // waiting frames downstream so the WFQ check decides admission.
        for (mut invalid, reason) in [
            (next.clone(), "cannot bypass its own PFC priority"),
            (departed.clone(), "no route at a bypassing priority"),
        ] {
            invalid.flows[1].priority = 3;
            invalid.flows[1].feedback_priority = 3;
            let queue = &mut invalid.switch_states[invalid.nodes[15].state_slot as usize].queues[0];
            let ingress = queue
                .pfc_state_mut()
                .unwrap()
                .ingresses
                .iter_mut()
                .find(|ingress| ingress.controlled_link.0 == 14)
                .unwrap();
            ingress.occupancy_bytes[3] = 5000;
            ingress.pause_asserted[3] = true;
            reject(&invalid, reason);
        }
        let mut invalid = departed;
        invalid.switch_states[invalid.nodes[14].state_slot as usize].departed_packets = 0;
        reject(&invalid, "prior departures");

        let queue = &mut next.switch_states[next.nodes[14].state_slot as usize].queues[0];
        let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler else {
            unreachable!()
        };
        let tag = wfq
            .packet_finish_times
            .get_mut(&queue.in_service.unwrap())
            .unwrap();
        *tag = &wfq.finish_times[0] + &wfq.finish_times[0];
        reject(&next, "in-service packet");

        // Before the bypass, priority zero cannot be skipped by any controller.
        let mut early = checkpoint(&image, &full(&image, Some(9001)));
        let queue = &mut early.switch_states[early.nodes[14].state_slot as usize].queues[0];
        let SchedulerKind::WeightedFairQueue(wfq) = &mut queue.scheduler else {
            unreachable!()
        };
        wfq.finish_times[0] = &wfq.finish_times[0] + &wfq.finish_times[0];
        reject(&early, "uncontrolled priority");
    }

    #[test]
    fn same_resume_controller_diagnostics_are_ordered_by_flow() {
        let image = compile(
            &std::fs::read_to_string("configs/host_pfc/host_pfc_multi_qp_tcp.toml")
                .unwrap()
                .replace(
                    "kmin_bytes = 300_000, kmax_bytes = 300_000",
                    "kmin_bytes = 1, kmax_bytes = 1",
                )
                .replace(
                    "rp_timer_ns = 50000",
                    "rp_timer_ns = 50000\nrate_decrease_interval_ns = 10000",
                ),
        );
        split(&image, 479512, &[Some(479513)]);
        let result = full(&image, Some(4_000_000));
        checkpoint(&image, &result);
        let rows: Vec<_> = result
            .diagnostics
            .unwrap()
            .mechanism_transitions
            .into_iter()
            .filter_map(|row| match row {
                MechanismTransitionRecord::Dcqcn(row) if row.key.time_ns == 479512 => {
                    Some((row.key, row.flow))
                }
                _ => None,
            })
            .collect();
        assert_eq!(rows.len(), 3);
        assert!(
            rows.windows(2)
                .all(|pair| pair[0].0 == pair[1].0 && pair[0].1 < pair[1].1)
        );
    }
}
