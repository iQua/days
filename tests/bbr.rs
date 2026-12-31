//! BBR version 3 in the event engines. Its rules are tested in executor/src/bbr/tests.
use days::scenario::{CompileError, compile_config};
use days_executor::bbr::Phase;
use days_executor::sack::bbr::BbrSender;
use days_executor::*;
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;

fn file_for(text: &str) -> tempfile::NamedTempFile {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    file
}

fn lower(text: &str) -> Result<SimulationImage, CompileError> {
    compile_config(file_for(text).path())
}

#[track_caller]
fn same(expected: &RunResult, actual: &RunResult) {
    assert_eq!(expected.summary, actual.summary);
    let [left, right] = [expected, actual].map(|run| format!("{run:#?}"));
    if let Some((line, (a, b))) =
        (left.lines().zip(right.lines()).enumerate()).find(|(_, (a, b))| a != b)
    {
        let from = left.lines().skip(line.saturating_sub(12)).take(12);
        panic!(
            "line {line}: {a} / {b} after {}",
            from.collect::<Vec<_>>().join("\n")
        );
    }
    assert_eq!(
        state_digest(expected, NonZeroUsize::MIN),
        state_digest(actual, NonZeroUsize::MIN)
    );
    assert_eq!(expected, actual);
    assert_eq!(format!("{expected:?}"), format!("{actual:?}"));
}

const MODES: [ObservationMode; 2] = [ObservationMode::Summary, ObservationMode::Full];

/// The same run on Scalar and on the CPU engine with one and with four workers.
#[track_caller]
fn check_host(image: &SimulationImage, cut: Option<u64>, mode: ObservationMode) -> RunResult {
    let result = run_scalar_with_observations(image, cut, mode).unwrap();
    for workers in [1, 4] {
        let config = CpuConfig {
            workers,
            ..Default::default()
        };
        let cpu = run_cpu_with_observations(image, cut, config, mode).unwrap();
        same(&result, &cpu.result);
    }
    result
}

/// The same run on every engine of this build.
#[track_caller]
fn check(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    let [_, full] = MODES.map(|mode| {
        let mut result = check_host(image, cut, mode);
        // Only the engines of the host count these.
        let diagnostics = result.diagnostics.take();
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        same(
            &result,
            &run_metal_with_observations(image, cut, MetalConfig::default(), mode)
                .unwrap()
                .result,
        );
        #[cfg(feature = "cuda")]
        same(
            &result,
            &run_cuda_with_observations(image, cut, CudaConfig::default(), mode)
                .unwrap()
                .result,
        );
        result.diagnostics = diagnostics;
        result
    });
    full
}

const BASE: &str = r#"
seed = 42
edges = [[0, 3], [1, 3], [2, 3], [3, 4]]
hosts = [0, 1, 2, 4]
duration = 5.0
[switch]
port_rate = 8000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
propagation_ns = 5000
"#;

/// One TCP flow of `size` bytes in packets of 1000 bytes with the keys of its table.
fn tcp(source: usize, target: usize, size: u64, keys: &str) -> String {
    format!(
        r#"
[[flow]]
flow_type = "TCP"
graph = [[{source}, {target}]]
[flow.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.tcp]
{keys}
"#
    )
}

const KEYS: &str = "cc_algorithm = \"BBR\"\nsack = true\n";

fn bbr(source: usize, target: usize, size: u64) -> String {
    tcp(source, target, size, KEYS)
}

fn senders(hosts: &[HostState]) -> impl Iterator<Item = (FlowId, &BbrSender)> {
    hosts
        .iter()
        .filter_map(|host| host.tcp_receivers.sack()?.bbr.as_deref())
        .flat_map(|bbr| &bbr.senders)
        .map(|(&flow, sender)| (flow, sender))
}

/// Every flow has arrived and has been acknowledged.
#[track_caller]
fn finished(run: &RunResult) {
    for sender in run.host_states.iter().flat_map(|host| &host.generators) {
        assert_eq!(sender.next_emission.status, GeneratorStatus::Finished);
    }
    for (_, sender) in senders(&run.host_states) {
        assert_eq!((sender.first, sender.state.inflight), (sender.end, 0));
    }
}

/// How often each packet of each flow was dropped, by its first octet.
fn drops(run: &RunResult) -> BTreeMap<(FlowId, u64), usize> {
    let packets: BTreeMap<_, _> = run.observed_packets.iter().map(|p| (p.id, p)).collect();
    let mut drops = BTreeMap::new();
    for arrival in &run.arrivals {
        if arrival.disposition == ArrivalDisposition::Dropped {
            let packet = packets[&arrival.payload];
            if let PacketKind::TcpData(header) = packet.kind {
                *drops.entry((packet.flow, header.sequence)).or_default() += 1;
            }
        }
    }
    drops
}

const STATES: &str = include_str!("bbr/states.toml");
const SHARED: &str = include_str!("bbr/shared.toml");
const CUBIC: &str = include_str!("bbr/cubic.toml");
const PROBE_LOSS: &str = include_str!("bbr/probe_loss.toml");

#[test]
fn one_flow_with_a_short_last_packet() {
    for size in [1, 1000, 1001, 3500, 9999, 100_300] {
        let image = lower(&format!("{BASE}{}", bbr(0, 4, size))).unwrap();
        let run = check(&image, None);
        finished(&run);
        assert_eq!(run.summary.received_bytes, u128::from(size));
        assert_eq!(run.summary.dropped_packets, 0);
    }
}

/// The states of one flow at cuts, one every `step`.
fn phases(image: &SimulationImage, step: u64, end: u64) -> BTreeSet<u8> {
    let mut seen = BTreeSet::new();
    for cut in (step..end).step_by(step as usize) {
        let run = run_scalar_with_observations(image, Some(cut), ObservationMode::Summary).unwrap();
        seen.extend(senders(&run.host_states).map(|(_, sender)| sender.state.phase as u8));
    }
    seen
}

#[test]
fn a_long_flow_goes_through_every_state() {
    let image = lower(STATES).unwrap();
    let run = check(&image, None);
    finished(&run);
    let all = [
        Phase::Startup,
        Phase::Drain,
        Phase::Down,
        Phase::Cruise,
        Phase::Refill,
        Phase::Up,
        Phase::ProbeRtt,
    ];
    let seen = phases(&image, 50_000_000, 13_000_000_000);
    assert_eq!(seen, all.map(|phase| phase as u8).into());
}

#[test]
fn a_probe_for_bandwidth_loses_a_packet() {
    let run = check(&lower(PROBE_LOSS).unwrap(), None);
    finished(&run);
    assert!(!drops(&run).is_empty());
}

#[test]
fn flows_share_a_link() {
    for text in [SHARED, CUBIC] {
        let run = check(&lower(text).unwrap(), None);
        finished(&run);
        assert!(run.summary.dropped_packets > 0);
    }
    let two = format!("{BASE}{}{}", bbr(0, 4, 200_000), bbr(1, 4, 200_000));
    finished(&check(&lower(&two).unwrap(), None));
}

fn incast(sources: usize, size: u64, capacity: usize) -> String {
    let edges: Vec<_> = (0..=sources)
        .map(|host| [host, sources + 1])
        .collect::<Vec<_>>();
    let hosts: Vec<_> = (0..=sources).collect();
    let mut text = BASE
        .replace("[[0, 3], [1, 3], [2, 3], [3, 4]]", &format!("{edges:?}"))
        .replace("[0, 1, 2, 4]", &format!("{hosts:?}"))
        .replace("capacity = 64", &format!("capacity = {capacity}"));
    for source in 0..sources {
        text += &bbr(source, sources, size);
    }
    text
}

#[test]
fn sixteen_flows_to_one_host() {
    for capacity in [8, 16, 64] {
        let run = check(&lower(&incast(16, 60_000, capacity)).unwrap(), None);
        finished(&run);
        // A packet that was sent again without need arrives twice.
        assert!(run.summary.received_bytes >= 16 * 60_000);
    }
}

/// Lost once, lost twice, and a lost tail that only the timer finds.
#[test]
fn losses() {
    let mut once = 0;
    let mut twice = 0;
    let mut tail = 0;
    let mut timeouts = 0;
    for (sources, size, capacity) in [
        (2, 100_000, 2),
        (3, 30_000, 3),
        (4, 60_300, 4),
        (8, 12_000, 4),
        (16, 60_000, 8),
    ] {
        let run = check(&lower(&incast(sources, size, capacity)).unwrap(), None);
        finished(&run);
        for ((_, start), count) in drops(&run) {
            once += usize::from(count == 1);
            twice += usize::from(count == 2);
            tail += usize::from(start + 1000 >= size);
        }
        // The timer is at least 1 s.
        timeouts += usize::from(run.arrivals.iter().any(|a| a.time_ns > 1_000_000_000));
    }
    assert!(
        once > 0 && twice > 0 && tail > 0 && timeouts > 0,
        "{once} {twice} {tail}"
    );
}

/// Data to a sender fills the queue in which its ACKs wait.
#[test]
fn replies_with_blocks_are_lost() {
    let text = format!(
        "{}{}{}{}{}",
        BASE.replace("capacity = 64", "capacity = 6"),
        bbr(0, 4, 200_000),
        bbr(1, 4, 200_000),
        bbr(1, 0, 200_000),
        bbr(2, 0, 200_000),
    );
    let run = check(&lower(&text).unwrap(), None);
    finished(&run);
    let kinds: BTreeMap<_, _> = run
        .observed_packets
        .iter()
        .map(|p| (p.id, p.kind))
        .collect();
    let lost = run.arrivals.iter().filter(|arrival| {
        arrival.disposition == ArrivalDisposition::Dropped
            && matches!(kinds[&arrival.payload], PacketKind::TcpSackAck(h) if h.block_count > 0)
    });
    assert!(lost.count() > 0);
}

#[test]
fn the_known_rtt_paces_a_short_message() {
    let ends = ["", "initial_rtt_ns = 25000\n", "initial_rtt_ns = 1\n"].map(|key| {
        let text = format!("{BASE}{}", tcp(0, 4, 20_000, &format!("{KEYS}{key}")));
        let image = lower(&text).unwrap();
        let run = check(&image, None);
        finished(&run);
        let (_, sender) = senders(&run.host_states).next().unwrap();
        assert_eq!(sender.state.phase, Phase::Startup);
        run.arrivals.iter().map(|a| a.time_ns).max().unwrap()
    });
    assert!(ends[1] < ends[0], "{ends:?}");
}

#[test]
fn a_set_of_flows() {
    let text = refuse::TREE
        .replace("seed = 51001", "seed = 103")
        .replace("capacity = 128", "capacity = 64")
        .replace("propagation_ns = 1000", "propagation_ns = 5000");
    let text = format!(
        r#"{text}
[routing]
policy = "FatTreeEcmp"
[[flow_set]]
flow_type = "TCP"
flow_count = 6
pairing = "SwitchOffsetHalf"
[flow_set.traffic]
initial_delay = 0.0
size = 40000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow_set.traffic.tcp]
{KEYS}initial_rtt_ns = 20000
"#
    );
    let image = lower(&text).unwrap();
    let rtts: Vec<_> = senders(&image.host_states)
        .map(|(_, sender)| sender.initial_rtt_ns)
        .collect();
    assert_eq!(rtts, [Some(20_000); 6]);
    let run = check(&image, None);
    finished(&run);
    assert_eq!(run.summary.received_bytes, 6 * 40_000);
}

#[path = "bbr/beside.rs"]
mod beside;

#[path = "bbr/cut.rs"]
mod cut;

#[path = "bbr/refuse.rs"]
mod refuse;

#[test]
fn the_example_of_the_documentation() {
    let image = lower(include_str!("../configs/tcp_bbr.toml")).unwrap();
    let run = check(&image, None);
    finished(&run);
    assert_eq!(run.summary.dropped_packets, 0);
}

/// A device keeps the records of the packets from SND.UNA to SND.NXT in a place of limited size. If
/// it is full, the run fails by name, or the planner gives it more and starts again.
#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
#[test]
fn more_packets_than_places() {
    // 4,000 packets fit into the path, and the planner starts with 1,024 records.
    let long = BASE
        .replace("propagation_ns = 5000", "propagation_ns = 1000000")
        .replace("capacity = 64", "capacity = 4096");
    let long = lower(&format!("{long}{}", bbr(0, 4, 4_000_000))).unwrap();
    let small = lower(&incast(3, 60_000, 6)).unwrap();
    let few = DeviceCapacityCaps {
        tcp_ledger_segments_per_flow: Some(4),
        ..Default::default()
    };
    for (image, capacity_caps, least) in [
        (&long, DeviceCapacityCaps::default(), 1024),
        (&small, few, 4),
    ] {
        let mut expected = check_host(image, None, ObservationMode::Full);
        finished(&expected);
        expected.diagnostics = None;
        macro_rules! device {
            ($run:ident, $config:ident, $arena:ident, $error:ident) => {
                let config = $config {
                    capacity_caps,
                    ..Default::default()
                };
                let full = ObservationMode::Full;
                let run = $run(image, None, config, full).unwrap();
                same(&expected, &run.result);
                let first = run.capacity_retry_trace[0];
                assert_eq!(first.arena, $arena::TcpSegmentLedger);
                assert_eq!((first.capacity, first.demand), (least, least + 1));
                let once = $config {
                    max_capacity_retries: 0,
                    ..config
                };
                let error = $run(image, None, once, full).map(|_| ()).unwrap_err();
                assert!(matches!(error, $error::CapacityExceeded {
                    arena: $arena::TcpSegmentLedger, flow: Some(_), capacity, ..
                } if capacity == least), "{error}");
            };
        }
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            device!(
                run_metal_with_observations,
                MetalConfig,
                MetalArena,
                MetalError
            );
        }
        #[cfg(feature = "cuda")]
        {
            device!(run_cuda_with_observations, CudaConfig, CudaArena, CudaError);
        }
    }
}
