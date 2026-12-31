//! Falcon in the event engines. The controller and its kernels are tested in executor/tests/falcon.
use days::scenario::{CompileError, compile_config};
use days_executor::*;
use std::num::NonZeroUsize;

fn file_for(text: &str) -> tempfile::NamedTempFile {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    file
}

fn lower(text: &str) -> Result<SimulationImage, CompileError> {
    compile_config(file_for(text).path())
}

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
        result.diagnostics = None;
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
        result
    });
    full
}

/// As [`check`]. No GPU runs `name` beside Falcon, and its refusal says so.
fn check_refused(image: &SimulationImage, name: &str) -> RunResult {
    for backend in [Backend::Metal, Backend::Cuda] {
        let error = validate(image, backend).unwrap_err().to_string();
        let why = format!("{backend} cannot combine Falcon with {name}");
        assert!(error.contains(&why), "{error}");
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        if backend == Backend::Metal {
            let error = run_metal(image, None, MetalConfig::default()).map(|_| ());
            assert!(error.unwrap_err().to_string().contains(&why));
        }
        #[cfg(feature = "cuda")]
        if backend == Backend::Cuda {
            let error = run_cuda(image, None, CudaConfig::default()).map(|_| ());
            assert!(error.unwrap_err().to_string().contains(&why));
        }
    }
    let [_, full] = MODES.map(|mode| check_host(image, None, mode));
    full
}

const BASE: &str = r#"
seed = 42
edges = [[0, 3], [1, 3], [2, 3]]
hosts = [0, 1, 2]
duration = 0.01
[switch]
port_rate = 8000000000
capacity = 64
discipline = "FIFO"
drop = "TailDrop"
[link]
propagation_ns = 1000
"#;

/// One flow of `size` bytes in packets of 1000 bytes with more keys of its table.
fn flow(source: usize, target: usize, size: u64, keys: &str) -> String {
    format!(
        r#"
[[flow]]
flow_type = "RoCE"
graph = [[{source}, {target}]]
priority = 1
[flow.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.roce]
congestion_control = "falcon"
retransmit_timeout_ns = 100000
feedback_priority = 2
[flow.traffic.falcon]
base_target_ns = 9000
hop_ns = 0
{keys}
"#
    )
}

const PLB: &str = include_str!("falcon/plb.toml");
const INCAST: &str = include_str!("falcon/incast.toml");
const ALL_TO_ALL: &str = include_str!("falcon/alltoall.toml");
const SLOW_RECEIVER: &str = include_str!("falcon/slow_receiver.toml");

fn handles(hosts: &[HostState]) -> impl Iterator<Item = (&FlowGeneratorState, FalconHandle)> {
    hosts
        .iter()
        .flat_map(|host| &host.generators)
        .filter_map(|sender| match sender.kind {
            FlowGeneratorKind::Falcon(handle) => Some((sender, handle)),
            _ => None,
        })
}

fn ends(hosts: &[HostState]) -> impl Iterator<Item = &FalconHost> {
    hosts.iter().filter_map(|host| host.falcon())
}

/// Every flow has arrived and has been acknowledged. No timer and no bitmap is left.
#[track_caller]
fn finished(run: &RunResult) {
    for (sender, handle) in handles(&run.host_states) {
        assert_eq!(sender.next_emission.status, GeneratorStatus::Finished);
        assert_eq!((handle.timer_ns, handle.pacer_armed), (None, false));
    }
    for host in ends(&run.host_states) {
        for sender in host.senders.values() {
            assert_eq!(sender.window.base, sender.packets);
            assert_eq!((sender.window.unacknowledged, sender.window.lost), (0, 0));
        }
        for receiver in host.receivers.values() {
            assert_eq!(receiver.base, receiver.packets);
            assert!(!receiver.ack_timer_armed);
        }
        assert!(host.live.is_empty());
    }
    for queue in run.switch_states.iter().flat_map(|switch| &switch.queues) {
        if let Some(SwitchLinkControl::Sack(port)) = &queue.pfc {
            assert!(port.live.is_empty());
        }
    }
}

/// How often each kind of a packet was seen: data, repeated data, ACK, EACK, NACK, probe.
fn seen(run: &RunResult) -> [usize; 6] {
    let mut count = [0; 6];
    let mut packets = std::collections::BTreeSet::new();
    for packet in &run.observed_packets {
        match packet.kind {
            PacketKind::FalconData(header) => {
                let place = if packets.insert((packet.flow, header.psn)) {
                    0
                } else {
                    1
                };
                count[place] += 1;
                count[5] += usize::from(header.eack_request);
            }
            PacketKind::FalconAck(_) => count[2] += 1,
            PacketKind::FalconExtendedAck(_) => count[3] += 1,
            PacketKind::FalconNack(_) => count[4] += 1,
            _ => {}
        }
    }
    count
}

#[test]
fn one_flow_with_a_short_last_packet() {
    let image = lower(&format!("{BASE}{}", flow(0, 1, 3500, ""))).unwrap();
    let run = check(&image, None);
    finished(&run);
    assert_eq!(run.summary.received_bytes, 3500);
    let [data, again, acks, eacks, nacks, _] = seen(&run);
    assert_eq!((data, again, eacks, nacks), (4, 0, 0, 0));
    assert!(acks > 0 && acks < 4);
    for packet in &run.observed_packets {
        if packet.kind.is_feedback() {
            assert_eq!(packet.size_bytes, 94);
            assert_eq!(image.flows[0].packet_priority(packet.kind), 2);
        }
    }
}

#[test]
fn the_scenarios_of_the_reference() {
    for (name, text) in [
        ("plb", PLB),
        ("incast", INCAST),
        ("alltoall", ALL_TO_ALL),
        ("slow_receiver", SLOW_RECEIVER),
        ("example", include_str!("../configs/roce/falcon.toml")),
    ] {
        println!("{name}");
        let image = lower(text).unwrap();
        let run = check(&image, None);
        finished(&run);
        println!("{name} {:?}", seen(&run));
    }
}

#[path = "falcon/network.rs"]
mod network;

#[path = "falcon/cut.rs"]
mod cut;

#[path = "falcon/refuse.rs"]
mod refuse;
