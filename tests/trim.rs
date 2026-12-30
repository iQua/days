//! End-to-end packet trimming. The pure rules have their own vectors in executor/tests/trim.rs.
use days::scenario::{CompileError, compile_config};
use days_executor::*;

use std::num::NonZeroUsize;

const INCAST: &str = include_str!("../configs/roce/trim.toml");

fn lower(text: &str) -> Result<SimulationImage, CompileError> {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    compile_config(file.path())
}

fn same(expected: &RunResult, actual: &RunResult, label: &str) {
    assert_eq!(expected.summary, actual.summary, "{label} counters");
    assert_eq!(
        state_digest(expected, NonZeroUsize::MIN),
        state_digest(actual, NonZeroUsize::MIN),
        "{label} digest"
    );
    assert_eq!(expected, actual, "{label} complete state");
}

fn check_hosts(image: &SimulationImage, cut: Option<u64>, mode: ObservationMode) -> RunResult {
    validate(image, Backend::Scalar).unwrap();
    let scalar = run_scalar_with_observations(image, cut, mode).unwrap();
    for workers in [1, 4] {
        let cpu = run_cpu_with_observations(
            image,
            cut,
            CpuConfig {
                workers,
                ..Default::default()
            },
            mode,
        )
        .unwrap()
        .result;
        same(&scalar, &cpu, &format!("CPU {workers}"));
    }
    scalar
}

fn check(image: &SimulationImage, cut: Option<u64>, mode: ObservationMode) -> RunResult {
    let scalar = check_hosts(image, cut, mode);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    check_device(
        &scalar,
        run_metal_with_observations(image, cut, MetalConfig::default(), mode)
            .unwrap()
            .result,
    );
    #[cfg(feature = "cuda")]
    check_device(
        &scalar,
        run_cuda_with_observations(image, cut, CudaConfig::default(), mode)
            .unwrap()
            .result,
    );
    scalar
}

#[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
fn check_device(scalar: &RunResult, device: RunResult) {
    let mut expected = scalar.clone();
    expected.diagnostics = None;
    same(&expected, &device, "device");
}

#[test]
fn scalar_rounds_refuse_full_observation_with_trimming() {
    let image = lower(
        r#"seed = 1
duration = 0.00002
edges = [[0,1]]
hosts = [0,1]

[link]
propagation_ns = 112
edge_attributes = [{ propagation_ns = 64, rate_bps = 8000000000 }]

[switch]
port_rate = 32000000000
capacity = 1
discipline = "FIFO"
drop = "TailDrop"
[switch.trim]
trimmed_capacity_bytes = 64

[[flow]]
flow_type = "PacketDistribution"
graph = [[0,1]]
[flow.traffic]
initial_delay = 0
size = 784
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 784, high = 784 }

[[flow]]
flow_type = "RoCE"
graph = [[0,1]]
[flow.traffic]
initial_delay = 0.000000944
size = 192
arr_dist = { type = "Uniform", low = 1, high = 1 }
pkt_size_dist = { type = "DiscreteUniform", low = 96, high = 96 }
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 8
retry_limit = 3
retransmit_timeout_ns = 10000
"#,
    )
    .unwrap();

    // In [1252, 1380) the header can finish at 1368 before rounds process
    // the upstream completion at 1284. Only Full records both FIFO sizes.
    let full = check_hosts(&image, Some(1369), ObservationMode::Full);
    assert!(full.arrivals.iter().any(|arrival| {
        arrival.time_ns == 1348 && arrival.disposition == ArrivalDisposition::Trimmed
    }));
    for cut in [
        Some(1284),
        Some(1285),
        Some(1349),
        Some(1368),
        Some(1369),
        None,
    ] {
        let serial = run_scalar(&image, cut).unwrap();
        let rounds = run_scalar_rounds(&image, cut).unwrap();
        same(&serial, &rounds.result, &format!("Summary at {cut:?}"));

        let Err(error) = run_scalar_rounds_with_observations(&image, cut, ObservationMode::Full)
        else {
            panic!("Scalar rounds accepted Full observation with trimming at {cut:?}");
        };
        let message = error.to_string();
        assert!(message.contains("trimming"), "{message}");
        assert!(message.contains("Full observation"), "{message}");
        assert!(
            message.contains("run_scalar_with_observations"),
            "{message}"
        );
    }
}

#[test]
fn trim_recovers_without_delivering_headers() {
    for ns in [500, 0] {
        let image =
            lower(&INCAST.replace("propagation_ns = 500", &format!("propagation_ns = {ns}")))
                .unwrap();
        let run = check(&image, None, ObservationMode::Full);
        assert_eq!(run.summary.received_bytes, 3 * 16384);
        assert_eq!(run.summary.received_packets, 12);
        assert_eq!(run.summary.dropped_packets, 0);
        let nacks = run
            .observed_packets
            .iter()
            .filter(|p| matches!(p.kind, PacketKind::RoceSelectiveNack(_)))
            .count();
        assert!(nacks > 0);
        assert!(
            run.observed_packets
                .iter()
                .all(|p| !matches!(p.kind, PacketKind::RoceTrimmed(_)))
        );
        assert_eq!(run.summary.feedback_packets, 12 + nacks as u128);
    }
}

#[test]
fn headers_stay_on_the_forward_route_but_cannot_take_a_new_mark() {
    let mut packet = PacketDescriptor {
        id: PayloadId(1),
        flow: FlowId(0),
        size_bytes: 64,
        ecn_marked: false,
        kind: PacketKind::RoceTrimmed(RoceTrimmedHeader {
            psn: 0,
            sent_time_ns: 1,
            retransmission: false,
            last_hop: false,
        }),
    };
    assert!(!packet.mark_ecn());
    assert!(!packet.ecn_marked);
    packet.ecn_marked = true;
    assert_eq!(packet.ecn_codepoint(), EcnCodepoint::Ce);
}

#[test]
fn the_box_does_not_enlarge_plain_state() {
    assert_eq!(size_of::<SwitchQueueState>(), 496);
    assert_eq!(size_of::<Option<SwitchLinkControl>>(), 216);
    assert_eq!(size_of::<PacketDescriptor>(), 64);
    assert_eq!(size_of::<PacketKind>(), 32);
    assert_eq!(size_of::<Event>(), 56);
}

fn checkpoint(image: &SimulationImage, run: &RunResult) -> SimulationImage {
    let mut next = image.clone();
    next.host_states.clone_from(&run.host_states);
    next.switch_states.clone_from(&run.switch_states);
    next.initial_packets.clone_from(&run.resident_packets);
    next.initial_events.clone_from(&run.pending_events);
    if let Some(s) = &mut next.spray {
        let cut = run.spray.as_ref().unwrap();
        s.flows.clone_from(&cut.flows);
        s.packet_choices.clone_from(&cut.packet_choices);
    }
    next
}

fn ports(run: &RunResult) -> impl Iterator<Item = &trim::TrimQueueState> {
    run.switch_states
        .iter()
        .flat_map(|s| &s.queues)
        .filter_map(SwitchQueueState::trim_state)
}

fn pair(src: usize, dst: usize, class: usize, mtu: u64, size: u64) -> String {
    format!(
        r#"
[[flow]]
flow_type = "RoCE"
graph = [[{src}, {dst}]]
priority = {class}
[flow.traffic]
initial_delay = 0.0
size = {size}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = {mtu}, high = {mtu} }}
[flow.traffic.roce]
congestion_control = "none"
recovery = "selective"
reorder_packets = 64
retry_limit = 2
retransmit_timeout_ns = 100000
ack_size_bytes = 64
"#
    )
}

fn star(n: usize, scheduler: &str, capacity: u64) -> String {
    let hosts: Vec<_> = (0..n).collect();
    let edges: Vec<_> = hosts.iter().map(|&h| [h, n]).collect();
    format!(
        r#"
seed = 7
edges = {edges:?}
hosts = {hosts:?}
duration = 0.001
[link]
propagation_ns = 500
[switch]
port_rate = 100000000000
capacity = {capacity}
weights = [1, 3]
priorities = [1, 2]
discipline = "{scheduler}"
drop = "TailDrop"
[switch.trim]
trimmed_capacity_bytes = 4096
"#
    )
}

#[test]
fn incast_and_all_to_all_keep_the_data_discipline() {
    for discipline in ["FIFO", "SP", "DRR", "WRR"] {
        for all in [false, true] {
            let hosts = if all { 5 } else { 17 };
            let mut scenario = star(hosts, discipline, 2);
            let mut total = 0;
            for src in 0..hosts {
                for dst in 0..hosts {
                    if src == dst || (!all && dst != 0) {
                        continue;
                    }
                    scenario += &pair(src, dst, src % 2, 4096, 8192);
                    total += 8192;
                }
            }
            let image = lower(&scenario).unwrap();
            let run = check(&image, None, ObservationMode::Summary);
            assert_eq!(run.summary.received_bytes, total, "{discipline}, all={all}");
            if !all {
                assert!(ports(&run).any(|q| q.trimmed_packets >= 14));
            }
        }
    }
}

#[test]
fn high_fifo_preserves_the_next_data_turn() {
    for discipline in ["SP", "DRR", "WRR"] {
        let mut config = star(6, discipline, 2);
        for src in 1..=5 {
            config += &pair(src, 0, 0, 4096, 4096);
        }
        let image = lower(&config).unwrap();
        // Five arrivals at 1656 ns. Two data packets wait, one header is on
        // the wire and the next two headers will each occupy it for 6 ns.
        let mut cut = checkpoint(&image, &run_scalar(&image, Some(1657)).unwrap());
        let slot = cut
            .switch_states
            .iter()
            .position(|s| s.queues[0].queue.len() == 2)
            .unwrap();
        let q = &mut cut.switch_states[slot].queues[0];
        let high = &q.trim_state().unwrap().high;
        assert_eq!(high.len(), 2);
        let headers = [high[0], high[1]];
        // Continue a DRR visit with enough credit for class 1, or a WRR
        // round in which class 1 has spent its turn. SP ranks class 1 first.
        let class = match &mut q.scheduler {
            SchedulerKind::StaticPriority { .. } => 1,
            SchedulerKind::DeficitRoundRobin(drr) => {
                drr.deficits_bytes[1] = 4096;
                1
            }
            SchedulerKind::WeightedRoundRobin(wrr) => {
                wrr.current_class = 1;
                wrr.packets_sent_in_round[1] = 3;
                0
            }
            _ => unreachable!(),
        };
        let q = &cut.switch_states[slot].queues[0];
        let packet = |id| cut.initial_packets.iter().find(|p| p.id == id).unwrap();
        for (time, header) in [(1663, headers[0]), (1669, headers[1])] {
            assert!(matches!(packet(header).kind, PacketKind::RoceTrimmed(_)));
            let run = check(&cut, Some(time), ObservationMode::Full);
            let now = &run.switch_states[slot].queues[0];
            assert_eq!(now.in_service, Some(header), "{discipline}");
            assert_eq!(now.queue, q.queue, "{discipline}");
            assert_eq!(now.scheduler, q.scheduler, "{discipline}");
        }
        let run = check(&cut, Some(1675), ObservationMode::Full);
        let next = run.switch_states[slot].queues[0].in_service.unwrap();
        assert!(q.queue.contains(&next));
        assert_eq!(packet(next).flow.0 % 2, class, "{discipline}");
    }
}

fn check_resume(image: &SimulationImage, time: u64) -> RunResult {
    let cut = check(image, Some(time), ObservationMode::Full);
    assert!(ports(&cut).any(|p| !p.high.is_empty()));
    let resumed = check(&checkpoint(image, &cut), None, ObservationMode::Full);
    let whole = check(image, None, ObservationMode::Full);
    assert_eq!(whole.host_states, resumed.host_states);
    assert_eq!(whole.switch_states, resumed.switch_states);
    assert_eq!(whole.pending_events, resumed.pending_events);
    assert_eq!(whole.resident_packets, resumed.resident_packets);
    assert_eq!(
        whole.summary.received_bytes,
        cut.summary.received_bytes + resumed.summary.received_bytes
    );
    assert!(
        resumed
            .observed_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::RoceTrimmed(_)))
    );
    whole
}

#[test]
fn cut_with_headers_waiting_preserves_bytes_and_order() {
    let image = lower(INCAST).unwrap();
    // Two 328 ns transmissions, each with 500 ns propagation, precede contention.
    let cut = check(&image, Some(1657), ObservationMode::Full);
    let Some(p) = ports(&cut).find(|p| !p.high.is_empty()) else {
        panic!("no headers at 1657 ns")
    };
    assert_eq!(p.high_bytes, 64);
    check_resume(&image, 1657);
}

const SPRAY: &str = r#"
seed = 7
duration = 0.001
[topology]
category = "SpectrumX"
[topology.spectrum_x]
gpus = 16
gpus_per_server = 4
nics_per_asw = 2
psws = 4
gpu_type = "H100"
nic_rate_bps = 8000000000
uplink_rate_bps = 3000000000
nvlink_rate_bps = 2400000000000
link_delay_ns = 300
nvlink_delay_ns = 25
[routing]
policy = "Spray"
spray = "feedback"
entropy_count = 8
hold_ns = 20000
saturated_pct = 75
[switch]
capacity = 0
discipline = "FIFO"
drop = "TailDrop"
ecn_capacity_bytes = 4000
ecn = { kmin_bytes = 3000, kmax_bytes = 4000, pmax = 0.5 }
[switch.trim]
size_bytes = 80
trimmed_capacity_bytes = 4000
"#;

#[test]
fn sprayed_headers_and_replies_keep_their_choice_across_a_cut() {
    let mut scenario = SPRAY.to_string();
    for (src, dst) in [(0, 9), (4, 13), (1, 13), (5, 13)] {
        scenario += &pair(src, dst, 0, 1000, 30000);
    }
    let image = lower(&scenario).unwrap();
    let time = (3..=40)
        .map(|i| i * 1000)
        .find(|&t| {
            let cut = run_scalar(&image, Some(t)).unwrap();
            let waiting = ports(&cut).any(|p| {
                p.high.iter().any(|&id| {
                    cut.resident_packets
                        .iter()
                        .any(|r| r.id == id && matches!(r.kind, PacketKind::RoceTrimmed(_)))
                })
            });
            waiting
        })
        .unwrap();
    let whole = check_resume(&image, time);
    assert!(ports(&whole).filter(|p| p.trimmed_packets > 0).count() >= 2);
    assert!(whole.observed_packets.iter().any(
        |p| matches!(p.kind,PacketKind::RoceSelectiveNack(h) if h.reason==RoceNackReason::Trimmed)
    ));
}

#[path = "trim/examples.rs"]
mod examples;

#[test]
fn collective_counts_only_packets_on_the_fabric_for_admission() {
    let image = lower(include_str!("trim/collective.toml")).unwrap();
    let run = check(&image, None, ObservationMode::Full);
    assert_eq!(run.summary.received_bytes, 8 * 4000);
    assert!(run.pending_events.is_empty());
    assert!(ports(&run).any(|p| p.trimmed_packets > 0));
}

#[test]
fn lost_grants_and_trimmed_chunks_finish_the_collective() {
    let image = lower(include_str!("trim/rendezvous.toml")).unwrap();
    // At 8,280 ns a 1,000-byte chunk frame is reduced to its header.
    let run = check_resume(&image, 8_281);
    let mut grants_lost = 0;
    let mut chunks_trimmed = 0;
    for (g, stage) in run
        .host_states
        .iter()
        .flat_map(|h| h.generators_with_stages())
    {
        let StageRole::Collective(c) = stage.unwrap().role else {
            panic!("expected a collective stage")
        };
        assert_eq!(g.next_emission.status, GeneratorStatus::Finished);
        // Look up the original frame once. A header is recorded on both
        // the trimming hop and the receiving host, and an ACK can drop too.
        let frames = run
            .observed_packets
            .iter()
            .filter(|p| p.flow == g.flow && matches!(p.kind, PacketKind::RoceData(_)));
        for p in frames {
            let saw = |d| {
                run.arrivals
                    .iter()
                    .any(|a| a.payload == p.id && a.disposition == d)
            };
            match c.rendezvous.unwrap().task {
                RendezvousTask::Cts if saw(ArrivalDisposition::Dropped) => grants_lost += 1,
                RendezvousTask::Data if saw(ArrivalDisposition::Trimmed) => chunks_trimmed += 1,
                _ => {}
            }
        }
    }
    assert_eq!((grants_lost, chunks_trimmed), (7, 10));
    // Four peers, three destinations each, two chunks per connection.
    assert_eq!(run.summary.received_bytes, 4 * 3 * 2 * (256 + 3000));

    #[cfg(feature = "test")]
    check_collective_sizing(&image);
}

#[cfg(feature = "test")]
fn check_collective_sizing(image: &SimulationImage) {
    let projected = size_default_device_plan(image).unwrap();
    assert_eq!(projected.total_device_bytes, 310_960);
    // Both plans have the same queues, stage state and event arenas.
    // Metal has two indirect dispatch words. Its spray offset is 40,
    // CUDA's is 36. The offset and the three trim limits end the params.
    #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
    {
        let mut expected = projected.clone();
        let params = &mut expected.planes[1];
        assert_eq!((params.name, params.words), ("params", 44));
        params.words -= 4;
        params.bytes -= 32;
        expected.total_device_bytes -= 32;
        let actual =
            size_cuda_plan_for_testing(image, None, Default::default(), ObservationMode::Summary)
                .unwrap();
        assert_eq!(actual, expected);
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let mut expected = projected;
        let control = &mut expected.planes[0];
        assert_eq!((control.name, control.words), ("control", 20));
        control.words += 2;
        control.bytes += 16;
        expected.total_device_bytes += 16;
        let actual =
            size_metal_plan_for_testing(image, None, Default::default(), ObservationMode::Summary)
                .unwrap();
        assert_eq!(actual, expected);
    }
}

#[test]
fn two_different_hops_on_one_path_trim_data() {
    let mut text = star(6, "FIFO", 1);
    text = text.replace(
        "edges = [[0, 6], [1, 6], [2, 6], [3, 6], [4, 6], [5, 6]]",
        "edges = [[0, 6], [1, 6], [2, 6], [3, 6], [0, 4], [0, 5]]",
    );
    for src in 1..6 {
        text += &pair(src, 0, 0, 4096, 16384);
    }
    let image = lower(&text).unwrap();
    let run = check(&image, None, ObservationMode::Full);
    let path = &image
        .flows
        .iter()
        .find(|f| f.source == NodeId(1))
        .unwrap()
        .route;
    let trims = path
        .iter()
        .skip(1)
        .filter(|link| {
            let port = image.links[link.0 as usize].source;
            let index = image.nodes[port.0 as usize].state_slot as usize;
            run.switch_states[index].queues[0]
                .trim_state()
                .unwrap()
                .trimmed_packets
                > 0
        })
        .count();
    assert_eq!(trims, 2);
    for reason in [RoceNackReason::Trimmed, RoceNackReason::TrimmedLastHop] {
        assert!(
            run.observed_packets
                .iter()
                .any(|p| matches!(p.kind,PacketKind::RoceSelectiveNack(h) if h.reason==reason))
        );
    }
    assert_eq!(run.summary.received_bytes, 5 * 16384);
}

#[track_caller]
fn invalid(image: &SimulationImage) {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 4 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        assert!(validate(image, backend).is_err(), "{backend:?}");
    }
}

#[test]
fn corrupt_checkpoints_cannot_lose_or_invent_headers() {
    let image = lower(INCAST).unwrap();
    let run = run_scalar(&image, Some(1657)).unwrap();
    let cut = checkpoint(&image, &run);
    let i = cut
        .switch_states
        .iter()
        .position(|s| !s.queues[0].trim_state().unwrap().high.is_empty())
        .unwrap();
    let first = cut.switch_states[i].queues[0].trim_state().unwrap().high[0];
    for fault in 0..5 {
        let mut bad = cut.clone();
        let queue = &mut bad.switch_states[i].queues[0];
        let Some(SwitchLinkControl::Trim(high)) = &mut queue.pfc else {
            unreachable!()
        };
        match fault {
            0 => high.high_bytes += 1,
            1 => high.config.control_capacity_bytes += 1,
            2 => {
                high.high.push_back(first);
                high.high_bytes *= 2;
            }
            3 => {
                high.high.pop_front();
                high.high_bytes = 0;
                queue.queue.push_back(first);
            }
            _ => {
                bad.initial_packets
                    .iter_mut()
                    .find(|p| p.id == first)
                    .unwrap()
                    .size_bytes = 63
            }
        }
        invalid(&bad);
    }
    let mut bad = image.clone();
    let path = &image.flows[0].route;
    for (i, link) in path.iter().enumerate() {
        let channel = bad.channels.iter_mut().find(|c| c.link == *link).unwrap();
        assert_eq!(channel.min_delay_ns, if i == 0 { 828 } else { 506 });
        if i == 1 {
            channel.min_delay_ns += 1;
        }
    }
    invalid(&bad);

    // A host can never send a shortened data packet on its first link.
    let first_link = run_scalar(&image, Some(400)).unwrap();
    let mut bad = checkpoint(&image, &first_link);
    validate(&bad, Backend::Scalar).unwrap();
    let p = bad
        .initial_packets
        .iter_mut()
        .find(|p| matches!(p.kind, PacketKind::RoceData(_)))
        .unwrap();
    let PacketKind::RoceData(h) = p.kind else {
        unreachable!()
    };
    p.kind = PacketKind::RoceTrimmed(trim::trimmed_header(h, false));
    p.size_bytes = 64;
    invalid(&bad);
}

#[test]
fn single_queue_certificates_and_partitions_report_their_limit() {
    use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
    let image = lower(INCAST).unwrap();
    for n in [1, 2] {
        let config = PartitionedConfig::cpu(n, PartitionPolicy::Lpt, CpuConfig::default());
        let error = run_partitioned(&image, None, &config, ObservationMode::Summary).unwrap_err();
        assert!(error.to_string().contains("switch.trim"));
    }
    let error =
        run_scalar_with_certificate_capture(&image, None, CaptureRequest::both()).unwrap_err();
    assert!(error.to_string().contains("switch.trim"));
}

#[test]
fn sp_checkpoint_trace_skips_the_header_in_service() {
    let image = lower(&INCAST.replace(
        "discipline = \"FIFO\"",
        "discipline = \"SP\"\npriorities = [1, 2]",
    ))
    .unwrap();
    let resumed = checkpoint(&image, &run_scalar(&image, Some(1657)).unwrap());
    let serving = resumed
        .switch_states
        .iter()
        .flat_map(|s| &s.queues)
        .filter_map(|q| q.in_service)
        .map(|id| resumed.initial_packets.iter().find(|p| p.id == id).unwrap());
    let csv = sp_transitions_csv(&[], &resumed).unwrap();
    let mut header = false;
    for packet in serving {
        let id = packet.id.0.to_string();
        header |= matches!(packet.kind, PacketKind::RoceTrimmed(_));
        assert_eq!(
            csv.lines().any(|row| {
                row.contains(",initial_in_service,") && row.split(',').nth(7) == Some(id.as_str())
            }),
            packet.kind.is_data()
        );
    }
    assert!(header && csv.contains(",initial_queued,"));
}

#[test]
fn fifo_explains_every_busy_period_including_the_high_class() {
    let image = lower(INCAST).unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let csv = fifo_transitions_csv(&run, &image).unwrap();
    for kind in [",trim,", ",enqueue_high,", ",initial_trim,"] {
        assert!(csv.contains(kind), "{kind}");
    }
    assert_eq!(
        csv.matches(",trim,").count() as u64,
        ports(&run).map(|p| p.trimmed_packets).sum::<u64>()
    );
    let resume = checkpoint(&image, &run_scalar(&image, Some(1657)).unwrap());
    let run = run_scalar_with_observations(&resume, None, ObservationMode::Full).unwrap();
    assert!(
        fifo_transitions_csv(&run, &resume)
            .unwrap()
            .contains(",initial_high,")
    );
}
