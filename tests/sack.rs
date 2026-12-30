//! The same TCP recovery and the same live options at each execution boundary.
use days::scenario::{CompileError, compile_config};
use days_executor::*;
use std::num::NonZeroUsize;

const EXAMPLE: &str = include_str!("../configs/tcp_sack.toml");

fn file_for(text: &str) -> tempfile::NamedTempFile {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    file
}

fn lower(text: &str) -> Result<SimulationImage, CompileError> {
    compile_config(file_for(text).path())
}

fn same(left: &RunResult, right: &RunResult) {
    assert_eq!(left.summary, right.summary);
    assert_eq!(
        state_digest(left, NonZeroUsize::MIN),
        state_digest(right, NonZeroUsize::MIN)
    );
    assert_eq!(left, right);
    assert_eq!(format!("{left:?}"), format!("{right:?}"));
}

fn check(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    let result = check_host(image, cut);
    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    let full = ObservationMode::Full;
    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    let device = |run: RunResult| {
        let mut expected = result.clone();
        expected.diagnostics = None;
        same(&expected, &run);
    };
    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    for streams_enabled in [true, false] {
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        device(
            run_metal_with_observations(
                image,
                cut,
                MetalConfig {
                    streams_enabled,
                    ..Default::default()
                },
                full,
            )
            .unwrap()
            .result,
        );
        #[cfg(feature = "cuda")]
        device(
            run_cuda_with_observations(
                image,
                cut,
                CudaConfig {
                    streams_enabled,
                    ..Default::default()
                },
                full,
            )
            .unwrap()
            .result,
        );
    }
    result
}

fn check_host(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    validate(image, Backend::Scalar).unwrap();
    validate(image, Backend::Cpu { workers: 4 }).unwrap();
    let full = ObservationMode::Full;
    let result = run_scalar_with_observations(image, cut, full).unwrap();
    for workers in [1, 4] {
        let config = CpuConfig {
            workers,
            ..Default::default()
        };
        same(
            &result,
            &run_cpu_with_observations(image, cut, config, full)
                .unwrap()
                .result,
        );
    }
    result
}

#[test]
fn default_still_uses_cumulative_acks() {
    let default = lower(&EXAMPLE.replace("sack = true", "")).unwrap();
    let explicit = lower(&EXAMPLE.replace("sack = true", "sack = false")).unwrap();
    assert_eq!(default, explicit);
    assert_eq!(format!("{default:?}"), format!("{explicit:?}"));
    assert_eq!(check(&default, None), check(&explicit, None));
}

#[test]
#[cfg(target_pointer_width = "64")]
fn ordinary_state_keeps_its_size() {
    assert_eq!(size_of::<Event>(), 56);
    assert_eq!(size_of::<PacketDescriptor>(), 64);
    assert_eq!(size_of::<PacketKind>(), 32);
    assert_eq!(size_of::<TcpReceivers>(), 16);
    assert_eq!(size_of::<HostState>(), 208);
    assert_eq!(size_of::<FlowGeneratorState>(), 344);
    assert_eq!(size_of::<SwitchQueueState>(), 496);
    assert_eq!(size_of::<FlowDescriptor>(), 80);
    assert_eq!(size_of::<RunResult>(), 432);
}

#[test]
fn multiple_losses_in_a_window() {
    for controller in ["Reno", "CUBIC", "DCTCP"] {
        let image = lower(&EXAMPLE.replace("Reno", controller)).unwrap();
        let result = check(&image, None);
        assert!(result.summary.dropped_packets > 1);
        assert!(
            result
                .observed_packets
                .iter()
                .any(|p| matches!(p.kind, PacketKind::TcpSackAck(h) if h.block_count > 1))
        );
        assert!(
            result
                .host_states
                .iter()
                .flat_map(|host| &host.generators)
                .all(|g| g.next_emission.status == GeneratorStatus::Finished)
        );
    }
}

fn checkpoint(image: &SimulationImage, run: &RunResult) -> SimulationImage {
    let mut next = image.clone();
    next.host_states.clone_from(&run.host_states);
    next.switch_states.clone_from(&run.switch_states);
    next.initial_packets.clone_from(&run.resident_packets);
    next.initial_events.clone_from(&run.pending_events);
    if let Some(plan) = next.spray.as_mut() {
        let cut = run.spray.as_ref().unwrap();
        plan.flows.clone_from(&cut.flows);
        plan.packet_choices.clone_from(&cut.packet_choices);
    }
    next
}

fn refuse(image: &SimulationImage, why: &str) {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 4 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        let message = validate(image, backend).unwrap_err().to_string();
        assert!(
            message.contains(why),
            "{backend:?} expected {why}, got {message}"
        );
    }
}

#[test]
fn resume_in_recovery_with_live_options() {
    let image = lower(EXAMPLE).unwrap();
    let whole = check(&image, None);
    let prefix = check(&image, Some(151_000));
    assert!(prefix.host_states.iter().flat_map(|h| &h.generators).any(
        |g| matches!(g.kind, FlowGeneratorKind::Tcp(tcp) if sack::mode(&tcp)==sack::Mode::Recovery)
    ));
    assert!(
        prefix
            .resident_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::TcpSackAck(_)))
    );
    let restart = checkpoint(&image, &prefix);
    let suffix = check(&restart, None);
    assert_eq!(whole.host_states, suffix.host_states);
    assert_eq!(whole.switch_states, suffix.switch_states);
    assert_eq!(whole.pending_events, suffix.pending_events);
    assert_eq!(whole.resident_packets, suffix.resident_packets);
    assert_eq!(
        whole.summary.received_bytes,
        prefix.summary.received_bytes + suffix.summary.received_bytes
    );

    let mut bad = restart.clone();
    for host in &mut bad.host_states {
        if let Some(table) = host.tcp_receivers.sack_mut() {
            table.live.clear();
        }
    }
    for sw in &mut bad.switch_states {
        if let Some(SwitchLinkControl::Sack(port)) = &mut sw.queues[0].pfc {
            port.live.clear();
        }
    }
    refuse(&bad, "SACK");
    let mut bad = restart.clone();
    for p in &mut bad.initial_packets {
        if let PacketKind::TcpSackAck(h) = &mut p.kind {
            h.block_count = 5;
        }
    }
    refuse(&bad, "SACK");
}

#[test]
fn malformed_scoreboard_is_refused() {
    let mut bad = lower(EXAMPLE).unwrap();
    let board = bad.host_states[0]
        .tcp_receivers
        .sack_mut()
        .unwrap()
        .senders
        .values_mut()
        .next()
        .unwrap();
    board.again = 1;
    refuse(&bad, "SACK");
}

#[test]
fn receiver_at_another_host_is_refused() {
    let start = lower(EXAMPLE).unwrap();
    let saved = checkpoint(&start, &check(&start, Some(151_000)));
    for image in [start, saved] {
        let receiver = image
            .host_states
            .iter()
            .position(|host| host.tcp_receivers.sack().is_some() && !host.tcp_receivers.is_empty())
            .unwrap();
        for other in (0..image.host_states.len()).filter(|host| *host != receiver) {
            let mut bad = image.clone();
            bad.host_states[other].tcp_receivers =
                image.host_states[receiver].tcp_receivers.clone();
            refuse(&bad, "owns TCP receiver for flow");
        }
    }
}

const SMALL: &str = include_str!("../configs/roce/plb.toml");

fn single() -> String {
    let (topology, first) = EXAMPLE.split_once("[[flow]]").unwrap();
    format!(
        "{topology}[[flow]]{}",
        first.split("[[flow]]").next().unwrap()
    )
}

#[test]
fn only_tcp_can_select_sack() {
    for value in ["true", "false"] {
        let body = &SMALL.split("[flow.traffic.swift.plb]").next().unwrap();
        let bad = format!("{body}\n[flow.traffic.tcp]\ncc_algorithm = \"Reno\"\nsack = {value}\n");
        assert!(lower(&bad).unwrap_err().to_string().contains("sack"));
        check(&lower(body).unwrap(), None);
    }
    let bad = single().replace("sack = true", "sack = 1");
    assert!(lower(&bad).is_err());
    let credit = single()
        .replace("[link]", "[link]\nmode = \"Credit\"")
        .replace(
            "[[flow]]",
            "[link.credit]\ninitial_credits = 4\nunit_bytes = 1000\ncoalesce_units = 2\n\n[[flow]]",
        );
    assert!(lower(&credit).unwrap_err().to_string().contains("SACK"));
    check(&lower(&credit.replace("sack = true", "")).unwrap(), None);
}

#[test]
fn partition_and_manifest_need_ordinary_tcp() {
    use days::scenario::{compile_config_with_ecmp_manifest, compile_config_with_witnesses};
    use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
    let tcp = single();
    let text = format!(
        "{}[[flow]]{}\n[routing]\npolicy = \"FatTreeEcmp\"\n",
        SMALL.split("[[flow]]").next().unwrap(),
        tcp.split_once("[[flow]]").unwrap().1
    );
    let sack = file_for(&text);
    let plain = file_for(&text.replace("sack = true", ""));
    assert!(
        compile_config_with_ecmp_manifest(sack.path())
            .unwrap_err()
            .to_string()
            .contains("SACK")
    );
    assert!(
        compile_config_with_witnesses(sack.path())
            .unwrap_err()
            .to_string()
            .contains("SACK")
    );
    compile_config_with_witnesses(plain.path()).unwrap();
    let (plain, _) = compile_config_with_ecmp_manifest(plain.path()).unwrap();
    let sack = compile_config(sack.path()).unwrap();
    for n in [1, 2] {
        let mut config = PartitionedConfig::cpu(
            n,
            PartitionPolicy::Lpt,
            CpuConfig {
                workers: 1,
                ..Default::default()
            },
        );
        config.round_records = true;
        let run = |image: &SimulationImage| {
            run_partitioned(image, None, &config, ObservationMode::Summary)
        };
        assert!(run(&sack).unwrap_err().to_string().contains("SACK"));
        run(&plain).unwrap();
        #[cfg(feature = "cuda")]
        if n == 1 {
            config.kinds = vec![days_executor::partition::PartitionKind::Cuda {
                config: CudaConfig::default(),
            }];
            let run = |image: &SimulationImage| {
                run_partitioned(image, None, &config, ObservationMode::Summary)
            };
            assert!(run(&sack).unwrap_err().to_string().contains("SACK"));
            run(&plain).unwrap();
        }
    }
}

#[test]
fn host_can_mix_device_mechanisms() {
    let swift = SMALL.split("[flow.traffic.swift.plb]").next().unwrap();
    let hpcc = include_str!("../configs/roce/hpcc_int.toml")
        .split("[[flow]]")
        .nth(1)
        .unwrap()
        .replace("200000", "12000")
        .replace("[[0, 1]]", "[[0, 5]]");
    let selective = include_str!("../configs/roce/roce_gbn_lossy.toml")
        .split("[[flow]]")
        .nth(1)
        .unwrap()
        .replace("size = 200000", "size = 8000")
        .replace("[[2, 0]]", "[[0, 5]]")
        + "recovery = \"selective\"\nreorder_packets = 32\nretry_limit = 20\n";
    let tcp = single()
        .split_once("[[flow]]")
        .unwrap()
        .1
        .replace("[[0, 4]]", "[[1, 6]]")
        .replace("100_000", "24000");
    let top = SMALL.split("[[flow]]").next().unwrap();
    for (name, neighbor) in [
        ("PLB", SMALL.to_string()),
        ("Swift", swift.to_string()),
        ("HPCC", format!("{top}[[flow]]{hpcc}")),
        ("selective RoCE", format!("{top}[[flow]]{selective}")),
    ] {
        let mixed = format!("{neighbor}\n[[flow]]{tcp}");
        let image = lower(&mixed).unwrap();
        for backend in [Backend::Metal, Backend::Cuda] {
            let error = validate(&image, backend).unwrap_err().to_string();
            assert!(error.contains("SACK") && error.contains(name), "{error}");
        }
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let error = run_metal(&image, None, MetalConfig::default())
                .unwrap_err()
                .to_string();
            assert!(error.contains("SACK") && error.contains(name), "{error}");
        }
        #[cfg(feature = "cuda")]
        {
            let error = run_cuda(&image, None, CudaConfig::default())
                .unwrap_err()
                .to_string();
            assert!(error.contains("SACK") && error.contains(name), "{error}");
        }
        check_host(&image, None);
        check(&lower(&mixed.replace("sack = true", "")).unwrap(), None);
    }
}

#[cfg(feature = "viz")]
#[test]
fn no_viewer_for_sack() {
    use days_executor::viz::{self, VizObserver};
    let sack = lower(&single()).unwrap();
    let plain = lower(&single().replace("sack = true", "")).unwrap();
    let (tap, _rx) = VizObserver::channel(vec![], 128);
    let mut tap = tap.with_host_headroom(16 << 20);
    let cpu = CpuConfig {
        workers: 1,
        ..Default::default()
    };
    let err = viz::run_cpu(&sack, None, cpu, Some(&mut tap)).unwrap_err();
    assert!(err.to_string().contains("SACK"));
    viz::run_cpu(&plain, None, cpu, Some(&mut tap)).unwrap();
    viz::run_cpu(&sack, None, cpu, None).unwrap();
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let (tap, _rx) = VizObserver::channel(vec![], 128);
        let mut tap = tap.with_host_headroom(16 << 20);
        let err = viz::run_metal(&sack, None, MetalConfig::default(), Some(&mut tap)).unwrap_err();
        assert!(err.to_string().contains("SACK"));
        viz::run_metal(&plain, None, MetalConfig::default(), Some(&mut tap)).unwrap();
        viz::run_metal(&sack, None, MetalConfig::default(), None).unwrap();
    }
}

#[test]
fn non_tcp_certificates_keep_the_wire_kind_and_live_ranges() {
    let image = lower(EXAMPLE).unwrap();
    let cut = Some(151_000);
    let (result, capture) =
        run_scalar_with_certificate_capture(&image, cut, CaptureRequest::taildrop_only()).unwrap();
    let csv = taildrop_transitions_csv(&capture, &result, &image).unwrap();
    assert!(csv.contains(",tcp_sack_ack,"));
    let (witnessed, witness) = run_scalar_with_witnesses(&image, cut).unwrap();
    same(&result, &witnessed);
    let rows = &witness.transport.sack;
    assert!(rows.lines().all(|row| row.split(',').count() == 12));
    for k in [",sender,", ",receiver,", ",ack,"] {
        assert!(
            rows.lines()
                .any(|l| l.starts_with("final,") && l.contains(k)),
            "{k}"
        );
    }
    assert!(witness.packets.contains(",tcp_sack_ack,"));
    let (_, plain) =
        run_scalar_with_witnesses(&lower(&EXAMPLE.replace("sack = true", "")).unwrap(), cut)
            .unwrap();
    assert!(plain.transport.sack.is_empty());
}

#[path = "sack/examples.rs"]
mod examples;

#[path = "sack/traffic.rs"]
mod traffic;
