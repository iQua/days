use super::*;

const MARK: &str = r#"
ecn_capacity_bytes = 32000
ecn = { kmin_bytes = 4000, kmax_bytes = 8000, pmax = 1 }
ecn_mark = "departure"
"#;
const FAT: &str = r#"
seed = 23
duration = 0.002
[topology]
category = "FatTree"
[topology.fat_tree]
k = 4
hosts_per_edge = 1
[switch]
port_rate = 100000000000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"
"#;
const SPRAY: &str = r#"
[routing]
policy = "Spray"
spray = "feedback"
entropy_count = 16
hold_ns = 10000
saturated_pct = 67
"#;
const LINK: &str = "\n[link]\npropagation_ns = 100\n";

fn pair(src: usize, dst: usize, size: u64) -> String {
    PAIR.replace("[[0, 1]]", &format!("[[{src}, {dst}]]"))
        .replace("9000", &size.to_string())
        .replace("retry_limit = 7", "retry_limit = 1000")
        .replace("timeout_ns = 20000", "timeout_ns = 100000")
}

fn complete(image: &SimulationImage, bytes: u128) -> RunResult {
    let result = check(image, None);
    for host in &result.host_states {
        for g in &host.generators {
            assert_eq!(
                g.next_emission.status,
                GeneratorStatus::Finished,
                "{:?}",
                g.flow
            );
        }
    }
    assert_eq!(result.summary.received_bytes, bytes);
    result
}

fn incast(trim: bool) -> String {
    let hosts: Vec<_> = (0..=16).collect();
    let edges: Vec<_> = hosts.iter().map(|&i| [i, 17]).collect();
    let mut s = format!(
        r#"
seed = 17
duration = 0.005
edges = {edges:?}
hosts = {hosts:?}
[switch]
port_rate = 100000000000
capacity = 128
discipline = "FIFO"
drop = "TailDrop"
{MARK}{}{LINK}"#,
        if trim { TRIM } else { "" }
    );
    for i in 0..16 {
        s += &pair(i, 16, 24001);
    }
    s
}

#[test]
fn sixteen_senders_with_trimming_or_timeout_recovery() {
    for trim in [true, false] {
        let image = lower(&incast(trim)).unwrap();
        let r = complete(&image, 16 * 24001);
        assert!(
            r.observed_packets
                .iter()
                .any(|p| matches!(p.kind,PacketKind::RoceData(h) if h.retransmission))
        );
        assert_eq!(
            r.observed_packets
                .iter()
                .any(|p| matches!(p.kind, PacketKind::RoceSelectiveNack(_))),
            trim
        );
        assert!(
            r.observed_packets.iter().any(
                |p| matches!(p.kind,PacketKind::RoceNsccAck(h) if h.ce_echo() && h.departed())
            )
        );
        assert_eq!(r.summary.dropped_packets != 0, !trim);
    }
}

#[test]
fn spray_keeps_the_choice_and_mark_on_each_kind_of_feedback() {
    for mark in [MARK.to_owned(), MARK.replace("departure", "arrival")] {
        let mut text = format!("{FAT}{mark}{TRIM}{LINK}{SPRAY}");
        for src in 0..5 {
            text += &pair(src, 7, 44017);
        }
        let image = lower(&text).unwrap();
        let done = complete(&image, 5 * 44017);
        assert!(
            done.observed_packets
                .iter()
                .any(|p| matches!(p.kind,PacketKind::RoceNsccAck(h) if h.ce_echo()))
        );
        assert!(
            done.observed_packets
                .iter()
                .any(|p| matches!(p.kind, PacketKind::RoceSelectiveNack(_)))
        );
        let t = (1..=80)
            .map(|i| i * 200)
            .find(|&t| {
                run_scalar(&image, Some(t))
                    .unwrap()
                    .resident_packets
                    .iter()
                    .any(|p| matches!(p.kind,PacketKind::RoceNsccAck(h) if h.departed()))
            })
            .unwrap();
        let part = check(&image, Some(t));
        let resumed = check(&checkpoint(&image, &part), None);
        assert_eq!(resumed.host_states, done.host_states);
        assert_eq!(resumed.switch_states, done.switch_states);
        let before = part.spray.unwrap();
        let after = resumed.spray.unwrap();
        let whole = done.spray.unwrap();
        assert_eq!(after.flows, whole.flows);
        assert_eq!(after.packet_choices, whole.packet_choices);
        let mut observed = before.observed_choices;
        observed.extend(after.observed_choices);
        observed.sort_unstable_by_key(|c| c.payload);
        observed.dedup();
        assert_eq!(observed, whole.observed_choices);
    }
}

#[test]
fn pfc_pauses_data_while_nscc_acks_use_their_own_priority() {
    let text = BASE
        .replace("0.001", "0.02")
        .replace("100000000000", "1000000000")
        .replace("capacity = 32", "capacity = 128")
        + r#"
mode = "Pfc"
[link.pfc]
host_links = true
buffer_capacity = [0, 32000, 0, 0, 0, 0, 0, 0]
xoff = [0, 4000, 0, 0, 0, 0, 0, 0]
xon = [0, 2000, 0, 0, 0, 0, 0, 0]
"# + &pair(0, 1, 20000)
        + &pair(2, 1, 20000);
    let image = lower(
        &text
            .replace("= 12000", "= 180000")
            .replace("timeout_ns = 100000\n", "timeout_ns = 800000\n"),
    )
    .unwrap();
    complete(&image, 40000);
    let r = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let records = r.diagnostics.unwrap().mechanism_transitions;
    for action in [PfcControlAction::Pause, PfcControlAction::Resume] {
        assert!(records.iter().any(|r|matches!(r,MechanismTransitionRecord::PfcControl(c) if c.action == action && c.priority == 1)));
    }
}

#[test]
fn explicit_and_generated_pairs_share_a_host_with_dcqcn_and_line_rate() {
    let flows = pair(0, 5, 12001)
        .replace("[[flow]]", "[[flow_set]]")
        .replace("[flow.traffic", "[flow_set.traffic")
        .replace("graph = [[0, 5]]", "flow_count = 5");
    let nscc = pair(0, 5, 12001);
    let plain = nscc
        .split("[flow.traffic.nscc]")
        .next()
        .unwrap()
        .replace("nscc", "none");
    let other = plain.replace("none", "dcqcn")
        + r#"
[flow.traffic.dcqcn]
rate_gbps = 100.0
min_rate_gbps = 1.0
max_rate_gbps = 100.0
g = 0.00390625
ai_rate_gbps = 0.5
hai_rate_gbps = 5.0
rp_timer_ns = 50000
"#;
    let refused = format!("{FAT}{MARK}{TRIM}{LINK}{flows}{nscc}{plain}{other}");
    assert!(lower(&refused).unwrap_err().to_string().contains("DCQCN"));
    let text = refused.replace(TRIM, "");
    let image = lower(&text).unwrap();
    let run = complete(&image, 8 * 12001);
    assert_eq!(
        run.host_states
            .iter()
            .filter_map(HostState::nscc)
            .map(|t| t.senders.len())
            .sum::<usize>(),
        6
    );
    let err = lower(&text.replace(
        "[flow_set.traffic.nscc]\nbase_rtt_ns = 12000",
        "[flow_set.traffic.nscc]\nbase_rtt_ns = 0",
    ))
    .unwrap_err();
    assert!(err.to_string().contains("flow_set.traffic.nscc"), "{err}");
}

#[test]
fn ring_all_reduce_with_and_without_clear_to_send_starts_each_controller_at_release() {
    for grant in [
        "",
        "[collective.rendezvous]\ncts_bytes = 80\ncts_priority = 4\n",
    ] {
        let traffic = PAIR
            .split_once("[flow.traffic]")
            .unwrap()
            .1
            .replace("[flow.traffic", "[collective.traffic")
            .replace("9000", "24000")
            .replace("timeout_ns = 20000", "timeout_ns = 100000");
        let text = format!(
            r#"{BASE}{TRIM}
[[compute]]
name = "start"
hosts = [0,1,2]
duration_ns = 1000
[[collective]]
name = "exchange"
after = "start"
collective_type = "RingAllReduce"
flow_type = "RoCE"
flow_count = 3
sources = [0,1,2]
sinks = [1,2,0]
{grant}
[collective.traffic]
{traffic}"#
        );
        let image = lower(&text).unwrap();
        let opened = check(&image, Some(1001));
        let mut released = 0;
        let mut blocked = 0;
        for t in opened.host_states.iter().filter_map(HostState::nscc) {
            for c in t.senders.values() {
                match c.state.last_adjust_ns {
                    1000 => {
                        assert_eq!(c.state.last_dec_ns, 1000);
                        released += 1;
                    }
                    0 => blocked += 1,
                    _ => panic!(),
                }
            }
        }
        assert_eq!(released, if grant.is_empty() { 3 } else { 12 });
        assert!(blocked >= 9);
        let done = complete(
            &image,
            12 * 8000 + if grant.is_empty() { 0 } else { 12 * 80 },
        );
        assert_eq!(
            check(&checkpoint(&image, &opened), None).host_states,
            done.host_states
        );
        let err = lower(&text.replace("= 12000", "= 0")).unwrap_err();
        assert!(err.to_string().contains("collective.traffic.nscc"), "{err}");
    }
}

fn file_for(text: &str) -> tempfile::NamedTempFile {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    file
}

#[test]
fn ecmp_can_route_nscc_even_though_the_manifest_cannot_encode_it() {
    use days::scenario::{compile_config_with_ecmp_manifest, compile_config_with_witnesses};
    let ecmp = format!(
        "{FAT}{LINK}\n[routing]\npolicy = \"FatTreeEcmp\"\n{}",
        pair(0, 5, 12001)
    );
    let text = ecmp
        .split("[flow.traffic.nscc]")
        .next()
        .unwrap()
        .replace("nscc", "none");
    let plain = file_for(&text);
    let nscc = file_for(&ecmp);
    assert!(
        compile_config_with_ecmp_manifest(nscc.path())
            .unwrap_err()
            .to_string()
            .contains("NSCC")
    );
    assert!(
        compile_config_with_witnesses(nscc.path())
            .unwrap_err()
            .to_string()
            .contains("NSCC")
    );
    complete(&compile_config(nscc.path()).unwrap(), 12001);
    compile_config_with_witnesses(plain.path()).unwrap();
    let (image, _) = compile_config_with_ecmp_manifest(plain.path()).unwrap();
    run_scalar_with_certificate_capture(&image, None, CaptureRequest::ecmp_only()).unwrap();
    complete(&image, 12001);
}

#[test]
fn link_credits_still_run_plain_selective_pairs() {
    let credit = r#"
mode = "Credit"
[link.credit]
initial_credits = 32
unit_bytes = 1000
coalesce_units = 2
"#;
    let text = format!("{BASE}{credit}{PAIR}");
    let error = lower(&text).unwrap_err().to_string();
    assert!(
        error.contains("NSCC") && error.contains("credit"),
        "{error}"
    );
    let plain = text
        .split("[flow.traffic.nscc]")
        .next()
        .unwrap()
        .replace("nscc", "none");
    complete(&lower(&plain).unwrap(), 9000);
}

#[test]
fn partition_frames_preserve_the_ack_words_and_endpoint_state() {
    use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
    let image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let config = PartitionedConfig::cpu(
        2,
        PartitionPolicy::Lpt,
        CpuConfig {
            workers: 1,
            ..Default::default()
        },
    );
    for mode in [ObservationMode::Summary, ObservationMode::Full] {
        for cut in [Some(5500), None] {
            let scalar = run_scalar_with_observations(&image, cut, mode).unwrap();
            let run = run_partitioned(&image, cut, &config, mode).unwrap();
            assert!(run.totals.cross_records > 0);
            let result = run.result.into_run_result(&image).unwrap();
            same(&scalar, &result);
        }
    }
    #[cfg(feature = "cuda")]
    {
        let plan = |n| {
            let map = days_executor::partition::PartitionMap::compute(
                &image,
                n,
                PartitionPolicy::Lpt,
                None,
            )
            .unwrap();
            cuda_device_plans(
                &image,
                None,
                CudaConfig::default(),
                ObservationMode::Summary,
                &map,
                &vec![0; n],
            )
        };
        let err = plan(2).unwrap_err().to_string();
        assert!(err.contains("selective") && err.contains("NSCC"), "{err}");
        // A one-device sizing request describes ordinary, direct CUDA execution.
        plan(1).unwrap();
        let mut gpu = config;
        gpu.kinds[0] = days_executor::partition::PartitionKind::Cuda {
            config: CudaConfig::default(),
        };
        let plain = lower(include_str!("../../configs/roce/roce_gbn_lossy.toml")).unwrap();
        for partitions in [2, 1] {
            gpu.kinds.truncate(partitions);
            let run =
                |i: &SimulationImage| run_partitioned(i, None, &gpu, ObservationMode::Summary);
            let err = run(&image).unwrap_err().to_string();
            assert!(err.contains("selective") && err.contains("NSCC"), "{err}");
            run(&plain).unwrap();
        }
    }
}

#[test]
fn other_host_controllers_run_beside_nscc_but_devices_name_the_incompatible_pair() {
    let plb = include_str!("../../configs/roce/plb.toml");
    let swift = plb.split("[flow.traffic.swift.plb]").next().unwrap();
    let top = plb.split("[[flow]]").next().unwrap();
    let tcp = include_str!("../../configs/tcp_sack.toml")
        .split("[[flow]]")
        .nth(1)
        .unwrap()
        .replace("100_000", "8000");
    let sack = format!("{top}[[flow]]{tcp}");
    for (name, neighbor) in [("Swift", swift), ("PLB", plb), ("SACK", &sack)] {
        let image = lower(&format!("{neighbor}\n{}", pair(0, 6, 8000))).unwrap();
        for backend in [Backend::Metal, Backend::Cuda] {
            let err = validate(&image, backend).unwrap_err().to_string();
            assert!(err.contains(name) && err.contains("NSCC"), "{err}");
        }
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let err = run_metal(&image, None, MetalConfig::default())
                .unwrap_err()
                .to_string();
            assert!(err.contains(name) && err.contains("NSCC"), "{err}");
        }
        #[cfg(feature = "cuda")]
        {
            let err = run_cuda(&image, None, CudaConfig::default())
                .unwrap_err()
                .to_string();
            assert!(err.contains(name) && err.contains("NSCC"), "{err}");
        }
        for mode in [ObservationMode::Summary, ObservationMode::Full] {
            let expected = run_scalar_with_observations(&image, None, mode).unwrap();
            for workers in [1, 4] {
                same(
                    &expected,
                    &run_cpu_with_observations(
                        &image,
                        None,
                        CpuConfig {
                            workers,
                            ..Default::default()
                        },
                        mode,
                    )
                    .unwrap()
                    .result,
                );
            }
            assert!(
                expected
                    .host_states
                    .iter()
                    .flat_map(|h| &h.generators)
                    .all(|g| g.next_emission.status == GeneratorStatus::Finished)
            );
        }
        check(&lower(neighbor).unwrap(), None);
    }
}

#[test]
fn the_existing_hpcc_exclusion_names_the_selective_nscc_pair() {
    let hpcc = include_str!("../../configs/roce/hpcc_int.toml")
        .split("[[flow]]")
        .nth(1)
        .unwrap()
        .replace("200000", "8000");
    let plain = format!("{BASE}[[flow]]{hpcc}");
    let err = lower(&format!("{plain}{}", pair(2, 1, 8000)))
        .unwrap_err()
        .to_string();
    assert!(err.contains("HPCC") && err.contains("NSCC"), "{err}");
    complete(&lower(&plain).unwrap(), 8 * (1000 + 3 * 8));
}

#[cfg(feature = "viz")]
#[test]
fn untrimmed_observation_keeps_the_same_controller_state() {
    use days_executor::viz::{self, VizObserver};
    let image = lower(&format!("{BASE}{PAIR}")).unwrap();
    let expected = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    let (tap, _rx) = VizObserver::channel(vec![], 128);
    let mut tap = tap.with_host_headroom(16 << 20);
    let config = CpuConfig {
        workers: 1,
        ..Default::default()
    };
    same(
        &expected,
        &viz::run_cpu(&image, None, config, Some(&mut tap))
            .unwrap()
            .result,
    );
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let (tap, _rx) = VizObserver::channel(vec![], 128);
        let mut tap = tap.with_host_headroom(16 << 20);
        same(
            &expected,
            &viz::run_metal(&image, None, MetalConfig::default(), Some(&mut tap))
                .unwrap()
                .result,
        );
    }
}

#[test]
fn documented_incast_changes_only_trimming_and_controller() {
    let trimmed = include_str!("../../configs/roce/nscc.toml");
    let untrimmed = trimmed.replace("[switch.trim]\ntrimmed_capacity_bytes = 4096\n", "");
    let dcqcn = untrimmed.replace("congestion_control = \"nscc\"", "congestion_control = \"dcqcn\"")
        .replace("[flow.traffic.nscc]\nbase_rtt_ns = 5400\ntarget_qdelay_ns = 4000\nqa_threshold_ns = 21600",
            "[flow.traffic.dcqcn]\nmax_rate_gbps = 100.0");
    let mut measurements = Vec::new();
    for (name, text) in [
        ("nscc_trim", trimmed),
        ("nscc", untrimmed.as_str()),
        ("dcqcn", dcqcn.as_str()),
    ] {
        let image = lower(text).unwrap();
        assert_eq!(image.trim_config().is_some(), name == "nscc_trim");
        assert_eq!(image.has_nscc(), name != "dcqcn");
        let run = complete(&image, 3 * 128000);
        let mut done = [None; 3];
        for a in &run.arrivals {
            if a.disposition != ArrivalDisposition::Feedback {
                continue;
            }
            let packet = run
                .observed_packets
                .iter()
                .find(|p| p.id == a.payload)
                .unwrap();
            let through_end = match packet.kind {
                PacketKind::RoceNsccAck(h) => h.expected_ord == 32,
                PacketKind::RoceSelectiveAck(h) => h.acknowledgment == 128000,
                _ => false,
            };
            if through_end {
                done[packet.flow.0 as usize].get_or_insert(a.time_ns);
            }
        }
        let time = done.map(Option::unwrap).into_iter().max().unwrap();
        let nacks = run
            .observed_packets
            .iter()
            .filter(|p| matches!(p.kind, PacketKind::RoceSelectiveNack(_)))
            .count();
        let repairs = run
            .observed_packets
            .iter()
            .filter(|p| matches!(p.kind,PacketKind::RoceData(h) if h.retransmission))
            .count();
        eprintln!(
            "{name} all_ack_ns={time} first_completions={done:?} nacks={nacks} repairs={repairs} {:?}",
            run.summary
        );
        assert_eq!(nacks != 0, name == "nscc_trim");
        measurements.push((time, nacks, repairs, run.summary.dropped_packets));
    }
    assert_eq!(
        measurements,
        [
            (115642, 49, 49, 0),
            (192408, 0, 50, 50),
            (130761, 0, 58, 58)
        ]
    );
}

#[test]
#[cfg(all(
    feature = "test",
    any(
        feature = "cuda",
        feature = "cuda-planner-test",
        all(feature = "metal", target_vendor = "apple")
    )
))]
fn device_plan_counts_the_controller_only_on_its_pair_and_excludes_spray_words() {
    let one = pair(0, 5, 12001);
    let ordinary = pair(1, 5, 12001)
        .split("[flow.traffic.nscc]")
        .next()
        .unwrap()
        .replace("nscc", "none");
    for routing in ["", SPRAY] {
        let image = lower(&format!("{FAT}{LINK}{routing}{one}{ordinary}")).unwrap();
        let verify = |plan: MechanismPlaneWords| {
            assert_eq!(plan.roce_receiver_rows, 2);
            // Both selective pairs own three two-word bitmaps. Only one
            // also has an RX count, a controller and two more bitmaps.
            assert_eq!(
                plan.roce_region_words,
                2 * (8 + 12 + 3 * 2) + 1 + 9 + 16 + 2 * 2
            );
        };
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        verify(mechanism_plane_words_metal_for_testing(&image, MetalConfig::default()).unwrap());
        #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
        verify(mechanism_plane_words_cuda_for_testing(&image, CudaConfig::default()).unwrap());
    }
}
