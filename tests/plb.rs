//! A Swift pair can keep a label while its neighbors spray or follow fixed routes.
use days::scenario::{CompileError, compile_config};
use days_executor::plb::{PlbPair, feedback_key, label_of, path_of_label};
use days_executor::*;
use std::num::NonZeroUsize;

const EXAMPLE: &str = include_str!("../configs/roce/plb.toml");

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
}

fn check(image: &SimulationImage, cut: Option<u64>) -> RunResult {
    let full = ObservationMode::Full;
    validate(image, Backend::Scalar).unwrap();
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
    #[cfg(any(all(feature = "metal", target_vendor = "apple"), feature = "cuda"))]
    let device = |run: RunResult| {
        if let (Some(reference), Some(actual)) = (&result.spray, &run.spray) {
            assert_eq!(reference.flows, actual.flows, "device path state");
        }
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

fn fixed() -> String {
    EXAMPLE.replace("attempt_threshold = 2", "attempt_threshold = 4294967295")
}

fn rail(text: &str) -> String {
    let rail = include_str!("accept/Spray.toml");
    let fabric = rail.split_once("[routing]").unwrap().0;
    format!(
        "{fabric}\n[switch]\ncapacity = 64\ndiscipline = \"FIFO\"\ndrop = \"TailDrop\"\n\n[[flow]]{}",
        text.split_once("[[flow]]")
            .unwrap()
            .1
            .replace("[[0, 5]]", "[[0, 1]]")
    )
}

#[test]
fn fixed_label_on_every_frame_and_its_reply() {
    for text in [fixed(), rail(&fixed())] {
        let image = lower(&text).unwrap();
        let run = check(&image, None);
        let plan = image.spray.as_deref().unwrap();
        let source = &image.host_states[0].generators[0];
        let row = &plan.flows[0];
        let pair = PlbPair {
            seed: image.seed,
            data_key: spray::flow_key(image.seed, source.rng_state, 0, 0, row.dst_slot.into()),
            feedback_key: feedback_key(image.seed, source.rng_state, 0, row.dst_slot.into()),
            src_slot: 0,
            dst_slot: row.dst_slot,
        };
        let first = label_of(image.seed, pair.data_key, 0);
        let choices = &run.spray.as_deref().unwrap().observed_choices;
        assert_eq!(run.summary.received_bytes, 32000);
        assert_eq!(choices.len(), 64);
        assert!(run.spray.as_deref().unwrap().packet_choices.is_empty());
        for packet in &run.observed_packets {
            let reply = match packet.kind {
                PacketKind::SwiftData(_) => false,
                PacketKind::SwiftAck(_) => true,
                other => panic!("unexpected packet {other:?}"),
            };
            assert_eq!(
                choices
                    .iter()
                    .find(|c| c.payload == packet.id)
                    .unwrap()
                    .value,
                first
            );
            let path = path_of_label(&plan.fabric, pair, reply, first).unwrap();
            let route = observed_route(&image.flows, Some((image.seed, plan)), &run, packet);
            assert_eq!(&*route, &path.links[..path.len as usize]);
        }
    }
}

#[test]
#[cfg(target_pointer_width = "64")]
fn path_storage_stays_within_its_existing_size() {
    assert_eq!(size_of::<SprayFlowState>(), 128);
    assert_eq!(size_of::<SprayImage>(), 280);
    assert_eq!(size_of::<SprayRunState>(), 96);
    assert_eq!(size_of::<RunResult>(), 432);
    assert_eq!(size_of::<FlowGeneratorState>(), 344);
    assert_eq!(size_of::<PacketDescriptor>(), 64);
    assert_eq!(size_of::<Event>(), 56);
}

fn ordinary_swift() -> &'static str {
    EXAMPLE.split_once("[flow.traffic.swift.plb]").unwrap().0
}

fn dcqcn(selective: bool) -> String {
    let input = include_str!("../configs/roce/roce_gbn_lossy.toml");
    let body = input
        .split("[[flow]]")
        .nth(1)
        .unwrap()
        .replace("size = 200000", "size = 8000")
        .replace(
            "retransmit_timeout_ns = 1000000",
            "retransmit_timeout_ns = 100000",
        );
    let mut result = format!("\n[[flow]]{body}");
    if selective {
        result = result.replace("[[2, 0]]", "[[0, 6]]");
        result += "recovery = \"selective\"\nreorder_packets = 32\nretry_limit = 20\n";
    }
    result
}

fn mixed() -> String {
    let mut text = EXAMPLE.to_owned();
    let plain = ordinary_swift().split_once("[[flow]]").unwrap().1;
    text += &format!("\n[[flow]]{}", plain.replace("[[0, 5]]", "[[0, 3]]"));
    let traffic = plain.split_once("[flow.traffic.roce]").unwrap().0;
    text += &format!(
        "\n[[flow]]{}[flow.traffic.tcp]\ncc_algorithm = \"Reno\"\n",
        traffic
            .replace("RoCE", "TCP")
            .replace("[[0, 5]]", "[[1, 5]]")
    );
    text += &dcqcn(false);
    text += &dcqcn(true);
    text
}

#[test]
fn static_neighbors_keep_their_actual_routes() {
    let via_rails =
        rail(&mixed()).replace("gpus = 2", "gpus = 8") + "\n[routing]\npolicy = \"SimAiEcmp\"\n";
    for text in [
        mixed(),
        mixed() + "\n[routing]\npolicy = \"FatTreeEcmp\"\n",
        via_rails,
    ] {
        let image = lower(&text).unwrap();
        let plan = image.spray.as_deref().unwrap();
        let run = check(&image, None);
        assert_eq!(run.summary.received_bytes, 3 * 32000 + 2 * 8000);
        let labelled = image
            .flows
            .iter()
            .find(|f| plan.flows[f.id.0 as usize].plb.is_some())
            .unwrap()
            .id;
        let state = &run.spray.as_ref().unwrap().flows[labelled.0 as usize];
        assert!(state.plb.as_ref().unwrap().state.moves > 0);
        let choices = &run.spray.as_deref().unwrap().observed_choices;
        assert_eq!(choices.len(), 64);
        for p in &run.observed_packets {
            if p.flow == labelled {
                assert!(choices.iter().any(|c| c.payload == p.id));
            } else {
                let f = &image.flows[p.flow.0 as usize];
                let route = observed_route(&image.flows, Some((image.seed, plan)), &run, p);
                let expected = if p.kind.travels_forward() {
                    &f.route
                } else {
                    &f.reverse_route
                };
                assert_eq!(&*route, expected);
            }
        }
    }
}

#[test]
fn a_label_and_a_feedback_fifo_can_share_one_sender() {
    let routing = "\n[routing]\npolicy = \"Spray\"\nspray = \"feedback\"\nentropy_count = 8\nhold_ns = 2000\nsaturated_pct = 80\n";
    let text = fixed() + &dcqcn(true) + routing;
    let image = lower(&text).unwrap();
    let run = check(&image, None);
    let rows = &run.spray.as_deref().unwrap().flows;
    assert_eq!(run.summary.received_bytes, 40000);
    assert_eq!(rows.iter().filter(|row| row.feedback.is_some()).count(), 1);
    let plain = ordinary_swift();
    let neighbor = plain.split_once("[[flow]]").unwrap().1;
    rejects(
        &(plain.to_owned() + routing),
        "Swift under Spray requires PLB",
    );
    rejects(
        &format!("{EXAMPLE}\n[[flow]]{neighbor}{routing}"),
        "Swift under Spray requires PLB",
    );
    rejects(
        &(fixed() + &dcqcn(false) + routing),
        "requires selective recovery",
    );
}

fn file_for(text: &str) -> tempfile::NamedTempFile {
    let file = tempfile::NamedTempFile::new().unwrap();
    std::fs::write(file.path(), text).unwrap();
    file
}

fn rejects(text: &str, why: &str) {
    let message = lower(text).unwrap_err().to_string();
    assert!(message.contains(why), "expected {why:?} in {message}");
}

#[test]
fn named_refusals_are_local_to_the_option() {
    let before = ordinary_swift();
    let credit = |s: &str| {
        s.replace("[link]", "[link]\nmode = \"Credit\"").replace(
            "[[flow]]",
            "[link.credit]\ninitial_credits = 4\nunit_bytes = 1000\ncoalesce_units = 2\n\n[[flow]]",
        )
    };
    let simple = |s: &str| {
        format!(
            "seed = 42\nduration = 0.001\nedges = [[0, 5]]\nhosts = [0, 5]\n[switch]{}",
            s.split_once("[switch]").unwrap().1
        )
    };
    rejects(&credit(EXAMPLE), "PLB does not support link credits");
    rejects(&simple(EXAMPLE), "PLB requires a canonical fat tree");
    rejects(
        &(fixed() + "\n[routing]\npolicy = \"Adaptive\"\n"),
        "PLB does not support Adaptive",
    );
    rejects(
        &EXAMPLE.replace("\"swift\"", "\"none\""),
        "PLB requires Swift",
    );
    rejects(
        &EXAMPLE.replace("ack_every_packets = 1", "ack_every_packets = 2"),
        "ack_every_packets",
    );
    for s in [
        credit(before),
        simple(before),
        fixed() + "\n[routing]\npolicy = \"ShortestPath\"\n",
    ] {
        let image = lower(&s).unwrap();
        assert_eq!(check(&image, None).summary.received_bytes, 32000);
    }
}

#[test]
fn both_partitions_and_the_ecmp_manifest_check_the_flow() {
    use days::scenario::{compile_config_with_ecmp_manifest, compile_config_with_witnesses};
    use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
    let ecmp = "\n[routing]\npolicy = \"FatTreeEcmp\"\n";
    let plb = file_for(&(fixed() + ecmp));
    let plain = file_for(&(ordinary_swift().to_owned() + ecmp));
    let err = compile_config_with_ecmp_manifest(plb.path()).unwrap_err();
    assert!(err.to_string().contains("PLB"));
    let err = compile_config_with_witnesses(plb.path()).unwrap_err();
    assert!(err.to_string().contains("PLB"));
    compile_config_with_witnesses(plain.path()).unwrap();
    let (plain, _) = compile_config_with_ecmp_manifest(plain.path()).unwrap();
    let plb = compile_config(plb.path()).unwrap();
    let err = run_scalar_with_witnesses(&plb, None).expect_err("fixed-route witness");
    assert!(err.to_string().contains("PLB"));
    run_scalar_with_witnesses(&plain, None).unwrap();
    for n in [1, 2] {
        let config = PartitionedConfig::cpu(
            n,
            PartitionPolicy::Lpt,
            CpuConfig {
                workers: 1,
                ..Default::default()
            },
        );
        let run = |image: &SimulationImage| {
            run_partitioned(image, None, &config, ObservationMode::Summary)
        };
        assert!(run(&plb).unwrap_err().to_string().contains("PLB"));
        run(&plain).unwrap();
    }
}

#[cfg(feature = "serving")]
#[test]
fn serving_cannot_graft_a_label() {
    use days::serving::graft::Graft;
    let graft = |text: &str| Graft::new(file_for(text).path(), None, &[], 9000, 1000);
    let error = graft(EXAMPLE).err().expect("PLB graft");
    assert!(error.to_string().contains("PLB"), "{error}");
    let run = graft(ordinary_swift()).unwrap();
    assert_eq!(
        run_scalar(run.image(), None)
            .unwrap()
            .summary
            .received_bytes,
        32000
    );
}

#[cfg(feature = "viz")]
#[test]
fn a_viewer_rejects_a_label_before_starting_an_observer() {
    use days_executor::viz::{self, VizObserver};
    let plb = lower(EXAMPLE).unwrap();
    let plain = lower(ordinary_swift()).unwrap();
    let (tap, _rx) = VizObserver::channel(vec![], 128);
    let mut tap = tap.with_host_headroom(16 << 20);
    let cpu = CpuConfig {
        workers: 1,
        ..Default::default()
    };
    let err = viz::run_cpu(&plb, None, cpu, Some(&mut tap)).unwrap_err();
    assert!(err.to_string().contains("PLB"));
    viz::run_cpu(&plain, None, cpu, Some(&mut tap)).unwrap();
    viz::run_cpu(&plb, None, cpu, None).unwrap();
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let (tap, _rx) = VizObserver::channel(vec![], 128);
        let mut tap = tap.with_host_headroom(16 << 20);
        fn run(
            image: &SimulationImage,
            tap: Option<&mut VizObserver>,
        ) -> Result<MetalRun, MetalError> {
            viz::run_metal(image, None, MetalConfig::default(), tap)
        }
        let err = run(&plb, Some(&mut tap)).unwrap_err();
        assert!(err.to_string().contains("PLB"));
        run(&plain, Some(&mut tap)).unwrap();
        run(&plb, None).unwrap();
    }
}

fn checkpoint(image: &SimulationImage, run: &RunResult) -> SimulationImage {
    let mut next = image.clone();
    next.host_states.clone_from(&run.host_states);
    next.switch_states.clone_from(&run.switch_states);
    next.initial_packets.clone_from(&run.resident_packets);
    next.initial_events.clone_from(&run.pending_events);
    let plan = next.spray.as_mut().unwrap();
    let cut = run.spray.as_ref().unwrap();
    plan.flows.clone_from(&cut.flows);
    plan.packet_choices.clone_from(&cut.packet_choices);
    next
}

fn end_state(run: &RunResult) -> plb::PlbState {
    run.spray.as_ref().unwrap().flows[0]
        .plb
        .as_ref()
        .unwrap()
        .state
}

#[test]
fn repeated_moves_survive_a_cut_with_both_directions_in_flight() {
    for s in [EXAMPLE.to_owned(), rail(EXAMPLE)] {
        let image = lower(&s).unwrap();
        let whole = check(&image, None);
        let moves = end_state(&whole).moves;
        assert!(moves >= 8, "{moves} moves");
        let data_key = image.spray.as_ref().unwrap().flows[0].flow_key;
        let labels = &whole.spray.as_ref().unwrap().observed_choices;
        for i in 0..=moves {
            let expected = label_of(image.seed, data_key, i);
            assert!(
                labels.iter().any(|choice| choice.value == expected),
                "move {i}"
            );
        }
        let first = label_of(image.seed, data_key, 0);
        let moved = labels.iter().find(|p| p.value != first).unwrap().payload;
        let time = whole
            .departures
            .iter()
            .find(|d| d.payload == moved)
            .unwrap()
            .time_ns;
        let prefix = check(&image, Some(time + 1));
        assert!((1..moves).contains(&end_state(&prefix).moves));
        assert!(prefix.resident_packets.iter().any(|p| p.kind.is_data()));
        assert!(prefix.resident_packets.iter().any(|p| !p.kind.is_data()));
        let suffix = check(&checkpoint(&image, &prefix), None);
        assert_eq!(whole.host_states, suffix.host_states);
        assert_eq!(whole.switch_states, suffix.switch_states);
        assert_eq!(whole.pending_events, suffix.pending_events);
        assert_eq!(whole.resident_packets, suffix.resident_packets);
        assert_eq!(
            whole.spray.as_ref().unwrap().flows,
            suffix.spray.as_ref().unwrap().flows
        );
        assert_eq!(
            whole.summary.received_bytes,
            prefix.summary.received_bytes + suffix.summary.received_bytes
        );
    }
}

#[path = "plb/examples.rs"]
mod examples;

#[path = "plb/network.rs"]
mod network;
