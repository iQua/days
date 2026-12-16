//! The equality gate proves that the retained legacy planner and the precomputed planner produce
//! the same values. It is not a specification oracle: primitives shared by both paths can drift
//! without making this gate fail, so those primitives require focused independent tests.
#![cfg(all(
    feature = "test",
    any(
        feature = "cuda",
        feature = "cuda-planner-test",
        all(feature = "metal", target_vendor = "apple")
    )
))]

use std::collections::VecDeque;
use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{
    ChannelStreamCapacityLevel, DeviceCapacityCaps, DeviceSizingReport, Event, EventKey, EventKind,
    FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorFeedbackState,
    GeneratorStatus, HostState, LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind,
    ObservationMode, PacketDescriptor, PacketKind, PayloadId, RateGenerator, RemoteChannel,
    ScheduledEmission, SimulationImage, event_phase,
};
#[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
use days_executor::{
    CudaConfig, assert_cuda_planner_bit_equal_for_testing, size_cuda_plan_for_testing,
};
#[cfg(all(feature = "metal", target_vendor = "apple"))]
use days_executor::{
    MetalConfig, assert_metal_planner_bit_equal_for_testing, size_metal_plan_for_testing,
};
use tempfile::NamedTempFile;

const FIXTURES: &[&str] = &[
    // Constant/open-loop FIFO and exact-rate source pacing.
    "configs/benchmarks/baseline/fattree_k4_f8_st.toml",
    // Sustained closed-loop TCP and the short TCP corpus.
    "configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml",
    "configs/benchmarks/lookahead/tcp_closed_k16.toml",
    // Multi-cohort width-via-load planning.
    "configs/benchmarks/width_via_load/fattree_k32_target_w01000.toml",
    // P15 lane R4: RoCE queue pairs (the RoCE region), and host-link PFC with a feedback class
    // apart from the data class (host rows, the class word).
    "configs/roce/roce_gbn_lossy.toml",
    "configs/host_pfc/host_pfc_multi_qp_tcp.toml",
    // P16 G2: collective and compute stages over RoCE and TCP, whose arenas are charged per host
    // chain (ruling G7), and the outbox capacity that sums them.
    "configs/roce/roce_compute_dag.toml",
    "configs/roce/roce_tcp_mixed_collectives.toml",
];

const TEST_CAPS: DeviceCapacityCaps = DeviceCapacityCaps {
    fallback_fel_events_per_lp: Some(8),
    queue_packets_per_lp: Some(4),
    channel_events_per_stream: Some(2),
    remote_staging_events_per_lp: Some(2),
    outbox_events_total: Some(64),
    tcp_receiver_ranges_per_flow: Some(4),
    tcp_ledger_segments_per_flow: Some(4),
    observation_events_per_lp: Some(2),
};

fn fixture_path(relative: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(relative)
}

fn compile_fixture(relative: &str) -> SimulationImage {
    let path = fixture_path(relative);
    compile_config(&path)
        .unwrap_or_else(|error| panic!("failed to lower {}: {error}", path.display()))
}

fn compile_variant(name: &str, replacements: &[(&str, &str)]) -> SimulationImage {
    let source = fixture_path("configs/benchmarks/baseline/fattree_k4_f8_st.toml");
    let mut config = fs::read_to_string(&source)
        .unwrap_or_else(|error| panic!("failed to read {}: {error}", source.display()));
    for (from, to) in replacements {
        assert!(config.contains(from), "{name}: missing replacement {from}");
        config = config.replacen(from, to, 1);
    }
    let file = NamedTempFile::new().expect("temporary planner fixture must open");
    fs::write(file.path(), config).expect("temporary planner fixture must be written");
    compile_config(file.path()).unwrap_or_else(|error| panic!("failed to lower {name}: {error}"))
}

fn rate_image() -> SimulationImage {
    let source = NodeId(0);
    let sink = NodeId(1);
    let forward_id = LinkId(0);
    let reverse_id = LinkId(1);
    let flow = FlowId(0);
    let token = PayloadId(0);
    let rate = RateGenerator {
        first_pacing_time_ns: 0,
        pacing_interval_ns: 2,
        packet_size_bytes: 2,
        total_bytes: 4,
        rate_numerator_bits_per_second: 8_000_000_000,
        rate_denominator: 1,
        credit_quanta: 0,
    };
    let packet = PacketDescriptor {
        id: token,
        flow,
        size_bytes: rate.packet_size_bytes,
        ecn_marked: false,
        kind: PacketKind::Data,
    };
    let forward = LinkDescriptor {
        id: forward_id,
        source,
        target: sink,
        rate_bps: 8_000_000_000,
        propagation_ns: 0,
    };
    let empty_host = |egress_link| HostState {
        egress_link,
        queue: VecDeque::new(),
        in_service: None,
        tx_ready_pending: false,
        generators: vec![],
        stages: vec![],
        tcp_receivers: vec![],
        dcqcn_receivers: vec![],
        roce_receivers: None,
        pfc: None,
        next_origin_seq: 0,
        next_payload_seq: 0,
        sourced_packets: 0,
        departed_packets: 0,
        received_packets: 0,
    };
    let mut source_state = empty_host(forward_id);
    source_state.generators.push(FlowGeneratorState {
        flow,
        packets_emitted: 0,
        bytes_emitted: 0,
        next_emission: ScheduledEmission {
            status: GeneratorStatus::Scheduled,
            departure_time_ns: 0,
            payload: token,
        },
        rng_state: 25,
        feedback: GeneratorFeedbackState {
            arrivals: 0,
            outstanding_bytes: 0,
            unacknowledged_bytes: 0,
        },
        kind: FlowGeneratorKind::Rate(rate),
    });
    source_state.next_origin_seq = 1;
    source_state.next_payload_seq = 1;

    SimulationImage {
        stop_time_ns: 1_000,
        nodes: vec![
            NodeDescriptor {
                id: source,
                kind: NodeKind::Host,
                state_slot: 0,
            },
            NodeDescriptor {
                id: sink,
                kind: NodeKind::Host,
                state_slot: 1,
            },
        ],
        host_states: vec![source_state, empty_host(reverse_id)],
        switch_states: vec![],
        flows: vec![FlowDescriptor {
            id: flow,
            source,
            target: sink,
            priority: 0,
            feedback_priority: 0,
            route: vec![forward_id],
            reverse_route: vec![reverse_id],
        }],
        initial_packets: vec![packet],
        links: vec![
            forward,
            LinkDescriptor {
                id: reverse_id,
                source: sink,
                target: source,
                rate_bps: 8_000_000_000,
                propagation_ns: 0,
            },
        ],
        channels: vec![
            RemoteChannel::for_packet_link(forward, rate.packet_size_bytes)
                .expect("rate channel delay must fit"),
        ],
        initial_events: vec![Event {
            key: EventKey {
                time_ns: 0,
                phase: event_phase(EventKind::PacingTimer),
                origin_node: source,
                origin_seq: 0,
            },
            target: source,
            kind: EventKind::PacingTimer,
            payload: token,
        }],
        seed: 25,
        stage_joins: Vec::new(),
        seeded_all_to_alls: Vec::new(),
        stage_streams: Vec::new(),
    }
}

/// The DCQCN fixture with inert PFC state. P16 D1 (ruling D10, condition 4): the legacy-format
/// `configs/dcqcn_1s.toml` no longer lowers, so this reads `configs/dcqcn/dcqcn_1s_zero_xoff.toml`,
/// which at `main` 9ff20ea lowered to the byte-identical image of the old splice (zero XOFF/XON
/// into the legacy file) with an equal Metal sizing report
/// (`days-gpu/evidence/P16/dcqcn-impl/planner-pin-move.txt`). The test pins no hash: it requires
/// host and device planning to agree on this image.
fn compile_dcqcn_inert_pfc_fixture() -> SimulationImage {
    let path = fixture_path("configs/dcqcn/dcqcn_1s_zero_xoff.toml");
    compile_config(&path)
        .unwrap_or_else(|error| panic!("failed to lower the DCQCN inert-PFC fixture: {error}"))
}

#[cfg(all(feature = "metal", target_vendor = "apple"))]
fn metal_config(streams_enabled: bool, capped: bool) -> MetalConfig {
    if !capped {
        return MetalConfig {
            streams_enabled,
            ..MetalConfig::default()
        };
    }
    MetalConfig {
        streams_enabled,
        capacity_caps: TEST_CAPS,
        max_fel_events_per_lp: Some(8),
        max_channel_events_per_stream: Some(2),
        max_queue_packets_per_lp: Some(4),
        max_outbox_events: None,
        max_observations: Some(2),
        ..MetalConfig::default()
    }
}

#[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
fn cuda_config(streams_enabled: bool, capped: bool) -> CudaConfig {
    if !capped {
        return CudaConfig {
            streams_enabled,
            ..CudaConfig::default()
        };
    }
    CudaConfig {
        streams_enabled,
        capacity_caps: TEST_CAPS,
        max_fel_events_per_lp: Some(8),
        max_channel_events_per_stream: Some(2),
        max_queue_packets_per_lp: Some(4),
        max_outbox_events: None,
        max_observations: Some(2),
        ..CudaConfig::default()
    }
}

fn assert_planners_equal(
    label: &str,
    image: &SimulationImage,
    streams_enabled: bool,
    observation_mode: ObservationMode,
    capped: bool,
) {
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_planner_bit_equal_for_testing(
        image,
        None,
        metal_config(streams_enabled, capped),
        observation_mode,
    )
    .unwrap_or_else(|error| panic!("Metal planner differs for {label}: {error}"));

    #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
    assert_cuda_planner_bit_equal_for_testing(
        image,
        None,
        cuda_config(streams_enabled, capped),
        observation_mode,
    )
    .unwrap_or_else(|error| panic!("CUDA planner differs for {label}: {error}"));
}

#[test]
fn device_planners_are_bit_equal_to_legacy_planning_across_fixture_families() {
    for relative in FIXTURES {
        let image = compile_fixture(relative);
        let capped = *relative != "configs/benchmarks/baseline/fattree_k4_f8_st.toml";
        assert_planners_equal(relative, &image, true, ObservationMode::Full, capped);
    }

    // SP, WRR, and accepted ECN-threshold policy variants use the same small config-backed image.
    for (name, image) in [
        (
            "deficit-round-robin",
            compile_variant(
                "deficit-round-robin",
                &[("discipline = \"FIFO\"", "discipline = \"DRR\"")],
            ),
        ),
        (
            "static-priority",
            compile_variant(
                "static-priority",
                &[("discipline = \"FIFO\"", "discipline = \"SP\"")],
            ),
        ),
        (
            "weighted-round-robin",
            compile_variant(
                "weighted-round-robin",
                &[("discipline = \"FIFO\"", "discipline = \"WRR\"")],
            ),
        ),
        (
            "ecn-threshold",
            compile_variant(
                "ecn-threshold",
                &[(
                    "drop = \"TailDrop\"",
                    "drop = \"TailDrop\"\necn_capacity_bytes = 100000\n\
                     ecn = { kmin_bytes = 50000, kmax_bytes = 50000, pmax = 1 }",
                )],
            ),
        ),
    ] {
        assert_planners_equal(name, &image, true, ObservationMode::Full, false);
    }

    assert_planners_equal(
        "rate-generator",
        &rate_image(),
        true,
        ObservationMode::Full,
        false,
    );
}

#[test]
fn device_planners_refuse_wfq_before_sizing() {
    let image = compile_variant(
        "weighted-fair-queue",
        &[("discipline = \"FIFO\"", "discipline = \"WFQ\"")],
    );
    let refusal = "WFQ requires exact unbounded arithmetic";
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert!(
        assert_metal_planner_bit_equal_for_testing(
            &image,
            None,
            MetalConfig::default(),
            ObservationMode::Full,
        )
        .unwrap_err()
        .to_string()
        .contains(refusal)
    );
    #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
    assert!(
        assert_cuda_planner_bit_equal_for_testing(
            &image,
            None,
            CudaConfig::default(),
            ObservationMode::Full,
        )
        .unwrap_err()
        .to_string()
        .contains(refusal)
    );
}

fn assert_0695_initial_plan(
    backend: &str,
    image: &SimulationImage,
    strict: DeviceSizingReport,
    retry_enabled: DeviceSizingReport,
    legacy: DeviceSizingReport,
    expected_total_device_bytes: usize,
) {
    const EVENT_WORDS: usize = 14;
    const CHANNEL_EVENT_WORDS: usize = 11;
    const SERVICE_EVENT_WORDS: usize = 5;
    const GENERATOR_EVENT_WORDS: usize = 10;

    assert_eq!(
        retry_enabled, strict,
        "{backend} retry state must be inert before a fault"
    );
    assert_eq!(
        strict.channel_stream_capacity_distribution,
        vec![ChannelStreamCapacityLevel {
            capacity: 2,
            stream_count: image.channels.len(),
        }],
        "the plane-wide cap remains the starting capacity for every stream",
    );
    let stream_records = strict
        .planes
        .iter()
        .find(|plane| plane.name == "stream_records")
        .expect("stream-record plane must exist");
    assert_eq!(
        stream_records.words,
        strict.event_arenas.channel_stream_event_slots * CHANNEL_EVENT_WORDS
            + strict.event_arenas.service_stream_event_slots * SERVICE_EVENT_WORDS
            + strict.event_arenas.generator_stream_event_slots * GENERATOR_EVENT_WORDS
    );
    // T21 fix 2 appended the per-round FEL root cache to `stream_state` (two words per LP) and one
    // params word that addresses it. Both are device scratch: nothing decodes them, and no capacity
    // number moved. The anchor is left at its pre-T21 value and the delta is DERIVED from this
    // plan's own dimensions, so it stays honest if the image or the region ever changes shape.
    let t21_round_scratch_bytes =
        (days_executor::device_sizing::round_scratch_words(image.nodes.len())
            .expect("round scratch must size")
            + 1)
            * std::mem::size_of::<u64>();
    // P14 Lane B T4 appended one params word addressing the PFC region (`u64::MAX` for this
    // image, which carries no PFC state and plans no PFC words). No other plane moved.
    let p14_pfc_params_bytes = std::mem::size_of::<u64>();
    // P15 lane R4 appended one params word addressing the RoCE receiver region (`u64::MAX` for this
    // image, which carries no queue pairs and plans no RoCE words). No other plane moved.
    let p15_roce_params_bytes = std::mem::size_of::<u64>();
    // P16 G1 appended one params word addressing the stage region (`u64::MAX` for this image, which
    // carries no collective or compute stage and plans no stage words). No other plane moved.
    let p16_stage_params_bytes = std::mem::size_of::<u64>();
    // P17 merge: the LP stream lists in `stream_state` no longer store the generator stream ids
    // (the device merge reads only each LP's inbound channels and service stream), one word per
    // distinct generator flow. DERIVED from the image, like the round-scratch delta above.
    let p17_generator_id_bytes = image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .map(|generator| generator.flow)
        .collect::<std::collections::BTreeSet<_>>()
        .len()
        * std::mem::size_of::<u64>();
    // P18 ring writes: a streams plan stages nothing. It drops the 12-word staging records (all
    // but the placeholder word) and the one channel id per staging slot in `stream_state`. The
    // slots are the legacy heap plan's: the same per-producer capacities, in 14-word records.
    let staging = |report: &DeviceSizingReport| {
        report
            .planes
            .iter()
            .find(|plane| plane.name == "remote_staging")
            .expect("remote-staging plane must exist")
            .words
    };
    assert_eq!(
        staging(&strict),
        1,
        "{backend}: a streams plan stages nothing"
    );
    assert_eq!(staging(&legacy) % EVENT_WORDS, 0);
    let staging_slots = staging(&legacy) / EVENT_WORDS;
    let p18_staging_bytes = (staging_slots * 12 - 1 + staging_slots) * std::mem::size_of::<u64>();
    // P18 c9: the `routes` plane stores each distinct route once; the repeated route words are
    // DERIVED from the image as every forward and reverse route's words less the distinct ones.
    let every_route_words = image
        .flows
        .iter()
        .map(|flow| flow.route.len() + flow.reverse_route.len())
        .sum::<usize>();
    let distinct_route_words = image
        .flows
        .iter()
        .flat_map(|flow| [flow.route.as_slice(), flow.reverse_route.as_slice()])
        .filter(|route| !route.is_empty())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .map(<[_]>::len)
        .sum::<usize>();
    let p18_shared_route_bytes =
        (every_route_words - distinct_route_words) * std::mem::size_of::<u64>();
    // P21 removed two rational tags and a tag offset per LP. FIFO has no class rows.
    let p21_wfq_bytes = image.nodes.len() * (29 - 8) * size_of::<u64>();
    // Each open-loop flow loses one unused TCP segment record.
    let unused_ledger_bytes = image.flows.len() * 5 * size_of::<u64>();
    assert_eq!(
        strict.total_device_bytes,
        expected_total_device_bytes
            + t21_round_scratch_bytes
            + p14_pfc_params_bytes
            + p15_roce_params_bytes
            + p16_stage_params_bytes
            - p17_generator_id_bytes
            - p18_staging_bytes
            - p18_shared_route_bytes
            - p21_wfq_bytes
            - unused_ledger_bytes,
        "{backend} initial plan bytes, pre-T21 anchor plus the derived round-scratch region, \
         the P14 PFC-offset params word, the P15 RoCE-offset params word and the P16 \
         stage-offset params word, less the P17 generator stream ids, P18 staging and \
         repeated routes, P21 WFQ metadata and unused TCP segment records",
    );
}

#[test]
fn channel_starting_cap_preserves_the_0695f02_initial_plan_bytes() {
    let image = compile_fixture("configs/benchmarks/baseline/fattree_k4_f8_st.toml");
    let tcp_generator_count = image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter(|generator| matches!(generator.kind, FlowGeneratorKind::Tcp(_)))
        .count();
    assert_eq!(
        tcp_generator_count, 0,
        "the ACK-minimum delta is image-derived: this PacketDistribution fixture lowers to \
         Constant generators and therefore has no TCP feedback leg",
    );
    let capacity_caps = DeviceCapacityCaps {
        channel_events_per_stream: Some(2),
        ..DeviceCapacityCaps::default()
    };

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_0695_initial_plan(
        "Metal",
        &image,
        size_metal_plan_for_testing(
            &image,
            None,
            MetalConfig {
                capacity_caps,
                max_capacity_retries: 0,
                ..MetalConfig::default()
            },
            ObservationMode::Summary,
        )
        .expect("strict Metal initial capped plan must size"),
        size_metal_plan_for_testing(
            &image,
            None,
            MetalConfig {
                capacity_caps,
                max_capacity_retries: 16,
                ..MetalConfig::default()
            },
            ObservationMode::Summary,
        )
        .expect("retry-enabled Metal initial capped plan must size"),
        size_metal_plan_for_testing(
            &image,
            None,
            MetalConfig {
                capacity_caps,
                streams_enabled: false,
                ..MetalConfig::default()
            },
            ObservationMode::Summary,
        )
        .expect("legacy Metal initial capped plan must size"),
        // T20i widened the per-flow TCP ledger metadata row from 4 words to 6 (ring head +
        // occupancy high-water). The eight open-loop flows still reserve those generic per-flow
        // rows, so the anchor moves by exactly 8 * 2 * 8 = 128 B. Nothing else in the plan
        // changed. T21's ACK minimum moves no bytes: the image-derived assertion above proves
        // this fixture has zero TCP generators.
        //
        // T21 stopped allocating the legacy exchange outbox in a streams-enabled plan, which is
        // what `MetalConfig::default()` selects here. The plane held 54,432 words (435,456 B) and
        // now holds one record (112 B), so the anchor moves by exactly -435,344 B. No capacity
        // number moved with it: `P_OUTBOX_CAPACITY` is still the derived 54,432, so this plan
        // faults and grows exactly where it did before. Nothing else in the plan changed.
        // O2.12 exact compact streams remove 13,232 B and 12-word streams staging removes
        // 62,208 B. Capacities remain record counts.
        1_269_928 + 128 - 435_344 - 75_440,
    );

    #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
    assert_0695_initial_plan(
        "CUDA",
        &image,
        size_cuda_plan_for_testing(
            &image,
            None,
            CudaConfig {
                capacity_caps,
                max_capacity_retries: 0,
                ..CudaConfig::default()
            },
            ObservationMode::Summary,
        )
        .expect("strict CUDA initial capped plan must size"),
        size_cuda_plan_for_testing(
            &image,
            None,
            CudaConfig {
                capacity_caps,
                max_capacity_retries: 16,
                ..CudaConfig::default()
            },
            ObservationMode::Summary,
        )
        .expect("retry-enabled CUDA initial capped plan must size"),
        size_cuda_plan_for_testing(
            &image,
            None,
            CudaConfig {
                capacity_caps,
                streams_enabled: false,
                ..CudaConfig::default()
            },
            ObservationMode::Summary,
        )
        .expect("legacy CUDA initial capped plan must size"),
        // T20i ledger-metadata widening: 8 flows * 2 words * 8 B = 128 B. T21 streams-path outbox
        // elision: -435,344 B. The image-derived ACK-minimum delta is zero; see the Metal anchor.
        1_269_904 + 128 - 435_344 - 75_440,
    );
}

/// T21: the legacy exchange outbox is storage only the legacy exchange path can address.
///
/// `days_exchange_prefix` (compaction offsets), `days_exchange_scatter` (the copy in) and
/// `days_exchange_merge`'s legacy branch (the drain out) are the only kernels that index the plane,
/// and a streams plan launches neither of the first two (P18) and takes the merge's streams branch.
/// A streams-enabled plan therefore allocates one record; a streams-disabled plan still allocates
/// the whole derived arena. Since P18 the streams path stages nothing either, so it reads neither
/// `P_OUTBOX_CAPACITY` nor any staging capacity.
#[test]
fn streams_enabled_plans_carry_one_outbox_record_and_legacy_plans_carry_the_arena() {
    const ONE_RECORD_WORDS: usize = 14;

    for relative in FIXTURES {
        let image = compile_fixture(relative);

        #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
        {
            let streams = size_cuda_plan_for_testing(
                &image,
                None,
                cuda_config(true, false),
                ObservationMode::Summary,
            )
            .expect("streams-enabled CUDA plan must size");
            let legacy = size_cuda_plan_for_testing(
                &image,
                None,
                cuda_config(false, false),
                ObservationMode::Summary,
            )
            .expect("legacy-exchange CUDA plan must size");
            assert_outbox_partition("CUDA", relative, &streams, &legacy, ONE_RECORD_WORDS);
        }

        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let streams = size_metal_plan_for_testing(
                &image,
                None,
                metal_config(true, false),
                ObservationMode::Summary,
            )
            .expect("streams-enabled Metal plan must size");
            let legacy = size_metal_plan_for_testing(
                &image,
                None,
                metal_config(false, false),
                ObservationMode::Summary,
            )
            .expect("legacy-exchange Metal plan must size");
            assert_outbox_partition("Metal", relative, &streams, &legacy, ONE_RECORD_WORDS);
        }
    }
}

#[cfg(any(
    feature = "cuda",
    feature = "cuda-planner-test",
    all(feature = "metal", target_vendor = "apple")
))]
fn assert_outbox_partition(
    backend: &str,
    fixture: &str,
    streams: &DeviceSizingReport,
    legacy: &DeviceSizingReport,
    one_record_words: usize,
) {
    let plane = |report: &DeviceSizingReport, name: &str| {
        report
            .planes
            .iter()
            .find(|plane| plane.name == name)
            .unwrap_or_else(|| panic!("{name} plane must exist"))
            .words
    };
    let streams_outbox = plane(streams, "outbox");
    let legacy_outbox = plane(legacy, "outbox");

    assert_eq!(
        streams_outbox, one_record_words,
        "{backend} {fixture}: a streams-enabled plan must carry one outbox record"
    );
    assert!(
        legacy_outbox > streams_outbox,
        "{backend} {fixture}: the legacy exchange path must keep its whole outbox arena \
         (streams {streams_outbox} words, legacy {legacy_outbox} words)"
    );
    // The derived outbox capacity — what both paths upload as `P_OUTBOX_CAPACITY` — is the sum of
    // the per-producer remote-staging capacities, so uncapped the legacy arena is exactly the
    // `remote_staging` plane. Since P18 a streams plan stages nothing: its producers write the
    // channel rings directly, and its staging plane is the one-word placeholder.
    assert_eq!(
        legacy_outbox,
        plane(legacy, "remote_staging"),
        "{backend} {fixture}: the uncapped legacy outbox arena is the remote-staging arena"
    );
    assert_eq!(
        plane(streams, "remote_staging"),
        1,
        "{backend} {fixture}: a streams plan stages nothing"
    );
}

#[test]
fn device_planner_equality_covers_stream_and_observation_modes() {
    let image = compile_fixture("configs/benchmarks/baseline/fattree_k4_f8_st.toml");
    for streams_enabled in [false, true] {
        for observation_mode in [ObservationMode::Summary, ObservationMode::Full] {
            assert_planners_equal(
                "mode-matrix",
                &image,
                streams_enabled,
                observation_mode,
                true,
            );
        }
    }
}

#[test]
fn unsupported_device_families_are_rejected_before_planning() {
    let mut planner_rejections = 0;
    for relative in ["configs/collective_tcp.toml", "configs/pfc.toml"] {
        let path = fixture_path(relative);
        let image = match compile_config(Path::new(&path)) {
            Ok(image) => image,
            Err(error) => {
                assert!(
                    matches!(relative, "configs/collective_tcp.toml" | "configs/pfc.toml"),
                    "unexpected lowering rejection for {}: {error}",
                    path.display()
                );
                continue;
            }
        };
        planner_rejections += 1;

        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        assert!(
            assert_metal_planner_bit_equal_for_testing(
                &image,
                None,
                metal_config(true, true),
                ObservationMode::Summary,
            )
            .is_err(),
            "Metal must reject {} before planning",
            path.display()
        );

        #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
        assert!(
            assert_cuda_planner_bit_equal_for_testing(
                &image,
                None,
                cuda_config(true, true),
                ObservationMode::Summary,
            )
            .is_err(),
            "CUDA must reject {} before planning",
            path.display()
        );
    }

    // P14 Lane B: DCQCN with (inert) PFC state now runs on both device backends, so its planner
    // must plan it, bit-equal to legacy planning, instead of rejecting it. A TailDrop packet
    // capacity beyond the devices' 32-bit queue limit keeps the rejection branch exercised (it was
    // RED admission until P16 ecnramp removed RED).
    let dcqcn = compile_dcqcn_inert_pfc_fixture();
    let mut oversized = dcqcn.clone();
    for queue in oversized
        .switch_states
        .iter_mut()
        .flat_map(|state| &mut state.queues)
    {
        queue.drop_mark = days_executor::DropMarkPolicy::TailDrop;
        queue.queue_capacity_packets = u64::from(u32::MAX) + 1;
    }
    planner_rejections += 1;

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert!(
        assert_metal_planner_bit_equal_for_testing(
            &oversized,
            None,
            metal_config(true, true),
            ObservationMode::Summary,
        )
        .is_err_and(|error| error.to_string().contains("exceeds backend Metal limit")),
        "Metal must reject an oversized queue before planning"
    );

    #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
    assert!(
        assert_cuda_planner_bit_equal_for_testing(
            &oversized,
            None,
            cuda_config(true, true),
            ObservationMode::Summary,
        )
        .is_err_and(|error| error.to_string().contains("exceeds backend Cuda limit")),
        "CUDA must reject an oversized queue before planning"
    );

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_metal_planner_bit_equal_for_testing(
        &dcqcn,
        None,
        metal_config(true, true),
        ObservationMode::Summary,
    )
    .expect("Metal must plan DCQCN with PFC state");

    #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
    assert_cuda_planner_bit_equal_for_testing(
        &dcqcn,
        None,
        cuda_config(true, true),
        ObservationMode::Summary,
    )
    .expect("CUDA must plan DCQCN with PFC state");

    assert_ne!(
        planner_rejections, 0,
        "device rejection branch must execute"
    );
}
