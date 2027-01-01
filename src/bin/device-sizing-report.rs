//! Host-only device sizing report.
//!
//! Projects a streams-enabled Summary plan without allocating device memory or
//! executing the simulation. Reports the shared projection and the backend ABI
//! adjustments for default whole-image uploads.
//!
//! Usage: `device-sizing-report [FIXTURE]`, with `FIXTURE` relative to the repository root. The
//! default is the k48 width-via-load 30% sustained fixture.

const DEFAULT_FIXTURE: &str =
    "configs/benchmarks/width_via_load_k48_h16/fattree_k48_h16_load_30_sustained.toml";

fn main() {
    let mut fixture = None;
    for argument in std::env::args().skip(1) {
        match argument.as_str() {
            unknown if unknown.starts_with("--") => panic!("unknown argument {unknown}"),
            path if fixture.is_none() => fixture = Some(path.to_owned()),
            extra => panic!("unexpected second fixture path {extra}"),
        }
    }
    let fixture = fixture.unwrap_or_else(|| DEFAULT_FIXTURE.to_owned());
    let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(&fixture);
    let image = days::scenario::compile_config(&path)
        .unwrap_or_else(|error| panic!("failed to compile {}: {error}", path.display()));
    let report = days_executor::size_default_device_plan(&image)
        .unwrap_or_else(|error| panic!("failed to size {}: {error}", path.display()));

    println!(
        "record=device_sizing_protocol mode=host_arithmetic_only allocates_device=false \
         executes_simulation=false plane_count={} fixture={fixture}",
        report.planes.len()
    );
    for plane in &report.planes {
        println!(
            "record=device_sizing_plane index={} name={} words={} bytes={} logical_bytes={} physical_bytes={} fixture={fixture}",
            plane.index,
            plane.name,
            plane.words,
            plane.bytes,
            plane.words * 8,
            plane.bytes,
        );
    }
    let (metal, cuda) = backend_totals(report.total_device_bytes, image.flows.is_empty());
    println!(
        "record=device_sizing_backend backend=metal indirect_dispatch_bytes=16 total_device_bytes={metal} fixture={fixture}"
    );
    println!(
        "record=device_sizing_backend backend=cuda params_delta_bytes=-8 empty_tcp_delta_bytes={} total_device_bytes={cuda} fixture={fixture}",
        if image.flows.is_empty() { 96 } else { 0 }
    );
    let arenas = report.event_arenas;
    println!(
        "record=device_sizing_arena legacy_heap_event_slots={} \
         fallback_heap_event_slots={} channel_stream_event_slots={} \
         service_stream_event_slots={} generator_stream_event_slots={} heap_arena_bytes={} \
         stream_arena_bytes={} total_event_arena_bytes={} legacy_heap_arena_bytes={} \
         fixture={fixture}",
        arenas.legacy_heap_event_slots,
        arenas.fallback_heap_event_slots,
        arenas.channel_stream_event_slots,
        arenas.service_stream_event_slots,
        arenas.generator_stream_event_slots,
        arenas.heap_arena_bytes,
        arenas.stream_arena_bytes,
        arenas.total_event_arena_bytes(),
        arenas.legacy_heap_arena_bytes,
    );
    println!(
        "record=device_sizing_total plane_count={} total_device_bytes={} \
         total_device_mib={:.6} total_device_gib={:.9} fixture={fixture}",
        report.planes.len(),
        report.total_device_bytes,
        report.total_device_bytes as f64 / 1_048_576.0,
        report.total_device_bytes as f64 / 1_073_741_824.0,
    );
}

// Metal appends two indirect-dispatch words. CUDA omits the Metal threadgroup
// parameter and reserves both TCP metadata rows even when there are no flows.
fn backend_totals(projected: usize, empty: bool) -> (usize, usize) {
    let metal = projected
        .checked_add(16)
        .expect("Metal plan bytes overflow");
    let cuda = (projected - 8)
        .checked_add(if empty { 12 * 8 } else { 0 })
        .expect("CUDA plan bytes overflow");
    (metal, cuda)
}

#[cfg(all(
    test,
    any(
        feature = "cuda-planner-test",
        feature = "cuda-test-hooks",
        all(feature = "cuda", feature = "test")
    )
))]
mod cuda_plan_tests {
    use days_executor::partition::{PartitionMap, PartitionPolicy};
    use days_executor::{
        CpuConfig, CudaConfig, CudaError, ObservationMode, cuda_partition_plan_report_for_testing,
        run_cpu_with_observations,
    };

    #[test]
    fn pfc_preflight_does_not_rescan_the_fabric_for_controllers() {
        let image =
            days::scenario::compile_config("configs/roce/hpcc_incast64_dragonfly.toml").unwrap();
        assert!(
            image
                .switch_states
                .iter()
                .any(|s| s.queues.iter().any(|q| q.pfc_state().is_some()))
        );
        let scans = days_executor::pfc_state_scans_cuda_plan_for_testing(
            &image,
            CudaConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                ..Default::default()
            },
        )
        .unwrap();
        // Inbound control lanes and packing. The transition bound uses the answer of the planner's
        // one pass over the switches. The debug codec additionally compares its packed length to
        // the independent size.
        assert_eq!(scans, 2 + usize::from(cfg!(debug_assertions)));
    }

    #[test]
    fn partition_caps_include_the_exchange_and_both_metadata_extensions() {
        let image = days::scenario::compile_config("configs/ci/executor_smoke.toml").unwrap();
        for count in [2, 3] {
            let map = PartitionMap::compute(&image, count, PartitionPolicy::Lpt, None).unwrap();
            for owner in 0..count {
                let plan = |limit| {
                    cuda_partition_plan_report_for_testing(
                        &image,
                        None,
                        CudaConfig {
                            max_device_bytes: limit,
                            ..Default::default()
                        },
                        ObservationMode::Summary,
                        Some((&map, owner)),
                    )
                };
                let full = plan(None).unwrap();
                let bytes = full.planned_bytes;
                assert!(bytes > full.device_bytes);
                for cap in [1, full.device_bytes, bytes - 8] {
                    assert_eq!(
                        plan(Some(cap)).unwrap_err(),
                        CudaError::DeviceMemoryExceeded {
                            planned_bytes: bytes,
                            limit_bytes: cap
                        }
                    );
                }
                assert_eq!(plan(Some(bytes)).unwrap().planned_bytes, bytes);
            }
        }
    }

    #[test]
    fn partition_admission_needs_a_local_owner_and_one_mapping_per_lp() {
        let image = days::scenario::compile_config("configs/ci/executor_smoke.toml").unwrap();
        let map = PartitionMap::compute(&image, 2, PartitionPolicy::Lpt, None).unwrap();
        let short = PartitionMap::from_owners(vec![0, 1], 2).unwrap();
        for partition in [(&map, map.partitions()), (&short, 0)] {
            for max_device_bytes in [Some(1), None] {
                let plan = cuda_partition_plan_report_for_testing(
                    &image,
                    None,
                    CudaConfig {
                        max_device_bytes,
                        ..Default::default()
                    },
                    ObservationMode::Summary,
                    Some(partition),
                );
                assert!(matches!(plan, Err(CudaError::Validation(_))));
            }
        }
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn partition_exchange_overflow_is_a_validation_error() {
        let image = days::scenario::compile_config("configs/ci/executor_smoke.toml").unwrap();
        let map = PartitionMap::compute(&image, 2, PartitionPolicy::Lpt, None).unwrap();
        let word = size_of::<u64>();
        let min_worklist = image.nodes.len().max(1);
        let probe = |max_observations, worklist_entries_total| {
            let mut config = CudaConfig {
                max_observations: Some(max_observations),
                ..Default::default()
            };
            config.capacity_floors.worklist_entries_total = worklist_entries_total;
            cuda_partition_plan_report_for_testing(
                &image,
                None,
                config,
                ObservationMode::Full,
                Some((&map, 0)),
            )
        };
        let base = probe(1, min_worklist).unwrap();
        let next = probe(2, min_worklist).unwrap();
        let obs_step = next.device_bytes - base.device_bytes;
        let exchange_bytes = base.planned_bytes - base.device_bytes;
        assert!(obs_step > 0 && obs_step.is_multiple_of(word));
        assert!(exchange_bytes > word && exchange_bytes.is_multiple_of(word));

        // Derive the exact word-aligned usize::MAX boundary from the plan's own
        // sizes so both production and cuda-test-hooks builds hit the boundary.
        let max_aligned = usize::MAX - (usize::MAX % word);
        let gap = max_aligned - base.planned_bytes;
        let max_observations = 1 + gap / obs_step;
        let fit_worklist = min_worklist + (gap % obs_step) / word;
        let base_fits_worklist = fit_worklist + exchange_bytes / word;

        assert_eq!(
            probe(max_observations, fit_worklist).unwrap().planned_bytes,
            max_aligned
        );
        // base_fits_worklist puts the unextended base at max_aligned (7 bytes
        // to spare) so the metadata extensions overflow; fit_worklist + 1 still
        // leaves room for base + metadata, but overflows once the exchange
        // plane is added.
        for entries in [base_fits_worklist, fit_worklist + 1] {
            let plan = probe(max_observations, entries);
            assert!(
                matches!(plan, Err(CudaError::Validation(ref reason)) if reason.contains("overflow")),
                "entries={entries}: {plan:?}"
            );
        }
    }

    #[test]
    #[ignore = "release check of both GPT-13B partition policies at the 25 ms CPU checkpoint"]
    fn partition_gpt13b_refusals_match_the_materialized_plans() {
        let mut image =
            days::scenario::compile_config("tests/fixtures/aicb/gpt13b-simai.toml").unwrap();
        let mode = ObservationMode::Summary;
        let checkpoint = run_cpu_with_observations(
            &image,
            Some(25_000_000),
            CpuConfig {
                workers: 2,
                ..Default::default()
            },
            mode,
        )
        .unwrap()
        .result;
        image.host_states = checkpoint.host_states;
        image.switch_states = checkpoint.switch_states;
        image.initial_packets = checkpoint.resident_packets;
        image.initial_events = checkpoint.pending_events;
        for policy in [PartitionPolicy::RailAligned, PartitionPolicy::Lpt] {
            let map = PartitionMap::compute(&image, 2, policy, None).unwrap();
            for owner in 0..2 {
                let plan = |limit| {
                    cuda_partition_plan_report_for_testing(
                        &image,
                        Some(29_000_000),
                        CudaConfig {
                            max_device_bytes: limit,
                            capacity_caps: days::STOCK_CAPACITY_CAPS,
                            ..Default::default()
                        },
                        mode,
                        Some((&map, owner)),
                    )
                };
                let bytes = plan(None).unwrap().planned_bytes;
                eprintln!("{policy:?} owner={owner} planned_bytes={bytes}");
                assert_eq!(
                    plan(Some(1)).unwrap_err(),
                    CudaError::DeviceMemoryExceeded {
                        planned_bytes: bytes,
                        limit_bytes: 1,
                    }
                );
                assert_eq!(plan(Some(bytes)).unwrap().planned_bytes, bytes);
            }
        }
    }
}

#[cfg(all(
    test,
    feature = "test",
    any(
        feature = "cuda",
        feature = "cuda-planner-test",
        all(feature = "metal", target_vendor = "apple")
    )
))]
mod tests {
    use days_executor::{DeviceSizingReport, ObservationMode, size_default_device_plan};

    fn compare(
        projected: &DeviceSizingReport,
        actual: &DeviceSizingReport,
        metal: bool,
        empty: bool,
    ) {
        assert_eq!(actual.event_arenas, projected.event_arenas);
        assert_eq!(
            actual.channel_stream_capacity_distribution,
            projected.channel_stream_capacity_distribution
        );
        assert_eq!(actual.planes.len(), 29);
        assert_eq!(projected.planes.len(), 29);
        let mut total = 0;
        for (expected, plane) in projected.planes.iter().zip(&actual.planes) {
            assert_eq!((expected.index, expected.name), (plane.index, plane.name));
            let words = match (metal, plane.name) {
                (true, "control") => expected.words + 2,
                (false, "params") => expected.words - 1,
                (false, "tcp_state") if empty => 13,
                _ => expected.words,
            };
            assert_eq!(plane.words, words, "{}", plane.name);
            assert_eq!(expected.bytes, expected.words.max(1) * 8, "{}", plane.name);
            assert_eq!(plane.bytes, words.max(1) * 8, "{}", plane.name);
            total += plane.bytes;
        }
        assert_eq!(actual.total_device_bytes, total);
        let (metal_bytes, cuda_bytes) = super::backend_totals(projected.total_device_bytes, empty);
        assert_eq!(total, if metal { metal_bytes } else { cuda_bytes });
    }

    #[test]
    fn summary_projection_matches_every_production_plane() {
        for fixture in [
            "configs/ci/executor_smoke.toml",
            "configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml",
            "configs/leanguard/fifo_pfc.toml",
            "configs/leanguard/testgen/dcqcn_single_flow.toml",
            "configs/roce/hpcc_incast64_dragonfly.toml",
            "configs/host_pfc/host_pfc_bidir_drr.toml",
            "configs/host_pfc/host_pfc_bidir_wrr.toml",
            "configs/roce/roce_lossless_pfc.toml",
            "configs/roce/roce_gbn_lossy.toml",
            "configs/host_pfc/host_pfc_multi_qp_tcp.toml",
            "configs/roce/roce_compute_dag.toml",
            "configs/rail/rail_mini_tcp_allgather.toml",
        ] {
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture);
            let image = days::scenario::compile_config(&path).unwrap();
            eprintln!("{fixture}");
            check(&image);
            if fixture == "configs/ci/executor_smoke.toml" {
                let mut idle = image;
                idle.channels.clear();
                idle.flows.clear();
                idle.initial_events.clear();
                idle.initial_packets.clear();
                for host in &mut idle.host_states {
                    host.generators.clear();
                }
                check(&idle);
            }
        }
    }

    #[test]
    fn only_images_with_packet_arrivals_plan_generator_rings() {
        for (fixture, records_per_flow) in [
            ("configs/ci/executor_smoke.toml", 2),
            ("configs/rail/rail_mini_tcp_allgather.toml", 2),
            ("configs/roce/roce_gbn_lossy.toml", 0),
            ("configs/leanguard/testgen/dcqcn_single_flow.toml", 0),
            ("configs/roce/hpcc_incast64_dragonfly.toml", 0),
        ] {
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture);
            let image = days::scenario::compile_config(&path).unwrap();
            let report = size_default_device_plan(&image).unwrap();
            assert_eq!(
                report.event_arenas.generator_stream_event_slots,
                records_per_flow * image.flows.len(),
                "{fixture}"
            );
        }
    }

    #[test]
    fn wfq_has_no_device_projection() {
        let image = days::scenario::compile_config("configs/leanguard/wfq_pfc.toml").unwrap();
        let error = size_default_device_plan(&image).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("WFQ requires exact unbounded arithmetic")
        );
    }

    #[test]
    fn both_planners_refuse_an_impossible_zero_plane_and_budget_the_last_valid_length() {
        use days_executor::DeviceCapacityFloors;

        let path =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/ci/executor_smoke.toml");
        let image = days::scenario::compile_config(&path).unwrap();
        let last = isize::MAX as usize / size_of::<u64>();
        let floors = |words| DeviceCapacityFloors {
            worklist_entries_total: words,
            ..Default::default()
        };
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            use days_executor::{MetalConfig, MetalError, size_metal_plan_for_testing};
            let plan = |words| {
                size_metal_plan_for_testing(
                    &image,
                    None,
                    MetalConfig {
                        capacity_floors: floors(words),
                        max_device_bytes: Some(1),
                        ..Default::default()
                    },
                    ObservationMode::Summary,
                )
            };
            assert!(
                matches!(plan(last + 1), Err(MetalError::Validation(reason)) if reason.contains("worklist"))
            );
            assert!(
                matches!(plan(last), Err(MetalError::DeviceMemoryExceeded { planned_bytes, limit_bytes: 1 }) if planned_bytes > isize::MAX as usize)
            );
        }
        #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
        {
            use days_executor::{CudaConfig, CudaError, size_cuda_plan_for_testing};
            let plan = |words| {
                size_cuda_plan_for_testing(
                    &image,
                    None,
                    CudaConfig {
                        capacity_floors: floors(words),
                        max_device_bytes: Some(1),
                        ..Default::default()
                    },
                    ObservationMode::Summary,
                )
            };
            assert!(
                matches!(plan(last + 1), Err(CudaError::Validation(reason)) if reason.contains("worklist"))
            );
            assert!(
                matches!(plan(last), Err(CudaError::DeviceMemoryExceeded { planned_bytes, limit_bytes: 1 }) if planned_bytes > isize::MAX as usize)
            );
        }
    }

    fn check(image: &days_executor::SimulationImage) {
        let report = size_default_device_plan(image).unwrap();
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            use days_executor::{MetalConfig, MetalError, size_metal_plan_for_testing};
            let plan = |limit| {
                size_metal_plan_for_testing(
                    image,
                    None,
                    MetalConfig {
                        max_device_bytes: limit,
                        ..Default::default()
                    },
                    ObservationMode::Summary,
                )
            };
            let actual = plan(None).unwrap();
            compare(&report, &actual, true, image.flows.is_empty());
            let bytes = actual.total_device_bytes;
            assert!(
                matches!(plan(Some(bytes - 8)), Err(MetalError::DeviceMemoryExceeded { planned_bytes, limit_bytes }) if planned_bytes == bytes && limit_bytes == bytes - 8)
            );
            for cap in [bytes, bytes + 8] {
                assert_eq!(plan(Some(cap)).unwrap(), actual);
            }
        }
        #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
        {
            use days_executor::{CudaConfig, CudaError, size_cuda_plan_for_testing};
            let plan = |limit| {
                size_cuda_plan_for_testing(
                    image,
                    None,
                    CudaConfig {
                        max_device_bytes: limit,
                        ..Default::default()
                    },
                    ObservationMode::Summary,
                )
            };
            let actual = plan(None).unwrap();
            compare(&report, &actual, false, image.flows.is_empty());
            let bytes = actual.total_device_bytes;
            assert!(
                matches!(plan(Some(bytes - 8)), Err(CudaError::DeviceMemoryExceeded { planned_bytes, limit_bytes }) if planned_bytes == bytes && limit_bytes == bytes - 8)
            );
            for cap in [bytes, bytes + 8] {
                assert_eq!(plan(Some(cap)).unwrap(), actual);
            }
        }
    }
}

#[cfg(all(
    test,
    feature = "test",
    any(
        feature = "cuda",
        feature = "cuda-planner-test",
        all(feature = "metal", target_vendor = "apple")
    )
))]
mod shared_join_tests {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    use days_executor::{ObservationMode, SimulationImage};

    #[global_allocator]
    static ALLOCATOR: PeakAllocation = PeakAllocation;
    struct PeakAllocation;

    thread_local! {
        static PEAK: Cell<Option<usize>> = const { Cell::new(None) };
    }

    fn record(bytes: usize) {
        let _ = PEAK.try_with(|peak| {
            if let Some(old) = peak.get() {
                peak.set(Some(old.max(bytes)));
            }
        });
    }

    // SAFETY: all operations forward the original arguments to System unchanged.
    unsafe impl GlobalAlloc for PeakAllocation {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            record(layout.size());
            unsafe { System.alloc(layout) }
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            record(layout.size());
            unsafe { System.alloc_zeroed(layout) }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
            record(size);
            unsafe { System.realloc(ptr, layout, size) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            unsafe { System.dealloc(ptr, layout) }
        }
    }

    fn peak_allocation<T>(plan: impl FnOnce() -> T) -> (T, usize) {
        PEAK.set(Some(0));
        let result = plan();
        (result, PEAK.take().unwrap())
    }

    // k sends to host 1 and k compute stages sharing one k-entry inbound join.
    fn shared_join(k: usize) -> SimulationImage {
        let mut text = String::from(
            r#"seed = 26
edges = [[0, 2], [1, 2]]
hosts = [0, 1]
duration = 0.05
[switch]
port_rate = 8000000000
capacity = 200
discipline = "FIFO"
drop = "TailDrop"
"#,
        );
        let sends = (0..k).map(|i| format!("send{i}")).collect::<Vec<_>>();
        for name in &sends {
            text.push_str(&format!(
                r#"[[collective]]
name = "{name}"
collective_type = "SendRecv"
flow_type = "RoCE"
flow_count = 2
sources = [0, 1]
[collective.traffic]
initial_delay = 0.0
size = 1000
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}
[collective.traffic.dcqcn]
max_rate_gbps = 8.0
[collective.traffic.roce]
retransmit_timeout_ns = 1000000
"#
            ));
        }
        for i in 0..k {
            let after = if i == 0 { &sends[..] } else { &sends[..1] };
            text.push_str(&format!(
                "\n[[compute]]\nname = \"c{i}\"\nhosts = [1]\nduration_ns = 1000\nafter = {after:?}\n"
            ));
        }
        let file = tempfile::NamedTempFile::new().unwrap();
        std::fs::write(file.path(), text).unwrap();
        let mut image = days::scenario::compile_config(file.path()).unwrap();
        assert_eq!(image.stage_joins.len(), k);
        let stages = &mut image.host_states[1].stages;
        assert_eq!(stages.len(), k);
        let dependencies = stages[0].unwrap().dependencies;
        assert_eq!(dependencies.inbound.count() as usize, k);
        for stage in stages {
            stage.as_mut().unwrap().dependencies = dependencies;
        }
        image
    }

    #[test]
    fn preflight_scratch_is_bounded_by_flows_for_a_shared_inbound_join() {
        for k in [128, 256, 512, 1024] {
            let image = shared_join(k);
            assert_eq!(image.flows.len(), 2 * k);
            // Largest observed scratch allocation is 96 B/flow. Collecting
            // k² flow IDs before deduplication would cost 512–4096 B/flow.
            let budget = 128 * image.flows.len();
            let mode = ObservationMode::Summary;
            #[cfg(all(feature = "metal", target_vendor = "apple"))]
            {
                use days_executor::{MetalConfig, MetalError, size_metal_plan_for_testing};
                let config = MetalConfig {
                    max_device_bytes: Some(1),
                    ..Default::default()
                };
                let (result, peak) =
                    peak_allocation(|| size_metal_plan_for_testing(&image, None, config, mode));
                eprintln!("metal k={k} peak={peak} result={result:?}");
                assert!(matches!(
                    result,
                    Err(MetalError::DeviceMemoryExceeded { limit_bytes: 1, .. })
                ));
                assert!((1..=budget).contains(&peak), "{peak} bytes for k={k}");
            }
            #[cfg(any(feature = "cuda", feature = "cuda-planner-test"))]
            {
                use days_executor::{CudaConfig, CudaError, size_cuda_plan_for_testing};
                let config = CudaConfig {
                    max_device_bytes: Some(1),
                    ..Default::default()
                };
                let (result, peak) =
                    peak_allocation(|| size_cuda_plan_for_testing(&image, None, config, mode));
                eprintln!("cuda k={k} peak={peak} result={result:?}");
                assert!(matches!(
                    result,
                    Err(CudaError::DeviceMemoryExceeded { limit_bytes: 1, .. })
                ));
                assert!((1..=budget).contains(&peak), "{peak} bytes for k={k}");
            }
        }
    }
}
