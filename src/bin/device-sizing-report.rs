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
        .unwrap_or_else(|error| panic!("failed to lower {}: {error}", path.display()));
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
    any(feature = "cuda-planner-test", all(feature = "cuda", feature = "test"))
))]
mod partition_tests {
    use days_executor::partition::{PartitionMap, PartitionPolicy};
    use days_executor::{
        CpuConfig, CudaConfig, CudaError, ObservationMode, cuda_partition_plan_report_for_testing,
        run_cpu_with_observations,
    };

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

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn partition_exchange_overflow_is_a_validation_error() {
        let image = days::scenario::compile_config("configs/ci/executor_smoke.toml").unwrap();
        let map = PartitionMap::compute(&image, 2, PartitionPolicy::Lpt, None).unwrap();
        let mut config = CudaConfig {
            max_observations: Some(14_411_518_807_585_565),
            ..Default::default()
        };
        // The 122-word base fits with seven bytes to spare. A shorter worklist
        // also leaves room for the metadata, but not for the exchange plane.
        for entries in [122, 100] {
            config.capacity_floors.worklist_entries_total = entries;
            let plan = cuda_partition_plan_report_for_testing(
                &image,
                None,
                config,
                ObservationMode::Full,
                Some((&map, 0)),
            );
            assert!(matches!(plan, Err(CudaError::Validation(_))));
        }
    }

    #[test]
    #[ignore = "release check of both B4 policies at the 25 ms CPU checkpoint"]
    fn partition_b4_refusals_match_the_materialized_plans() {
        let mut image =
            days::scenario::compile_config("tests/fixtures/aicb/b4-simai.toml").unwrap();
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
            "configs/p14/dcqcn_simple_zero_xoff.toml",
            "configs/p15/roce_lossless_pfc.toml",
            "configs/p15/roce_gbn_lossy.toml",
            "configs/p15/hostpfc_multi_qp_tcp.toml",
            "configs/p15/roce_compute_dag.toml",
            "configs/p16/rail_mini_tcp_allgather.toml",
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
