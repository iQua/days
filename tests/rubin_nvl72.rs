//! Vera Rubin rack placement, full-config lowering, and reduced exactness tests.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    time::Instant,
};

use days::{
    scenario::compile_config,
    topos::rail::{RailTopology, ServerLocality},
};
use days_executor::{
    Backend, CollectiveAlgorithm, NodeKind, SimulationImage, StageRole, size_default_device_plan,
    validate,
};

const INKLING: &str = "rubin-nvl72-1rack-inkling.toml";
const DEEPSEEK: &str = "rubin-nvl72-1rack-deepseek-v3.toml";
const PACKET: &str = "rubin-nvl72-1rack-inkling-packet.toml";
const INKLING_16: &str = "rubin-nvl72-16racks-inkling.toml";
const DEEPSEEK_16: &str = "rubin-nvl72-16racks-deepseek-v3.toml";

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("configs/workloads")
        .join(name)
}

fn fixture_text(name: &str) -> String {
    fs::read_to_string(fixture(name)).unwrap_or_else(|error| panic!("{name}: {error}"))
}

#[test]
fn deepseek_ledger_counts_routed_slots_and_excludes_shared_experts() {
    for name in [DEEPSEEK, DEEPSEEK_16] {
        let config: toml::Table = toml::from_str(&fixture_text(name)).unwrap();
        let template = &config["workload"]["template"];
        let distinct = template["distinct_parameters"].as_integer().unwrap();
        let routed = template["routed_expert_parameters"].as_integer().unwrap();
        assert_eq!(distinct - routed, 14_563_302_400, "{name}");
        assert_eq!(routed, 735_647_367_168, "{name}");
        // Align the ordinary-DP chunks without increasing the distinct parameter count.
        assert_eq!(template["tp_replicas"]["other"].as_integer(), Some(6_656));
    }
}

fn lower(path: &Path) -> SimulationImage {
    compile_config(path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

fn check_topology(name: &str, image: &SimulationImage, racks: u32, experts: i64) {
    let config: toml::Table = toml::from_str(&fixture_text(name)).unwrap();
    let topology = config["topology"]["spectrum_x"].clone().try_into().unwrap();
    let rail = RailTopology::new(&topology).unwrap().profile();
    let packet = name == PACKET;
    let (servers, gpus_per_server, asws, psws, lps, fabric_rate) = if packet {
        (36, 2, 2, 1, 148, 12_000_000_000_000)
    } else {
        (
            racks,
            72,
            72,
            racks,
            (288 * racks) as usize,
            1_600_000_000_000,
        )
    };
    assert_eq!(rail.gpus, 72 * racks, "{name}");
    assert_eq!(rail.servers(), servers, "{name}");
    assert_eq!(rail.gpus_per_server, gpus_per_server, "{name}");
    assert_eq!((rail.asws, rail.psws), (asws, psws), "{name}");
    assert_eq!(rail.nic_rate_bps, fabric_rate, "{name}");
    assert_eq!(rail.uplink_rate_bps, fabric_rate, "{name}");
    assert_eq!(rail.nvlink_rate_bps, 12_000_000_000_000, "{name}");
    assert_eq!(image.host_states.len(), rail.gpus as usize, "{name}");
    assert_eq!(image.nodes.len(), lps, "{name}");
    let physical_switches: BTreeSet<_> = image
        .switch_states
        .iter()
        .map(|port| port.physical_switch)
        .collect();
    assert_eq!(physical_switches.len(), (asws + psws) as usize, "{name}");

    let template = &config["workload"]["template"];
    assert_eq!(
        template["sequence_length"].as_integer(),
        Some(4096),
        "{name}"
    );
    assert_eq!(template["experts"].as_integer(), Some(experts), "{name}");
    assert_eq!(
        template["parallelism"]["ep"].as_integer(),
        Some(36),
        "{name}"
    );
    assert_eq!(
        template["parallelism"]["tp"].as_integer(),
        Some(2),
        "{name}"
    );
    assert_eq!(
        template["micro_batch"].as_integer(),
        Some(if racks == 1 { 1 } else { 9 }),
        "{name}"
    );
    assert_eq!(image.seeded_all_to_alls.is_empty(), racks != 1, "{name}");
    let traffic = &template["transport"]["traffic"];
    let mtu = traffic["pkt_size_dist"]["high"].as_integer().unwrap() as u64;
    let window = traffic["roce"]["window_bytes"].as_integer().unwrap() as u64;
    let reachable = ServerLocality::new(rail).max_bdp_bytes(mtu).unwrap();
    if servers == 1 {
        // Every distinct pair crosses only NVLink: (4 × 25 + 2 × 6) ns at 1500 B/ns.
        assert_eq!(reachable, 168_000, "{name}");
        assert_eq!(window, 836_000, "{name}");
        assert!(window >= reachable, "{name}");
    } else {
        assert_eq!(window, if packet { 336_000 } else { 836_000 }, "{name}");
        assert_eq!(reachable, window, "{name}");
    }
    let kmin = config["switch"]["ecn_by_rate"][0]["kmin_bytes"]
        .as_integer()
        .unwrap();
    for tier in config["link"]["pfc"]["by_tier"].as_array().unwrap() {
        assert!(kmin < tier["xoff"][3].as_integer().unwrap(), "{name}");
    }
    if packet {
        assert_eq!(traffic["roce"]["congestion_control"].as_str(), Some("none"));
        check_packet_spine(image, u64::from(rail.psw_index(0)));
    }
}

fn check_packet_spine(image: &SimulationImage, spine: u64) {
    let mut flows_by_collective = BTreeMap::new();
    for host in &image.host_states {
        for (generator, stage) in host.generators_with_stages() {
            let Some(StageRole::Collective(id)) = stage.map(|stage| stage.role) else {
                continue;
            };
            let flow = &image.flows[generator.flow.0 as usize];
            let transits_spine = flow.route.iter().any(|link| {
                let egress = image.links[link.0 as usize].source;
                let node = &image.nodes[egress.0 as usize];
                node.kind == NodeKind::Switch
                    && image.switch_states[node.state_slot as usize].physical_switch == spine
            });
            if transits_spine {
                *flows_by_collective
                    .entry((id.algorithm, id.group_size, id.declared_total_bytes))
                    .or_insert(0) += 1;
            }
        }
    }
    // EP36 and DP36 stay on their rails. Only the joint token counts and world reductions
    // need the spine. Count each lowered data flow that crosses it once.
    assert_eq!(
        flows_by_collective,
        BTreeMap::from([
            ((CollectiveAlgorithm::AllGather, 72, 82_944), 245_376),
            ((CollectiveAlgorithm::RingAllReduce, 72, 4_096), 20_448),
        ])
    );
}

#[test]
fn one_rack_scenarios_lower_with_the_expected_fabrics() {
    for (name, experts) in [(PACKET, 144), (INKLING, 144), (DEEPSEEK, 288)] {
        let image = lower(&fixture(name));
        check_topology(name, &image, 1, experts);
        validate(&image, Backend::Cuda).unwrap_or_else(|error| panic!("{name}: {error}"));
        assert!(!image.flows.is_empty(), "{name}");
        assert_eq!(
            image.flows.iter().any(|flow| !flow.route.is_empty()),
            name == PACKET
        );
    }
}

#[cfg(feature = "test")]
#[test]
fn expert_and_tensor_parallel_groups_stay_inside_each_rack() {
    use days::{scenario::workload::Algorithm, workload::template::inspect};

    for (name, racks) in [
        (INKLING, 1),
        (DEEPSEEK, 1),
        (INKLING_16, 16),
        (DEEPSEEK_16, 16),
    ] {
        // Inspect the real group memberships before uniform EP and local TP fuse into delays.
        let plan = inspect(&fixture_text(name)).unwrap_or_else(|error| panic!("{name}: {error}"));
        let mut ep_groups = BTreeSet::new();
        let mut tp_groups = BTreeSet::new();
        for row in &plan.rows {
            let group = &row.group;
            if row.algorithm == Algorithm::AllToAll {
                assert_eq!(group.len(), 36, "{name}");
                ep_groups.insert(group);
            } else if group.len() == 2 {
                tp_groups.insert(group);
            } else if row.label != "token_counts" {
                continue;
            }
            let rack = group[0] / 72;
            assert!(
                group.iter().all(|rank| rank / 72 == rack),
                "{name}: {}",
                row.label
            );
        }
        let rank_set = |groups: &BTreeSet<&Vec<u32>>| {
            groups
                .iter()
                .flat_map(|group| group.iter().copied())
                .collect::<BTreeSet<_>>()
        };
        let expected: BTreeSet<_> = (0..72 * racks).collect();
        assert_eq!(ep_groups.len(), 2 * racks as usize, "{name}");
        assert_eq!(rank_set(&ep_groups), expected, "{name}");
        assert_eq!(tp_groups.len(), 36 * racks as usize, "{name}");
        assert_eq!(rank_set(&tp_groups), expected, "{name}");
    }
}

#[cfg(feature = "test")]
#[test]
fn one_rack_scenarios_finish_in_the_same_complete_state() {
    use days::{
        scenario::{compile_config_with_workload, workload::OperationKind},
        topos::route::RouteWorkers,
        workload::template::inspect,
    };
    use days_executor::{
        CpuConfig, GeneratorStatus, ObservationMode, run_cpu_with_observations,
        run_scalar_with_observations,
    };

    for name in [INKLING, DEEPSEEK, PACKET] {
        // Drain the step prefix through the first forward MoE combine, on both EP rails.
        // Shorten the sequence to 16 and keep the original model, routing and transport.
        let text = fixture_text(name).replace("sequence_length = 4096", "sequence_length = 16");
        let mut workload = inspect(&text)
            .unwrap_or_else(|error| panic!("{name}: {error}"))
            .workload;
        let first_combine = workload
            .operations
            .iter()
            .find_map(|op| match &op.kind {
                OperationKind::Collective(c)
                    if c.seeded
                        .is_some_and(|matrix| matrix.transpose && matrix.bytes_per_copy > 2) =>
                {
                    c.issue_ordinal
                }
                _ => None,
            })
            .expect("the first forward EP combine is present");
        let end = workload.operations.iter().rposition(|op| {
            matches!(&op.kind, OperationKind::Collective(c) if c.issue_ordinal == Some(first_combine))
        }).unwrap();
        workload.operations.truncate(end + 1);
        let (fabric, _) = text.split_once("[workload.template]").unwrap();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(name);
        fs::write(&path, fabric).unwrap();
        let image = compile_config_with_workload(&path, &workload, RouteWorkers::serial())
            .unwrap_or_else(|error| panic!("{name}: {error}"));
        let observation = ObservationMode::Summary;
        let scalar = run_scalar_with_observations(&image, None, observation).unwrap();
        assert!(scalar.pending_events.is_empty(), "{name}");
        assert_eq!(scalar.summary.dropped_packets, 0, "{name}");
        assert_eq!(
            scalar.summary.received_packets > 0,
            name == PACKET,
            "{name}"
        );
        assert!(
            scalar
                .host_states
                .iter()
                .flat_map(|host| &host.generators)
                .all(|generator| generator.next_emission.status == GeneratorStatus::Finished),
            "{name}: some stages did not finish"
        );
        for workers in [1, 2, 4] {
            let cpu = run_cpu_with_observations(
                &image,
                None,
                CpuConfig {
                    workers,
                    ..Default::default()
                },
                observation,
            )
            .unwrap();
            assert!(
                cpu.result == scalar,
                "{name}: CPU-{workers} differs from Scalar"
            );
        }
        #[cfg(all(feature = "metal", target_vendor = "apple"))]
        {
            let config = days_executor::MetalConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                ..Default::default()
            };
            let metal =
                days_executor::run_metal_with_observations(&image, None, config, observation)
                    .unwrap_or_else(|error| panic!("{name}: {error}"));
            assert!(metal.result == scalar, "{name}: Metal differs from Scalar");
        }
        #[cfg(feature = "cuda")]
        {
            let config = days_executor::CudaConfig {
                capacity_caps: days::STOCK_CAPACITY_CAPS,
                ..Default::default()
            };
            let cuda = days_executor::run_cuda_with_observations(&image, None, config, observation)
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            assert!(cuda.result == scalar, "{name}: CUDA differs from Scalar");
        }
    }
}

#[test]
#[ignore = "release gate: tens of millions of flows per 1,152-GPU training image exceed routine CI memory"]
fn sixteen_rack_scenarios_lower_and_report_default_device_plan_bytes() {
    for (name, experts) in [(INKLING_16, 144), (DEEPSEEK_16, 288)] {
        let start = Instant::now();
        let image = lower(&fixture(name));
        let lowering_ns = start.elapsed().as_nanos();
        println!(
            "record=p19_rubin_lowering fixture={name} lowering_ns={lowering_ns} flows={}",
            image.flows.len()
        );
        check_topology(name, &image, 16, experts);
        let plan =
            size_default_device_plan(&image).unwrap_or_else(|error| panic!("{name}: {error}"));
        let queue_records = plan
            .planes
            .iter()
            .find(|plane| plane.name == "queue_records")
            .unwrap();
        println!(
            "record=p19_rubin_plan fixture={name} projected_default_device_bytes={} queue_records_bytes={}",
            plan.total_device_bytes, queue_records.bytes
        );
    }
}
