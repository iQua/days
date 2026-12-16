//! Check input parameters and complete results for the open-loop, closed-loop and
//! rack-local evaluation fixtures. The short open-loop and closed-loop workloads
//! share a fat tree and traffic matrix.
//!
//! Compare Scalar with CPU and, when enabled on Apple platforms, Metal. The frozen
//! anchors use the byte count and FNV-1a64 hash of the complete pretty-printed
//! `RunResult`, as in the CLI's `record=days_result`. Each ignored test specifies
//! its observation horizon.

#[path = "support/open_loop.rs"]
mod open_loop;

use std::fmt::{self, Debug, Write as _};
use std::path::PathBuf;

use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, ObservationMode, RunResult, SimulationImage, run_cpu_with_observations,
    run_scalar_with_observations, validate,
};

const FNV1A64_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A64_PRIME: u64 = 0x0000_0100_0000_01b3;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Fingerprint {
    bytes: u64,
    fnv1a64: u64,
}

struct FingerprintWriter(Fingerprint);

impl fmt::Write for FingerprintWriter {
    fn write_str(&mut self, value: &str) -> fmt::Result {
        self.0.bytes = self
            .0
            .bytes
            .checked_add(value.len() as u64)
            .ok_or(fmt::Error)?;
        self.0.fnv1a64 = value.bytes().fold(self.0.fnv1a64, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(FNV1A64_PRIME)
        });
        Ok(())
    }
}

fn fingerprint(value: &impl Debug) -> Fingerprint {
    let mut writer = FingerprintWriter(Fingerprint {
        bytes: 0,
        fnv1a64: FNV1A64_OFFSET_BASIS,
    });
    write!(&mut writer, "{value:#?}").expect("debug serialization length must fit in u64");
    writer.0
}

fn fixture_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs/benchmarks/evaluation")
        .join(name)
}

fn fixture_table(name: &str) -> toml::Table {
    std::fs::read_to_string(fixture_path(name))
        .unwrap_or_else(|error| panic!("{name} must be readable: {error}"))
        .parse::<toml::Table>()
        .unwrap_or_else(|error| panic!("{name} must parse: {error}"))
}

fn lower(name: &str) -> SimulationImage {
    let path = fixture_path(name);
    compile_config(&path).unwrap_or_else(|error| panic!("{} must lower: {error}", path.display()))
}

fn scalar_run(image: &SimulationImage, horizon_ns: Option<u64>) -> RunResult {
    run_scalar_with_observations(image, horizon_ns, ObservationMode::Summary)
        .expect("scalar run must succeed")
}

/// Runs the fixture on every backend this machine can reach and returns the shared result.
///
/// Scalar is the reference. CPU is run at two different worker counts because the worker count is
/// a host scheduling parameter and must be invisible in complete state. Metal joins on Apple
/// hardware. CUDA is NOT reachable here; the four-backend claim for these fixtures is closed by
/// the next measurer round on boston/madrid, and is not asserted by this test.
fn identical_across_local_backends(
    name: &str,
    image: &SimulationImage,
    horizon_ns: Option<u64>,
) -> Fingerprint {
    validate(image, Backend::Scalar).unwrap_or_else(|error| panic!("{name} scalar: {error}"));
    let scalar = scalar_run(image, horizon_ns);
    let reference = fingerprint(&scalar);

    for workers in [2_usize, 4] {
        validate(image, Backend::Cpu { workers })
            .unwrap_or_else(|error| panic!("{name} cpu {workers}: {error}"));
        let cpu = run_cpu_with_observations(
            image,
            horizon_ns,
            CpuConfig {
                workers,
                ..CpuConfig::default()
            },
            ObservationMode::Summary,
        )
        .unwrap_or_else(|error| panic!("{name} cpu {workers} run: {error}"));
        assert_eq!(
            cpu.result, scalar,
            "{name}: CPU with {workers} workers diverged from scalar"
        );
        assert_eq!(fingerprint(&cpu.result), reference);
    }

    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        use days_executor::{MetalConfig, MetalExecutor};
        let executor = MetalExecutor::new().expect("Metal executor must initialize");
        let run = executor
            .run_with_observations(
                image,
                horizon_ns,
                MetalConfig::default(),
                ObservationMode::Summary,
            )
            .unwrap_or_else(|error| panic!("{name} metal run: {error}"));
        assert_eq!(run.result, scalar, "{name}: Metal diverged from scalar");
        assert_eq!(fingerprint(&run.result), reference);
    }

    reference
}

fn assert_anchor(name: &str, actual: Fingerprint, bytes: u64, fnv1a64: u64) {
    assert_eq!(
        actual,
        Fingerprint { bytes, fnv1a64 },
        "{name}: frozen anchor moved (got bytes={} fnv1a64={:016x})",
        actual.bytes,
        actual.fnv1a64
    );
}

// -------------------------------------------------------------------------------------------
// Open-loop k = 32 fat tree at 10%, 30%, 60% and 90% offered host load.
// -------------------------------------------------------------------------------------------

/// Only the packet interval changes across the four loads. Keep the fabric, traffic
/// matrix, routing, packet size, per-flow byte budget, horizon and seed fixed.
#[test]
fn open_loop_load_sweep_varies_the_packet_interval() {
    const POINTS: [(&str, f64); 4] = [
        ("open_loop_k32_load_10.toml", 0.000_001_232),
        ("open_loop_k32_load_30.toml", 0.000_000_411),
        ("open_loop_k32_load_60.toml", 0.000_000_205),
        ("open_loop_k32_load_90.toml", 0.000_000_137),
    ];
    for (name, interval) in POINTS {
        let config = fixture_table(name);
        assert_eq!(config["seed"].as_integer(), Some(21_032), "{name} seed");
        assert_eq!(
            config["duration"].as_float(),
            Some(0.000_020),
            // This sweep spans 20 slots of 1,000 ns. The 20 ms fixtures in
            // `tests/open_loop_20ms_fixtures.rs` span 20,000 such slots.
            "{name} horizon must be 20 us, i.e. 20 quanta of GeDES's 1,000 ns timeslot"
        );
        assert_eq!(config["topology"]["fat_tree"]["k"].as_integer(), Some(32));
        assert_eq!(
            config["topology"]["fat_tree"]["hosts_per_edge"].as_integer(),
            Some(16)
        );
        assert_eq!(
            config["switch"]["port_rate"].as_integer(),
            Some(100_000_000_000)
        );
        assert_eq!(config["switch"]["capacity"].as_integer(), Some(1_024));
        assert_eq!(config["link"]["propagation_ns"].as_integer(), Some(1_000));
        assert_eq!(
            config["routing"]["policy"].as_str(),
            Some("FatTreeEcmp"),
            "{name}: single-path routing concentrates cross-pod flows onto few cores (E1 k=32: 6 of 256, busiest 53%) — ECMP required for comparability"
        );

        let flow_set = &config["flow_set"][0];
        assert_eq!(
            flow_set["flow_count"].as_integer(),
            Some(8_192),
            "{name}: every host must be a source, as in GeDES's UDP mode"
        );
        assert_eq!(flow_set["pairing"].as_str(), Some("SwitchOffsetHalf"));
        let traffic = &flow_set["traffic"];
        assert_eq!(
            traffic["pkt_size_dist"]["low"].as_integer(),
            Some(1_540),
            "{name}: 1,460 B payload + 80 B header, matched to GeDES on the wire"
        );
        assert_eq!(traffic["size"].as_integer(), Some(1_540_000));
        assert_eq!(
            traffic["arr_dist"]["low"].as_float(),
            Some(interval),
            "{name} interval"
        );
        assert_eq!(traffic["arr_dist"]["low"], traffic["arr_dist"]["high"]);
    }
}

/// Check disclosed pacing and the independently observed finite-window load.
#[test]
fn open_loop_achieved_offered_load_matches_the_disclosed_values() {
    for load in [10, 30, 60, 90] {
        let name = format!("open_loop_k32_load_{load}.toml");
        open_loop::check_load(&name, load, 20_000, 1_000);
    }
}

/// No packets drop in the first 20 us at any load. The longer run tests how
/// the same static ECMP routes behave after queues have had time to fill.
#[test]
#[ignore = "explicit P12 E1 anchor: full 20 us horizon on all four points"]
fn open_loop_anchors_are_drop_free_and_identical_across_local_backends() {
    const ANCHORS: [(&str, u64, u64, u128); 4] = [
        (
            "open_loop_k32_load_10.toml",
            70_809_309,
            0x951c_ad2c_3d9f_39f8,
            139_264,
        ),
        (
            "open_loop_k32_load_30.toml",
            131_534_072,
            0x2dbb_d522_d243_3b86,
            401_408,
        ),
        (
            "open_loop_k32_load_60.toml",
            256_696_554,
            0xb1ba_5a9d_872d_abbc,
            802_816,
        ),
        (
            "open_loop_k32_load_90.toml",
            379_505_175,
            0x8ae1_9e3f_4c91_b029,
            1_196_032,
        ),
    ];
    for ((name, bytes, fnv1a64, sourced), percent) in
        ANCHORS.into_iter().zip([10.472, 30.184, 60.368, 89.936])
    {
        let image = lower(name);
        let scalar = scalar_run(&image, None);
        assert_eq!(scalar.summary.sourced_packets, sourced, "{name} sourced");
        open_loop::Traffic::read(name).check_window(
            &image,
            scalar.summary,
            image.stop_time_ns,
            percent,
        );
        assert_eq!(
            scalar.summary.dropped_packets, 0,
            "{name}: E1 must be drop-free; GeDES reports no queue overflow on this matrix"
        );
        assert_anchor(
            name,
            identical_across_local_backends(name, &image, None),
            bytes,
            fnv1a64,
        );
    }
}

// -------------------------------------------------------------------------------------------
// Closed-loop TCP Reno on the same k = 32 fabric and traffic matrix.
// -------------------------------------------------------------------------------------------

#[test]
fn closed_reno_reuses_open_loop_fabric_and_pairing() {
    let open_loop_90 = fixture_table("open_loop_k32_load_90.toml");
    let closed_reno = fixture_table("tcp_reno_closed_k32.toml");
    for key in ["topology", "switch", "link", "routing"] {
        assert_eq!(
            open_loop_90[key], closed_reno[key],
            "E2 must share E1's {key}"
        );
    }
    assert_eq!(closed_reno["seed"], open_loop_90["seed"]);
    assert_eq!(
        closed_reno["duration"].as_float(),
        Some(0.001_152),
        "E2 needs the standing k=32 closed-loop horizon: 20 us is under two round trips"
    );
    let flow_set = &closed_reno["flow_set"][0];
    assert_eq!(flow_set["flow_type"].as_str(), Some("TCP"));
    assert_eq!(flow_set["flow_count"].as_integer(), Some(8_192));
    assert_eq!(flow_set["pairing"].as_str(), Some("SwitchOffsetHalf"));
    assert_eq!(
        flow_set["traffic"]["pkt_size_dist"]["low"].as_integer(),
        Some(1_460),
        "GeDES's as-shipped TCP payload, and E1's wire packet minus the same 80 B header"
    );
    assert_eq!(
        flow_set["traffic"]["size"].as_integer(),
        Some(16_777_216),
        "a 100 Gbit/s host can place at most 14.4 MB in 1.152 ms, so no flow may complete"
    );
}

#[test]
#[ignore = "explicit P12 E2 anchor: 50 us probe horizon, not the fixture's 1.152 ms"]
fn closed_reno_anchor_is_identical_across_local_backends() {
    let name = "tcp_reno_closed_k32.toml";
    let image = lower(name);
    assert_anchor(
        name,
        identical_across_local_backends(name, &image, Some(50_000)),
        CLOSED_RENO_ANCHOR_BYTES,
        CLOSED_RENO_ANCHOR_FNV,
    );
}

// -------------------------------------------------------------------------------------------
// F-HET, F-BURST, F-TOPO, AQM — the wave-4 showcase fixtures.
// -------------------------------------------------------------------------------------------

#[test]
fn fat_tree_delay_tiers_span_100_to_10000_ns() {
    let name = "fat_tree_k8_tiered_delays.toml";
    let config = fixture_table(name);
    let tiers = &config["link"]["propagation_tiers"];
    assert_eq!(tiers["host_to_edge_ns"].as_integer(), Some(100));
    assert_eq!(tiers["edge_to_aggregation_ns"].as_integer(), Some(1_000));
    assert_eq!(tiers["aggregation_to_core_ns"].as_integer(), Some(10_000));
    assert!(
        config["link"].get("propagation_ns").is_none(),
        "a tiered fixture must not also declare a uniform delay"
    );

    let image = lower(name);
    let mut delays = image
        .links
        .iter()
        .map(|link| link.propagation_ns)
        .collect::<Vec<_>>();
    delays.sort_unstable();
    delays.dedup();
    assert_eq!(
        delays,
        vec![100, 1_000, 10_000],
        "all three tiers must be present in the one image"
    );

    // The rack-local phase must fall silent strictly before the horizon, and strictly before the
    // inter-pod phase does: that gap is the whole showcase.
    let rack = &config["flow_set"][0];
    let inter_pod = &config["flow_set"][1];
    assert_eq!(rack["pairing"].as_str(), Some("SameSwitchNext"));
    assert_eq!(inter_pod["pairing"].as_str(), Some("SwitchOffsetHalf"));
    let last_emission = |set: &toml::Value, packet_bytes: u64| {
        let size = set["traffic"]["size"].as_integer().unwrap() as u64;
        let interval = set["traffic"]["arr_dist"]["low"].as_float().unwrap();
        (size.div_ceil(packet_bytes) - 1) as f64 * interval
    };
    let rack_end = last_emission(rack, 1_540);
    let inter_pod_end = last_emission(inter_pod, 1_540);
    let horizon = config["duration"].as_float().unwrap();
    assert!(
        rack_end < inter_pod_end && inter_pod_end < horizon,
        "rack phase must end ({rack_end}) before the inter-pod phase ({inter_pod_end}) and both \
         before the horizon ({horizon})"
    );

    // The sparsity sentence in the fixture header is load-bearing for the wave-4 honesty
    // constraint, so the number in it is pinned rather than asserted by eye. 128 x 25 + 32 x 20.
    let result = scalar_run(&image, None);
    assert_eq!(result.summary.sourced_packets, 3_840);
}

#[test]
fn byte_terminated_coflows_start_250_us_apart_and_drain() {
    let name = "burst_coflow_phases.toml";
    let config = fixture_table(name);
    assert!(
        config.get("collective").is_none(),
        "{name}: a collective phrasing is refused on the device backends, so this fixture must \
         stay on a generator every backend supports"
    );
    let phases = config["flow_set"].as_array().expect("four coflow phases");
    assert_eq!(phases.len(), 4);
    let mut delays = Vec::new();
    for phase in phases {
        assert_eq!(phase["flow_type"].as_str(), Some("TCP"));
        assert_eq!(phase["flow_count"].as_integer(), Some(16));
        assert_eq!(phase["pairing"].as_str(), Some("SwitchOffsetHalf"));
        assert_eq!(phase["traffic"]["size"].as_integer(), Some(146_000));
        assert_eq!(
            phase["traffic"]["tcp"]["cc_algorithm"].as_str(),
            Some("TCPReno"),
            "{name}: the closed loop IS the protocol depth this fixture claims"
        );
        delays.push(phase["traffic"]["initial_delay"].as_float().unwrap());
    }
    assert_eq!(delays, vec![0.0, 0.000_250, 0.000_500, 0.000_750]);
    assert_eq!(config["duration"].as_float(), Some(0.001_000));

    // The silences are only real if every phase drains before the next one starts. Nothing
    // resident and nothing pending at the horizon is the evidence.
    let image = lower(name);
    assert_eq!(image.flows.len(), 4 * 16);
    let result = scalar_run(&image, None);
    assert_eq!(result.pending_events.len(), 0, "{name}: fabric must drain");
    assert_eq!(
        result.resident_packets.len(),
        0,
        "{name}: fabric must drain"
    );
    assert_eq!(result.summary.dropped_packets, 0);
}

#[test]
fn balanced_dragonfly_uses_non_fat_tree_addressing() {
    let name = "dragonfly_g33.toml";
    let config = fixture_table(name);
    let dragonfly = &config["topology"]["dragonfly"];
    assert_eq!(dragonfly["routers_per_group"].as_integer(), Some(8));
    assert_eq!(dragonfly["global_ports_per_router"].as_integer(), Some(4));
    assert_eq!(dragonfly["hosts_per_router"].as_integer(), Some(4));
    assert!(
        config.get("routing").is_none(),
        "minimal dragonfly routing has no equal-cost set to spread over"
    );

    let image = lower(name);
    // g = a*h + 1 = 33 groups, 264 routers, 1,056 hosts.
    // Undirected fabric links: 33 * C(8,2) intra-group + C(33,2) global.
    let fabric_links = 33 * 28 + 33 * 32 / 2;
    assert_eq!(image.links.len(), 2 * fabric_links + 2 * 1_056);
    assert_eq!(image.flows.len(), 1_056);

    // With more than one host per router the endpoint sampler shuffles and pairs index i with
    // (i + n/2) mod n; at n = 1,056 that offset IS n/2, so the matrix is a fixed-point-free
    // involution, not a draw from the full symmetric group. The header says so; this pins it.
    let mut partner = std::collections::BTreeMap::<u64, u64>::new();
    for flow in &image.flows {
        assert_ne!(flow.source, flow.target, "no host may send to itself");
        assert!(partner.insert(flow.source.0, flow.target.0).is_none());
    }
    assert_eq!(partner.len(), 1_056);
    for (source, target) in &partner {
        assert_eq!(
            partner.get(target),
            Some(source),
            "host {source} pairs with {target}, but {target} does not pair back"
        );
    }
}

#[test]
fn aqm_fixture_marks_below_a_tight_threshold_under_a_32_to_1_incast() {
    let name = "aqm_alias_incast32.toml";
    let config = fixture_table(name);
    assert_eq!(config["switch"]["drop"].as_str(), Some("TailDrop"));
    assert_eq!(config["switch"]["capacity"].as_integer(), Some(64));
    assert_eq!(
        config["switch"]["ecn_capacity_bytes"].as_integer(),
        Some(64 * 512)
    );
    assert_eq!(
        config["switch"]["ecn"]["kmin_bytes"].as_integer(),
        Some(8 * 512)
    );
    assert_eq!(
        config["switch"]["ecn"]["kmax_bytes"].as_integer(),
        Some(8 * 512)
    );
    assert_eq!(
        config["routing"]["policy"].as_str(),
        Some("FatTreeEcmp"),
        "without it the senders would also pile onto one core switch and the fixture would no \
         longer isolate the receiver-port AQM"
    );
    let flows = config["flow"].as_array().expect("explicit incast flows");
    assert_eq!(flows.len(), 32);
    for (index, flow) in flows.iter().enumerate() {
        assert_eq!(
            flow["flow_type"].as_str(),
            Some("PacketDistribution"),
            "{name}: no ECN-reacting protocol reaches all four backends, so this fixture stays \
             open-loop and keeps the marking decision itself as the observable"
        );
        let graph = flow["graph"].as_array().unwrap()[0].as_array().unwrap();
        assert_eq!(graph[0].as_integer(), Some(index as i64 + 1));
        assert_eq!(
            graph[1].as_integer(),
            Some(0),
            "every sender targets host 0"
        );
    }

    // The threshold has to be crossed, or there is no marking decision to alias. Marks live on
    // packets that are still in the fabric at the horizon and on packets queued in the switches.
    let image = lower(name);
    assert_eq!(image.flows.len(), 32);
    let result = scalar_run(&image, None);
    let marked_resident = result
        .resident_packets
        .iter()
        .filter(|packet| packet.ecn_marked)
        .count();
    assert!(
        marked_resident > 0,
        "{name}: no packet crossed the ECN threshold, so there is nothing to alias"
    );
}

/// Frozen showcase anchors, one test each so that a capability boundary hit by one fixture cannot
/// hide the state of the others.
macro_rules! showcase_anchor {
    ($test:ident, $fixture:literal, $bytes:literal, $fnv:literal) => {
        #[test]
        #[ignore = "explicit P12 showcase anchor: full horizon"]
        fn $test() {
            let image = lower($fixture);
            assert_anchor(
                $fixture,
                identical_across_local_backends($fixture, &image, None),
                $bytes,
                $fnv,
            );
        }
    };
}

showcase_anchor!(
    tiered_delay_anchor_is_identical_across_local_backends,
    "fat_tree_k8_tiered_delays.toml",
    692_615,
    0xe31a_26ac_20c5_b24b
);
showcase_anchor!(
    coflow_anchor_is_identical_across_local_backends,
    "burst_coflow_phases.toml",
    216_717,
    0xc0d4_21d4_59ae_a53f
);
showcase_anchor!(
    dragonfly_anchor_is_identical_across_local_backends,
    "dragonfly_g33.toml",
    7_343_196,
    0x016f_d8e5_6994_926e
);
showcase_anchor!(
    aqm_anchor_is_identical_across_local_backends,
    "aqm_alias_incast32.toml",
    827_241,
    0x8b3c_a55f_7c1f_9e1d
);

// -------------------------------------------------------------------------------------------
// Rack-local traffic for comparison with the legacy simulator.
// -------------------------------------------------------------------------------------------

#[test]
fn rack_local_matrix_uses_byte_limits_and_default_routing() {
    for arm in ["st", "mt"] {
        let name = format!("rack_local_{arm}.toml");
        let config = fixture_table(&name);
        assert!(
            config.get("routing").is_none(),
            "{name}: legacy has no equal-cost multipath, so E3 must stay on default routing"
        );
        assert_eq!(config["topology"]["fat_tree"]["k"].as_integer(), Some(32));
        assert_eq!(config["switch"]["port_rate"].as_integer(), Some(3_200_000));
        let flows = config["flow"].as_array().expect("explicit flows");
        assert_eq!(flows.len(), 16_896);
        for flow in flows {
            let traffic = &flow["traffic"];
            assert!(
                traffic.get("size").is_some() && traffic.get("duration").is_none(),
                "{name}: every flow must be byte-terminated -- legacy emits one extra packet per \
                 duration-terminated flow"
            );
        }
        // 93.8% of packets rack-local: 8,192 flows at 4,800 packets against 8,704 at 300.
        let rack_local_packets = 8_192 * 4_800;
        let other_packets = 8_704 * 300;
        let share = rack_local_packets as f64 / (rack_local_packets + other_packets) as f64;
        assert!(
            share > 0.93,
            "{name}: the matrix must stay rack-local-dominant, got {share}"
        );
    }
}

/// The re-freeze is only a re-freeze if the flows are the ones the slide preview measured.
#[test]
fn rack_local_generator_reproduces_the_committed_fixtures_byte_for_byte() {
    let directory = std::env::temp_dir().join(format!("days-t21-e3-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("temporary output directory");
    let generator = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs/benchmarks/evaluation/gen_rack_local.py");
    let status = std::process::Command::new("python3")
        .arg(&generator)
        .arg("--out-dir")
        .arg(&directory)
        .status()
        .expect("python3 must be available to regenerate E3");
    assert!(status.success(), "E3 generator failed");
    for arm in ["st", "mt"] {
        let name = format!("rack_local_{arm}.toml");
        let regenerated = std::fs::read(directory.join(&name)).expect("regenerated fixture");
        let committed = std::fs::read(fixture_path(&name)).expect("committed fixture");
        assert!(
            regenerated == committed,
            "{name}: the committed fixture is not what the generator produces"
        );
    }
    let _ = std::fs::remove_dir_all(&directory);
}

#[test]
#[ignore = "explicit P12 E3 anchor: full 18 s simulated horizon, ~16.9k flows"]
fn rack_local_anchor_is_identical_across_local_backends() {
    let name = "rack_local_st.toml";
    let image = lower(name);
    assert_anchor(
        name,
        identical_across_local_backends(name, &image, None),
        RACK_LOCAL_ANCHOR_BYTES,
        RACK_LOCAL_ANCHOR_FNV,
    );
}

/// The rack-local fixtures differ only in the legacy threading settings.
/// Days ignores these keys, so both inputs must lower to the same image.
#[test]
#[ignore = "explicit P12 E3 gate: lowers two 3.8 MB fixtures"]
fn rack_local_arms_lower_to_the_same_image() {
    let st = lower("rack_local_st.toml");
    let mt = lower("rack_local_mt.toml");
    assert_eq!(fingerprint(&st), fingerprint(&mt));
}

// The closed-loop anchor uses the first 50 us of a 1.152 ms run. The rack-local
// anchor covers all 18 simulated seconds and checks the full 41,932,800 packets.
const CLOSED_RENO_ANCHOR_BYTES: u64 = 218_993_720;
const CLOSED_RENO_ANCHOR_FNV: u64 = 0x2e8b_31d8_1ccd_20f9;
const RACK_LOCAL_ANCHOR_BYTES: u64 = 50_178_088;
const RACK_LOCAL_ANCHOR_FNV: u64 = 0x803c_69f2_c227_23cc;
