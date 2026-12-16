//! Replay the native GeDES k = 32 TCP workload to completion.
//!
//! The committed seed-41 CSV fixes the size, start time and endpoints of all 8,192
//! flows. Check the source digest, regenerate the fixture byte for byte and verify
//! each flow after converting GeDES host indices to the Days attachment grid.
//! The fabric uses 100 Gbit/s ports and the Days Reno benchmark's 1,024-packet queues.
//!
//! Compare Scalar with two- and four-worker CPU runs. With Metal enabled on Apple
//! hardware, the prefix comparison includes Metal and a separate completion test
//! checks its fingerprint and capacity retries. This suite does not exercise CUDA.
//!
//! The two anchors cover the first 1.152 ms and the drained state. Each records the
//! byte count and FNV-1a64 hash of the whole summary-mode `RunResult` rendered with
//! pretty `Debug`, as in the `days` CLI's `record=days_result` line. Separate Scalar
//! round metrics pin the drain time and round count.

use std::collections::BTreeMap;
use std::fmt::{self, Debug, Write as _};
use std::path::PathBuf;

use days::scenario::compile_config;
use days::topos::build::{PairingPolicy, build_graph};
use days_executor::{
    Backend, CpuConfig, ObservationMode, RunResult, SimulationImage, run_cpu_with_observations,
    run_scalar_rounds_with_observations, run_scalar_with_observations, validate,
};

const FNV1A64_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A64_PRIME: u64 = 0x0000_0100_0000_01b3;

const FIXTURE: &str = "gedes_native_k32.toml";
const FLOW_TABLE: &str = "gedes_k32_seed41_flows.csv";

/// MD5 of the flow table from GeDES `script.py` at revision
/// `1376c638a0ae66116430f953da137d0c536675ad`. The published k = 32 sweep uses
/// `--rng_seed=41` and `--flow_time_range=10000000`. Both boston (RTX 4090,
/// sm_89, x86_64) and madrid (GB10, sm_121, aarch64) produced this digest.
/// The saturated load variant has a different digest starting with `e94a96ea`.
const FLOW_TABLE_MD5: &str = "f9eec61c11a29a998d2c849f120eb396";

// The workload, as GeDES drew it. Every one of these is arithmetic over the committed CSV.
const FLOW_COUNT: usize = 8_192;
const TOTAL_PAYLOAD_BYTES: u128 = 104_063_174_620;
const SMALLEST_FLOW_BYTES: u64 = 1_460;
const LARGEST_FLOW_BYTES: u64 = 29_200_000;
const LATEST_ARRIVAL_NS: u64 = 95_787_147;
const EARLIEST_ARRIVAL_NS: u64 = 214;
const SEGMENT_BYTES: u64 = 1_460;

// The fabric, as GeDES fixes it.
const FT_K: i64 = 32;
const HOSTS_PER_EDGE: i64 = 16;
const EDGE_SWITCHES: usize = 512;
const PORT_RATE_BPS: i64 = 100_000_000_000;
const PROPAGATION_NS: i64 = 1_000;
/// The Days Reno benchmarks use 1,024 packets. GeDES sets `Switch_DEFAULT_EGRESS_QUEUE_SIZE = 200`.
const SWITCH_CAPACITY_PACKETS: i64 = 1_024;

/// The simulation must drain before this upper bound on `duration`, in nanoseconds.
const HORIZON_NS: u64 = 4_000_000_000;
/// Days' RTO floor (`executor/src/tcp.rs` `MIN_RTO_NS`) — RFC 6298's one second.
const RTO_FLOOR_NS: u64 = 1_000_000_000;
/// Latest armed retransmission deadline measured with 200-packet queues, where
/// seven flows waited on timers. This sizes the horizon for potential losses.
const MEASURED_LATEST_RTO_DEADLINE_NS: u64 = 1_013_783_350;
/// Scalar drained all 8,192 flows with zero drops and zero retransmitted bytes.
/// The last round's frontier gives the drain time, which the fingerprints omit.
const MEASURED_DRAIN_NS: u64 = 96_054_393;
/// The number of Scalar rounds needed to reach `MEASURED_DRAIN_NS`.
const MEASURED_ROUNDS: usize = 78_999;

/// The prefix matches the 1.152 ms GeDES measurement window and the closed-loop Reno horizon.
const PREFIX_ANCHOR_NS: u64 = 1_152_000;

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

/// One explicit TCP flow from the committed fixture.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct FixtureFlow {
    source: u64,
    target: u64,
    size_bytes: u64,
    initial_delay_ns: u64,
}

/// Parses `initial_delay` back to exact nanoseconds from the literal text.
///
/// The fixture writes nine fraction digits precisely so the value round-trips through decimal
/// without touching a float, and `toml`'s own f64 parse would defeat that. Reading the literal is
/// what Days' lowering does too (`ExactDecimal` is a source span), so this is the same arithmetic.
fn exact_nanoseconds(literal: &str) -> u64 {
    let (whole, fraction) = literal
        .split_once('.')
        .unwrap_or_else(|| panic!("initial_delay `{literal}` must be a decimal-seconds literal"));
    assert_eq!(
        fraction.len(),
        9,
        "initial_delay `{literal}` must carry exactly nine fraction digits"
    );
    whole.parse::<u64>().expect("whole seconds") * 1_000_000_000
        + fraction.parse::<u64>().expect("fraction nanoseconds")
}

/// The 8,192 explicit flows, read out of the committed fixture text.
fn fixture_flows() -> Vec<FixtureFlow> {
    let text = std::fs::read_to_string(fixture_path(FIXTURE)).expect("E4 fixture must be readable");
    let table = text.parse::<toml::Table>().expect("E4 fixture must parse");
    let flows = table["flow"].as_array().expect("E4 must use `[[flow]]`");

    // `initial_delay` has to come from the raw text, not from `toml`'s f64.
    let mut delays = Vec::with_capacity(flows.len());
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("traffic = {initial_delay = ") {
            let literal = rest.split(',').next().expect("initial_delay literal");
            delays.push(exact_nanoseconds(literal));
        }
    }
    assert_eq!(
        delays.len(),
        flows.len(),
        "every `[[flow]]` must carry one `initial_delay` literal on its own traffic line"
    );

    flows
        .iter()
        .zip(delays)
        .map(|(flow, initial_delay_ns)| {
            assert_eq!(
                flow["flow_type"].as_str(),
                Some("TCP"),
                "every E4 flow is closed-loop TCP"
            );
            let graph = flow["graph"].as_array().expect("graph");
            assert_eq!(graph.len(), 1, "one endpoint pair per explicit flow");
            let pair = graph[0].as_array().expect("endpoint pair");
            let traffic = flow["traffic"].as_table().expect("traffic");
            FixtureFlow {
                source: pair[0].as_integer().expect("source") as u64,
                target: pair[1].as_integer().expect("target") as u64,
                size_bytes: traffic["size"].as_integer().expect("size") as u64,
                initial_delay_ns,
            }
        })
        .collect()
}

/// GeDES's emitted flow table, keyed by GeDES host index: `(target index, bytes, start ns)`.
fn gedes_flow_table() -> BTreeMap<u64, (u64, u64, u64)> {
    const IP_BASE: u64 = 0xC0A8_0000;
    const IP_GROUP_SIZE: u64 = 48;
    let text =
        std::fs::read_to_string(fixture_path(FLOW_TABLE)).expect("flow table must be readable");
    let host_index = |ip: u64| {
        let offset = ip - IP_BASE;
        let (group, ordinal) = (offset / IP_GROUP_SIZE, offset % IP_GROUP_SIZE);
        assert!(ordinal < HOSTS_PER_EDGE as u64, "rack ordinal out of range");
        group * HOSTS_PER_EDGE as u64 + ordinal
    };
    let mut rows = BTreeMap::new();
    for line in text.lines().skip(1) {
        let fields = line.split(',').collect::<Vec<_>>();
        let parse = |index: usize| fields[index].parse::<u64>().expect("numeric CSV field");
        rows.insert(
            host_index(parse(0)),
            (host_index(parse(1)), parse(2), parse(3)),
        );
    }
    rows
}

/// GeDES's switch-major host index -> Days' ordinal-major host id.
fn days_host_id(gedes_index: u64) -> u64 {
    let (switch, ordinal) = (
        gedes_index / HOSTS_PER_EDGE as u64,
        gedes_index % HOSTS_PER_EDGE as u64,
    );
    ordinal * EDGE_SWITCHES as u64 + switch
}

/// Return the Scalar prefix fingerprint after comparing results and fingerprints
/// with CPU at two and four workers and, when enabled on Apple hardware, Metal.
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

/// Compare the complete Scalar run with CPU at two and four workers. The separate
/// `gedes_native_completion_on_metal_matches_the_frozen_scalar_anchor` test requires Metal to
/// finish without a capacity retry and match the same frozen fingerprint.
fn identical_across_cpu_backends(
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
    reference
}

// -------------------------------------------------------------------------------------------
// 1. Provenance.
// -------------------------------------------------------------------------------------------

/// Check the original GeDES CSV bytes, including the header and row order.
#[test]
fn the_flow_table_is_gedes_own_emitted_output() {
    let bytes = std::fs::read(fixture_path(FLOW_TABLE)).expect("flow table must be readable");
    assert_eq!(
        md5_hex(&bytes),
        FLOW_TABLE_MD5,
        "{FLOW_TABLE} is not the CSV GeDES emitted for `script.py`'s k=32 row at --rng_seed=41"
    );
    let text = String::from_utf8(bytes).expect("flow table is ASCII CSV");
    let mut lines = text.lines();
    assert_eq!(
        lines.next(),
        Some("source_ip,dst_ip,flow_size,start_timestamp,completed_timestamp,flow_completion_time"),
        "GeDES's own header must be present verbatim"
    );
    assert_eq!(lines.count(), FLOW_COUNT, "one row per host, k^3/4 = 8192");
}

/// The generator reproduces the committed fixture byte for byte.
#[test]
fn the_generator_reproduces_the_committed_fixture() {
    let directory = std::env::temp_dir().join(format!("days-t21-e4-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("temporary output directory");
    let generator = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("configs/benchmarks/evaluation/gen_gedes_native.py");
    let status = std::process::Command::new("python3")
        .arg(&generator)
        .arg("--out-dir")
        .arg(&directory)
        .status()
        .expect("python3 must be available to regenerate E4");
    assert!(status.success(), "E4 generator failed");
    let regenerated = std::fs::read(directory.join(FIXTURE)).expect("regenerated fixture");
    let committed = std::fs::read(fixture_path(FIXTURE)).expect("committed fixture");
    assert!(
        regenerated == committed,
        "{FIXTURE}: the committed fixture is not what the generator produces"
    );
    let _ = std::fs::remove_dir_all(&directory);
}

// -------------------------------------------------------------------------------------------
// 2. Workload fidelity.
// -------------------------------------------------------------------------------------------

/// Compare each source's peer, byte count and start time with the GeDES table.
/// An aggregate byte count alone would miss flows assigned the wrong size or start.
#[test]
fn every_tcp_flow_matches_native_gedes_input() {
    let gedes = gedes_flow_table();
    assert_eq!(gedes.len(), FLOW_COUNT);
    let fixture = fixture_flows();
    assert_eq!(fixture.len(), FLOW_COUNT);

    let by_source = fixture
        .iter()
        .map(|flow| (flow.source, *flow))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(
        by_source.len(),
        FLOW_COUNT,
        "one flow per source host, as GeDES generates one connection per node"
    );

    for (gedes_source, (gedes_target, size_bytes, start_ns)) in gedes {
        let source = days_host_id(gedes_source);
        let flow = by_source
            .get(&source)
            .unwrap_or_else(|| panic!("GeDES host {gedes_source} has no E4 flow"));
        assert_eq!(
            flow.target,
            days_host_id(gedes_target),
            "GeDES host {gedes_source}: endpoint does not map to GeDES's peer"
        );
        assert_eq!(
            flow.size_bytes, size_bytes,
            "GeDES host {gedes_source}: byte count is not GeDES's flow_size"
        );
        assert_eq!(
            flow.initial_delay_ns, start_ns,
            "GeDES host {gedes_source}: start instant is not GeDES's start_timestamp"
        );
    }
}

/// Pin total payload, segment alignment and the extrema of flow sizes and start times.
#[test]
fn native_tcp_totals_match_gedes_flow_table() {
    let flows = fixture_flows();
    let total = flows
        .iter()
        .map(|flow| u128::from(flow.size_bytes))
        .sum::<u128>();
    assert_eq!(
        total, TOTAL_PAYLOAD_BYTES,
        "E4's byte gate is the exact sum of GeDES's own flow_size column"
    );
    assert_eq!(
        total % u128::from(SEGMENT_BYTES),
        0,
        "GeDES draws flow sizes in 1,460 B units, so the total is a whole number of segments"
    );
    assert_eq!(
        flows.iter().map(|flow| flow.size_bytes).min(),
        Some(SMALLEST_FLOW_BYTES)
    );
    assert_eq!(
        flows.iter().map(|flow| flow.size_bytes).max(),
        Some(LARGEST_FLOW_BYTES),
        "the largest flow is GeDES's 2 x average_flow_size truncation, 20,000 segments"
    );
    assert_eq!(
        flows.iter().map(|flow| flow.initial_delay_ns).max(),
        Some(LATEST_ARRIVAL_NS)
    );
    assert_eq!(
        flows.iter().map(|flow| flow.initial_delay_ns).min(),
        Some(EARLIEST_ARRIVAL_NS),
        "the earliest of GeDES's 8,192 exponential arrivals; NOT zero, so E4 has no flow that \
         starts at the origin and its very first event is already GeDES's draw"
    );
}

/// Compare the explicit endpoints with `SwitchOffsetHalf` computed from host attachments.
/// Applying GeDES's switch-major half-offset directly to ordinal-major Days IDs would
/// pair hosts within one rack while still producing a valid permutation.
#[test]
fn gedes_native_endpoints_are_the_switch_offset_half_permutation() {
    let (_, attachments) = build_graph(
        fixture_path(FIXTURE)
            .to_str()
            .expect("fixture path is UTF-8"),
    )
    .expect("E4 topology must build");
    assert_eq!(attachments.len(), FLOW_COUNT);
    let structural = attachments
        .structural_flow_pairs(PairingPolicy::SwitchOffsetHalf, FLOW_COUNT)
        .expect("SwitchOffsetHalf must be computable on E4's grid");

    let fixture = fixture_flows();
    let stated = fixture
        .iter()
        .map(|flow| (flow.source as usize, flow.target as usize))
        .collect::<Vec<_>>();
    assert_eq!(
        stated, structural,
        "E4's explicit endpoints are not the SwitchOffsetHalf permutation GeDES's i <-> i + N/2 \
         pairing becomes on Days' host grid"
    );
    assert_eq!(
        stated[0].0, 0,
        "flows are emitted in ascending Days source host id"
    );
}

// -------------------------------------------------------------------------------------------
// 3. Contract.
// -------------------------------------------------------------------------------------------

/// Check the shared fat-tree parameters, ECMP policy, FIFO tail drop and Reno segment size.
#[test]
fn native_tcp_fabric_matches_supported_gedes_parameters() {
    let config = fixture_table(FIXTURE);
    assert_eq!(config["topology"]["category"].as_str(), Some("FatTree"));
    assert_eq!(config["topology"]["fat_tree"]["k"].as_integer(), Some(FT_K));
    assert_eq!(
        config["topology"]["fat_tree"]["hosts_per_edge"].as_integer(),
        Some(HOSTS_PER_EDGE),
        "8,192 hosts = k^3/4, GeDES's own host count"
    );
    assert_eq!(
        config["switch"]["port_rate"].as_integer(),
        Some(PORT_RATE_BPS),
        "GeDES's tx_rate = 100 bits/ns"
    );
    assert_eq!(
        config["link"]["propagation_ns"].as_integer(),
        Some(PROPAGATION_NS),
        "GeDES's popogation_delay = 1000 ns per link"
    );
    assert_eq!(config["switch"]["discipline"].as_str(), Some("FIFO"));
    assert_eq!(
        config["switch"]["drop"].as_str(),
        Some("TailDrop"),
        "GeDES's switch queues are tail-drop; it has no AQM on this path"
    );
    assert_eq!(
        config["routing"]["policy"].as_str(),
        Some("FatTreeEcmp"),
        "equal-cost multipath, stated. GeDES sprays per packet by round robin and Days selects one \
         path per flow by hash; both are ECMP over the same fat tree and neither is the other, \
         which is a disclosure, not a defect. Days' single-path table is not an option under an \
         offset permutation."
    );

    // Every flow is closed-loop Reno on a 1,460 B segment — GeDES's MSS.
    let text = std::fs::read_to_string(fixture_path(FIXTURE)).expect("fixture readable");
    assert_eq!(
        text.matches(r#"pkt_size_dist = {type = "DiscreteUniform", low = 1460, high = 1460}"#)
            .count(),
        FLOW_COUNT
    );
    assert_eq!(
        text.matches(r#"tcp = {cc_algorithm = "TCPReno"}"#).count(),
        FLOW_COUNT
    );
}

/// Keep the 1,024-packet queue depth shared with the closed-loop Reno fixture.
///
/// With GeDES's 200-packet queues, 776 tail drops among 142,738,118 sourced packets
/// affected seven flows. Only 8,185 of 8,192 flows finished by 150 ms and 8,189 by 4 s.
/// A timeout reduces `cwnd` to one MSS while bytes remain in flight. With a 1 s RTO
/// floor and measured RTTs of 25–36 µs, the affected flows advanced about 39 kB per
/// timeout. The completion benchmark therefore uses the deeper queues.
#[test]
fn gedes_native_keeps_the_family_queue_depth_and_says_why() {
    let gedes_native = fixture_table(FIXTURE);
    let closed_reno = fixture_table("tcp_reno_closed_k32.toml");
    assert_eq!(
        gedes_native["switch"]["capacity"].as_integer(),
        Some(SWITCH_CAPACITY_PACKETS)
    );
    assert_eq!(
        gedes_native["switch"]["capacity"], closed_reno["switch"]["capacity"],
        "E4 and E2 must share the family queue depth; the GeDES-depth variant is a separate row"
    );
    assert_ne!(
        SWITCH_CAPACITY_PACKETS, 200,
        "200 is GeDES's egress depth and is the value this workload provably does not complete at"
    );
    // Check that both fixtures also share switch settings, topology, links and routing.
    for key in ["port_rate", "weights", "discipline", "drop"] {
        assert_eq!(
            gedes_native["switch"].get(key),
            closed_reno["switch"].get(key),
            "E4 and E2 must agree on switch {key}"
        );
    }
    assert_eq!(gedes_native["topology"], closed_reno["topology"]);
    assert_eq!(gedes_native["link"], closed_reno["link"]);
    assert_eq!(gedes_native["routing"], closed_reno["routing"]);
}

/// The 4 s horizon must leave room for TCP recovery. The latest flow starts at
/// 95.787147 ms, and the largest needs 2.336 ms to serialize at 100 Gbit/s. Their
/// sum exceeds the measured drop-free drain time but falls well short of the first
/// retransmission deadline observed with shallow queues.
///
/// Allow one doubled timeout beyond that measured deadline. A further doubling would
/// exceed the horizon, leaving an unfinished run for the completion test to detect.
#[test]
fn gedes_native_horizon_is_a_non_binding_upper_bound() {
    let config = fixture_table(FIXTURE);
    let duration = config["duration"]
        .as_float()
        .expect("duration is a decimal-seconds literal");
    assert_eq!(duration, HORIZON_NS as f64 / 1e9);

    // Compare the measured drain with the last arrival plus the longest serialization time.
    let serialisation_ns = LARGEST_FLOW_BYTES * 8 * 1_000_000_000 / PORT_RATE_BPS as u64;
    assert_eq!(serialisation_ns, 2_336_000, "29.2 MB at 100 Gbit/s");
    let uncongested_drain_ns = LATEST_ARRIVAL_NS + serialisation_ns;
    assert_eq!(uncongested_drain_ns, 98_123_147);
    assert!(
        uncongested_drain_ns < HORIZON_NS,
        "the horizon must exceed the uncongested drain bound"
    );
    assert!(
        MEASURED_DRAIN_NS < uncongested_drain_ns,
        "the measured drain must sit under its own uncongested bound, or the bound is wrong"
    );

    // The shallow-queue deadline exceeds ten times that serialization-based estimate.
    const {
        assert!(
            MEASURED_LATEST_RTO_DEADLINE_NS > RTO_FLOOR_NS,
            "the measured deadline must be at or beyond the floor, or the constant is stale"
        );
    }
    assert!(
        MEASURED_LATEST_RTO_DEADLINE_NS > 10 * uncongested_drain_ns,
        "the RTO floor, not the workload, is what sizes this fixture — if that ever stops being \
         true the header's explanation has to be rewritten"
    );

    // The first backoff adds two seconds. The next would add another four.
    let one_backoff_ns = MEASURED_LATEST_RTO_DEADLINE_NS + 2 * RTO_FLOOR_NS;
    let two_backoffs_ns = one_backoff_ns + 4 * RTO_FLOOR_NS;
    assert!(one_backoff_ns < HORIZON_NS, "one backoff must fit");
    assert!(
        two_backoffs_ns > HORIZON_NS,
        "two backoffs must NOT fit; an unbounded horizon would absorb a pathology instead of \
         reporting it"
    );
}

/// Lowering must preserve the TCP flow count, MSS and total GeDES payload.
#[test]
fn gedes_native_lowers_to_gedes_byte_demand() {
    let image = lower(FIXTURE);
    let mut flows = 0_usize;
    let mut demanded = 0_u128;
    for host in &image.host_states {
        for generator in &host.generators {
            if let days_executor::FlowGeneratorKind::Tcp(tcp) = generator.kind {
                flows += 1;
                demanded += u128::from(tcp.total_bytes);
                assert_eq!(tcp.mss_bytes, SEGMENT_BYTES, "GeDES's MSS");
            }
        }
    }
    assert_eq!(
        flows, FLOW_COUNT,
        "8,192 closed-loop generators, one per host"
    );
    assert_eq!(
        demanded, TOTAL_PAYLOAD_BYTES,
        "the lowered image must demand exactly GeDES's byte total"
    );
}

/// Closed-loop TCP controls send timing after the initial delay. Replacing the
/// compatibility field `arr_dist` on every flow must leave the lowered image unchanged.
///
/// The frozen legacy TCP source draws application data from that distribution.
/// Over the same 4 s horizon it processed 98,280 packets at a 1 s interval, 196,536
/// at 500 ms, 981,330 at 100 ms and 9,670,380 at 10 ms. At 1 ms the port scheduler
/// reported `InvalidScheduledTime` (`legacy/src/schedulers/port.rs:425`) and the run
/// reported zero packets despite a successful exit status.
#[test]
fn changing_arr_dist_preserves_the_native_gedes_image() {
    let committed = std::fs::read_to_string(fixture_path(FIXTURE)).expect("fixture readable");
    let respelled = committed.replace(
        r#"arr_dist = {type = "Uniform", low = 1.0, high = 1.0}"#,
        r#"arr_dist = {type = "Uniform", low = 0.0000001168, high = 0.0000001168}"#,
    );
    assert_eq!(
        respelled.matches("0.0000001168").count(),
        FLOW_COUNT * 2,
        "the respelling must touch every flow, or the comparison proves nothing"
    );

    let directory = std::env::temp_dir().join(format!("days-t21-e4-arr-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("temporary directory");
    let path = directory.join(FIXTURE);
    std::fs::write(&path, respelled).expect("respelled fixture");
    let respelled_image = compile_config(&path).expect("respelled fixture must lower");
    let _ = std::fs::remove_dir_all(&directory);

    assert_eq!(
        lower(FIXTURE),
        respelled_image,
        "arr_dist reached E4's lowered image; the legacy-vs-Days divergence recorded in \
         evidence/P12/e4-authoring.md would have to be restated"
    );
}

/// Derive the Metal `tcp_state` size from the fixture's individual flow sizes.
///
/// The 65,535-byte slow-start threshold and 1,460-byte MSS give an encoded window
/// of `W = 45` segments. Over 4 s, up to 314,317 round trips fit at the 12,726 ns
/// minimum RTT. That leaves room for Reno's window to grow until the ledger bound
/// reaches each flow's finite cap of `ceil(size / MSS) + 8`.
///
/// Receiver ranges still use the smaller of that cap and `2 * W + 4`. Compared with
/// a ledger limited to `2 * W + 8` records per flow, the plan adds 70,541,451 records
/// (2,821,658,040 bytes) without changing the other regions. The host-only projection
/// must agree with the production Metal plan.
#[test]
#[cfg(all(feature = "test", feature = "metal", target_vendor = "apple"))]
fn gedes_native_metal_plan_sizes_every_flows_ledger_at_its_finite_data_cap() {
    use days_executor::{MetalConfig, size_metal_plan_for_testing};

    /// At `W = 45`, the encoded window allows up to 94 receiver ranges per flow.
    const RECEIVER_RANGE_BOUND: u64 = 2 * 45 + 4;
    /// `tcp_state` layout: 7 receiver words and 6 ledger-metadata words per flow, then the two
    /// record arenas at 2 and 5 words each.
    const PER_FLOW_METADATA_WORDS: u64 = 7 + 6;
    const METAL_TCP_STATE_BYTES_BEFORE_THE_LEDGER_FIX: u64 = 45_144_368;

    let image = lower(FIXTURE);
    let report = size_metal_plan_for_testing(
        &image,
        None,
        MetalConfig::default(),
        ObservationMode::Summary,
    )
    .expect("E4's production Metal plan must size");
    let plane = report
        .planes
        .iter()
        .find(|plane| plane.name == "tcp_state")
        .expect("the Metal plan must carry a tcp_state plane");

    let (mut ledger_records, mut receiver_ranges, mut ledger_records_at_the_old_bound) = (0, 0, 0);
    for flow in fixture_flows() {
        let finite_data_cap = flow.size_bytes.div_ceil(SEGMENT_BYTES) + 8;
        ledger_records += finite_data_cap;
        receiver_ranges += finite_data_cap.min(RECEIVER_RANGE_BOUND);
        ledger_records_at_the_old_bound += finite_data_cap.min(2 * 45 + 8);
    }
    let words =
        PER_FLOW_METADATA_WORDS * FLOW_COUNT as u64 + 2 * receiver_ranges + 5 * ledger_records;

    assert_eq!(
        plane.bytes as u64,
        words * 8,
        "E4's production Metal tcp_state plane is no longer the derived four-region sum"
    );
    assert_eq!(
        plane.bytes as u64,
        METAL_TCP_STATE_BYTES_BEFORE_THE_LEDGER_FIX
            + 40 * (ledger_records - ledger_records_at_the_old_bound),
        "the plane must move by exactly the ledger records the fix added, and by nothing else"
    );

    let projected = days_executor::size_default_device_plan(&image)
        .expect("E4's host-only default projection must size");
    let projected_plane = projected
        .planes
        .iter()
        .find(|plane| plane.name == "tcp_state")
        .expect("the host-only projection must carry a tcp_state plane");
    assert_eq!(
        projected_plane.bytes, plane.bytes,
        "the host-only projection and production Metal plan must use the same finite TCP cap"
    );

    // The window-only limit of 98 records falls short of the finite caps by millions of slots.
    assert_eq!(2 * 45 + 8, 98);
    assert!(ledger_records - ledger_records_at_the_old_bound > 70_000_000);
}

// -------------------------------------------------------------------------------------------
// 4/5. Identity and anchors.
// -------------------------------------------------------------------------------------------

/// Pin the first 1.152 ms on Scalar, CPU and optionally Metal. GeDES reported
/// 284 of 8,192 flows complete at this point, while arrivals were still in progress.
#[test]
#[ignore = "explicit P12 E4 PREFIX anchor: 1.152 ms of the 4 s horizon, 8,192 TCP flows on k=32"]
fn gedes_native_prefix_anchor_is_identical_across_local_backends() {
    let image = lower(FIXTURE);
    let observed = identical_across_local_backends(FIXTURE, &image, Some(PREFIX_ANCHOR_NS));
    println!(
        "E4 PREFIX anchor @ {PREFIX_ANCHOR_NS} ns: bytes={} fnv1a64={:016x}",
        observed.bytes, observed.fnv1a64
    );
    assert_anchor(
        FIXTURE,
        observed,
        GEDES_NATIVE_PREFIX_ANCHOR_BYTES,
        GEDES_NATIVE_PREFIX_ANCHOR_FNV,
    );
}

/// Pin the drained state on Scalar and CPU. With no resident packets, pending events
/// or armed timers, its rendering is smaller than the prefix. The separate Metal test
/// checks the same completion fingerprint with `MetalConfig::default()`.
#[test]
#[ignore = "explicit P12 E4 RUN-TO-COMPLETION anchor: full 4 s horizon, 104 GB of payload"]
fn gedes_native_completion_anchor_matches_scalar_and_cpu() {
    let image = lower(FIXTURE);
    let observed = identical_across_cpu_backends(FIXTURE, &image, None);
    println!(
        "E4 COMPLETION anchor (scalar + CPU x2/x4; Metal completion checked separately): bytes={} fnv1a64={:016x}",
        observed.bytes, observed.fnv1a64
    );
    assert_anchor(
        FIXTURE,
        observed,
        GEDES_NATIVE_COMPLETION_ANCHOR_BYTES,
        GEDES_NATIVE_COMPLETION_ANCHOR_FNV,
    );
}

/// Check that all 8,192 flows finish, acknowledge the exact GeDES payload and drain
/// before the horizon with no bytes in flight, armed timers, resident packets or
/// pending events. Check the last frontier and round count independently.
#[test]
#[ignore = "explicit P12 E4 count gates: full 4 s horizon, 104 GB of payload"]
fn gedes_native_runs_to_completion_and_drains() {
    let image = lower(FIXTURE);
    // The last `RoundMetrics::frontier_ns` gives the time the fabric drained.
    let run = run_scalar_rounds_with_observations(&image, None, ObservationMode::Summary)
        .expect("scalar round run must succeed");
    let result = run.result;
    let drain_ns = run
        .rounds
        .last()
        .map(|round| round.frontier_ns)
        .expect("a run this long has rounds");
    println!(
        "E4 DRAIN: drainNs={drain_ns} horizonNs={HORIZON_NS} marginNs={} rounds={} \
         uncongestedDrainBoundNs={}",
        HORIZON_NS.saturating_sub(drain_ns),
        run.rounds.len(),
        LATEST_ARRIVAL_NS + LARGEST_FLOW_BYTES * 8 * 1_000_000_000 / PORT_RATE_BPS as u64,
    );

    // Collect diagnostics before asserting so a failure identifies every stalled flow.
    let mut completed = 0_usize;
    let mut demanded = 0_u128;
    let mut emitted = 0_u128;
    let mut acked = 0_u128;
    let mut in_flight = 0_u128;
    let mut in_flight_flows = 0_usize;
    let mut armed_timers = 0_usize;
    let mut latest_deadline_ns = 0_u64;
    let mut stalled = Vec::new();
    for host in &result.host_states {
        for generator in &host.generators {
            if let days_executor::FlowGeneratorKind::Tcp(tcp) = generator.kind {
                demanded += u128::from(tcp.total_bytes);
                emitted += u128::from(generator.bytes_emitted);
                acked += u128::from(tcp.highest_ack);
                if tcp.highest_ack >= tcp.total_bytes {
                    completed += 1;
                } else {
                    // Report the remaining work and any armed deadline for this incomplete flow.
                    stalled.push((
                        generator.flow,
                        tcp.total_bytes,
                        tcp.highest_ack,
                        tcp.bytes_in_flight,
                        tcp.rto_ns,
                        tcp.srtt_ns,
                        tcp.active_timer.map(|timer| timer.deadline_ns),
                    ));
                }
                if tcp.bytes_in_flight != 0 {
                    in_flight += u128::from(tcp.bytes_in_flight);
                    in_flight_flows += 1;
                }
                if let Some(timer) = tcp.active_timer {
                    armed_timers += 1;
                    latest_deadline_ns = latest_deadline_ns.max(timer.deadline_ns);
                }
            }
        }
    }
    for entry in &stalled {
        println!(
            "E4 stalled flow {:?}: total={} acked={} inFlight={} rto_ns={} srtt_ns={} \
             timerDeadlineNs={:?}",
            entry.0, entry.1, entry.2, entry.3, entry.4, entry.5, entry.6
        );
    }
    println!("E4 latest armed retransmission deadline: {latest_deadline_ns} ns");

    println!(
        "E4 completion state: completed={completed}/{FLOW_COUNT} demandedBytes={demanded} \
         ackedBytes={acked} emittedBytes={emitted} flowsWithBytesInFlight={in_flight_flows} \
         bytesInFlight={in_flight} armedRetransmissionTimers={armed_timers} \
         residentPackets={} pendingEvents={}",
        result.resident_packets.len(),
        result.pending_events.len(),
    );
    // Once every flow has finished, payload emitted beyond total demand is retransmitted data.
    let retransmitted = emitted.saturating_sub(demanded);
    println!(
        "E4 retransmission publication: demanded={demanded} B emitted={emitted} B \
         retransmitted={retransmitted} B ({:.6}%) sourced={} received={} departed={} \
         dropped_packets={} dropped_bytes={}",
        100.0 * retransmitted as f64 / demanded as f64,
        result.summary.sourced_packets,
        result.summary.received_packets,
        result.summary.departed_packets,
        result.summary.dropped_packets,
        result.summary.dropped_bytes,
    );

    assert_eq!(demanded, TOTAL_PAYLOAD_BYTES);
    assert_eq!(completed, FLOW_COUNT, "8,192 of 8,192 flows must complete");
    assert_eq!(
        acked, TOTAL_PAYLOAD_BYTES,
        "every flow's cumulative ACK must reach its own GeDES-defined size, so the fabric \
         delivered exactly the byte total GeDES's table demands"
    );
    assert_eq!(
        in_flight, 0,
        "a completed flow has nothing in flight ({in_flight_flows} flows still did)"
    );
    assert_eq!(
        armed_timers, 0,
        "no retransmission timer may still be armed once every flow has completed"
    );
    assert!(
        result.resident_packets.is_empty(),
        "the fabric must be empty at the drain instant"
    );
    assert!(
        result.pending_events.is_empty(),
        "no event may remain scheduled once every flow has completed"
    );
    // As in the ns-3 scenario, the fabric must drain strictly before the horizon.
    assert!(
        drain_ns < HORIZON_NS,
        "the horizon was BINDING (drain {drain_ns} ns >= {HORIZON_NS} ns): E4 is a completion-time \
         fixture, not a fixed-window one"
    );

    // The fingerprint omits round metrics. Check both values against the measurements
    // shared with the fixture header and generator.
    assert_eq!(
        drain_ns, MEASURED_DRAIN_NS,
        "E4's DRAIN INSTANT moved. This is E4's own time-to-completion metric; if the change is \
         intended, the fixture header, the generator, this constant and \
         evidence/P12/e4-authoring.md must all move with it in the same commit"
    );
    assert_eq!(
        run.rounds.len(),
        MEASURED_ROUNDS,
        "E4's EXECUTOR ROUND COUNT moved; same obligation as the drain instant above"
    );
}

/// Metal must complete the full drop-free workload without a capacity retry and
/// match the frozen Scalar fingerprint.
///
/// The regression case is `FlowId(3667)`, a 29,200,000-byte flow with 20,000 segments.
/// A plan based only on the initial window reserved at most 98 ledger records. Both
/// Metal and CUDA observed demand for a 99th. With starts spread over 95.787 ms,
/// successive retries could hit different flows because each retry grows only the
/// affected flow's ledger. Sizing for window growth across the full horizon gives
/// each flow its finite data cap before execution.
#[test]
#[cfg(all(feature = "metal", target_vendor = "apple"))]
#[ignore = "explicit P12 E4 Metal completion anchor: full 4 s horizon, 104 GB of payload"]
fn gedes_native_completion_on_metal_matches_the_frozen_scalar_anchor() {
    use days_executor::{MetalConfig, MetalExecutor};
    let image = lower(FIXTURE);
    let executor = MetalExecutor::new().expect("Metal executor must initialize");
    let run = executor
        .run_with_observations(
            &image,
            None,
            MetalConfig::default(),
            ObservationMode::Summary,
        )
        .unwrap_or_else(|error| {
            panic!(
                "Metal must now RUN E4 to completion; it refused with: {error}. Before T21's \
                 ledger fix this refused with `TCP segment ledger capacity of 98 records \
                 exceeded at flow FlowId(3667); observed demand 99` — see this test's doc comment \
                 and evidence/P12/ledger98-fix.md."
            )
        });
    assert!(
        run.capacity_retry_trace.is_empty(),
        "E4's drop-free ledger is planned at its finite data capacity, so a capacity retry means \
         the plan-time reservation regressed to a snapshot again: {:?}",
        run.capacity_retry_trace
    );
    let observed = fingerprint(&run.result);
    println!(
        "E4 COMPLETION anchor on Metal: bytes={} fnv1a64={:016x}",
        observed.bytes, observed.fnv1a64
    );
    assert_anchor(
        FIXTURE,
        observed,
        GEDES_NATIVE_COMPLETION_ANCHOR_BYTES,
        GEDES_NATIVE_COMPLETION_ANCHOR_FNV,
    );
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
// Frozen prefix and completion fingerprints.
// -------------------------------------------------------------------------------------------

/// Fingerprint of the first 1.152 ms for Scalar, CPU and Metal.
const GEDES_NATIVE_PREFIX_ANCHOR_BYTES: u64 = 114_896_891;
const GEDES_NATIVE_PREFIX_ANCHOR_FNV: u64 = 0x9d85_6e6d_66b0_17ae;

/// Completion fingerprint shared by Scalar, CPU (two and four workers) and Metal.
/// An isolated checkout of the fixture revision produced the same value as the
/// shared worktree.
const GEDES_NATIVE_COMPLETION_ANCHOR_BYTES: u64 = 50_866_719;
const GEDES_NATIVE_COMPLETION_ANCHOR_FNV: u64 = 0x64fb_70c3_3345_c10e;

// -------------------------------------------------------------------------------------------
// md5, so the provenance gate does not need a dependency the workspace does not already carry.
// -------------------------------------------------------------------------------------------

fn md5_hex(message: &[u8]) -> String {
    const S: [u32; 64] = [
        7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 5, 9, 14, 20, 5, 9, 14, 20, 5,
        9, 14, 20, 5, 9, 14, 20, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 6, 10,
        15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21,
    ];
    let k: [u32; 64] =
        std::array::from_fn(|index| ((index as f64 + 1.0).sin().abs() * 4_294_967_296.0) as u32);

    let mut state = [0x6745_2301_u32, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476];
    let mut padded = message.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&((message.len() as u64) * 8).to_le_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let words: [u32; 16] = std::array::from_fn(|index| {
            u32::from_le_bytes(chunk[index * 4..index * 4 + 4].try_into().expect("word"))
        });
        let [mut a, mut b, mut c, mut d] = state;
        for index in 0..64 {
            let (mut f, g) = match index / 16 {
                0 => ((b & c) | (!b & d), index),
                1 => ((d & b) | (!d & c), (5 * index + 1) % 16),
                2 => (b ^ c ^ d, (3 * index + 5) % 16),
                _ => (c ^ (b | !d), (7 * index) % 16),
            };
            f = f
                .wrapping_add(a)
                .wrapping_add(k[index])
                .wrapping_add(words[g]);
            a = d;
            d = c;
            c = b;
            b = b.wrapping_add(f.rotate_left(S[index]));
        }
        state[0] = state[0].wrapping_add(a);
        state[1] = state[1].wrapping_add(b);
        state[2] = state[2].wrapping_add(c);
        state[3] = state[3].wrapping_add(d);
    }

    state
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

#[cfg(test)]
mod md5_self_check {
    use super::md5_hex;

    /// RFC 1321 test vectors, so the provenance gate cannot pass on a broken digest.
    #[test]
    fn md5_matches_rfc1321_vectors() {
        assert_eq!(md5_hex(b""), "d41d8cd98f00b204e9800998ecf8427e");
        assert_eq!(md5_hex(b"abc"), "900150983cd24fb0d6963f7d28e17f72");
        assert_eq!(
            md5_hex(b"message digest"),
            "f96b697d7cb7938d525a2f31aaf161d0"
        );
        assert_eq!(
            md5_hex(b"abcdefghijklmnopqrstuvwxyz"),
            "c3fcd3d76192e4007dfb496cca67e13b"
        );
    }
}
