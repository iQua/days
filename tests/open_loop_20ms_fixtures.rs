//! Open-loop fat-tree fixtures for the 20 ms span of GeDES `--timeslots=20000` runs.
//!
//! The 20 us fixtures in `evaluation_fixture_anchors.rs` give each flow `size = 1_540_000` B,
//! enough for 1,000 packets. Extending `duration` alone would exhaust the budget in under
//! 1.24 ms at every load. The 20 ms fixtures increase `size` to cover exactly the emissions
//! due by the horizon, preserving the same traffic matrix and pacing.
//!
//! The ignored tests compare complete results across backends and pin Scalar fingerprints.
//! Only the 10% load uses the full 20 ms for this comparison. The higher loads use 200 us
//! prefixes to capture the onset of losses under static ECMP.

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

/// GeDES advances 20,000 timeslots of 1,000 ns each.
const HORIZON_NS: u64 = 20_000_000;
/// On-wire packet: 1,460 B payload + 80 B header, matched to GeDES exactly.
const WIRE_BYTES: u64 = 1_540;

/// The four points, as `(load, fixture, inter-packet interval ns, per-flow packets, size bytes)`.
const POINTS: [(u32, &str, u64, u64, i64); 4] = [
    (
        10,
        "open_loop_20ms_k32_load_10.toml",
        1_232,
        16_234,
        25_000_360,
    ),
    (
        30,
        "open_loop_20ms_k32_load_30.toml",
        411,
        48_662,
        74_939_480,
    ),
    (
        60,
        "open_loop_20ms_k32_load_60.toml",
        205,
        97_561,
        150_243_940,
    ),
    (
        90,
        "open_loop_20ms_k32_load_90.toml",
        137,
        145_986,
        224_818_440,
    ),
];

/// Corresponding 20 us fixture, interval in ns and frozen `sourced_packets` count.
const OPEN_LOOP_POINTS: [(&str, u64, u128); 4] = [
    ("open_loop_k32_load_10.toml", 1_232, 139_264),
    ("open_loop_k32_load_30.toml", 411, 401_408),
    ("open_loop_k32_load_60.toml", 205, 802_816),
    ("open_loop_k32_load_90.toml", 137, 1_196_032),
];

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

/// Number of emissions a horizon admits from a flow paced at a fixed integer interval.
///
/// A `PacketDistribution` flow emits at `t = 0, I, 2I, ...`, so the count is `floor(H/I) + 1`.
/// Use the same count for the 20 ms byte budgets and the independent 20 us checks.
fn emissions_admitted(horizon_ns: u64, interval_ns: u64) -> u64 {
    horizon_ns / interval_ns + 1
}

/// Return the Scalar fingerprint after comparing full `RunResult` values in Summary mode.
/// CPU runs with two and four workers. Metal joins on Apple targets with the feature enabled.
/// This helper does not run CUDA.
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
// Contract.
// -------------------------------------------------------------------------------------------

/// Check the budget formula against the independent 20 us counts in
/// `evaluation_fixture_anchors.rs`. At loads of 10%, 30%, 60% and 90%, each of the
/// 8,192 flows must emit 17, 49, 98 and 146 packets respectively.
#[test]
fn the_emission_model_reproduces_the_frozen_open_loop_sourced_anchors() {
    for (name, interval_ns, frozen_sourced) in OPEN_LOOP_POINTS {
        let short = open_loop::Traffic::read(name);
        assert_eq!((short.horizon_ns, short.interval_ns), (20_000, interval_ns));
        let per_flow = emissions_admitted(short.horizon_ns, short.interval_ns);
        assert!(
            per_flow <= short.packets_per_flow,
            "{name} must fund each emission"
        );
        assert_eq!(
            u128::from(per_flow) * u128::from(short.hosts),
            frozen_sourced,
            "{name}: floor(20000/{interval_ns}) + 1 = {per_flow} per flow does not reproduce the \
             frozen anchor; the model that authored E1-LONG's budgets is wrong"
        );
    }
}

/// Only `duration`, `size` and `log_path` should change between the 20 us and 20 ms fixtures.
/// Compare the fabric, routing, seed, threading, flow count, pairing and packet timing
/// in the parsed tables so both runs offer the same traffic at each load.
#[test]
fn open_loop_20ms_changes_only_horizon_budget_and_log_path() {
    for (load, long_name, _, _, _) in POINTS {
        let short_name = format!("open_loop_k32_load_{load:02}.toml");
        let short = fixture_table(&short_name);
        let long = fixture_table(long_name);

        for key in ["topology", "switch", "link", "routing", "seed", "threading"] {
            assert_eq!(
                short.get(key),
                long.get(key),
                "{long_name}: must share E1's {key}"
            );
        }
        assert_eq!(
            short.keys().collect::<Vec<_>>(),
            long.keys().collect::<Vec<_>>(),
            "{long_name}: must not add or drop a top-level key"
        );

        let short_set = &short["flow_set"][0];
        let long_set = &long["flow_set"][0];
        for key in ["flow_type", "flow_count", "pairing"] {
            assert_eq!(
                short_set.get(key),
                long_set.get(key),
                "{long_name}: must share E1's flow_set {key}"
            );
        }
        for key in ["initial_delay", "arr_dist", "pkt_size_dist"] {
            assert_eq!(
                short_set["traffic"].get(key),
                long_set["traffic"].get(key),
                "{long_name}: must share E1's traffic {key} -- the interval especially, since the \
                 achieved offered load is a property of it alone"
            );
        }

        // A longer run needs a larger per-flow budget to sustain the offered load.
        assert_ne!(short["duration"], long["duration"]);
        assert_ne!(short_set["traffic"]["size"], long_set["traffic"]["size"]);
        assert_eq!(
            long["log_path"].as_str(),
            Some(format!("logs/evaluation/open_loop_20ms_k32_load_{load:02}").as_str())
        );
    }
}

/// At `TIMESLOT_LENGTH = 1,000 ns`, GeDES's 20,000 slots span 20 ms.
/// The short fixtures span only 20 slots.
#[test]
fn e1long_horizon_is_gedes_twenty_thousand_thousand_nanosecond_timeslots() {
    const GEDES_TIMESLOTS: u64 = 20_000;
    const GEDES_TIMESLOT_NS: u64 = 1_000;
    assert_eq!(GEDES_TIMESLOTS * GEDES_TIMESLOT_NS, HORIZON_NS);
    for (_, name, _, _, _) in POINTS {
        let config = fixture_table(name);
        assert_eq!(
            config["duration"].as_float(),
            Some(HORIZON_NS as f64 / 1e9),
            "{name}: horizon must be GeDES's 20,000 x 1,000 ns span, i.e. 20 ms"
        );
    }
}

/// For a budget of N packets at interval I, the last funded emission must fall within
/// the 20 ms horizon and the next must fall beyond it. These bounds determine N uniquely.
#[test]
fn open_loop_20ms_budgets_are_minimal_and_sufficient_for_the_twenty_millisecond_horizon() {
    for (_, name, interval_ns, per_flow, size) in POINTS {
        let config = fixture_table(name);
        let traffic = &config["flow_set"][0]["traffic"];
        assert_eq!(
            traffic["arr_dist"]["low"].as_float(),
            Some(interval_ns as f64 / 1e9),
            "{name}: interval"
        );
        assert_eq!(traffic["arr_dist"]["low"], traffic["arr_dist"]["high"]);
        assert_eq!(
            traffic["pkt_size_dist"]["low"].as_integer(),
            Some(WIRE_BYTES as i64),
            "{name}: 1,460 B payload + 80 B header, matched to GeDES on the wire"
        );
        assert_eq!(traffic["size"].as_integer(), Some(size), "{name}: budget");

        // The budget must be a whole number of wire packets, or the last packet is a runt and the
        // offered-load arithmetic stops holding.
        let budget = size as u64;
        assert_eq!(
            budget % WIRE_BYTES,
            0,
            "{name}: budget must be whole packets"
        );
        assert_eq!(budget / WIRE_BYTES, per_flow, "{name}: packets per flow");

        assert_eq!(
            per_flow,
            emissions_admitted(HORIZON_NS, interval_ns),
            "{name}: budget must be floor(H/I) + 1 packets"
        );
        assert!(
            (per_flow - 1) * interval_ns <= HORIZON_NS,
            "{name}: SUFFICIENT fails -- the last funded emission at {} ns is past the horizon",
            (per_flow - 1) * interval_ns
        );
        assert!(
            per_flow * interval_ns > HORIZON_NS,
            "{name}: MINIMAL fails -- packet {} would be funded at {} ns, inside the horizon, so \
             the budget is not the tightest one that spans it",
            per_flow + 1,
            per_flow * interval_ns
        );
    }
}

/// At the same pacing, 1,000 packets would last from 0.137 ms at 90% load to 1.231 ms
/// at 10% load, under 7% of the 20 ms span. The larger budget must place the last
/// emission at or beyond 99.9% of the span.
#[test]
fn open_loop_20ms_stays_active_after_short_budget_drains() {
    for ((_, name, interval_ns, per_flow, _), (short_name, _, _)) in
        POINTS.into_iter().zip(OPEN_LOOP_POINTS)
    {
        let short = open_loop::Traffic::read(short_name);
        let long = open_loop::Traffic::read(name);
        assert_eq!(
            (short.interval_ns, long.interval_ns),
            (interval_ns, interval_ns)
        );
        assert_eq!(
            (short.packets_per_flow, long.packets_per_flow),
            (1_000, per_flow)
        );
        assert_eq!(long.horizon_ns, HORIZON_NS);
        let open_loop_last = (short.packets_per_flow - 1) * short.interval_ns;
        let long_last = (long.packets_per_flow - 1) * long.interval_ns;
        assert!(
            open_loop_last * 100 < HORIZON_NS * 7,
            "{name}: E1's budget was expected to drain inside 7% of the span, got {open_loop_last} ns"
        );
        assert!(
            long_last * 1_000 >= HORIZON_NS * 999,
            "{name}: E1-LONG traffic must persist past 99.9% of the span, got {long_last} ns"
        );
    }
}

/// Compare both pacing and the measured 2 us prefix against the short fixtures' values.
#[test]
fn open_loop_20ms_matches_short_run_pacing_and_2us_load() {
    for (load, name, _, per_flow, _) in POINTS {
        open_loop::check_load(name, load, HORIZON_NS, per_flow);
    }
}

/// Compare analytical packet totals for all four loads with GeDES `tx_packets` over 20 ms.
/// Only the 10% anchor simulates the full span.
#[test]
fn open_loop_20ms_sourced_packet_totals_are_the_pinned_cross_arm_quantities() {
    const EXPECTED: [u128; 4] = [132_988_928, 398_639_104, 799_219_712, 1_195_917_312];
    // GeDES `tx_packets` at 10%, 30%, 60% and 90% load over 20 ms.
    const GEDES_TX: [u128; 4] = [132_980_736, 398_958_592, 797_917_184, 1_196_875_776];
    for (((_, name, _, per_flow, _), expected), gedes) in
        POINTS.into_iter().zip(EXPECTED).zip(GEDES_TX)
    {
        let long = open_loop::Traffic::read(name);
        assert_eq!(long.horizon_ns, HORIZON_NS);
        assert_eq!(long.packets_per_flow, per_flow);
        assert_eq!(
            emissions_admitted(long.horizon_ns, long.interval_ns),
            per_flow
        );
        let total = u128::from(long.packets_per_flow) * u128::from(long.hosts);
        assert_eq!(total, expected, "{name}");
        // Allow under 0.2% relative error for interval rounding (up to 0.163% in paced load).
        let relative = (expected as f64 - gedes as f64).abs() / gedes as f64;
        assert!(
            relative < 0.002,
            "{name}: {expected} sourced against GeDES's {gedes} is {relative} relative, which is \
             more than the disclosed interval-rounding deviation can explain"
        );
    }
}

// -------------------------------------------------------------------------------------------
// Static ECMP capacity at each offered load.
// -------------------------------------------------------------------------------------------

/// Compute the busiest link's flow count, sustainable flows per link and number of
/// overloaded links directly from the lowered routes and pacing interval.
fn ecmp_link_pressure(name: &str, interval_ns: u64) -> (u64, u64, usize) {
    let image = lower(name);
    let mut per_link = std::collections::BTreeMap::<u64, u64>::new();
    for flow in &image.flows {
        for link in &flow.route {
            *per_link.entry(link.0).or_default() += 1;
        }
    }
    // Serialization takes 123.2 ns for 1,540 B at 100 Gbit/s. Use tenths of a nanosecond
    // to compute `floor(interval_ns / 123.2)` with integer arithmetic.
    let sustainable = (10 * interval_ns) / 1_232;
    let overloaded = per_link
        .values()
        .filter(|count| **count > sustainable)
        .count();
    let busiest = *per_link
        .values()
        .max()
        .unwrap_or_else(|| panic!("{name}: no routed links"));
    (busiest, sustainable, overloaded)
}

/// Only the 10% load fits the capacity of every link under static ECMP.
///
/// `FatTreeEcmp` chooses the aggregation group and core offset from separate halves of the
/// flow hash (`src/topos/route.rs`). The 16 flows leaving each edge switch can collide on
/// its 16 uplinks. At loads of 10%, 30%, 60% and 90%, the busiest link carries 6, 7, 7 and
/// 7 flows respectively, while a 100 Gbit/s link can sustain 10, 3, 1 and 1.
///
/// The 1,024-packet queues absorb the initial excess for 20 us at every load. At 200 us,
/// Scalar measured 0, 2,506, 440,564 and 2,200,132 drops respectively. The static check
/// below identifies overloaded links independently of those measurements.
///
/// GeDES delivered fractions of 0.999692, 0.999651, 0.999641 and 0.999630 over 20 ms.
/// Packets still in flight accounted for its entire shortfall. Only the 10% load provides
/// a drop-free 20 ms comparison here. Assigning an uplink per source ordinal would change
/// the routing policy and invalidate this check of the hash-selected paths.
#[test]
fn static_ecmp_cannot_sustain_this_matrix_above_the_ten_percent_point() {
    const EXPECTED: [(u64, u64, usize); 4] = [
        // (busiest link, flows it can sustain, links offered more than they can serve)
        (6, 10, 0),
        (7, 3, 592),
        (7, 1, 8_608),
        (7, 1, 8_640),
    ];
    for ((load, name, interval_ns, _, _), expected) in POINTS.into_iter().zip(EXPECTED) {
        let actual = ecmp_link_pressure(name, interval_ns);
        assert_eq!(
            actual, expected,
            "{name}: hash-ECMP link pressure moved (busiest, sustainable, overloaded) = {actual:?}"
        );
        let (busiest, sustainable, overloaded) = actual;
        assert_eq!(
            overloaded == 0,
            busiest <= sustainable,
            "{name}: the busiest link and the overloaded-link count must agree"
        );
        if load == 10 {
            assert_eq!(
                overloaded, 0,
                "{name}: the 10% point is the one long-span row whose fabric is not the bottleneck"
            );
        } else {
            assert!(
                overloaded > 0,
                "{name}: this point is EXPECTED to overload under hash ECMP; if it no longer does, \
                 the routing policy changed and the E1-LONG drop disclosure must be revisited"
            );
        }
    }
}

// -------------------------------------------------------------------------------------------
// Anchors.
// -------------------------------------------------------------------------------------------

/// Register each load separately so a failure at one load leaves the others runnable.
/// Pin the measured drop count alongside the complete-state fingerprint to catch changes
/// in routing, queueing or pacing.
macro_rules! open_loop_20ms_anchor {
    (
        $test:ident, $fixture:literal, $horizon:expr,
        $sourced:literal, $percent:literal, $dropped:literal, $bytes:literal, $fnv:literal
    ) => {
        #[test]
        #[ignore = "explicit P12 E1-LONG anchor: see ANCHOR HORIZONS below"]
        fn $test() {
            let image = lower($fixture);
            let horizon: Option<u64> = $horizon;
            let scalar = scalar_run(&image, horizon);
            assert_eq!(scalar.summary.sourced_packets, $sourced, "{} sourced", $fixture);
            open_loop::Traffic::read($fixture).check_window(
                &image, scalar.summary, horizon.unwrap_or(image.stop_time_ns), $percent,
            );
            assert_eq!(
                scalar.summary.dropped_packets, $dropped,
                "{}: frozen drop count moved -- E1-LONG's loss is a structural property of static \
                 ECMP on this matrix (see static_ecmp_cannot_sustain_this_matrix_above_the_ten_\
                 percent_point), so a move here is a semantics change, not noise",
                $fixture
            );
            assert_anchor(
                $fixture,
                identical_across_local_backends($fixture, &image, horizon),
                $bytes,
                $fnv,
            );
        }
    };
}

// ANCHOR HORIZONS
//
// At 10% load no link is overloaded. The full 20 ms anchor checks all 132,988,928 packets
// and zero drops.
//
// At 30%, 60% and 90% load static ECMP overloads 592, 8,608 and 8,640 links respectively.
// By 200 us the runs have lost 0.06%, 5.5% and 18.4% of sourced packets. The 90% run already
// holds 3.64 million resident packets and renders a 1.3 GB complete state.
//
// These prefixes cover ten times the short fixture's duration and about 23 round trips
// of 8.6 us each. They pin losses and backend identity while every flow still has ample
// budget. They cannot establish delivery over the full 20 ms.

open_loop_20ms_anchor!(
    open_loop_20ms_load10_anchor_is_drop_free_and_identical_across_local_backends,
    "open_loop_20ms_k32_load_10.toml",
    None,
    132_988_928,
    10.000_144,
    0,
    70_900_544,
    0x9f9e_8d13_e311_1ff2
);
open_loop_20ms_anchor!(
    open_loop_20ms_load30_prefix_anchor_is_identical_across_local_backends,
    "open_loop_20ms_k32_load_30.toml",
    Some(200_000),
    3_989_504,
    29.999_2,
    2_506,
    172_686_274,
    0x642e_36cd_58f8_f5bb
);
open_loop_20ms_anchor!(
    open_loop_20ms_load60_prefix_anchor_is_identical_across_local_backends,
    "open_loop_20ms_k32_load_60.toml",
    Some(200_000),
    7_995_392,
    60.121_6,
    440_564,
    776_891_569,
    0xa605_defe_7f00_8d65
);
open_loop_20ms_anchor!(
    open_loop_20ms_load90_prefix_anchor_is_identical_across_local_backends,
    "open_loop_20ms_k32_load_90.toml",
    Some(200_000),
    11_960_320,
    89.936,
    2_200_132,
    1_313_022_440,
    0xa3cf_8acc_e34c_0780
);
