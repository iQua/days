//! Regenerate 53 LeanGuard acceptance traces with Scalar. Compare 50 CSVs and the
//! stop-time and horizon files byte for byte. For three cases where ECN units
//! differ, check the fixture header and the regenerated trace's row count, byte
//! count and FNV-1a64 hash. Set `DAYS_UPDATE_LEANGUARD_FIXTURES=1` to write the traces.

use std::fs;
use std::path::{Path, PathBuf};

use days::scenario::compile_config;
use days_executor::{
    ObservationMode, SimulationImage, collective_transitions_csv, dcqcn_cnp_arrivals_csv,
    dcqcn_transitions_csv, roce_receiver_transitions_csv, roce_sender_transitions_csv,
    run_scalar_with_observations,
};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn fixture_path(name: &str) -> PathBuf {
    root().join("lean/fixtures/days/protocols").join(name)
}

fn compile_with_edits(rel_config: &str, edits: &[(&str, &str)]) -> SimulationImage {
    let source_path = root().join(rel_config);
    if edits.is_empty() {
        return compile_config(&source_path)
            .unwrap_or_else(|e| panic!("compile {}: {e}", source_path.display()));
    }
    let mut text = fs::read_to_string(&source_path)
        .unwrap_or_else(|e| panic!("read {}: {e}", source_path.display()));
    for &(from, to) in edits {
        assert!(
            text.contains(from),
            "{}: expected snippet {:?} not found",
            source_path.display(),
            from
        );
        text = text.replace(from, to);
    }
    let dir = tempfile::tempdir().unwrap();
    let cfg = dir.path().join("case.toml");
    fs::write(&cfg, text).unwrap();
    compile_config(&cfg).unwrap_or_else(|e| panic!("compile edited {rel_config}: {e}"))
}

fn first_diff(expected: &str, actual: &str) -> String {
    let mut exp_lines = expected.lines();
    let mut act_lines = actual.lines();
    let mut line_no = 1usize;
    loop {
        match (exp_lines.next(), act_lines.next()) {
            (Some(e), Some(a)) if e == a => line_no += 1,
            (e, a) => {
                return format!(
                    "first diff at line {line_no}: committed={e:?} regenerated={a:?} \
                     (committed_bytes={}, regenerated_bytes={})",
                    expected.len(),
                    actual.len()
                );
            }
        }
    }
}

fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

fn check_fixture(name: &str, actual: &str, failures: &mut Vec<String>) {
    let path = fixture_path(name);
    if std::env::var_os("DAYS_UPDATE_LEANGUARD_FIXTURES").is_some() {
        fs::write(&path, actual).unwrap();
    }
    let expected = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("read fixture {}: {e}", path.display()));
    if expected != actual {
        failures.push(format!("{name}: {}", first_diff(&expected, actual)));
    }
}

fn check_fixture_path(path: &Path) -> String {
    path.file_name().unwrap().to_string_lossy().into_owned()
}

#[test]
fn roce_bundle_accept_fixtures_match_merged_producer() {
    struct Bundle {
        stem: &'static str,
        config: &'static str,
        edits: &'static [(&'static str, &'static str)],
        horizon: Option<u64>,
        has_collective: bool,
    }

    const BUNDLES: &[Bundle] = &[
        Bundle {
            stem: "roce_trace_witness_executor_accept",
            config: "tests/roce_witness.toml",
            edits: &[],
            horizon: None,
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_stopped_executor_accept",
            config: "tests/roce_witness.toml",
            edits: &[("duration = 0.0002", "duration = 0.00004")],
            horizon: None,
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_timeout_executor_accept",
            config: "configs/roce/roce_timeout.toml",
            edits: &[],
            horizon: None,
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_nack_only_executor_accept",
            config: "configs/roce/roce_nack_only.toml",
            edits: &[],
            horizon: None,
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_hostpfc_prefix_executor_accept",
            config: "configs/host_pfc/host_pfc_incast_lossless.toml",
            edits: &[],
            horizon: Some(1_871_513),
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_roce_dag_prefix_executor_accept",
            config: "configs/roce/roce_compute_dag.toml",
            edits: &[("size = 400000", "size = 8000")],
            horizon: Some(150_000),
            has_collective: true,
        },
        Bundle {
            stem: "roce_trace_roce_tcp_mixed_executor_accept",
            config: "configs/roce/roce_tcp_mixed_collectives.toml",
            edits: &[("size = 30000", "size = 6000")],
            horizon: None,
            has_collective: true,
        },
        Bundle {
            stem: "roce_trace_nocc_echo_executor_accept",
            config: "configs/roce_fixed_rate/roce_fixed_rate_marked.toml",
            edits: &[
                ("size = 200000", "size = 40000"),
                (
                    "kmin_bytes = 20_000, kmax_bytes = 60_000",
                    "kmin_bytes = 4_000, kmax_bytes = 12_000",
                ),
            ],
            horizon: None,
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_nocc_mixed_executor_accept",
            config: "configs/roce_fixed_rate/roce_fixed_rate_mixed.toml",
            edits: &[
                ("size = 200000", "size = 40000"),
                (
                    "kmin_bytes = 20_000, kmax_bytes = 60_000",
                    "kmin_bytes = 4_000, kmax_bytes = 12_000",
                ),
            ],
            horizon: None,
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_nocc_lossy_executor_accept",
            config: "configs/roce_fixed_rate/roce_fixed_rate_gbn_lossy.toml",
            edits: &[("size = 200000", "size = 40000")],
            horizon: None,
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_window_prefix_executor_accept",
            config: "configs/dcqcn_controller/dcqcn_mlx_window.toml",
            edits: &[],
            horizon: Some(400_000),
            has_collective: false,
        },
        Bundle {
            stem: "roce_trace_window_timeout_prefix_executor_accept",
            config: "configs/roce/roce_gbn_lossy.toml",
            edits: &[(
                "retransmit_timeout_ns = 1000000",
                "retransmit_timeout_ns = 100000\nwindow_bytes = 8000",
            )],
            horizon: Some(900_000),
            has_collective: false,
        },
    ];

    let mut csv_count = 0usize;
    let mut failures = Vec::new();
    for b in BUNDLES {
        let image = compile_with_edits(b.config, b.edits);
        let result = run_scalar_with_observations(&image, b.horizon, ObservationMode::Full)
            .unwrap_or_else(|e| panic!("run {}: {e}", b.stem));
        let records = &result.diagnostics.as_ref().unwrap().mechanism_transitions;

        let sender = roce_sender_transitions_csv(records).unwrap();
        let receiver = roce_receiver_transitions_csv(records).unwrap();
        let dcqcn = dcqcn_transitions_csv(records).unwrap();

        for (suffix, csv) in [
            ("sender.csv", sender),
            ("receiver.csv", receiver),
            ("dcqcn.csv", dcqcn),
        ] {
            csv_count += 1;
            check_fixture(&format!("{}.{suffix}", b.stem), &csv, &mut failures);
        }
        if b.has_collective {
            csv_count += 1;
            let collective = collective_transitions_csv(records, &image).unwrap();
            check_fixture(
                &format!("{}.collective.csv", b.stem),
                &collective,
                &mut failures,
            );
        }
        check_fixture(
            &format!("{}.stop_time_ns", b.stem),
            &format!("{}\n", image.stop_time_ns),
            &mut failures,
        );
        if let Some(h) = b.horizon {
            check_fixture(
                &format!("{}.horizon_ns", b.stem),
                &format!("{h}\n"),
                &mut failures,
            );
        }
    }
    assert_eq!(csv_count, 38, "expected 38 RoCE bundle CSVs");
    assert!(
        failures.is_empty(),
        "stale RoCE bundle fixtures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn collective_roce_accept_fixtures_match_merged_producer() {
    type Edit = (&'static str, &'static str);
    struct ExactCase {
        name: &'static str,
        config: &'static str,
        edits: &'static [Edit],
    }
    struct PacketThresholdCase {
        name: &'static str,
        config: &'static str,
        edits: &'static [Edit],
        rows: usize,
        bytes: usize,
        hash: u64,
    }

    // Exact byte-for-byte regeneration comparison against committed fixtures.
    const EXACT_CASES: &[ExactCase] = &[
        ExactCase {
            name: "collective_roce_compute_dag_executor_accept.csv",
            config: "configs/roce/roce_compute_dag.toml",
            edits: &[("size = 400000", "size = 8000")],
        },
        ExactCase {
            name: "collective_roce_tcp_mixed_executor_accept.csv",
            config: "configs/roce/roce_tcp_mixed_collectives.toml",
            edits: &[("size = 30000", "size = 6000")],
        },
    ];

    let mut failures = Vec::new();
    for case in EXACT_CASES {
        let image = compile_with_edits(case.config, case.edits);
        let result = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .unwrap_or_else(|e| panic!("run {}: {e}", case.name));
        let records = &result.diagnostics.as_ref().unwrap().mechanism_transitions;
        let csv = collective_transitions_csv(records, &image).unwrap();
        check_fixture(case.name, &csv, &mut failures);
    }

    // run-days-collective-campaign.sh mutates specific lines of the two fixtures
    // generated with packet-based `drop = "ECN_THRESHOLD"`. Keep those files intact.
    // The current configs use `ecn_capacity_bytes = 8_000`, so compare the headers
    // and pin the regenerated rows, byte counts and hashes separately.
    const PACKET_THRESHOLD_CASES: &[PacketThresholdCase] = &[
        PacketThresholdCase {
            name: "collective_roce_ring_lossy_executor_accept.csv",
            config: "configs/roce/roce_ring_lossy.toml",
            edits: &[("size = 400000", "size = 40000")],
            rows: 223,
            bytes: 55_356,
            hash: 0xcd0c_d1ec_eb30_224b,
        },
        PacketThresholdCase {
            name: "collective_roce_allgather_compute_lossy_executor_accept.csv",
            config: "configs/roce/roce_allgather_compute_lossy.toml",
            edits: &[
                ("size = 40000\n", "size = 20000\n"),
                ("size = 400000\n", "size = 40000\n"),
            ],
            rows: 261,
            bytes: 62_647,
            hash: 0x8f26_dbcb_e6a4_49a3,
        },
    ];
    for case in PACKET_THRESHOLD_CASES {
        let committed = fs::read_to_string(fixture_path(case.name)).unwrap();
        let image = compile_with_edits(case.config, case.edits);
        let result = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .unwrap_or_else(|e| panic!("run {}: {e}", case.name));
        let records = &result.diagnostics.as_ref().unwrap().mechanism_transitions;
        let csv = collective_transitions_csv(records, &image).unwrap();
        assert_eq!(
            csv.lines().next(),
            committed.lines().next(),
            "{}: regenerated CSV header drifted",
            case.name
        );
        let rows = csv.lines().count().saturating_sub(1);
        let hash = fnv1a64(csv.as_bytes());
        assert_eq!(
            (rows, csv.len(), hash),
            (case.rows, case.bytes, case.hash),
            "{}: regenerated trace drifted",
            case.name
        );
    }

    assert_eq!(EXACT_CASES.len() + PACKET_THRESHOLD_CASES.len(), 4);
    assert!(
        failures.is_empty(),
        "stale collective fixtures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn dcqcn_controller_and_cnp_join_accept_fixtures_match_merged_producer() {
    let mut failures = Vec::new();

    // 2 standalone controller CSVs that match byte-for-byte.
    const EXACT_CONTROLLERS: &[(&str, &str, Option<u64>)] = &[
        (
            "dcqcn_qp_timeout_accept.csv",
            "configs/roce/roce_timeout.toml",
            None,
        ),
        (
            "dcqcn_single_flow_ticks_accept.csv",
            "configs/dcqcn/dcqcn_single_flow.toml",
            None,
        ),
    ];
    for &(name, config, horizon) in EXACT_CONTROLLERS {
        let image = compile_with_edits(config, &[]);
        let result = run_scalar_with_observations(&image, horizon, ObservationMode::Full)
            .unwrap_or_else(|e| panic!("run {name}: {e}"));
        let records = &result.diagnostics.as_ref().unwrap().mechanism_transitions;
        let csv = dcqcn_transitions_csv(records).unwrap();
        check_fixture(name, &csv, &mut failures);
    }

    // dcqcn_coincident_prefix_accept.csv used ecn_threshold = 0.05.
    // dcqcn_mlx_coincident_qp.toml uses kmin_bytes = 50_000, so only the header
    // must match the fixture. Pin the regenerated trace separately.
    {
        let name = "dcqcn_coincident_prefix_accept.csv";
        let committed = fs::read_to_string(fixture_path(name)).unwrap();
        let image =
            compile_with_edits("configs/dcqcn_controller/dcqcn_mlx_coincident_qp.toml", &[]);
        let result = run_scalar_with_observations(&image, None, ObservationMode::Full)
            .unwrap_or_else(|e| panic!("run {name}: {e}"));
        let records = &result.diagnostics.as_ref().unwrap().mechanism_transitions;
        let csv = dcqcn_transitions_csv(records).unwrap();
        assert_eq!(
            csv.lines().next(),
            committed.lines().next(),
            "{name}: regenerated CSV header drifted"
        );
        let rows = csv.lines().count().saturating_sub(1);
        let hash = fnv1a64(csv.as_bytes());
        assert_eq!(
            (rows, csv.len(), hash),
            (548, 153_025, 0xed4d_1e07_b08d_fd4e),
            "{name}: regenerated trace drifted"
        );
    }

    // 4 CNP join pairs (8 CSVs), all byte-for-byte.
    const JOINS: &[(&str, &str, Option<u64>)] = &[
        (
            "dcqcn_cnp_join_single_flow_accept",
            "configs/dcqcn/dcqcn_single_flow.toml",
            None,
        ),
        (
            "dcqcn_cnp_join_blocked_prefix_accept",
            "configs/dcqcn_controller/dcqcn_mlx_blocked.toml",
            Some(1_800_000),
        ),
        (
            "dcqcn_cnp_join_coincident_prefix_accept",
            "configs/dcqcn_controller/dcqcn_mlx_coincident.toml",
            Some(2_050_000),
        ),
        (
            "dcqcn_cnp_join_multi_accept",
            "configs/dcqcn/dcqcn_multi_zero_xoff.toml",
            None,
        ),
    ];
    for &(stem, config, horizon) in JOINS {
        let image = compile_with_edits(config, &[]);
        let result = run_scalar_with_observations(&image, horizon, ObservationMode::Full)
            .unwrap_or_else(|e| panic!("run {stem}: {e}"));
        let records = &result.diagnostics.as_ref().unwrap().mechanism_transitions;
        let dcqcn = dcqcn_transitions_csv(records).unwrap();
        let cnp = dcqcn_cnp_arrivals_csv(&result.arrivals, &result.observed_packets);
        check_fixture(
            &check_fixture_path(&fixture_path(&format!("{stem}.dcqcn.csv"))),
            &dcqcn,
            &mut failures,
        );
        check_fixture(
            &check_fixture_path(&fixture_path(&format!("{stem}.cnp.csv"))),
            &cnp,
            &mut failures,
        );
    }

    assert_eq!(EXACT_CONTROLLERS.len() + 1 + 2 * JOINS.len(), 11);
    assert!(
        failures.is_empty(),
        "stale DCQCN/CNP fixtures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
