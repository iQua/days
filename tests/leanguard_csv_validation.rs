//! Build the LeanGuard checkers first. Each probe changes just one input of an accepted command.
use std::fs;
use std::path::Path;

use assert_cmd::Command;
use predicates::prelude::PredicateBooleanExt;
use predicates::str::{contains, starts_with};

const MECHANISMS: &str = "days_mechanisms_check";
const ROCE: &str = "days_roce_check";
const PFC: &str = "roce_pending_timeout_twin.pfc.csv";

fn checker(binary: &str) -> Command {
    Command::new(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("lean/.lake/build/bin")
            .join(binary),
    )
}

fn check(binary: &str, args: &[&str], empty_allowed: &[&str]) {
    let dir = Path::new("lean/fixtures/days/protocols");
    let run = |args: &[&str], csv: String| {
        checker(binary)
            .current_dir(dir)
            .args(args)
            .write_stdin(csv)
            .assert()
    };
    run(args, String::new()).success().stdout("ACCEPT\n");
    for (i, path) in args.iter().enumerate().filter(|(_, p)| p.ends_with(".csv")) {
        let csv = fs::read_to_string(dir.join(path)).unwrap();
        let mut probe = args.to_vec();
        probe[i] = "/dev/stdin";
        let header = csv.lines().next().unwrap();
        let duplicate = csv
            .lines()
            .map(|line| format!("{line},{}\n", line.split(',').next().unwrap()))
            .collect();
        run(&probe, duplicate)
            .code(2)
            .stderr(contains("line 1: duplicate column").and(starts_with("REJECT:").not()));
        // Rust decodes quotes and the initial BOM, then trims Unicode whitespace.
        // The invalid first field must never disappear into an ignored extension.
        let first = header.split_once(',').unwrap().0;
        let rows: String = csv
            .lines()
            .skip(1)
            .map(|line| format!("INVALID,{line}\n"))
            .collect();
        for alias in [
            format!("\"{first}\""),
            format!("\u{feff}{first}"),
            format!("\u{a0}{first}\u{a0}"),
        ] {
            run(&probe, format!("{alias},{header}\n{rows}"))
                .code(2)
                .stderr(
                    contains("line 1: unsupported CSV header").and(starts_with("REJECT:").not()),
                );
        }
        // Even an empty auxiliary must have a complete schema. A bad row must not mask this error.
        let (short, missing) = header.rsplit_once(',').unwrap();
        for data in ["", "not-a-row"] {
            run(&probe, format!("{short}\n{data}"))
                .code(2)
                .stderr(contains(format!(": {missing}")).and(starts_with("REJECT:").not()));
        }
        // A malformed data row is a parse error (exit 2 without REJECT:).
        let bad_row = header
            .split(',')
            .map(|_| "NOT_A_VALID_FIELD")
            .collect::<Vec<_>>()
            .join(",");
        run(&probe, format!("{header}\n{bad_row}\n"))
            .code(2)
            .stderr(starts_with("REJECT:").not());
        let only_header = run(&probe, format!("{header}\r\n  \n"));
        if empty_allowed.contains(path) {
            only_header.success().stdout("ACCEPT\n");
        } else if path.ends_with(".fifo.csv") {
            // The companion can parse, but the TailDrop queues must be accounted for.
            only_header
                .code(1)
                .stderr(contains("missing from required FIFO companion"));
        } else {
            only_header.code(2).stderr(
                contains("expected at least one data row").and(starts_with("REJECT:").not()),
            );
        }
    }
}

#[test]
fn disguised_ecn_column_cannot_hide_an_invalid_mark() {
    let csv =
        fs::read_to_string("lean/fixtures/days/protocols/aqm_mark_mutation_reject.csv").unwrap();
    let (header, data) = csv.split_once('\n').unwrap();
    // The second column supplies a valid mark, concealing the original zero.
    let rows: String = data
        .lines()
        .map(|row| format!("{row},{}\n", u8::from(row.ends_with(",mark"))))
        .collect();
    for alias in [
        "\"ecn_after\"",
        "\x0becn_after",
        "ecn_after\x0c",
        "\recn_after",
    ] {
        let header = header.replace("ecn_after", alias);
        checker("days_aqm_check")
            .arg("/dev/stdin")
            .write_stdin(format!("{header},ecn_after\n{rows}"))
            .assert()
            .code(2)
            .stderr(contains("line 1: unsupported CSV header").and(starts_with("REJECT:").not()));
    }
}

#[test]
fn csv_naturals_require_decimal_digits_after_trimming() {
    let csv = fs::read_to_string("lean/fixtures/days/protocols/aqm_executor_accept.csv").unwrap();
    let file = tempfile::NamedTempFile::new().unwrap();
    let run = |seed: &str| {
        let input = csv.replacen(",25,", &format!(",{seed},"), 1);
        fs::write(file.path(), input.replace('\n', "\r\n")).unwrap();
        checker("days_aqm_check").arg(file.path()).assert()
    };
    run(" 0025\t").success().stdout("ACCEPT\n");
    run("2_5")
        .code(2)
        .stderr(contains("line 2: invalid Nat: '2_5'"));
}

#[test]
fn time_quantum_requires_decimal_digits() {
    let run = |ns: &str| {
        checker("legacy_wfq_check")
            .args([
                "--time-quantum-ns",
                ns,
                "lean/fixtures/legacy/wfq/wfq_single_class_accept.csv",
            ])
            .assert()
    };
    run("00").success().stdout("ACCEPT\n");
    run("0_0").code(2).stderr(starts_with("usage:"));
}

#[test]
fn standalone_schemas() {
    for (binary, path) in [
        ("legacy_aqm_check", "../../legacy/aqm/taildrop_accept.csv"),
        (
            "legacy_cubic_check",
            "../../legacy/cubic/cubic_flight_size_backoff_accept.csv",
        ),
        (
            "legacy_drr_check",
            "../../legacy/drr/drr_single_class_accept.csv",
        ),
        (
            "legacy_wfq_check",
            "../../legacy/wfq/wfq_single_class_accept.csv",
        ),
        ("days_tcp_check", "../tcp/reno-compiled-tcp-events.csv"),
        ("days_sp_check", "../sp/sp_priority_and_fifo_accept.csv"),
        ("days_aqm_check", "aqm_executor_accept.csv"),
        ("days_aqm_diff", "aqm_executor_accept.csv"),
        (
            "days_collective_diff",
            "collective_compute_chain_executor_accept.csv",
        ),
        (
            "days_collective_check",
            "collective_compute_chain_executor_accept.csv",
        ),
        ("days_dcqcn_check", "dcqcn_single_flow_ticks_accept.csv"),
    ] {
        check(binary, &[path], &[]);
    }
}

#[test]
fn legacy_control_and_cross_layer_schemas() {
    let dir = tempfile::tempdir().unwrap();
    let pfc = dir.path().join("pfc.csv");
    let dcqcn = dir.path().join("dcqcn.csv");
    fs::write(&pfc, "time_ns,event_id,kind,sender_id,receiver_id,priority,pfc_frame_id,class_enable,pause_quanta,queue_occupancy_bytes,xoff_threshold_bytes,xon_threshold_bytes,buffer_capacity_bytes,refresh_interval_ns,drain_interval_ns
0,0,pfc_sent,1,2,0,1,1,100,1000,1000,500,5000,100,300
1,1,pfc_recv,1,2,0,1,1,100,,,,,,
").unwrap();
    fs::write(&dcqcn, "time_ns,event_id,kind,endpoint_id,flow_id,pkt_id,pkt_flow_id,trigger_ecn,cnp_priority,cnp_size_b,cnp_ecn,cnp_cwr,cnp_last_packet,cnp_interval_ns,g_ppb,mi_ppb,init_rate_bps,min_rate_bps,max_rate_bps,ai_rate_bps,hai_rate_bps,alpha_ppb,rate_bps,cnp_seen,last_cnp_ns
100,1,timer_tick,1,1,,,,,,,,,50,1000000,500000000,100,100,100,1,2,0,100,false,
").unwrap();
    let pfc = pfc.to_str().unwrap();
    let dcqcn = dcqcn.to_str().unwrap();
    check("legacy_pfc_check", &[pfc], &[]);
    check("legacy_dcqcn_check", &[dcqcn], &[]);
    check(
        "legacy_aqm_dcqcn_check",
        &["../../legacy/aqm/taildrop_accept.csv", dcqcn],
        &[],
    );
}

#[test]
fn mechanism_schemas() {
    for (mode, path) in [
        ("rate", "rate_executor_accept.csv"),
        ("pfc", "pfc_executor_accept.csv"),
        ("drr", "drr_executor_accept.csv"),
        ("wrr", "wrr_executor_accept.csv"),
        ("wfq", "wfq_compiled_executor_accept.csv"),
        ("fifo", "fifo_compiled_executor_accept.csv"),
    ] {
        check(MECHANISMS, &[mode, path], &[]);
        if matches!(mode, "wfq" | "fifo") {
            check(MECHANISMS, &[mode, path, PFC], &[PFC]);
        }
    }
    check(
        MECHANISMS,
        &[
            "taildrop",
            "taildrop_byte_overflow_executor_accept.csv",
            "--fifo",
            "taildrop_byte_overflow_executor_accept.fifo.csv",
            "--pfc",
            PFC,
        ],
        &[PFC],
    );
    check(
        MECHANISMS,
        &[
            "ecmp",
            "ecmp_fattree_short_1ns_prefix_executor_accept.csv",
            "ecmp_fattree_short_1ns_prefix_executor_accept.manifest.csv",
        ],
        &[],
    );
}

#[test]
fn transport_and_companion_schemas() {
    let dir = tempfile::tempdir().unwrap();
    let collective = dir.path().join("collective.csv");
    let header = fs::read_to_string(
        "lean/fixtures/days/protocols/collective_compute_chain_executor_accept.csv",
    )
    .unwrap();
    fs::write(&collective, header.lines().next().unwrap()).unwrap();
    let collective = collective.to_str().unwrap();
    let cnp = dir.path().join("cnp.csv");
    fs::write(&cnp, "time_ns,flow_id,payload\n").unwrap();
    let cnp = cnp.to_str().unwrap();
    check(
        "days_dcqcn_check",
        &["trace", "dcqcn_qp_timeout_accept.csv", cnp],
        &[cnp],
    );
    check(
        ROCE,
        &["receiver", "roce_pending_timeout_twin.receiver.csv"],
        &[],
    );
    let sender = "roce_trace_nocc_lossy_executor_accept.sender.csv";
    let receiver = "roce_trace_nocc_lossy_executor_accept.receiver.csv";
    let controller = "roce_trace_nocc_lossy_executor_accept.dcqcn.csv";
    let pfc = "roce_trace_nocc_lossy_executor_accept.pfc.csv";
    check(
        ROCE,
        &["sender", sender, controller, "--pfc", pfc, "50000000"],
        &[controller, pfc],
    );
    check(
        ROCE,
        &[
            "trace",
            sender,
            receiver,
            controller,
            "--pfc",
            pfc,
            "--collective",
            collective,
            "50000000",
        ],
        &[controller, pfc, collective],
    );
}

#[test]
fn cubic_preserves_optional_columns_and_reordering_but_rejects_duplicate_extensions() {
    // Without flight_size_bytes, backoff uses the 1000-byte congestion window.
    let csv = fs::read_to_string("lean/fixtures/legacy/cubic/cubic_flight_size_backoff_accept.csv")
        .unwrap()
        .replace("flight_size_bytes,", "")
        .replace(",100,70,70,", ",700,700,");
    let reordered = csv
        .lines()
        .map(|line| {
            let fields = line.split(',').rev().collect::<Vec<_>>().join(",");
            format!("extra,{fields}\r\n")
        })
        .collect::<String>();
    checker("legacy_cubic_check")
        .arg("/dev/stdin")
        .write_stdin(reordered.clone())
        .assert()
        .success()
        .stdout("ACCEPT\n");
    checker("legacy_cubic_check")
        .arg("/dev/stdin")
        .write_stdin(reordered.replace("extra,", "extra, extra ,"))
        .assert()
        .code(2)
        .stderr(contains("duplicate column: extra").and(starts_with("REJECT:").not()));
}

#[test]
fn witness_schema_and_unknown_mechanism_exit_two_on_parse_errors() {
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("run.csv"), "bad_header\n").unwrap();
    fs::write(dir.path().join("events.csv"), "bad_header\n").unwrap();
    fs::write(dir.path().join("packets.csv"), "bad_header\n").unwrap();
    checker("days_witness_schema")
        .arg(dir.path())
        .assert()
        .code(2)
        .stderr(starts_with("REJECT:").not());

    checker(MECHANISMS)
        .args([
            "unknown",
            "lean/fixtures/days/protocols/drr_executor_accept.csv",
        ])
        .assert()
        .code(2)
        .stderr(contains("invalid mechanism: unknown").and(starts_with("REJECT:").not()));
}
