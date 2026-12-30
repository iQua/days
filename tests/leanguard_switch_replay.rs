//! Replay Scalar switch witnesses. Build the checker first with
//! `lake build days_mechanisms_check` in `lean/`.
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use days::scenario::compile_config_with_witnesses;
use days_executor::{SimulationImage, run_scalar_with_witnesses};
use tempfile::TempDir;

struct Capture {
    root: TempDir,
    windows: Vec<PathBuf>,
}

impl Capture {
    fn new(path: &str, ends: &[Option<u64>]) -> Self {
        let (image, input) = compile_config_with_witnesses(path).unwrap();
        Self::run(image, input.routing.to_csv(), ends)
    }

    fn run(mut image: SimulationImage, routing: String, ends: &[Option<u64>]) -> Self {
        let root = tempfile::tempdir().unwrap();
        fs::write(root.path().join("routing.csv"), routing).unwrap();
        let mut windows = vec![];
        for end in ends {
            let path = root.path().join(windows.len().to_string());
            fs::create_dir(&path).unwrap();
            let (r, w) = run_scalar_with_witnesses(&image, *end).unwrap();
            for (name, csv) in w.tables() {
                fs::write(path.join(format!("{name}.csv")), csv).unwrap();
            }
            image.host_states = r.host_states;
            image.switch_states = r.switch_states;
            image.initial_packets = r.resident_packets;
            image.initial_events = r.pending_events;
            windows.push(path);
        }
        let capture = Self { root, windows };
        capture.check(&capture.windows, None);
        capture
    }

    fn check(&self, windows: &[PathBuf], error: Option<&str>) {
        let out = Command::new("lean/.lake/build/bin/days_mechanisms_check")
            .arg("replay")
            .arg(self.root.path().join("routing.csv"))
            .args(windows)
            .output()
            .unwrap();
        let msg = String::from_utf8_lossy(&out.stderr);
        if let Some(why) = error {
            assert_eq!(out.status.code(), Some(1), "{msg}");
            assert!(msg.contains(why), "expected {why}, got {msg}");
        } else {
            assert!(out.status.success(), "{msg}");
            assert!(String::from_utf8_lossy(&out.stdout).contains("ACCEPT"));
        }
    }

    fn corrupt(&self, index: usize, name: &str, old: &str, new: &str, why: &str) {
        let path = self.windows[index].join(format!("{name}.csv"));
        let csv = fs::read_to_string(&path).unwrap();
        assert!(csv.contains(old), "{name}: {old}");
        fs::write(&path, csv.replacen(old, new, 1)).unwrap();
        self.check(&self.windows, Some(why));
        fs::write(path, csv).unwrap();
    }
}

fn lower(text: &str) -> (SimulationImage, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("scenario.toml");
    fs::write(&path, text).unwrap();
    let (image, inputs) = compile_config_with_witnesses(path).unwrap();
    (image, inputs.routing.to_csv())
}

const FIFO: &str = include_str!("../configs/leanguard/sched_fifo.toml");

#[test]
fn replay_joins_the_exclusive_cut_to_the_next_initial_inventory() {
    for name in [
        "ecmp_fattree_short",
        "ecmp_rail_multi",
        "tcp_reno",
        "fifo_pfc",
        "taildrop_ecn_bytecap",
    ] {
        let capture = Capture::new(
            &format!("configs/leanguard/{name}.toml"),
            &[Some(0), Some(601), Some(6021), None],
        );
        if name == "fifo_pfc" {
            capture.check(&capture.windows[3..], Some("fresh"));
            capture.corrupt(3, "packets", "initial,", "final,", "boundary");
        }
    }
}

#[test]
fn replay_derives_shortest_ties_in_both_directions_before_the_first_dispatch() {
    let (image, routing) = lower(&FIFO.replace("[2, 3]", "[2, 3], [0, 4], [2, 4]"));
    let c = Capture::run(image, routing, &[Some(0)]);
    c.corrupt(0, "flows", "0;5;15;8", "0;4;13;8", "route");
    c.corrupt(0, "flows", "2;10;14;3", "2;9;11;3", "route");
}

#[test]
fn replay_charges_whole_packets_and_observes_half_open_duration() {
    let (image, routing) = lower(
        &FIFO
            .replace("size = 6000", "size = 2501")
            .replace("size = 3000", "duration = 0.0000006"),
    );
    let c = Capture::run(image, routing, &[Some(500), None]);
    c.corrupt(1, "senders", "3,3000,finished", "3,2501,finished", "source");
    c.corrupt(0, "sources", "duration_ns,600", "duration_ns,601", "source");
    c.corrupt(0, "events", "0,0,,,,0\n", "0,0,,,,\n", "injection");
}

#[test]
fn replay_requires_serialization_hop_identity_and_a_real_arrival() {
    let c = Capture::new("configs/leanguard/sched_fifo.toml", &[None]);
    c.corrupt(0, "links", "8000000000,0", "4000000000,0", "service");
    c.corrupt(
        0,
        "events",
        "remote_arrival,4,0,0",
        "remote_arrival,4,0,1",
        "mismatch",
    );
    c.corrupt(0, "events", ",admitted,0,", ",dropped,0,", "admission");
    c.corrupt(
        0,
        "nodes",
        "final,2,host,,0,0,0,12",
        "final,2,host,,0,0,0,11",
        "node",
    );
    c.corrupt(0, "run", "100000,,", "100000,500,", "cut");
}

#[test]
fn replay_requires_the_data_and_control_channels_and_all_monitor_priorities() {
    let c = Capture::new("configs/leanguard/sched_fifo.toml", &[None]);
    let channel = "0,0,4,0,remote_arrival,1000";
    c.corrupt(
        0,
        "channels",
        channel,
        "0,0,5,0,remote_arrival,1000",
        "channel",
    );
    c.corrupt(
        0,
        "channels",
        channel,
        "0,0,4,0,remote_arrival,1001",
        "channel",
    );

    let c = Capture::new("configs/leanguard/fifo_pfc.toml", &[None]);
    c.corrupt(
        0,
        "channels",
        "9,14,5,12,remote_arrival,64",
        "9,14,5,12,remote_arrival,63",
        "PFC",
    );
    let path = c.windows[0].join("monitors.csv");
    let csv = fs::read_to_string(&path).unwrap();
    let stripped: String = csv
        .lines()
        .filter(|l| !l.contains(",8,0,15,13,1,"))
        .map(|l| format!("{l}\n"))
        .collect();
    fs::write(path, stripped).unwrap();
    c.check(&c.windows, Some("PFC"));
}

#[test]
fn replay_matches_pause_and_resume_and_recomputes_marking() {
    let c = Capture::new("configs/leanguard/fifo_pfc.toml", &[Some(6021), None]);
    c.corrupt(0, "packets", ",5,3,1\n", ",5,3,0\n", "PFC");
    let c = Capture::new("configs/leanguard/testgen/dcqcn_single_flow.toml", &[None]);
    c.corrupt(0, "events", ",admitted,1,", ",admitted,0,", "admission");
    c.corrupt(0, "packets", ",roce_data,1000,", ",data,1000,", "kind");
}

#[test]
fn replay_selects_fresh_eligible_heads_and_prioritizes_feedback() {
    for name in ["sched_fifo", "sched_drr", "sched_wrr", "sched_sp"] {
        Capture::new(
            &format!("configs/leanguard/{name}.toml"),
            &[Some(2111), None],
        );
    }
    for discipline in ["DRR", "WFQ"] {
        // Each equal-sized packet consumes one complete grant.
        let (image, routing) = lower(
            &FIFO
                .replace(
                    "discipline = \"FIFO\"",
                    &format!("discipline = \"{discipline}\"\nweights = [1, 1]"),
                )
                .replace("low = 1000, high = 1000", "low = 1500, high = 1500")
                .replace("low = 500, high = 500", "low = 1500, high = 1500"),
        );
        Capture::run(image, routing, &[Some(2111), None]);
    }
    let c = Capture::new("configs/roce/roce_feedback_priority.toml", &[Some(80000)]);
    c.corrupt(0, "packets", ",roce_ack,", ",tcp_ack,", "kind");
    Capture::new(
        "tests/fixtures/leanguard_mixed_transport.toml",
        &[Some(13000), None],
    );
}

#[test]
fn replay_derives_selection_from_waiters_and_resumes_paused_sp() {
    let c = Capture::new("configs/leanguard/sched_sp.toml", &[None]);
    c.corrupt(
        0,
        "queues",
        "initial,11,0,11,,,0,0,100,taildrop,,,,,,SP,1;2",
        "initial,11,0,11,,,0,0,100,taildrop,,,,,,SP,2;1",
        "service choice",
    );
    let (image, routing) = lower(&include_str!("../configs/leanguard/fifo_pfc.toml").replace(
        "discipline = \"FIFO\"",
        "discipline = \"SP\"\npriorities = [2, 1]",
    ));
    Capture::run(image, routing, &[Some(6021), Some(10000), None]);
}

#[test]
fn replay_checks_which_sender_the_card_of_a_host_serves() {
    let c = Capture::new(
        "configs/host_pfc/host_pfc_multi_qp_tcp.toml",
        &[Some(320001), Some(500000)],
    );
    // Three senders of host 1 wait at the cut, and the first window has served two of them.
    c.corrupt(
        0,
        "pauses",
        "final,1,0,3,,0;1;2",
        "final,1,0,3,,0;2",
        "pause",
    );
    // A sender that rests is not served.
    c.corrupt(
        0,
        "senders",
        "\n3,1,1,0,0,scheduled,",
        "\n3,1,1,0,0,blocked,",
        "a frame of a sender whose turn it is not",
    );
}

#[test]
fn replay_keeps_wire_ce_separate_from_tcp_sender_ledger() {
    let before = Capture::new("configs/roce/roce_mixed_tcp.toml", &[Some(584000), None]);
    before.corrupt(
        0,
        "packets",
        "final,463,0,tcp_data,1000,1,",
        "final,463,0,tcp_data,1000,0,",
        "resident packet 463",
    );
    let after = Capture::new("configs/roce/roce_mixed_tcp.toml", &[Some(584001), None]);
    after.corrupt(
        0,
        "packets",
        "final,463,0,tcp_data,1000,0,",
        "final,463,0,tcp_data,1000,1,",
        "resident packet 463",
    );
    for cut in [584500, 584960] {
        Capture::new("configs/roce/roce_mixed_tcp.toml", &[Some(cut), None]);
    }
    let (image, routing) = lower(
        &include_str!("../configs/roce/roce_mixed_tcp.toml")
            .replace("duration = 0.02", "duration = 0.0005845"),
    );
    let short = Capture::run(image, routing, &[None]);
    short.corrupt(
        0,
        "packets",
        "final,463,0,tcp_data,1000,0,",
        "final,463,0,tcp_data,1000,1,",
        "resident packet 463",
    );
}

#[test]
#[ignore = "requires days_mechanisms_check with grant and chunk phases"]
fn replay_grants_and_chunks_across_a_cut() {
    let c = Capture::new("configs/collective_rendezvous.toml", &[Some(4001), None]);
    let path = c.root.path().join("routing.csv");
    let routing = fs::read_to_string(&path).unwrap();
    for bad in ["3;0;8;0;0;0", "3;0;6;1;0;0"] {
        fs::write(&path, routing.replacen("3;0;6;0;0;0", bad, 1)).unwrap();
        c.check(&c.windows, Some("collective_stage"));
    }
}

#[test]
#[ignore = "needs days_mechanisms_check with PLB support"]
fn replay_checks_the_plb_label_even_when_the_route_is_unchanged() {
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("pair.toml");
    let pair = include_str!("../configs/roce/plb.toml");
    // The two hosts share a leaf. All 20-bit labels select the same path.
    fs::write(
        &config,
        pair.replace("hosts_per_edge = 1", "hosts_per_edge = 2")
            .replace("[[0, 5]]", "[[0, 1]]"),
    )
    .unwrap();
    for (i, scenario) in [config, PathBuf::from("configs/roce/plb.toml")]
        .iter()
        .enumerate()
    {
        let log = dir.path().join(i.to_string());
        let run = Command::new(env!("CARGO_BIN_EXE_leanguard-run"))
            .args(["--config"])
            .arg(scenario)
            .arg("--log-path")
            .arg(&log)
            .args(["--checker-dir", "lean/.lake/build/bin"])
            .output()
            .unwrap();
        let output = String::from_utf8_lossy(&run.stdout);
        assert!(
            run.status.success(),
            "{output} {}",
            String::from_utf8_lossy(&run.stderr)
        );
        for name in ["fifo", "taildrop", "plb"] {
            assert!(
                output.contains(&format!("days_mechanisms_check:{name}")),
                "{output}"
            );
        }
        let file = log.join("plb_events.csv");
        let csv = fs::read_to_string(&file).unwrap();
        let mut rdr = csv::Reader::from_reader(csv.as_bytes());
        let header = rdr.headers().unwrap().clone();
        let col = |s: &str| header.iter().position(|h| h == s).unwrap();
        let records: Vec<_> = rdr.records().map(Result::unwrap).collect();
        for (kind, field, error) in [
            ("send", "label", "label"),
            ("reply", "label", "label"),
            ("reply", "switch_path", "path"),
            ("end", "moves", "counters"),
        ] {
            let mut rows = records.clone();
            let row = rows.iter_mut().find(|r| &r[col("kind")] == kind).unwrap();
            let mut cells: Vec<_> = row.iter().map(str::to_owned).collect();
            let pos = col(field);
            cells[pos] = if field == "switch_path" {
                "999".into()
            } else {
                (cells[pos].parse::<u64>().unwrap() ^ 1).to_string()
            };
            *row = csv::StringRecord::from(cells);
            let mut writer = csv::Writer::from_path(&file).unwrap();
            writer.write_record(&header).unwrap();
            for row in rows {
                writer.write_record(&row).unwrap();
            }
            writer.flush().unwrap();
            let bad = Command::new("lean/.lake/build/bin/days_mechanisms_check")
                .arg("plb")
                .arg(&file)
                .output()
                .unwrap();
            assert_eq!(bad.status.code(), Some(1));
            let reason = String::from_utf8_lossy(&bad.stderr);
            assert!(reason.contains(error), "{reason}");
        }
    }
}
