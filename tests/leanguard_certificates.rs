//! P16 L2: LeanGuard certificates from scenarios lowered by the Days compiler.
//!
//! Each `configs/leanguard/<name>.toml` lowers through `compile_config`; the certificate its Scalar
//! full-observation run writes is committed under `lean/fixtures/days/`, byte for byte, and a CPU run
//! must write the same bytes. CI's LeanGuard job checks the committed certificates (expected
//! ACCEPT) and mutations of them (expected REJECT): `run-tcp-campaign.sh` and
//! `run-days-mechanism-campaign.sh` (its `wfq` mode certifies exact-rational WFQ in Days), and
//! `run-sp-campaign.sh` for Static Priority. Set `DAYS_UPDATE_LEANGUARD_FIXTURES=1` to regenerate.

use std::fs;
use std::path::Path;

use days::scenario::compile_config;
use days_executor::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
use days_executor::{
    CpuConfig, DiagnosticPlanes, MechanismTransitionRecord, ObservationMode, RunResult,
    SimulationImage, aqm_transitions_csv, drr_transitions_csv, fifo_transitions_csv,
    pfc_transitions_csv, run_cpu_with_observations, run_scalar_with_observations,
    sp_transitions_csv, tcp_transitions_csv, wfq_transitions_csv, wrr_transitions_csv,
};

/// Which certificate family a fixture writes.
#[derive(Clone, Copy, Debug)]
enum Family {
    Tcp,
    Pfc,
    Drr,
    Wrr,
    Wfq,
    Fifo,
    Sp,
    Aqm,
}

impl Family {
    /// The certificate of a run of `image` (WFQ and SP certificates start from its queues).
    fn csv(self, result: &RunResult, image: &SimulationImage) -> String {
        let diagnostics: &DiagnosticPlanes = result.diagnostics.as_ref().unwrap();
        let records = &diagnostics.mechanism_transitions;
        match self {
            Self::Tcp => tcp_transitions_csv(&diagnostics.tcp_transitions).unwrap(),
            Self::Pfc => pfc_transitions_csv(records).unwrap(),
            Self::Drr => drr_transitions_csv(records).unwrap(),
            Self::Wrr => wrr_transitions_csv(records).unwrap(),
            Self::Wfq => wfq_transitions_csv(records, image).unwrap(),
            Self::Fifo => fifo_transitions_csv(result, image).unwrap(),
            Self::Sp => sp_transitions_csv(records, image).unwrap(),
            Self::Aqm => aqm_transitions_csv(
                &diagnostics.aqm_transitions,
                &result.observed_packets,
                image.seed,
            )
            .unwrap(),
        }
    }
}

fn lower(config: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("configs/leanguard")
        .join(format!("{config}.toml"));
    compile_config(&path).unwrap_or_else(|error| panic!("{} must lower: {error}", path.display()))
}

/// The certificate the Scalar oracle writes for `configs/leanguard/<config>.toml`, after checking
/// that a two-worker CPU run writes the same bytes.
fn certificate(config: &str, family: Family) -> String {
    certificates(config, &lower(config), &[family]).remove(0)
}

/// The certificates of `families` the Scalar oracle writes for `image`, after checking that a
/// two-worker CPU run, and CPU+CPU partitioned runs at k = 2 and 3 under the LPT, seeded random
/// and rail-aligned maps (P18 stage 2a, design §6), write the same bytes.
fn certificates(name: &str, image: &SimulationImage, families: &[Family]) -> Vec<String> {
    let scalar = run_scalar_with_observations(image, None, ObservationMode::Full).unwrap();
    let cpu = run_cpu_with_observations(
        image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Full,
    )
    .unwrap();
    let partitioned = [2, 3]
        .into_iter()
        .flat_map(|partitions| {
            [
                PartitionPolicy::Lpt,
                PartitionPolicy::SeededRandom(0x5eed),
                PartitionPolicy::RailAligned,
            ]
            .into_iter()
            .map(move |policy| (partitions, policy))
        })
        .map(|(partitions, policy)| {
            let config = PartitionedConfig::cpu(
                partitions,
                policy,
                CpuConfig {
                    workers: 2,
                    ..CpuConfig::default()
                },
            );
            let run = run_partitioned(image, None, &config, ObservationMode::Full).unwrap();
            let result = run.result.into_run_result(image).unwrap();
            (format!("k = {partitions} {policy:?}"), result)
        })
        .collect::<Vec<_>>();
    families
        .iter()
        .map(|family| {
            let csv = family.csv(&scalar, image);
            assert_eq!(
                family.csv(&cpu.result, image),
                csv,
                "{name}: CPU and Scalar certificates differ"
            );
            for (label, result) in &partitioned {
                assert_eq!(
                    family.csv(result, image),
                    csv,
                    "{name}: CPU+CPU partitions ({label}) and Scalar certificates differ"
                );
            }
            csv
        })
        .collect()
}

/// The image that resumes `image` from its Scalar state at `horizon_ns` (the checkpoint of
/// `tests/pfc_service_identity.rs`), and that state.
fn resumed(image: &SimulationImage, horizon_ns: u64) -> (SimulationImage, RunResult) {
    let checkpoint =
        run_scalar_with_observations(image, Some(horizon_ns), ObservationMode::Full).unwrap();
    let mut resumed = image.clone();
    resumed.host_states.clone_from(&checkpoint.host_states);
    resumed.switch_states.clone_from(&checkpoint.switch_states);
    resumed
        .initial_packets
        .clone_from(&checkpoint.resident_packets);
    resumed
        .initial_events
        .clone_from(&checkpoint.pending_events);
    (resumed, checkpoint)
}

/// Compares `csv` with the committed fixture, or writes it under `DAYS_UPDATE_LEANGUARD_FIXTURES`.
fn assert_fixture(csv: &str, fixture: &str) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("lean/fixtures/days")
        .join(fixture);
    if std::env::var_os("DAYS_UPDATE_LEANGUARD_FIXTURES").is_some() {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, csv).unwrap();
    }
    assert_eq!(
        csv,
        fs::read_to_string(&path).unwrap_or_default(),
        "{fixture}"
    );
}

/// The number of data rows of `csv` whose `column` equals `value`.
fn rows_with(csv: &str, column: &str, value: &str) -> usize {
    let mut lines = csv.lines();
    let header = lines.next().unwrap();
    let index = header.split(',').position(|name| name == column).unwrap();
    lines
        .filter(|line| line.split(',').nth(index) == Some(value))
        .count()
}

#[test]
fn compiled_tcp_certificates_cover_loss_recovery_and_timeout() {
    for (config, fixture, algorithm) in [
        ("tcp_reno", "tcp/reno-compiled-tcp-events.csv", "Reno"),
        ("tcp_cubic", "tcp/cubic-compiled-tcp-events.csv", "CUBIC"),
    ] {
        let csv = certificate(config, Family::Tcp);
        assert_eq!(
            rows_with(&csv, "algorithm", algorithm),
            csv.lines().count() - 1
        );
        for kind in ["new_ack", "duplicate_ack", "timeout"] {
            assert!(
                rows_with(&csv, "kind", kind) > 0,
                "{config} has no {kind} row"
            );
        }
        assert!(
            rows_with(&csv, "after_phase", "fast_recovery") > 0,
            "{config} never enters fast recovery"
        );
        assert_fixture(&csv, fixture);
    }
}

#[test]
fn compiled_switch_pfc_certificate_pauses_and_resumes_a_switch_link() {
    let csv = certificate("pfc_switch", Family::Pfc);
    assert!(rows_with(&csv, "control_action", "pause") > 0);
    assert!(rows_with(&csv, "control_action", "resume") > 0);
    assert_fixture(&csv, "protocols/pfc_compiled_executor_accept.csv");
}

#[test]
fn compiled_round_robin_certificates_serve_both_classes() {
    for (config, family, fixture) in [
        (
            "sched_drr",
            Family::Drr,
            "protocols/drr_compiled_executor_accept.csv",
        ),
        (
            "sched_wrr",
            Family::Wrr,
            "protocols/wrr_compiled_executor_accept.csv",
        ),
    ] {
        let csv = certificate(config, family);
        // Flows 0 and 1 map to classes 0 and 1 (`flow % 2`); both must be served.
        assert!(csv.lines().count() > 1, "{config} wrote no rows");
        assert_fixture(&csv, fixture);
    }
}

#[test]
fn compiled_wfq_certificate_records_exact_tags_and_every_service_decision() {
    let csv = certificate("sched_wfq", Family::Wfq);
    let enqueues = rows_with(&csv, "kind", "enqueue");
    let selects = rows_with(&csv, "kind", "select");
    let completes = rows_with(&csv, "kind", "complete");
    assert!(enqueues > 0 && selects > 0 && completes > 0);
    assert_eq!(enqueues + selects + completes, csv.lines().count() - 1);
    // The weights [1, 3] make virtual time advance by fractions of a bit: the certificate carries
    // exact rationals, never a rounded projection.
    assert!(csv.lines().skip(1).any(|line| {
        line.split(',')
            .any(|field| field.contains('/') && !field.ends_with("/1"))
    }));
    assert_fixture(&csv, "protocols/wfq_compiled_executor_accept.csv");
}

/// `numerator/denominator` as a pair, compared by cross-multiplication.
fn ratio(value: &str) -> (u128, u128) {
    let (numerator, denominator) = value.split_once('/').unwrap();
    (numerator.parse().unwrap(), denominator.parse().unwrap())
}

fn less(left: (u128, u128), right: (u128, u128)) -> bool {
    left.0 * right.1 < right.0 * left.1
}

#[test]
fn compiled_wfq_certificate_under_pfc_serves_past_paused_smaller_tags() {
    let csv = certificate("wfq_pfc", Family::Wfq);
    let header = csv.lines().next().unwrap().split(',').collect::<Vec<_>>();
    let column = |name: &str| header.iter().position(|field| *field == name).unwrap();
    let (kind, finish, queued, paused) = (
        column("kind"),
        column("finish_tag"),
        column("queued_packets"),
        column("paused_priorities"),
    );
    // Some service start finds priority 3 paused and serves a packet whose finish tag exceeds a
    // paused packet's: the certificate records the decision that PFC changes.
    let bypasses = csv
        .lines()
        .skip(1)
        .map(|line| line.split(',').collect::<Vec<_>>())
        .filter(|row| row[kind] == "select" && row[paused] == "3")
        .filter(|row| {
            row[queued].split(';').any(|packet| {
                let fields = packet.split(':').collect::<Vec<_>>();
                fields[3] == "3" && less(ratio(fields[4]), ratio(row[finish]))
            })
        })
        .count();
    assert!(
        bypasses > 0,
        "no service start bypasses a paused smaller tag"
    );
    assert_fixture(&csv, "protocols/wfq_pfc_compiled_executor_accept.csv");
    // The pause log the WFQ checker joins its paused sets to.
    assert_fixture(
        &certificate("wfq_pfc", Family::Pfc),
        "protocols/wfq_pfc_compiled_executor_accept.pfc.csv",
    );
}

#[test]
fn compiled_sp_certificate_records_enqueue_schedule_and_depart() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/leanguard/sched_sp.toml");
    let image = compile_config(&path).unwrap();
    // `days_sp_check` has no pause model: the SP certificate fixture runs without PFC.
    assert!(
        image
            .switch_states
            .iter()
            .flat_map(|state| &state.queues)
            .all(|queue| queue.pfc.is_none())
    );
    let csv = certificate("sched_sp", Family::Sp);
    for kind in ["enqueue", "schedule", "depart"] {
        assert!(rows_with(&csv, "kind", kind) > 0, "no {kind} row");
    }
    assert_fixture(&csv, "sp/sp_compiled_executor_accept.csv");
}

/// Runs resumed from a checkpoint start with non-empty WFQ and SP queues, a packet in service and
/// (WFQ) non-zero virtual time: their certificates open with `initial` rows carrying that state.
#[test]
fn resumed_wfq_and_sp_certificates_start_from_the_checkpoint_state() {
    for (config, family, fixture) in [
        (
            "sched_wfq",
            Family::Wfq,
            "protocols/wfq_resumed_executor_accept.csv",
        ),
        ("sched_sp", Family::Sp, "sp/sp_resumed_executor_accept.csv"),
    ] {
        let (image, checkpoint) = resumed(&lower(config), 3_000);
        assert!(
            checkpoint
                .switch_states
                .iter()
                .flat_map(|state| &state.queues)
                .any(|queue| !queue.queue.is_empty() && queue.in_service.is_some()),
            "{config}: the checkpoint holds no queued and in-service packets"
        );
        let csv = certificates(config, &image, &[family]).remove(0);
        assert!(csv.contains(",initial"), "{config}: no initial row");
        assert_fixture(&csv, fixture);
    }
}

/// The WFQ incast resumed from its seventh eighth-of-the-run checkpoint, taken while a switch
/// queue is paused: its WFQ certificate starts paused, and the PFC certificate of the same run is
/// the pause log the WFQ checker joins.
#[test]
fn resumed_wfq_incast_certificate_starts_paused() {
    let image = lower("wfq_incast");
    let (image, checkpoint) = resumed(&image, image.stop_time_ns / 8 * 7);
    assert!(
        checkpoint
            .switch_states
            .iter()
            .flat_map(|state| &state.queues)
            .filter_map(|queue| queue.pfc_state())
            .any(|pfc| pfc.paused_by_controller.iter().any(|set| !set.is_empty())),
        "the checkpoint pauses no switch queue"
    );
    let mut csvs = certificates("wfq_incast", &image, &[Family::Wfq, Family::Pfc]);
    let pfc = csvs.pop().unwrap();
    let wfq = csvs.pop().unwrap();
    let header = wfq.lines().next().unwrap().split(',').collect::<Vec<_>>();
    let column = |name: &str| header.iter().position(|field| *field == name).unwrap();
    assert!(
        wfq.lines().skip(1).any(|line| {
            let row = line.split(',').collect::<Vec<_>>();
            row[column("kind")] == "initial" && !row[column("paused_priorities")].is_empty()
        }),
        "no initial row starts paused"
    );
    assert_fixture(&wfq, "protocols/wfq_incast_resumed_executor_accept.csv");
    assert_fixture(&pfc, "protocols/wfq_incast_resumed_executor_accept.pfc.csv");
}

/// RoCE ACKs share an ECN-step queue with data: Days marks only data packets, so the
/// certificate names each packet's kind and some ACKs are admitted unmarked at or above the
/// step, where a data packet would be marked.
#[test]
fn compiled_aqm_certificate_names_packet_kinds_and_acks_stay_unmarked() {
    let csv = certificate("aqm_roce_acks", Family::Aqm);
    let header = csv.lines().next().unwrap().split(',').collect::<Vec<_>>();
    let column = |name: &str| header.iter().position(|field| *field == name).unwrap();
    let rows = csv
        .lines()
        .skip(1)
        .map(|line| line.split(',').collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let at_threshold = |row: &Vec<&str>| {
        row[column("queued_bytes_before")].parse::<u64>().unwrap()
            + row[column("packet_size_bytes")].parse::<u64>().unwrap()
            >= row[column("kmax_bytes")].parse::<u64>().unwrap()
    };
    assert!(
        rows.iter()
            .any(|row| row[column("packet_kind")] == "roce_ack"
                && at_threshold(row)
                && row[column("action")] == "enqueue"),
        "no ACK is admitted unmarked at or above the threshold"
    );
    assert!(
        rows.iter().any(|row| row[column("packet_kind")] == "roce_data"
            && row[column("action")] == "mark"),
        "no data packet is marked"
    );
    assert_fixture(&csv, "protocols/aqm_roce_acks_compiled_executor_accept.csv");
}

/// The same RoCE-ACK queue on an ECN ramp (P16 ecnramp; it was RED_ECN): inside the ramp a data
/// arrival is marked or not by its draw, and an ACK never draws and is admitted unmarked
/// (aqmkind review M3).
#[test]
fn compiled_ramp_aqm_certificate_draws_for_data_and_admits_acks_unmarked() {
    let csv = certificate("aqm_roce_acks_ramp", Family::Aqm);
    let header = csv.lines().next().unwrap().split(',').collect::<Vec<_>>();
    let column = |name: &str| header.iter().position(|field| *field == name).unwrap();
    let rows = csv
        .lines()
        .skip(1)
        .map(|line| line.split(',').collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let field = |row: &Vec<&str>, name: &str| row[column(name)].parse::<u64>().unwrap();
    let inside = |row: &Vec<&str>| {
        let depth = field(row, "queued_bytes_before") + field(row, "packet_size_bytes");
        depth > field(row, "kmin_bytes") && depth < field(row, "kmax_bytes")
    };
    assert!(
        rows.iter()
            .all(|row| field(row, "kmin_bytes") < field(row, "kmax_bytes"))
    );
    let count = |kind: &str, action: &str| {
        rows.iter()
            .filter(|row| {
                row[column("packet_kind")] == kind && inside(row) && row[column("action")] == action
            })
            .count()
    };
    assert!(
        count("roce_ack", "enqueue") > 0,
        "no ACK admitted inside the ramp"
    );
    assert_eq!(count("roce_ack", "mark"), 0, "an ACK is marked");
    assert!(
        count("roce_data", "mark") > 0,
        "no data packet marked inside the ramp"
    );
    assert!(
        count("roce_data", "enqueue") > 0,
        "no data packet admitted unmarked inside the ramp"
    );
    assert_fixture(
        &csv,
        "protocols/aqm_roce_acks_ramp_compiled_executor_accept.csv",
    );
}

#[test]
fn the_wfq_record_does_not_grow_the_mechanism_record() {
    // The WFQ record is boxed: full observation retains one `MechanismTransitionRecord` per
    // transition, and its size stays that of the largest variant before WFQ. P18 Amendment 8
    // moved the RoCE sender's grid anchor into the before and after views' tail padding (384 B ->
    // 368 B), and P18 f2park Amendment 9 appended `controller_due_ns: u64` (returning to `main`'s
    // 384 B).
    assert_eq!(std::mem::size_of::<MechanismTransitionRecord>(), 384);
}

#[test]
fn compiled_fifo_certificate_records_enqueue_schedule_and_depart() {
    let csv = certificate("sched_fifo", Family::Fifo);
    for kind in ["enqueue", "schedule", "depart"] {
        assert!(rows_with(&csv, "kind", kind) > 0, "missing {kind}");
    }
    assert!(
        rows_with(&csv, "kind", "external_depart") > 0,
        "a host departure must witness admission to the first FIFO hop"
    );
    assert_fixture(&csv, "protocols/fifo_compiled_executor_accept.csv");
}

/// The producer of a FIFO admission can be a different scheduler. A checkpoint taken during
/// propagation has its RemoteArrival in the initial image and no longer sees the SP departure.
#[test]
fn fifo_witnesses_a_mixed_scheduler_departure_and_its_in_flight_checkpoint() {
    let mut image = lower("sched_fifo");
    let ingress = image.flows[0].route[1];
    let receiver = image.links[image.flows[0].route[2].0 as usize].source;
    let sender = image.links[ingress.0 as usize].source;
    let queue = image
        .switch_states
        .iter_mut()
        .flat_map(|switch| &mut switch.queues)
        .find(|queue| queue.egress_link == Some(ingress))
        .unwrap();
    queue.scheduler = days_executor::SchedulerKind::StaticPriority {
        priorities: vec![0],
    };
    image.links[ingress.0 as usize].propagation_ns = 25;
    days_executor::validate(&image, days_executor::Backend::Scalar).unwrap();
    let mut full = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let (payload, sent) = full
        .diagnostics
        .as_ref()
        .unwrap()
        .mechanism_transitions
        .iter()
        .find_map(|record| match record {
            MechanismTransitionRecord::Sp(record)
                if record.node == sender
                    && record.kind == days_executor::SpTransitionKind::Depart =>
            {
                Some((record.packet.payload, record.key.time_ns))
            }
            _ => None,
        })
        .unwrap();
    let fresh = fifo_transitions_csv(&full, &image).unwrap();
    full.departures
        .retain(|d| (d.payload, d.time_ns) != (payload, sent));
    assert!(matches!(fifo_transitions_csv(&full, &image),
        Err(days_executor::SchedulerTraceError::MissingTransmission { node, payload: id })
            if node == receiver && id == payload));

    let (checkpoint, _) = resumed(&image, sent + 1);
    let suffix = run_scalar_with_observations(&checkpoint, None, ObservationMode::Full).unwrap();
    let resumed = fifo_transitions_csv(&suffix, &checkpoint).unwrap();
    for (csv, kind, time) in [
        (fresh, "external_depart", sent),
        (resumed, "checkpoint_arrival", sent + 25),
    ] {
        let mut reader = csv::Reader::from_reader(csv.as_bytes());
        let header = reader.headers().unwrap().clone();
        let col = |name: &str| header.iter().position(|field| field == name).unwrap();
        let matches = reader
            .records()
            .map(Result::unwrap)
            .filter(|row| {
                let number = |name| row[col(name)].parse::<u64>().ok();
                &row[col("kind")] == kind
                    && number("payload") == Some(payload.0)
                    && number("ingress_link") == Some(ingress.0)
                    && number("event_origin_node") == Some(sender.0)
                    && number("node_id") == Some(receiver.0)
                    && number("time_ns") == Some(time)
            })
            .count();
        assert_eq!(matches, 1, "expected one matching {kind} witness");
    }
}

#[test]
fn fifo_checkpoint_keeps_an_unmonitored_packets_actual_priority() {
    let (mut image, _) = resumed(&lower("sched_fifo"), 3_000);
    for flow in &mut image.flows {
        flow.priority = 3;
    }
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let csv = fifo_transitions_csv(&result, &image).unwrap();
    let mut reader = csv::Reader::from_reader(csv.as_bytes());
    let header = reader.headers().unwrap().clone();
    let col = |name: &str| header.iter().position(|field| field == name).unwrap();
    let actual = header
        .iter()
        .position(|field| field == "initial_packet_priority")
        .expect("missing actual priority of the unmonitored checkpoint packet");
    let mut checked = 0;
    for row in reader.records().map(Result::unwrap) {
        if matches!(&row[col("kind")], "initial_in_service" | "initial_queued") {
            assert_eq!(&row[col("pfc_monitor")], "0");
            assert_eq!(&row[col("pfc_priority")], "0");
            assert_eq!(&row[actual], "3");
            checked += 1;
        } else {
            assert!(row[actual].is_empty());
        }
    }
    assert!(checked > 0);
}

#[test]
fn resumed_fifo_certificate_starts_with_the_queue_and_in_service_packet() {
    let (image, _) = resumed(&lower("sched_fifo"), 3_000);
    let csv = certificates("resumed FIFO", &image, &[Family::Fifo]).remove(0);
    for kind in ["initial_queued", "initial_in_service", "depart"] {
        assert!(rows_with(&csv, "kind", kind) > 0, "missing {kind}");
    }
    assert_fixture(&csv, "protocols/fifo_resumed_executor_accept.csv");
}

#[test]
fn compiled_fifo_certificate_schedules_an_unpaused_class_under_pfc() {
    let image = lower("fifo_pfc");
    let csvs = certificates("FIFO with PFC", &image, &[Family::Fifo, Family::Pfc]);
    let mut reader = csv::Reader::from_reader(csvs[0].as_bytes());
    let header = reader.headers().unwrap().clone();
    let column = |name: &str| header.iter().position(|field| field == name).unwrap();
    let mut queues = std::collections::BTreeMap::new();
    let mut bypassed_paused_head = false;
    for row in reader.records() {
        let row = row.unwrap();
        let field = |name| &row[column(name)];
        let queue = queues
            .entry((field("node_id").to_owned(), field("queue_id").to_owned()))
            .or_insert_with(Vec::new);
        match field("kind") {
            "enqueue" => queue.push((
                field("payload").to_owned(),
                field("pfc_priority").to_owned(),
            )),
            "schedule" => {
                let pos = queue
                    .iter()
                    .position(|(id, _)| id == field("payload"))
                    .unwrap();
                if pos > 0 {
                    assert!(queue[..pos].iter().all(|(_, priority)| {
                        field("paused_priorities").split(';').any(|p| p == priority)
                    }));
                    bypassed_paused_head = true;
                }
                queue.remove(pos);
            }
            _ => {}
        }
    }
    assert!(bypassed_paused_head, "the fixture must exercise PFC bypass");
    assert!(rows_with(&csvs[1], "control_action", "resume") > 0);
    assert_fixture(&csvs[0], "protocols/fifo_pfc_compiled_executor_accept.csv");
    assert_fixture(
        &csvs[1],
        "protocols/fifo_pfc_compiled_executor_accept.pfc.csv",
    );
}

#[test]
fn fifo_summary_retains_no_certificate_rows() {
    let image = lower("fifo_pfc");
    let scalar = run_scalar_with_observations(&image, None, ObservationMode::Summary).unwrap();
    let cpu = run_cpu_with_observations(
        &image,
        None,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        ObservationMode::Summary,
    )
    .unwrap();
    assert!(scalar.summary.departed_packets > 0);
    assert!(scalar.diagnostics.is_none());
    assert!(cpu.result.diagnostics.is_none());
}
