//! Bind the Lean TCP receiver and segment-ledger proofs to states from real runs.
//!
//! Scalar runs of the Reno loss fixture and a CUBIC variant with 100 kB flows stop at a grid of
//! exclusive horizons. At each cut, every receiver holding out-of-order ranges with a pending
//! data segment gives a receiver row, and every TCP sender with recorded segments and a pending
//! advancing ACK gives a ledger row. `CheckStream.lean` checks that each row lies in the proofs'
//! admitted domain and replays it through the extracted receive merge and ledger steps.

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

use days::scenario::compile_config;
use days_executor::{
    EventKind, FlowGeneratorKind, ObservationMode, PacketKind, run_scalar_with_observations,
};
use serde_json::json;

const RENO_LOSS: &str = "configs/benchmarks/evaluation/tcp_loss_k4.toml";

/// Total bytes, frontier, segment start and end, then the held ranges' bounds in order.
type ReceiverRow = Vec<u64>;
/// Cumulative ACK, next sequence, the advancing ACK, then each recorded segment's sequence
/// and length in sequence order (every copy, as a checkpoint seeds the ledger).
type LedgerRow = Vec<u64>;

fn rows(path: &str, horizons: &[u64]) -> (Vec<ReceiverRow>, Vec<LedgerRow>) {
    let image = compile_config(path).unwrap();
    let mut receivers = Vec::new();
    let mut ledgers = Vec::new();
    for &horizon in horizons {
        let run =
            run_scalar_with_observations(&image, Some(horizon), ObservationMode::Summary).unwrap();
        let packets = run
            .resident_packets
            .iter()
            .map(|packet| (packet.id, *packet))
            .collect::<BTreeMap<_, _>>();
        let mut pending = run.pending_events.clone();
        pending.sort_by_key(|event| event.key);
        let arrivals = pending
            .iter()
            .filter(|event| {
                matches!(
                    event.kind,
                    EventKind::PacketArrival | EventKind::RemoteArrival
                )
            })
            .filter_map(|event| {
                packets
                    .get(&event.payload)
                    .map(|packet| (event.target, *packet))
            })
            .collect::<Vec<_>>();
        let mut senders = BTreeMap::new();
        for state in &run.host_states {
            for generator in &state.generators {
                if let FlowGeneratorKind::Tcp(tcp) = generator.kind {
                    senders.insert(generator.flow, tcp);
                }
            }
        }
        for state in &run.host_states {
            for receiver in &state.tcp_receivers {
                if receiver.out_of_order.is_empty() {
                    continue;
                }
                let flow = &image.flows[receiver.flow.0 as usize];
                let Some((_, segment)) = arrivals.iter().find(|(target, packet)| {
                    *target == flow.target
                        && packet.flow == receiver.flow
                        && matches!(packet.kind, PacketKind::TcpData(_))
                }) else {
                    continue;
                };
                let PacketKind::TcpData(header) = segment.kind else {
                    unreachable!()
                };
                let mut row = vec![
                    senders[&receiver.flow].total_bytes,
                    receiver.next_expected_sequence,
                    header.sequence,
                    header.sequence + segment.size_bytes,
                ];
                for range in &receiver.out_of_order {
                    row.extend([range.start, range.end]);
                }
                receivers.push(row);
            }
        }
        for (&flow, tcp) in &senders {
            let source = image.flows[flow.0 as usize].source;
            let Some(ack) = arrivals
                .iter()
                .find_map(|(target, packet)| match packet.kind {
                    PacketKind::TcpAck(header) if *target == source && packet.flow == flow => {
                        Some(header.acknowledgment)
                    }
                    _ => None,
                })
            else {
                continue;
            };
            if ack <= tcp.highest_ack {
                continue;
            }
            let mut row = vec![
                tcp.highest_ack,
                tcp.next_sequence,
                ack.min(tcp.next_sequence),
            ];
            let segments = packets
                .values()
                .filter(|packet| packet.flow == flow)
                .filter_map(|packet| match packet.kind {
                    PacketKind::TcpData(header) => Some((header.sequence, packet.size_bytes)),
                    _ => None,
                })
                .collect::<BTreeSet<_>>();
            if segments.len() < 2 {
                continue;
            }
            for (sequence, size) in segments {
                row.extend([sequence, size]);
            }
            ledgers.push(row);
        }
    }
    (receivers, ledgers)
}

#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn tcp_receiver_and_ledger_states() {
    let cubic = tempfile::tempdir().unwrap();
    let cubic_path = cubic.path().join("cubic_loss.toml");
    let source = std::fs::read_to_string(RENO_LOSS).unwrap();
    let variant = source
        .replace("size = 3500", "size = 100000")
        .replace("cc_algorithm = \"TCPReno\"", "cc_algorithm = \"TCPCubic\"");
    assert_ne!(variant, source);
    std::fs::write(&cubic_path, variant).unwrap();

    let horizons = (1..=400).map(|step| step * 1_000).collect::<Vec<_>>();
    let mut receivers = Vec::new();
    let mut ledgers = Vec::new();
    for path in [RENO_LOSS, cubic_path.to_str().unwrap()] {
        let (r, l) = rows(path, &horizons);
        receivers.extend(r);
        ledgers.extend(l);
    }
    let receivers = receivers.into_iter().collect::<BTreeSet<_>>();
    let ledgers = ledgers.into_iter().collect::<BTreeSet<_>>();
    // An ACK strictly inside a recorded segment exercises the trim; count the rows that do.
    let trims = ledgers
        .iter()
        .filter(|row| {
            row[3..]
                .chunks(2)
                .any(|segment| segment[0] < row[2] && row[2] < segment[0] + segment[1])
        })
        .count();
    println!(
        "{} receivers, {} ledgers, {trims} trims",
        receivers.len(),
        ledgers.len()
    );
    assert!(
        receivers.len() >= 4 && ledgers.len() >= 16,
        "too few witness rows"
    );

    let input = tempfile::NamedTempFile::new().unwrap();
    serde_json::to_writer(
        input.as_file(),
        &json!({ "receivers": receivers, "ledgers": ledgers }),
    )
    .unwrap();
    if std::env::var_os("TCP_STREAM_WITNESS_PRINT").is_some() {
        println!("{}", std::fs::read_to_string(input.path()).unwrap());
    }
    let check = Command::new("lake")
        .current_dir("proofs")
        .args(["env", "lean", "--run", "CheckStream.lean"])
        .arg(input.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&check.stdout);
    assert!(
        check.status.success(),
        "{stdout}\n{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert!(
        stdout.contains(&format!(
            "PASS {} TCP receivers, {} TCP ledgers",
            receivers.len(),
            ledgers.len()
        )),
        "{stdout}"
    );
    print!("{stdout}");
}
