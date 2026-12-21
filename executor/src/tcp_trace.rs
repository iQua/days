//! Days TCP v1 CSV projection for LeanGuard replay. In the existing 40 columns
//! ca_credit carries Reno bytes or CUBIC W_est, w_last_max_scaled is cwnd_prior,
//! and recovery_high_input carries next_sequence on duplicates and timeouts.
//! A trace containing DCTCP has nine additional columns. The TCP v1 checker
//! supports only the two original algorithms and rejects DCTCP traces.

use std::fmt::{self, Write};

use crate::{TcpCongestionControl, TcpPhase, TcpTransitionInput, TcpTransitionRecord};

const HEADER: &str = "time_ns,event_phase,event_origin_node,event_origin_sequence,kind,node_id,flow_id,algorithm,mss_bytes,acked_bytes,rtt_ns,flight_bytes,acknowledgment,recovery_high_input,before_phase,before_cwnd_bytes,before_ssthresh_bytes,before_dupacks,before_recovery_high,before_ca_credit,before_cwnd_scaled,before_ssthresh_scaled,before_w_max_scaled,before_w_last_max_scaled,before_epoch_ns,before_srtt_ns,before_k_ns,after_phase,after_cwnd_bytes,after_ssthresh_bytes,after_dupacks,after_recovery_high,after_ca_credit,after_cwnd_scaled,after_ssthresh_scaled,after_w_max_scaled,after_w_last_max_scaled,after_epoch_ns,after_srtt_ns,after_k_ns\n";

/// A TCP transition certificate cannot represent two observations for the same engine event.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpTraceError {
    pub duplicate_key: crate::EventKey,
}

impl fmt::Display for TcpTraceError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "duplicate canonical TCP transition key {:?}",
            self.duplicate_key
        )
    }
}

impl std::error::Error for TcpTraceError {}

/// Serializes full-observation scalar/CPU TCP records in canonical event-key order.
pub fn tcp_transitions_csv(records: &[TcpTransitionRecord]) -> Result<String, TcpTraceError> {
    let mut records = records.to_vec();
    records.sort_by_key(|record| record.key);
    let mut dctcp = false;
    let mut previous = None;
    for record in &records {
        if previous == Some(record.key) {
            return Err(TcpTraceError {
                duplicate_key: record.key,
            });
        }
        previous = Some(record.key);
        dctcp |= matches!(record.before, TcpCongestionControl::Dctcp(..));
    }
    let mut csv = String::from(HEADER);
    if dctcp {
        csv.pop();
        csv.push_str(",ece,before_alpha,before_window_end,before_bytes_acked,before_bytes_marked,after_alpha,after_window_end,after_bytes_acked,after_bytes_marked\n");
    }
    for record in records {
        let (kind, acked, rtt, flight, acknowledgment, recovery_high_input) = match record.input {
            TcpTransitionInput::NewAck {
                acknowledged_bytes,
                rtt_sample_ns,
                flight_size_bytes,
                acknowledgment,
            }
            | TcpTransitionInput::DctcpAck {
                acknowledged_bytes,
                rtt_sample_ns,
                flight_size_bytes,
                acknowledgment,
                ..
            } => (
                "new_ack",
                Some(acknowledged_bytes),
                Some(rtt_sample_ns),
                flight_size_bytes,
                Some(acknowledgment),
                None,
            ),
            TcpTransitionInput::DuplicateAck {
                flight_size_bytes,
                recovery_high_sequence,
            } => (
                "duplicate_ack",
                None,
                None,
                flight_size_bytes,
                None,
                Some(recovery_high_sequence),
            ),
            TcpTransitionInput::Timeout {
                flight_size_bytes,
                recovery_high_sequence,
            } => (
                "timeout",
                None,
                None,
                flight_size_bytes,
                None,
                Some(recovery_high_sequence),
            ),
        };
        let algorithm = record.before.label();
        debug_assert_eq!(algorithm, record.after.label());
        write!(
            csv,
            "{},{},{},{},{kind},{},{},{algorithm},{},{},{},{flight},{},{},",
            record.key.time_ns,
            record.key.phase,
            record.key.origin_node.0,
            record.key.origin_seq,
            record.node.0,
            record.flow.0,
            record.mss_bytes,
            optional(acked),
            optional(rtt),
            optional(acknowledgment),
            optional(recovery_high_input),
        )
        .expect("writing to String cannot fail");
        write_state(&mut csv, record.before, record.mss_bytes);
        csv.push(',');
        write_state(&mut csv, record.after, record.mss_bytes);
        if dctcp {
            csv.push(',');
            if let (TcpTransitionInput::DctcpAck { ece, .. }, TcpCongestionControl::Dctcp(..)) =
                (record.input, record.before)
            {
                csv.push(if ece { '1' } else { '0' });
            }
            for state in [record.before, record.after] {
                if let TcpCongestionControl::Dctcp(_, w) = state {
                    write!(
                        csv,
                        ",{},{},{},{}",
                        w.alpha, w.window_end, w.bytes_acked, w.bytes_marked
                    )
                    .expect("writing to String cannot fail");
                } else {
                    csv.push_str(",,,,");
                }
            }
        }
        csv.push('\n');
    }
    Ok(csv)
}

pub(crate) fn write_state(csv: &mut String, control: TcpCongestionControl, mss_bytes: u64) {
    write!(
        csv,
        "{},{},{},{},{},{},{},{},{},{},{},{},{}",
        phase(control.phase()),
        control.cwnd_bytes(mss_bytes),
        control.ssthresh_bytes(),
        control.duplicate_acks(),
        control.recovery_high_sequence(),
        control.ca_credit(),
        control.cwnd_scaled(),
        control.ssthresh_scaled(),
        control.w_max_scaled(),
        control.w_last_max_scaled(),
        optional(control.epoch_start_ns()),
        control.srtt_ns(),
        control.cubic_k_ns(),
    )
    .expect("writing to String cannot fail");
}

fn optional(value: Option<u64>) -> String {
    value.map_or_else(String::new, |value| value.to_string())
}

const fn phase(phase: TcpPhase) -> &'static str {
    match phase {
        TcpPhase::SlowStart => "slow_start",
        TcpPhase::CongestionAvoidance => "congestion_avoidance",
        TcpPhase::FastRecovery => "fast_recovery",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{EventKey, FlowId, NodeId};

    #[test]
    fn csv_has_a_stable_fixed_width_schema() {
        let before = TcpCongestionControl::reno(512);
        let mut after = before;
        after.on_new_ack(512, 10, 10, 1024, 512);
        let csv = tcp_transitions_csv(&[TcpTransitionRecord {
            key: EventKey {
                time_ns: 10,
                phase: 0,
                origin_node: NodeId(1),
                origin_seq: 2,
            },
            node: NodeId(0),
            flow: FlowId(0),
            mss_bytes: 512,
            input: TcpTransitionInput::NewAck {
                acknowledged_bytes: 512,
                rtt_sample_ns: 10,
                flight_size_bytes: 1024,
                acknowledgment: 512,
            },
            before,
            after,
        }])
        .expect("unique canonical key");
        let lines = csv.lines().collect::<Vec<_>>();
        assert_eq!(lines.len(), 2);
        assert_eq!(lines[0].split(',').count(), 40);
        assert_eq!(lines[1].split(',').count(), 40);
        assert!(
            lines[0].starts_with("time_ns,event_phase,event_origin_node,event_origin_sequence,")
        );
    }

    #[test]
    fn duplicate_canonical_keys_are_rejected() {
        let control = TcpCongestionControl::reno(512);
        let record = TcpTransitionRecord {
            key: EventKey {
                time_ns: 10,
                phase: 0,
                origin_node: NodeId(1),
                origin_seq: 2,
            },
            node: NodeId(0),
            flow: FlowId(0),
            mss_bytes: 512,
            input: TcpTransitionInput::Timeout {
                flight_size_bytes: 1024,
                recovery_high_sequence: 1024,
            },
            before: control,
            after: control,
        };
        assert_eq!(
            tcp_transitions_csv(&[record, record]),
            Err(TcpTraceError {
                duplicate_key: record.key
            })
        );
    }

    #[test]
    fn rows_use_the_complete_canonical_event_key_order() {
        let control = TcpCongestionControl::reno(512);
        let record = |key| TcpTransitionRecord {
            key,
            node: NodeId(0),
            flow: FlowId(0),
            mss_bytes: 512,
            input: TcpTransitionInput::Timeout {
                flight_size_bytes: 1024,
                recovery_high_sequence: 1024,
            },
            before: control,
            after: control,
        };
        let csv = tcp_transitions_csv(&[
            record(EventKey {
                time_ns: 10,
                phase: 1,
                origin_node: NodeId(0),
                origin_seq: 0,
            }),
            record(EventKey {
                time_ns: 10,
                phase: 0,
                origin_node: NodeId(2),
                origin_seq: 1,
            }),
            record(EventKey {
                time_ns: 10,
                phase: 0,
                origin_node: NodeId(1),
                origin_seq: 9,
            }),
        ])
        .expect("keys are unique");

        let keys = csv
            .lines()
            .skip(1)
            .map(|line| line.split(',').take(4).collect::<Vec<_>>().join(","))
            .collect::<Vec<_>>();
        assert_eq!(keys, ["10,0,1,9", "10,0,2,1", "10,1,0,0"]);
    }
}
