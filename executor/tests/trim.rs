//! Packet trimming (R31): the worked cases of `proofs/Proof/Trim/Examples.lean` with their numbers,
//! then random events against a plain reference written from `proofs/Proof/Trim/Spec.lean`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::{self, Command};

use days_executor::ecn_ramp::{EcnRampAction, ecn_ramp_decision};
use days_executor::mark_point::{self, MarkPoint};
use days_executor::roce_selective::{
    apply_selective_ack, apply_selective_nack, next_ordinal, ring_set, ring_test,
};
use days_executor::spray::feedback_penalize;
use days_executor::trim::{
    TrimArrival, TrimConfig, TrimOutcome, TrimQueueState, TrimRefusal, TrimScenario, TrimmedAnswer,
    answer_trimmed, arrive, blames_path, next_high, refusal, take_high, trimmed_header,
};
use days_executor::validate::trim::{HighPacket, high};
use days_executor::{
    DcqcnController, EcnRampPolicy, FlowId, PayloadId, RoceCongestionControl, RoceDataHeader,
    RoceGenerator, RoceNackReason, RocePacer, RoceSelectiveAckHeader, RoceSelectiveNackHeader,
    RoceSelectiveReceiverState, RoceSelectiveSenderState, RoceTrimmedHeader, SprayFeedbackState,
    serialization_time_ns,
};

/* The reference */

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Data { trimmable: bool },
    Trimmed { last_hop: bool },
    Control,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Packet {
    payload: u64,
    bytes: u64,
    kind: Kind,
    ce: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Outcome {
    Queued,
    Marked,
    Trimmed,
    Dropped,
}

#[derive(Clone, Copy, Debug)]
enum Policy {
    TailDrop(u64),
    Ramp(EcnRampPolicy),
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Port {
    data: Vec<Packet>,
    high: Vec<Packet>,
    busy: Option<Packet>,
    trimmed: u64,
    dropped: u64,
    departed: u64,
}

fn bytes_of(packets: &[Packet]) -> u64 {
    packets.iter().map(|packet| packet.bytes).sum()
}

/// `u / 2^64 < P(depth)`, in whole numbers.
fn below_probability(ramp: &EcnRampPolicy, depth: u64, u: u64) -> bool {
    if depth < ramp.kmin_bytes {
        return false;
    }
    if depth >= ramp.kmax_bytes {
        return true;
    }
    let left = u128::from(u)
        * u128::from(ramp.pmax_denominator)
        * u128::from(ramp.kmax_bytes - ramp.kmin_bytes);
    left < (u128::from(ramp.pmax_numerator) * u128::from(depth - ramp.kmin_bytes)) << 64
}

impl Port {
    /// `if queue_trimmed.size < queue_trimmed.drop_threshold: enqueue else: drop`.
    fn join_high(&mut self, config: &TrimConfig, packet: Packet, kept: Outcome) -> Outcome {
        let limit = if packet.kind == Kind::Control {
            config.control_capacity_bytes
        } else {
            config.trimmed_capacity_bytes
        };
        if bytes_of(&self.high) + packet.bytes <= limit {
            self.high.push(packet);
            kept
        } else {
            self.dropped += 1;
            Outcome::Dropped
        }
    }

    fn arrive(
        &mut self,
        config: &TrimConfig,
        policy: Policy,
        last_hop: bool,
        u: u64,
        packet: Packet,
        point: MarkPoint,
    ) -> Outcome {
        let Kind::Data { trimmable } = packet.kind else {
            return self.join_high(config, packet, Outcome::Queued);
        };
        let depth = bytes_of(&self.data) + packet.bytes;
        let (fits, mark) = match policy {
            Policy::TailDrop(capacity) => {
                (capacity == 0 || (self.data.len() as u64) < capacity, false)
            }
            Policy::Ramp(ramp) => (
                depth <= ramp.capacity_bytes,
                point == MarkPoint::Arrival && below_probability(&ramp, depth, u),
            ),
        };
        if fits {
            let ce = packet.ce || mark;
            self.data.push(Packet { ce, ..packet });
            return if mark {
                Outcome::Marked
            } else {
                Outcome::Queued
            };
        }
        if !trimmable {
            self.dropped += 1;
            return Outcome::Dropped;
        }
        let small = Packet {
            bytes: packet.bytes.min(config.size_bytes),
            kind: Kind::Trimmed { last_hop },
            ..packet
        };
        let outcome = self.join_high(config, small, Outcome::Trimmed);
        if outcome == Outcome::Trimmed {
            self.trimmed += 1;
        }
        outcome
    }

    /// First come, first served in each class. Returns the packet as it goes on the wire.
    fn serve(&mut self, policy: Policy, u: u64, point: MarkPoint) -> Option<Packet> {
        assert!(self.busy.is_none());
        self.busy = if !self.high.is_empty() {
            Some(self.high.remove(0))
        } else if !self.data.is_empty() {
            let mut packet = self.data.remove(0);
            if let (Policy::Ramp(ramp), MarkPoint::Departure) = (policy, point) {
                packet.ce |= below_probability(&ramp, bytes_of(&self.data), u);
            }
            Some(packet)
        } else {
            None
        };
        self.busy
    }

    fn complete(&mut self) {
        assert!(self.busy.take().is_some());
        self.departed += 1;
    }
}

/* The same port around the functions of Days */

struct DaysPort {
    state: TrimQueueState,
    data: Vec<Packet>,
    /// The packets of `state.high`.
    store: BTreeMap<u64, Packet>,
    busy: Option<Packet>,
    dropped: u64,
    departed: u64,
}

impl DaysPort {
    fn new(config: TrimConfig, port: &Port) -> Self {
        let mut state = TrimQueueState::new(config);
        state
            .high
            .extend(port.high.iter().map(|packet| PayloadId(packet.payload)));
        state.high_bytes = bytes_of(&port.high);
        state.trimmed_packets = port.trimmed;
        Self {
            state,
            data: port.data.clone(),
            store: port.high.iter().map(|p| (p.payload, *p)).collect(),
            busy: port.busy,
            dropped: port.dropped,
            departed: port.departed,
        }
    }

    fn view(&self) -> Port {
        let look = |id: PayloadId| {
            let packet = self.store.get(&id.0)?;
            Some(HighPacket {
                trimmed: matches!(packet.kind, Kind::Trimmed { .. }),
                size_bytes: packet.bytes,
            })
        };
        assert_eq!(high(&self.state, &look), Ok(()));
        Port {
            data: self.data.clone(),
            high: self.state.high.iter().map(|id| self.store[&id.0]).collect(),
            busy: self.busy,
            trimmed: self.state.trimmed_packets,
            dropped: self.dropped,
            departed: self.departed,
        }
    }

    fn arrive(
        &mut self,
        policy: Policy,
        last_hop: bool,
        u: u64,
        mut packet: Packet,
        point: MarkPoint,
    ) -> Outcome {
        let arrival = match packet.kind {
            Kind::Trimmed { .. } => TrimArrival::Trimmed,
            Kind::Control => TrimArrival::Control,
            Kind::Data { trimmable } => {
                let queued = bytes_of(&self.data);
                let decision = match policy {
                    Policy::TailDrop(capacity)
                        if capacity != 0 && self.data.len() as u64 >= capacity =>
                    {
                        EcnRampAction::Drop
                    }
                    Policy::TailDrop(_) => EcnRampAction::Enqueue,
                    Policy::Ramp(ramp) if point == MarkPoint::Departure => {
                        mark_point::arriving(&ramp, queued, packet.bytes)
                    }
                    Policy::Ramp(ramp) => {
                        ecn_ramp_decision(&ramp, queued, packet.bytes, true, || u)
                    }
                };
                TrimArrival::Data {
                    decision,
                    // Read only for a drop.
                    trimmable: decision == EcnRampAction::Drop && trimmable,
                }
            }
        };
        let id = PayloadId(packet.payload);
        match arrive(&mut self.state, id, packet.bytes, arrival) {
            TrimOutcome::Queued => {
                self.data.push(packet);
                Outcome::Queued
            }
            TrimOutcome::Marked => {
                packet.ce = true;
                self.data.push(packet);
                Outcome::Marked
            }
            TrimOutcome::High => {
                self.store.insert(packet.payload, packet);
                Outcome::Queued
            }
            TrimOutcome::Trimmed { size_bytes } => {
                packet.bytes = size_bytes;
                packet.kind = Kind::Trimmed { last_hop };
                self.store.insert(packet.payload, packet);
                Outcome::Trimmed
            }
            TrimOutcome::Dropped => {
                self.dropped += 1;
                Outcome::Dropped
            }
        }
    }

    fn serve(&mut self, policy: Policy, u: u64, point: MarkPoint) -> Option<Packet> {
        assert!(self.busy.is_none());
        self.busy = if let Some(head) = next_high(&self.state) {
            let packet = self.store.remove(&head.0).unwrap();
            assert_eq!(take_high(&mut self.state, packet.bytes), Some(head));
            Some(packet)
        } else if !self.data.is_empty() {
            let mut packet = self.data.remove(0);
            if let (Policy::Ramp(ramp), MarkPoint::Departure) = (policy, point) {
                let behind = bytes_of(&self.data);
                let action = mark_point::leaving(&ramp, behind, true, || u);
                packet.ce |= action == EcnRampAction::Mark;
            }
            Some(packet)
        } else {
            None
        };
        self.busy
    }
}

/* The packets and ports of the worked cases */

const CONFIG: TrimConfig = TrimConfig {
    size_bytes: 64,
    trimmed_capacity_bytes: 200,
    control_capacity_bytes: 264,
};

/// Room for two waiting data packets.
const LIMIT2: Policy = Policy::TailDrop(2);

fn data(payload: u64, bytes: u64) -> Packet {
    Packet {
        payload,
        bytes,
        kind: Kind::Data { trimmable: true },
        ce: false,
    }
}

fn header_of(payload: u64, bytes: u64) -> Packet {
    Packet {
        kind: Kind::Trimmed { last_hop: false },
        ..data(payload, bytes)
    }
}

fn header(payload: u64) -> Packet {
    header_of(payload, 64)
}

fn ack(payload: u64) -> Packet {
    Packet {
        kind: Kind::Control,
        ..data(payload, 64)
    }
}

fn marked(packet: Packet) -> Packet {
    Packet { ce: true, ..packet }
}

/// A port with these waiting packets, and packet 0 in service.
fn port(low: &[Packet], high: &[Packet]) -> Port {
    Port {
        data: low.to_vec(),
        high: high.to_vec(),
        busy: Some(data(0, 4096)),
        ..Port::default()
    }
}

fn arrival_with(
    policy: Policy,
    last_hop: bool,
    before: &Port,
    packet: Packet,
    point: MarkPoint,
    u: u64,
) -> (Port, Outcome) {
    let mut days = DaysPort::new(CONFIG, before);
    let outcome = days.arrive(policy, last_hop, u, packet, point);
    let mut reference = before.clone();
    assert_eq!(
        reference.arrive(&CONFIG, policy, last_hop, u, packet, point),
        outcome
    );
    assert_eq!(days.view(), reference);
    (reference, outcome)
}

fn arrival(policy: Policy, last_hop: bool, before: &Port, packet: Packet) -> (Port, Outcome) {
    arrival_with(policy, last_hop, before, packet, MarkPoint::Arrival, 0)
}

/* The switch */

#[test]
fn case_01_room_for_one_more_packet() {
    assert_eq!(
        arrival(LIMIT2, false, &port(&[data(1, 4096)], &[]), data(2, 4096)),
        (port(&[data(1, 4096), data(2, 4096)], &[]), Outcome::Queued)
    );
}

#[test]
fn case_02_a_full_queue_trims_and_the_mark_stays() {
    let full = [data(1, 4096), data(2, 4096)];
    assert_eq!(
        arrival(LIMIT2, false, &port(&full, &[]), marked(data(3, 4096))),
        (
            Port {
                trimmed: 1,
                ..port(&full, &[marked(header(3))])
            },
            Outcome::Trimmed
        )
    );
}

#[test]
fn case_03_at_a_port_to_a_host_the_kind_is_last_hop() {
    let full = [data(1, 4096), data(2, 4096)];
    let last = Packet {
        kind: Kind::Trimmed { last_hop: true },
        ..header(3)
    };
    assert_eq!(
        arrival(LIMIT2, true, &port(&full, &[]), data(3, 4096)),
        (
            Port {
                trimmed: 1,
                ..port(&full, &[last])
            },
            Outcome::Trimmed
        )
    );
}

#[test]
fn case_04_a_full_high_class_drops_the_trimmed_packet() {
    let before = port(
        &[data(1, 4096), data(2, 4096)],
        &[header(5), header(6), header(7)],
    );
    assert_eq!(
        arrival(LIMIT2, false, &before, data(3, 4096)),
        (
            Port {
                dropped: 1,
                ..before.clone()
            },
            Outcome::Dropped
        )
    );
}

#[test]
fn case_05_the_boundary_of_the_high_class() {
    let outcome = |waiting| {
        let before = port(&[], &[header(5), header(6), header_of(7, waiting)]);
        arrival(LIMIT2, false, &before, header(8)).1
    };
    assert_eq!(outcome(8), Outcome::Queued);
    assert_eq!(outcome(9), Outcome::Dropped);
}

#[test]
fn case_06_a_control_packet_has_a_limit_of_its_own() {
    let full = [data(1, 4096), data(2, 4096)];
    assert_eq!(
        arrival(
            LIMIT2,
            false,
            &port(&full, &[header(5), header(6), header(7)]),
            ack(8)
        ),
        (
            port(&full, &[header(5), header(6), header(7), ack(8)]),
            Outcome::Queued
        )
    );
}

#[test]
fn case_07_a_trimmed_packet_at_the_next_switch_stays_as_it_is() {
    let full = [data(1, 4096), data(2, 4096)];
    assert_eq!(
        arrival(LIMIT2, true, &port(&full, &[]), header(9)),
        (port(&full, &[header(9)]), Outcome::Queued)
    );
}

#[test]
fn case_08_data_that_is_not_trimmable_is_dropped() {
    let before = port(&[data(1, 4096), data(2, 4096)], &[]);
    let other = Packet {
        kind: Kind::Data { trimmable: false },
        ..data(3, 1000)
    };
    assert_eq!(
        arrival(LIMIT2, false, &before, other),
        (
            Port {
                dropped: 1,
                ..before.clone()
            },
            Outcome::Dropped
        )
    );
}

#[test]
fn case_09_a_small_last_packet_keeps_its_length() {
    let full = [data(1, 4096), data(2, 4096)];
    assert_eq!(
        arrival(LIMIT2, false, &port(&full, &[]), data(3, 40)),
        (
            Port {
                trimmed: 1,
                ..port(&full, &[header_of(3, 40)])
            },
            Outcome::Trimmed
        )
    );
}

/// A mark from 5,000 bytes on, and room for 8,192 bytes of data.
const RAMP: Policy = Policy::Ramp(EcnRampPolicy {
    capacity_bytes: 8192,
    kmin_bytes: 5000,
    kmax_bytes: 5000,
    pmax_numerator: 1,
    pmax_denominator: 1,
});

#[test]
fn case_10_a_ramp_counts_data_only() {
    let high = [header(5), header(6), header(7)];
    assert_eq!(
        arrival(RAMP, false, &port(&[data(1, 4096)], &high), data(2, 4096)),
        (
            port(&[data(1, 4096), marked(data(2, 4096))], &high),
            Outcome::Marked
        )
    );
    assert_eq!(
        arrival(RAMP, false, &port(&[data(1, 4097)], &[]), data(2, 4096)),
        (
            Port {
                trimmed: 1,
                ..port(&[data(1, 4097)], &[header(2)])
            },
            Outcome::Trimmed
        )
    );
}

/// The packet that an idle port with these waiting packets sends, and the port after it.
fn service(policy: Policy, low: &[Packet], high: &[Packet], point: MarkPoint) -> (Port, Packet) {
    let mut reference = Port {
        busy: None,
        ..port(low, high)
    };
    let mut days = DaysPort::new(CONFIG, &reference);
    let sent = days.serve(policy, 0, point);
    assert_eq!(reference.serve(policy, 0, point), sent);
    assert_eq!(days.view(), reference);
    (reference, sent.unwrap())
}

#[test]
fn case_11_the_high_class_leaves_first() {
    let low = [data(1, 4096), data(2, 4096)];
    let (after, sent) = service(LIMIT2, &low, &[header(3)], MarkPoint::Arrival);
    assert_eq!(
        (after.data, after.high, sent),
        (low.to_vec(), vec![], header(3))
    );
    let (after, sent) = service(LIMIT2, &low, &[], MarkPoint::Arrival);
    assert_eq!((after.data, sent), (vec![data(2, 4096)], data(1, 4096)));
    // A busy port asks for no packet: `egress::claim` in the engine. An empty one has none.
    let mut empty = TrimQueueState::new(CONFIG);
    assert_eq!(next_high(&empty), None);
    assert_eq!(take_high(&mut empty, 0), None);
    assert_eq!(empty, TrimQueueState::new(CONFIG));
}

#[test]
fn case_12_times_at_100_gigabits() {
    assert_eq!(serialization_time_ns(4096, 100_000_000_000), Ok(328));
    assert_eq!(serialization_time_ns(64, 100_000_000_000), Ok(6));
}

/* The receiver: 40,000 bytes in packets of 4,000 and a window of 4 packets */

fn receiver(expected: u64, received: &[u64]) -> RoceSelectiveReceiverState {
    let mut state = RoceSelectiveReceiverState::new(FlowId(0), 40_000, 4000, 4, 64);
    state.expected_ord = expected;
    state.expected_psn = expected * 4000;
    state.high_ord = received.iter().map(|ord| ord + 1).max().unwrap_or(expected);
    for &ord in received {
        ring_set(&mut state.received, ord);
    }
    state
}

fn arrived(psn: u64) -> RoceTrimmedHeader {
    RoceTrimmedHeader {
        psn,
        sent_time_ns: 777,
        retransmission: false,
        last_hop: false,
    }
}

fn nack(psn: u64) -> RoceSelectiveNackHeader {
    RoceSelectiveNackHeader {
        acknowledgment: psn,
        echoed_sent_time_ns: 777,
        acknowledged_bytes: 4000,
        ce_echo: false,
        reason: RoceNackReason::Trimmed,
        retransmission: false,
    }
}

#[test]
fn case_13_a_trimmed_packet_gets_a_nack() {
    assert_eq!(
        answer_trimmed(&receiver(2, &[3]), arrived(8000), false),
        TrimmedAnswer::Nack(nack(8000))
    );
    assert_eq!(RoceNackReason::Trimmed as u8, 1);
}

#[test]
fn case_14_the_nack_repeats_mark_retransmission_and_last_hop() {
    let packet = RoceTrimmedHeader {
        retransmission: true,
        last_hop: true,
        ..arrived(8000)
    };
    assert_eq!(
        answer_trimmed(&receiver(2, &[3]), packet, true),
        TrimmedAnswer::Nack(RoceSelectiveNackHeader {
            ce_echo: true,
            reason: RoceNackReason::TrimmedLastHop,
            retransmission: true,
            ..nack(8000)
        })
    );
    assert_eq!(RoceNackReason::TrimmedLastHop as u8, 2);
}

#[test]
fn case_15_a_copy_of_a_received_packet_gets_a_nack() {
    for psn in [12_000, 0] {
        assert_eq!(
            answer_trimmed(&receiver(2, &[3]), arrived(psn), false),
            TrimmedAnswer::Nack(nack(psn))
        );
    }
}

#[test]
fn case_16_no_nack_outside_the_window() {
    let answer = |expected, psn| answer_trimmed(&receiver(expected, &[]), arrived(psn), false);
    assert_eq!(answer(2, 20_000), TrimmedAnswer::Nack(nack(20_000)));
    assert_eq!(answer(2, 24_000), TrimmedAnswer::Silent);
    assert_eq!(answer(6, 8000), TrimmedAnswer::Nack(nack(8000)));
    assert_eq!(answer(6, 4000), TrimmedAnswer::Silent);
}

#[test]
fn a_nack_names_a_packet_of_the_flow() {
    let mut short = receiver(2, &[]);
    short.total_bytes = 10_001;
    assert_eq!(
        answer_trimmed(&short, arrived(8000), false),
        TrimmedAnswer::Nack(RoceSelectiveNackHeader {
            acknowledged_bytes: 2001,
            ..nack(8000)
        })
    );
    for psn in [10_001, 12_000, 8001] {
        assert_eq!(
            answer_trimmed(&short, arrived(psn), false),
            TrimmedAnswer::Invalid
        );
    }
}

/* The sender: the same transfer, a timeout of 50,000 ns and `retry_limit = 2` */

fn sender() -> (RoceGenerator, RoceSelectiveSenderState) {
    let pair = RoceGenerator {
        pacer: RocePacer {
            first_pacing_time_ns: 9000,
            pacing_interval_ns: 320,
            mtu_bytes: 4000,
            total_bytes: 40_000,
        },
        controller: DcqcnController::fixed_rate(100_000_000_000),
        pacing_timer_payload: PayloadId(0),
        next_psn: 24_000,
        snd_una: 8000,
        rto_deadline_ns: 60_000,
        rto_ns: 50_000,
        window_bytes: 0,
        pacer_armed: false,
        variable_window: false,
        congestion_control: RoceCongestionControl::None,
    };
    let mut selective = RoceSelectiveSenderState::new(FlowId(0), 4, 2);
    selective.una_ord = 2;
    selective.high_ord = 6;
    ring_set(&mut selective.acked, 3);
    selective.repair_cursor = 2;
    selective.timer_generation = 4;
    selective.active_timer_generation = 4;
    selective.first_send_time_ns = Some(0);
    (pair, selective)
}

/// Without the last part of the case, that the pair waits for the card: `scalar::selective` does it.
#[test]
fn case_17_a_nack_queues_a_repair_and_starts_the_timer_again() {
    let (mut pair, mut selective) = sender();
    let update = apply_selective_nack(
        &mut pair,
        &mut selective,
        nack(16_000).acknowledgment,
        20_000,
    )
    .unwrap()
    .unwrap();
    assert!(update.scheduled_repair && !update.exhausted_now);
    assert_eq!(update.superseded_deadline_ns, Some(60_000));
    assert_eq!(update.armed_deadline_ns, Some(70_000));
    assert!(ring_test(&selective.pending_repairs, 4));
    assert_eq!(selective.pending_repair_count, 1);
    assert_eq!(selective.active_timer_generation, 5);
    assert_eq!(selective.retry_count, 0);
    assert_eq!(pair.rto_deadline_ns, 70_000);
}

#[test]
fn case_18_the_repair_is_the_same_packet() {
    let (mut pair, mut selective) = sender();
    apply_selective_nack(&mut pair, &mut selective, 16_000, 20_000)
        .unwrap()
        .unwrap();
    assert_eq!(next_ordinal(&pair, &selective), Some(4));
}

#[test]
fn case_19_a_nack_for_an_acknowledged_packet_changes_nothing() {
    for psn in [12_000, 4000] {
        let (mut pair, mut selective) = sender();
        assert!(!blames_path(4000, &selective, &nack(psn)));
        let update = apply_selective_nack(&mut pair, &mut selective, psn, 20_000)
            .unwrap()
            .unwrap();
        assert!(!update.scheduled_repair);
        assert_eq!(update.armed_deadline_ns, None);
        assert_eq!((pair, selective), sender());
    }
}

#[test]
fn case_20_an_acknowledgment_takes_the_repair_back() {
    let (mut pair, mut selective) = sender();
    ring_set(&mut selective.pending_repairs, 4);
    selective.pending_repair_count = 1;
    selective.repair_cursor = 4;
    let header = RoceSelectiveAckHeader {
        acknowledgment: 8000,
        sack_bitmap: 6,
        trigger_offset: 2,
        sack_offset: 0,
        ce_echo: false,
    };
    apply_selective_ack(&mut pair, &mut selective, header, 21_000)
        .unwrap()
        .unwrap();
    assert!(ring_test(&selective.acked, 3) && ring_test(&selective.acked, 4));
    assert_eq!(selective.pending_repair_count, 0);
    assert!(!ring_test(&selective.pending_repairs, 4));
}

#[test]
fn case_21_nacks_do_not_spend_retries() {
    for (before, now, deadline) in [(0, 20_000, 70_000), (2, 40_000, 240_000)] {
        let (mut pair, mut selective) = sender();
        selective.retry_count = before;
        apply_selective_nack(&mut pair, &mut selective, 8000, now)
            .unwrap()
            .unwrap();
        assert!(ring_test(&selective.pending_repairs, 2));
        assert_eq!(selective.retry_count, before);
        assert!(!selective.exhausted);
        assert_eq!(pair.rto_deadline_ns, deadline);
    }
}

/* The choice of paths */

fn nack4(reason: RoceNackReason, ce_echo: bool) -> RoceSelectiveNackHeader {
    RoceSelectiveNackHeader {
        reason,
        ce_echo,
        ..nack(16_000)
    }
}

/// The last part, a NACK without a path choice, is the caller's: it has no value to report.
#[test]
fn case_22_which_nacks_report_their_path() {
    let (_, selective) = sender();
    let blames = |reason, ce| blames_path(4000, &selective, &nack4(reason, ce));
    assert!(blames(RoceNackReason::Trimmed, false));
    assert!(blames(RoceNackReason::Trimmed, true));
    assert!(blames(RoceNackReason::TrimmedLastHop, true));
    assert!(!blames(RoceNackReason::TrimmedLastHop, false));
}

#[test]
fn case_23_a_reported_path_is_blocked() {
    let (_, selective) = sender();
    let after = |reason| {
        let mut feedback = SprayFeedbackState::new(8);
        if blames_path(4000, &selective, &nack4(reason, false)) {
            assert!(feedback_penalize(&mut feedback, 1000, 20_000, 5));
        }
        (feedback.blocked_until[5], feedback.blocked_until[4])
    };
    assert_eq!(after(RoceNackReason::Trimmed), (21_000, 0));
    assert_eq!(after(RoceNackReason::TrimmedLastHop), (0, 0));
}

/* The checks of a scenario */

const SCENARIO: TrimScenario = TrimScenario {
    lossless: false,
    weighted_fair: false,
    dcqcn: false,
    unlimited_data: false,
    ramp_capacity_bytes: None,
    smallest_trimmable_bytes: Some(4096),
    largest_data_bytes: 4096,
    largest_control_bytes: 64,
};

/// A limit of `2^64` is not a word: the parser refuses it (`src/scenario/compile/trim.rs`).
#[test]
fn case_24_each_refusal_has_its_cause() {
    let with = |change: &dyn Fn(&mut TrimScenario, &mut TrimConfig)| {
        let (mut scenario, mut config) = (SCENARIO, CONFIG);
        change(&mut scenario, &mut config);
        refusal(&scenario, &config)
    };
    use TrimRefusal::*;
    assert_eq!(with(&|_, _| ()), None);
    assert_eq!(with(&|s, _| s.lossless = true), Some(LosslessLinks));
    assert_eq!(
        with(&|s, _| s.weighted_fair = true),
        Some(WeightedFairQueue)
    );
    assert_eq!(
        with(&|s, _| s.smallest_trimmable_bytes = None),
        Some(NoSelectivePair)
    );
    assert_eq!(with(&|s, _| s.dcqcn = true), Some(DcqcnPair));
    assert_eq!(with(&|_, c| c.size_bytes = 63), Some(SizeTooSmall));
    assert_eq!(
        with(&|s, _| s.smallest_trimmable_bytes = Some(64)),
        Some(SizeNotSmaller)
    );
    assert_eq!(with(&|s, _| s.smallest_trimmable_bytes = Some(65)), None);
    assert_eq!(with(&|s, _| s.unlimited_data = true), Some(UnlimitedData));
    assert_eq!(
        with(&|s, _| {
            s.ramp_capacity_bytes = Some(8192);
            s.largest_data_bytes = 8193;
        }),
        Some(DataNeverFits)
    );
    assert_eq!(
        with(&|_, c| c.trimmed_capacity_bytes = 63),
        Some(TrimmedNeverFits)
    );
    assert_eq!(
        with(&|_, c| c.control_capacity_bytes = 199),
        Some(ControlTooSmall)
    );
    assert_eq!(
        with(&|s, _| s.largest_control_bytes = 265),
        Some(ControlTooSmall)
    );
    // The order: the first refusal that holds is named.
    assert_eq!(
        with(&|s, c| {
            s.dcqcn = true;
            s.smallest_trimmable_bytes = None;
            c.size_bytes = 0;
        }),
        Some(NoSelectivePair)
    );
}

/* With the mark at departure */

#[test]
fn case_25_the_mark_at_departure_counts_data_only() {
    let mark = |low: &[Packet], high: &[Packet]| {
        let (_, sent) = service(RAMP, low, high, MarkPoint::Departure);
        (sent.payload, sent.ce)
    };
    let two = [data(1, 4096), data(2, 4096)];
    let three = [data(1, 4096), data(2, 4096), data(3, 904)];
    assert_eq!(mark(&two, &[]), (1, false));
    assert_eq!(mark(&three, &[]), (1, true));
    assert_eq!(mark(&three, &[header(5)]), (5, false));
    // 192 bytes come into `high` while packet 1 leaves 4,900 bytes of data behind.
    let Policy::Ramp(ramp) = RAMP else {
        unreachable!()
    };
    let behind = port(&[data(2, 4900)], &[header(5), header(6), header(7)]);
    assert_eq!(
        mark_point::leaving(&ramp, bytes_of(&behind.data), true, || 0),
        EcnRampAction::Enqueue
    );
}

#[test]
fn case_26_from_the_arrival_to_the_wire() {
    // The thresholds of p. 514 for a bandwidth-delay product of 100,000 bytes.
    let ramp = Policy::Ramp(EcnRampPolicy {
        capacity_bytes: 110_000,
        kmin_bytes: 20_000,
        kmax_bytes: 80_000,
        pmax_numerator: 1,
        pmax_denominator: 1,
    });
    let mut low = vec![data(1, 4000)];
    low.extend([data(2, 4000); 19]);
    let run = |point| {
        let (after, outcome) =
            arrival_with(ramp, true, &port(&low, &[]), data(3, 4096), point, u64::MAX);
        let mut days = DaysPort::new(CONFIG, &after);
        let wire: Vec<_> = (0..21)
            .map(|_| {
                days.busy = None;
                let sent = days.serve(ramp, u64::MAX, point).unwrap();
                (sent.payload, sent.ce)
            })
            .collect();
        (outcome, wire)
    };
    let expected = |first, last| {
        let mut wire = vec![(1, first)];
        wire.extend([(2, false); 19]);
        wire.push((3, last));
        wire
    };
    assert_eq!(
        run(MarkPoint::Arrival),
        (Outcome::Marked, expected(false, true))
    );
    assert_eq!(
        run(MarkPoint::Departure),
        (Outcome::Queued, expected(true, false))
    );
}

/* Random events */

struct Draws(u64);

impl Draws {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    fn below(&mut self, limit: u64) -> u64 {
        self.next() % limit
    }

    fn of<T: Copy>(&mut self, choices: &[T]) -> T {
        choices[self.below(choices.len() as u64) as usize]
    }
}

#[test]
fn random_arrivals_and_services_equal_the_reference() {
    let mut draws = Draws(1);
    let mut seen = BTreeMap::new();
    for _ in 0..400 {
        let trimmed_capacity_bytes = 64 + draws.below(300);
        let config = TrimConfig {
            size_bytes: 64 + draws.below(2) * 20,
            trimmed_capacity_bytes,
            control_capacity_bytes: trimmed_capacity_bytes + draws.below(100),
        };
        let kmin_bytes = 1 + draws.below(6000);
        let policy = if draws.below(2) == 0 {
            Policy::TailDrop(draws.below(5))
        } else {
            Policy::Ramp(EcnRampPolicy {
                capacity_bytes: 12_000,
                kmin_bytes,
                kmax_bytes: kmin_bytes + 1 + draws.below(6000),
                pmax_numerator: 1,
                pmax_denominator: draws.of(&[1, 2, 5]),
            })
        };
        let point = draws.of(&[MarkPoint::Arrival, MarkPoint::Departure]);
        let last_hop = draws.below(2) == 0;
        let mut reference = Port::default();
        let mut days = DaysPort::new(config, &reference);
        for payload in 0..300 {
            if draws.below(3) != 0 {
                let kind = match draws.below(8) {
                    0 => Kind::Trimmed {
                        last_hop: draws.below(2) == 0,
                    },
                    1 => Kind::Control,
                    2 => Kind::Data { trimmable: false },
                    _ => Kind::Data { trimmable: true },
                };
                let packet = Packet {
                    payload,
                    bytes: match kind {
                        Kind::Trimmed { .. } => 1 + draws.below(config.size_bytes),
                        Kind::Control => 40 + draws.below(60),
                        Kind::Data { .. } => draws.of(&[1, 40, 64, 84, 1500, 4096]),
                    },
                    kind,
                    ce: draws.below(4) == 0,
                };
                let u = draws.next();
                let outcome = days.arrive(policy, last_hop, u, packet, point);
                assert_eq!(
                    outcome,
                    reference.arrive(&config, policy, last_hop, u, packet, point)
                );
                *seen.entry(format!("{kind:?} {outcome:?}")).or_insert(0) += 1;
            } else {
                let u = draws.next();
                assert_eq!(
                    days.serve(policy, u, point),
                    reference.serve(policy, u, point)
                );
                if days.busy.take().is_some() {
                    days.departed += 1;
                    reference.complete();
                }
            }
            assert_eq!(days.view(), reference);
        }
        // Nothing is lost without a count.
        let kept = (reference.data.len() + reference.high.len()) as u64;
        assert!(kept + reference.dropped + reference.departed <= 300);
    }
    for case in [
        "Data { trimmable: true } Queued",
        "Data { trimmable: true } Marked",
        "Data { trimmable: true } Trimmed",
        "Data { trimmable: true } Dropped",
        "Data { trimmable: false } Dropped",
        "Trimmed { last_hop: true } Queued",
        "Trimmed { last_hop: true } Dropped",
        "Control Queued",
        "Control Dropped",
    ] {
        assert!(seen.get(case).is_some_and(|&count| count > 50), "{case}");
    }
}

/// Limits at the end of the word do not wrap.
#[test]
fn large_sizes_are_dropped() {
    let mut port = TrimQueueState::new(TrimConfig {
        size_bytes: 64,
        trimmed_capacity_bytes: 200,
        control_capacity_bytes: u64::MAX,
    });
    let mut join = |payload, bytes, arrival| arrive(&mut port, PayloadId(payload), bytes, arrival);
    assert_eq!(
        join(0, u64::MAX, TrimArrival::Trimmed),
        TrimOutcome::Dropped
    );
    assert_eq!(join(1, u64::MAX, TrimArrival::Control), TrimOutcome::High);
    assert_eq!(join(2, 1, TrimArrival::Control), TrimOutcome::Dropped);
    assert_eq!(join(3, 1, TrimArrival::Trimmed), TrimOutcome::Dropped);
    assert_eq!(port.high_bytes, u64::MAX);
    // Fewer bytes than the packet has: no run reaches this, and nothing changes.
    port.high_bytes = 3;
    let before = port.clone();
    assert_eq!(take_high(&mut port, 4), None);
    assert_eq!(port, before);
}

#[test]
fn random_trimmed_packets_equal_the_reference() {
    let mut draws = Draws(2);
    let (mut silent, mut answered) = (0, 0);
    for _ in 0..100_000 {
        let mtu = draws.of(&[1, 65, 4096, u64::from(u32::MAX)]);
        let packets = 1 + draws.below(40);
        let total = (packets - 1) * mtu + 1 + draws.below(mtu);
        let window = 1 + draws.below(12) as u32;
        let mut state = RoceSelectiveReceiverState::new(FlowId(0), total, mtu, window, 64);
        state.expected_ord = draws.below(packets + 1);
        let ord = draws.below(packets + 2);
        let shift = if mtu > 1 && draws.below(8) == 0 { 1 } else { 0 };
        let packet = RoceTrimmedHeader {
            psn: ord * mtu + shift,
            sent_time_ns: draws.next(),
            retransmission: draws.below(2) == 0,
            last_hop: draws.below(2) == 0,
        };
        let ce = draws.below(2) == 0;
        let (expected, window) = (state.expected_ord, u64::from(window));
        let answer = if packet.psn >= total || !packet.psn.is_multiple_of(mtu) {
            TrimmedAnswer::Invalid
        } else if expected + window <= ord || ord + window < expected {
            silent += 1;
            TrimmedAnswer::Silent
        } else {
            answered += 1;
            TrimmedAnswer::Nack(RoceSelectiveNackHeader {
                acknowledgment: ord * mtu,
                echoed_sent_time_ns: packet.sent_time_ns,
                acknowledged_bytes: u32::try_from(mtu.min(total - ord * mtu)).unwrap(),
                ce_echo: ce,
                reason: if packet.last_hop {
                    RoceNackReason::TrimmedLastHop
                } else {
                    RoceNackReason::Trimmed
                },
                retransmission: packet.retransmission,
            })
        };
        assert_eq!(answer_trimmed(&state, packet, ce), answer);
    }
    assert!(silent > 1000 && answered > 1000);
}

#[test]
fn random_nacks_blame_the_path_of_an_outstanding_packet() {
    let mut draws = Draws(3);
    let mut blamed = 0;
    for _ in 0..20_000 {
        let window = 1 + draws.below(200) as u32;
        let mut state = RoceSelectiveSenderState::new(FlowId(0), window, 1);
        state.una_ord = draws.below(1000);
        state.high_ord = state.una_ord + draws.below(u64::from(window) + 1);
        let mut acked = BTreeSet::new();
        for ord in state.una_ord + 1..state.high_ord {
            if draws.below(2) == 0 {
                ring_set(&mut state.acked, ord);
                acked.insert(ord);
            }
        }
        let ord = (state.una_ord + draws.below(u64::from(window) + 4)).saturating_sub(2);
        let header = RoceSelectiveNackHeader {
            acknowledgment: ord * 4096,
            ..nack4(
                draws.of(&[
                    RoceNackReason::Missing,
                    RoceNackReason::Trimmed,
                    RoceNackReason::TrimmedLastHop,
                ]),
                draws.below(2) == 0,
            )
        };
        let outstanding = state.una_ord <= ord && ord < state.high_ord && !acked.contains(&ord);
        let expected = outstanding && (header.reason == RoceNackReason::Trimmed || header.ce_echo);
        assert_eq!(blames_path(4096, &state, &header), expected);
        blamed += u32::from(expected);
    }
    assert!(blamed > 1000);
}

#[test]
fn the_header_of_a_trimmed_packet_keeps_the_fields_of_its_data() {
    let packet = RoceDataHeader {
        psn: 8000,
        sent_time_ns: 5,
        retransmission: true,
    };
    for last_hop in [false, true] {
        assert_eq!(
            trimmed_header(packet, last_hop),
            RoceTrimmedHeader {
                psn: 8000,
                sent_time_ns: 5,
                retransmission: true,
                last_hop,
            }
        );
    }
}

#[test]
fn the_state_of_a_port_is_checked() {
    let look = |id: PayloadId| match id.0 {
        1 => Some(HighPacket {
            trimmed: true,
            size_bytes: 64,
        }),
        2 => Some(HighPacket {
            trimmed: false,
            size_bytes: 100,
        }),
        3 => Some(HighPacket {
            trimmed: true,
            size_bytes: 65,
        }),
        4 => Some(HighPacket {
            trimmed: false,
            size_bytes: u64::MAX,
        }),
        _ => None,
    };
    let check = |ids: &[u64], bytes| {
        let mut port = TrimQueueState::new(CONFIG);
        port.high.extend(ids.iter().map(|&id| PayloadId(id)));
        port.high_bytes = bytes;
        high(&port, &look)
    };
    let mut wrapped = TrimQueueState::new(CONFIG);
    wrapped.high = std::collections::VecDeque::with_capacity(2);
    wrapped.high.extend([PayloadId(9), PayloadId(1)]);
    wrapped.high.pop_front();
    wrapped.high.push_back(PayloadId(2));
    assert!(!wrapped.high.as_slices().1.is_empty());
    wrapped.high_bytes = 164;
    assert_eq!(high(&wrapped, &look), Ok(()));
    assert_eq!(check(&[], 0), Ok(()));
    assert_eq!(check(&[1, 2, 2], 264), Ok(()));
    for (ids, bytes, reason) in [
        (&[1, 2][..], 163, "disagrees"),
        (&[1, 2, 2, 1], 328, "control_capacity_bytes"),
        (&[3], 65, "size_bytes"),
        (&[9], 0, "neither"),
        (&[4, 1], 63, "2^64"),
    ] {
        assert!(check(ids, bytes).unwrap_err().contains(reason), "{ids:?}");
    }
}

#[cfg(target_pointer_width = "64")]
#[test]
fn sizes() {
    assert_eq!(size_of::<TrimConfig>(), 24);
    assert_eq!(size_of::<TrimQueueState>(), 72);
    assert_eq!(size_of::<RoceTrimmedHeader>(), 24);
    assert_eq!(size_of::<RoceSelectiveNackHeader>(), 24);
    assert_eq!(size_of::<TrimOutcome>(), 16);
}

/* The text of the kernels */

/// Compiles `kernels/trim.inc` as C++ and compares each answer with that of the Rust.
#[test]
fn the_text_of_the_kernels_agrees() {
    let program = format!(
        r#"#include <cstdint>
#include <cstdio>
using uint = uint32_t;
using ulong = uint64_t;
#define DAYS_TRIM 1
{}
int main() {{
    unsigned long long v[9];
    char what;
    while (std::scanf(" %c", &what) == 1) {{
        for (auto &x : v)
            if (std::scanf("%llu", &x) != 1) return 1;
        if (what == 's') {{
            TrimArrival n = trim_arrive(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]);
            std::printf("%u %llu %llu %llu\n", n.outcome, (unsigned long long)n.size_bytes,
                (unsigned long long)n.high_bytes, (unsigned long long)n.trimmed_packets);
        }} else if (what == 'r') {{
            std::printf("%u %u\n", trim_answer(v[0], v[1], v[2], v[3], v[4]), trim_reason(v[5]));
        }} else {{
            std::printf("%d\n", trim_blames_path(v[0], v[1], v[2], v[3], v[4], v[5]));
        }}
    }}
}}
"#,
        include_str!("../src/kernels/trim.inc")
    );
    let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("trim_{}", process::id()));
    let source = base.with_extension("cpp");
    fs::write(&source, program).unwrap();
    let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_owned());
    let built = Command::new(&compiler)
        .args(["-std=c++17", "-O1", "-Wall", "-Werror", "-o"])
        .args([&base, &source])
        .status()
        .unwrap_or_else(|error| panic!("{compiler}: {error}"));
    assert!(built.success(), "{}", source.display());

    let (input, expected) = kernel_cases();
    let given = base.with_extension("in");
    fs::write(&given, input).unwrap();
    let output = Command::new(&base)
        .stdin(fs::File::open(&given).unwrap())
        .output()
        .unwrap();
    assert!(output.status.success());
    let output = String::from_utf8(output.stdout).unwrap();
    assert_eq!(output.lines().count(), expected.len());
    for (index, (line, expected)) in output.lines().zip(&expected).enumerate() {
        assert_eq!(line, expected, "case {index}");
    }
    for file in [&base, &source, &given] {
        fs::remove_file(file).unwrap();
    }
}

/// Lines for the program, and what the Rust answers.
fn kernel_cases() -> (String, Vec<String>) {
    let mut draws = Draws(4);
    let (mut input, mut expected) = (String::new(), Vec::new());
    for _ in 0..50_000 {
        let config = TrimConfig {
            size_bytes: draws.of(&[64, 100]),
            trimmed_capacity_bytes: draws.of(&[100, 264, 1000]),
            control_capacity_bytes: draws.of(&[1000, 2000, u64::MAX]),
        };
        let mut port = TrimQueueState::new(config);
        port.high_bytes = draws.of(&[0, 36, 164, 200, 900, 1936, u64::MAX - 64]);
        port.trimmed_packets = draws.of(&[0, 1, 9, u64::MAX]);
        let size = draws.of(&[40, 64, 65, 100, 4096]);
        let decision = draws.of(&[
            EcnRampAction::Enqueue,
            EcnRampAction::Mark,
            EcnRampAction::Drop,
            EcnRampAction::Drop,
        ]);
        let trimmable = draws.below(4) != 0;
        let (arrives, arrival) = draws.of(&[
            (
                0,
                TrimArrival::Data {
                    decision,
                    trimmable,
                },
            ),
            (1, TrimArrival::Trimmed),
            (2, TrimArrival::Control),
        ]);
        input += &format!(
            "s {} {} {} {} {} {arrives} {} {} {size}\n",
            config.size_bytes,
            config.trimmed_capacity_bytes,
            config.control_capacity_bytes,
            port.high_bytes,
            port.trimmed_packets,
            decision as u8,
            u8::from(trimmable),
        );
        let (outcome, size) = match arrive(&mut port, PayloadId(0), size, arrival) {
            TrimOutcome::Queued => (0, size),
            TrimOutcome::Marked => (1, size),
            TrimOutcome::Dropped => (2, size),
            TrimOutcome::High => (3, size),
            TrimOutcome::Trimmed { size_bytes } => (4, size_bytes),
        };
        expected.push(format!(
            "{outcome} {size} {} {}",
            port.high_bytes, port.trimmed_packets
        ));
    }
    for _ in 0..50_000 {
        let mtu = draws.of(&[0, 1, 1000]);
        let edge = mtu == 1 && draws.below(2) == 0;
        let total = if edge { u64::MAX } else { draws.below(30_000) };
        let window = 1 + draws.below(10) as u32;
        let mut state = RoceSelectiveReceiverState::new(FlowId(0), total, mtu, window, 64);
        state.expected_ord = if edge { u64::MAX - 3 } else { draws.below(31) };
        let packet = RoceTrimmedHeader {
            last_hop: draws.below(2) == 0,
            ..arrived(if edge {
                u64::MAX - draws.below(6)
            } else {
                draws.below(32) * 1000 + draws.below(8) / 7
            })
        };
        input += &format!(
            "r {mtu} {total} {window} {} {} {} 0 0 0\n",
            state.expected_ord,
            packet.psn,
            u8::from(packet.last_hop)
        );
        let reason = if packet.last_hop { 2 } else { 1 };
        expected.push(match answer_trimmed(&state, packet, false) {
            TrimmedAnswer::Invalid => format!("0 {reason}"),
            TrimmedAnswer::Silent => format!("1 {reason}"),
            TrimmedAnswer::Nack(header) => format!("2 {}", header.reason as u8),
        });
    }
    for _ in 0..50_000 {
        let mut state = RoceSelectiveSenderState::new(FlowId(0), 8, 1);
        state.una_ord = draws.below(10);
        state.high_ord = state.una_ord + draws.below(9);
        let ord = draws.below(20);
        let acked = state.una_ord < ord && ord < state.high_ord && draws.below(2) == 0;
        if acked {
            ring_set(&mut state.acked, ord);
        }
        let header = RoceSelectiveNackHeader {
            acknowledgment: ord,
            ..nack4(
                draws.of(&[
                    RoceNackReason::Missing,
                    RoceNackReason::Trimmed,
                    RoceNackReason::TrimmedLastHop,
                ]),
                draws.below(2) == 0,
            )
        };
        input += &format!(
            "b {} {} {ord} {} {} {} 0 0 0\n",
            state.una_ord,
            state.high_ord,
            u8::from(acked),
            header.reason as u8,
            u8::from(header.ce_echo)
        );
        expected.push(u8::from(blames_path(1, &state, &header)).to_string());
    }
    (input, expected)
}
