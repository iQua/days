//! The ECN mark at departure: the worked cases of `proofs/Proof/Queue/MarkAtDeparture.lean` with
//! their numbers, then random queues against a plain reference.

use std::fs;
use std::path::Path;
use std::process::{self, Command};

use days_executor::EcnRampPolicy;
use days_executor::ecn_ramp::{EcnRampAction, ecn_ramp_decision};
use days_executor::mark_point::{MarkPoint, MarkRefusal, arriving, leaving, refusal};

/// Room for 10,000 bytes. The probability starts at 2,000 and is certain from 6,000 on, and below
/// that it goes up to 1/2.
const RAMP: EcnRampPolicy = EcnRampPolicy {
    capacity_bytes: 10_000,
    kmin_bytes: 2000,
    kmax_bytes: 6000,
    pmax_numerator: 1,
    pmax_denominator: 2,
};

/// The largest variate: it marks only where the mark is certain.
const TOP: u64 = u64::MAX;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Packet {
    payload: u64,
    bytes: u64,
    capable: bool,
    ce: bool,
}

fn data(payload: u64, bytes: u64) -> Packet {
    Packet {
        payload,
        bytes,
        capable: true,
        ce: false,
    }
}

fn ack(payload: u64, bytes: u64) -> Packet {
    Packet {
        capable: false,
        ..data(payload, bytes)
    }
}

fn depth(waiting: &[Packet]) -> u64 {
    waiting.iter().map(|packet| packet.bytes).sum()
}

/// The row of `aqm.csv` that a decision writes: depth, size, mark before and after, action.
type Row = (u64, u64, bool, bool, EcnRampAction);

fn at_arrival(waiting: &[Packet], packet: Packet, u: u64) -> EcnRampAction {
    ecn_ramp_decision(&RAMP, depth(waiting), packet.bytes, packet.capable, || u)
}

/// An arrival with the option: the decision, and the row if there is one now.
fn arrival(waiting: &mut Vec<Packet>, packet: Packet) -> (EcnRampAction, Option<Row>) {
    let queued = depth(waiting);
    let action = arriving(&RAMP, queued, packet.bytes);
    if action == EcnRampAction::Drop {
        let row = (queued, packet.bytes, packet.ce, packet.ce, action);
        return (action, Some(row));
    }
    waiting.push(packet);
    (action, None)
}

/// The packet that leaves, the first one that `open` allows, with its row.
fn serve(waiting: &mut Vec<Packet>, u: u64, open: impl Fn(&Packet) -> bool) -> (Packet, Row) {
    let position = waiting.iter().position(open).unwrap();
    let mut packet = waiting.remove(position);
    let before = packet.ce;
    let behind = depth(waiting);
    let action = leaving(&RAMP, behind, packet.capable, || u);
    packet.ce |= action == EcnRampAction::Mark;
    (packet, (behind, packet.bytes, before, packet.ce, action))
}

/// Number and mark of the packet that leaves.
fn mark(waiting: &[Packet], u: u64) -> (u64, bool) {
    let (packet, _) = serve(&mut waiting.to_vec(), u, |_| true);
    (packet.payload, packet.ce)
}

#[test]
fn case_01_a_packet_joins_unmarked() {
    let mut waiting = vec![data(1, 6000)];
    assert_eq!(
        at_arrival(&waiting, data(2, 1000), TOP),
        EcnRampAction::Mark
    );
    assert_eq!(
        arrival(&mut waiting, data(2, 1000)),
        (EcnRampAction::Enqueue, None)
    );
    assert_eq!(waiting, [data(1, 6000), data(2, 1000)]);
}

/// Without the veto of PFC, which comes before both functions and writes no row.
#[test]
fn case_02_the_capacity_holds_at_arrival() {
    let mut waiting = vec![data(1, 9000)];
    assert_eq!(
        arrival(&mut waiting.clone(), data(2, 1000)),
        (EcnRampAction::Enqueue, None)
    );
    assert_eq!(
        arrival(&mut waiting, data(2, 1001)),
        (
            EcnRampAction::Drop,
            Some((9000, 1001, false, false, EcnRampAction::Drop))
        )
    );
    assert_eq!(waiting, [data(1, 9000)]);
}

#[test]
fn case_03_a_packet_that_leaves_nothing_behind_is_not_marked() {
    assert_eq!(at_arrival(&[], data(1, 6000), TOP), EcnRampAction::Mark);
    assert_eq!(mark(&[data(1, 6000)], 0), (1, false));
}

#[test]
fn case_04_the_leaving_packet_does_not_count() {
    let waiting = [data(1, 1000), data(2, 4000)];
    assert_eq!(mark(&waiting, 1 << 62), (1, false));
    assert_eq!(mark(&waiting, (1 << 62) - 1), (1, true));
    let mut left = waiting.to_vec();
    let (packet, row) = serve(&mut left, (1 << 62) - 1, |_| true);
    assert_eq!(left, [data(2, 4000)]);
    assert_eq!(
        packet,
        Packet {
            ce: true,
            ..data(1, 1000)
        }
    );
    assert_eq!(row, (4000, 1000, false, true, EcnRampAction::Mark));
}

#[test]
fn case_05_the_two_ends_of_the_ramp() {
    assert_eq!(mark(&[data(1, 1000), data(2, 2000)], 0), (1, false));
    assert_eq!(mark(&[data(1, 1000), data(2, 6000)], TOP), (1, true));
    assert_eq!(mark(&[data(1, 1000), data(2, 5999)], TOP), (1, false));
}

#[test]
fn case_06_an_arrival_of_the_same_nanosecond_counts() {
    let mut waiting = vec![data(1, 1000), data(2, 5000)];
    assert_eq!(mark(&waiting, TOP), (1, false));
    arrival(&mut waiting, data(3, 1000));
    assert_eq!(mark(&waiting, TOP), (1, true));
}

#[test]
fn case_07_the_first_packet_of_a_burst_carries_the_mark() {
    let burst = [data(1, 3000), data(2, 3000), data(3, 3000)];
    let at_arrivals: Vec<_> = (0..3)
        .map(|first| at_arrival(&burst[..first], burst[first], TOP))
        .collect();
    assert_eq!(
        at_arrivals,
        [
            EcnRampAction::Enqueue,
            EcnRampAction::Mark,
            EcnRampAction::Mark
        ]
    );
    assert_eq!(mark(&burst, TOP), (1, true));
    assert_eq!(mark(&burst[1..], TOP), (2, false));
    assert_eq!(mark(&burst[2..], TOP), (3, false));
}

#[test]
fn case_08_an_ack_is_not_marked_but_counts() {
    assert_eq!(mark(&[ack(1, 64), data(2, 6000)], 0), (1, false));
    let waiting = [data(1, 1000), data(2, 5936), ack(3, 64)];
    assert_eq!(mark(&waiting, TOP), (1, true));
}

#[test]
fn case_09_a_paused_class_counts() {
    let mut waiting = vec![data(1, 6000), data(2, 1000)];
    let (packet, _) = serve(&mut waiting, TOP, |packet| packet.payload != 1);
    assert_eq!((packet.payload, packet.ce), (2, true));
}

#[test]
fn case_10_an_earlier_mark_stays() {
    let packet = Packet {
        ce: true,
        ..data(1, 1000)
    };
    assert_eq!(mark(&[packet], TOP), (1, true));
}

/// Without the option nothing calls `leaving`. That the default is the mark at arrival is all that
/// this file can say about case 11.
#[test]
fn case_11_the_default_is_the_mark_at_arrival() {
    assert_eq!(MarkPoint::default(), MarkPoint::Arrival);
}

#[test]
fn case_12_the_checks() {
    use MarkPoint::{Arrival, Departure};
    assert_eq!(refusal(Departure, false, false), Some(MarkRefusal::NoRamp));
    assert_eq!(
        refusal(Departure, true, true),
        Some(MarkRefusal::LinkCredits)
    );
    assert_eq!(refusal(Departure, true, false), None);
    assert_eq!(refusal(Arrival, false, true), None);
    assert_eq!(refusal(Departure, false, true), Some(MarkRefusal::NoRamp));
}

fn draw(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut value = *state;
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

#[test]
fn random_queues_equal_the_reference() {
    let mut state = 1;
    let (mut marks, mut drops) = (0, 0);
    for _ in 0..200_000 {
        let kmin_bytes = 1 + draw(&mut state) % 5000;
        let kmax_bytes = kmin_bytes + 1 + draw(&mut state) % 5000;
        let policy = EcnRampPolicy {
            capacity_bytes: kmax_bytes + draw(&mut state) % 5000,
            kmin_bytes,
            kmax_bytes,
            pmax_numerator: 1,
            pmax_denominator: 1 + draw(&mut state) % 10,
        };
        let (queued, size) = (draw(&mut state) % 15_000, draw(&mut state) % 5000);
        // The same packets are dropped with and without the option, and none is marked.
        let dropped = queued + size > policy.capacity_bytes;
        drops += u32::from(dropped);
        let expected = if dropped {
            EcnRampAction::Drop
        } else {
            EcnRampAction::Enqueue
        };
        assert_eq!(arriving(&policy, queued, size), expected);
        assert_eq!(
            ecn_ramp_decision(&policy, queued, size, true, || state) == EcnRampAction::Drop,
            dropped
        );

        let behind = queued % (policy.capacity_bytes + 1);
        let (capable, u) = (!draw(&mut state).is_multiple_of(4), draw(&mut state));
        // u / 2^64 < Pmax (behind - kmin) / (kmax - kmin)
        let below = u128::from(u)
            * u128::from(policy.pmax_denominator)
            * u128::from(kmax_bytes - kmin_bytes)
            < u128::from(behind.saturating_sub(kmin_bytes)) << 64;
        let marked = capable && (behind >= kmax_bytes || below);
        marks += u32::from(marked);
        let mut calls = 0;
        let action = leaving(&policy, behind, capable, || {
            calls += 1;
            u
        });
        assert_eq!(action == EcnRampAction::Mark, marked);
        assert_ne!(action, EcnRampAction::Drop);
        assert!(calls <= 1);
    }
    assert!(marks > 1000 && drops > 1000);
}

/// The largest numbers a queue can hold.
#[test]
fn large_queues_do_not_wrap() {
    let policy = EcnRampPolicy {
        capacity_bytes: u64::MAX,
        kmin_bytes: 1,
        kmax_bytes: u64::MAX,
        pmax_numerator: 1,
        pmax_denominator: 1,
    };
    assert_eq!(arriving(&policy, u64::MAX, 1), EcnRampAction::Drop);
    assert_eq!(arriving(&policy, u64::MAX - 1, 1), EcnRampAction::Enqueue);
    assert_eq!(
        leaving(&policy, u64::MAX, true, || u64::MAX),
        EcnRampAction::Mark
    );
    assert_eq!(
        leaving(&policy, u64::MAX - 1, true, || u64::MAX),
        EcnRampAction::Enqueue
    );
}

/// Compiles the text of the kernels as C++ and compares each answer with that of the Rust.
#[test]
fn the_text_of_the_kernels_agrees() {
    let program = format!(
        r#"#include <cstdint>
#include <cstdio>
using uint = uint32_t;
using ulong = uint64_t;
#define DAYS_MARK_AT_DEPARTURE 1
{}
int main() {{
    unsigned long long v[6];
    while (std::scanf("%llu %llu %llu %llu %llu %llu", v, v + 1, v + 2, v + 3, v + 4, v + 5) == 6)
        std::printf("%d\n", mark_leaving(v[0], v[1], v[2], v[3], v[4], v[5]));
}}
"#,
        include_str!("../src/kernels/trim.inc")
    );
    let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("mark_{}", process::id()));
    let source = base.with_extension("cpp");
    fs::write(&source, program).unwrap();
    let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_owned());
    let built = Command::new(&compiler)
        .args(["-std=c++17", "-O1", "-Wall", "-Werror", "-o"])
        .args([&base, &source])
        .status()
        .unwrap_or_else(|error| panic!("{compiler}: {error}"));
    assert!(built.success(), "{}", source.display());

    let mut state = 3;
    let (mut input, mut expected) = (String::new(), String::new());
    for _ in 0..50_000 {
        let kmin_bytes = 1 + draw(&mut state) % 5000;
        let kmax_bytes = kmin_bytes + draw(&mut state) % 3 * 2000;
        let policy = EcnRampPolicy {
            capacity_bytes: kmax_bytes + 5000,
            kmin_bytes,
            kmax_bytes,
            pmax_numerator: 1 + draw(&mut state) % 3,
            pmax_denominator: 4,
        };
        let behind = draw(&mut state) % policy.capacity_bytes;
        let (capable, u) = (!draw(&mut state).is_multiple_of(4), draw(&mut state));
        let span = policy.pmax_denominator * (kmax_bytes - kmin_bytes);
        let scaled = (u128::from(u) * u128::from(span)) >> 64;
        input += &format!(
            "{} {behind} {kmin_bytes} {kmax_bytes} {} {scaled}\n",
            u8::from(capable),
            policy.pmax_numerator
        );
        let marked = leaving(&policy, behind, capable, || u) == EcnRampAction::Mark;
        expected += &format!("{}\n", u8::from(marked));
    }
    let given = base.with_extension("in");
    fs::write(&given, input).unwrap();
    let output = Command::new(&base)
        .stdin(fs::File::open(&given).unwrap())
        .output()
        .unwrap();
    assert!(output.status.success());
    assert!(String::from_utf8(output.stdout).unwrap() == expected);
    for file in [&base, &source, &given] {
        fs::remove_file(file).unwrap();
    }
}
