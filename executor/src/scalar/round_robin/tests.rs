//! The one-port examples from Proof/RoundRobin/Examples.lean. One byte takes one ns.
#![allow(non_snake_case)] // Keep the names used in the specification.

use super::*;
use std::collections::VecDeque;

fn packet(id: u64, class: u64, size_bytes: u64) -> PacketDescriptor {
    PacketDescriptor {
        id: PayloadId(id),
        flow: FlowId(class),
        size_bytes,
        kind: PacketKind::Data,
        ecn_marked: false,
    }
}

fn serve(
    state: &mut DrrSchedulerState,
    waiting: &[PacketDescriptor],
    eligible: &[PacketDescriptor],
) -> (PacketDescriptor, u128) {
    let (rank, steps) = drr(state, eligible, NodeId(0)).unwrap().unwrap();
    let winner = eligible[rank];
    let remaining: VecDeque<_> = waiting
        .iter()
        .map(|p| p.id)
        .filter(|&id| id != winner.id)
        .collect();
    let mut scheduler: SchedulerKind = SchedulerKind::DeficitRoundRobin(state.clone());
    drain(&mut scheduler, &remaining, |id| {
        waiting.iter().find(|p| p.id == id).map(|p| p.flow)
    });
    let SchedulerKind::DeficitRoundRobin(after) = scheduler else {
        unreachable!()
    };
    *state = after;
    (winner, steps)
}

#[derive(Default)]
struct Sent {
    order: Vec<u64>,
    visits: Vec<u64>,
    starts: Vec<u64>,
}

fn run(
    limit: usize,
    weights: &[u64],
    bursts: &[(u64, u64, usize, u64)],
    window: Option<u64>,
) -> Sent {
    let mut state = DrrSchedulerState::from_weights(weights.to_vec()).unwrap();
    let mut future = VecDeque::new();
    for &(time, class, count, size) in bursts {
        for _ in 0..count {
            future.push_back((time, packet(future.len() as u64, class, size)));
        }
    }
    let mut next = future.len() as u64;
    let mut waiting = Vec::new();
    let mut time = 0;
    let mut sent = Sent::default();
    while sent.order.len() < limit {
        if waiting.is_empty() {
            let Some(&(arrival, _)) = future.front() else {
                break;
            };
            time = time.max(arrival);
        }
        while future.front().is_some_and(|&(t, _)| t <= time) {
            waiting.push(future.pop_front().unwrap().1);
        }
        let (p, steps) = serve(&mut state, &waiting, &waiting);
        waiting.retain(|q| q.id != p.id);
        sent.order.push(p.flow.0);
        sent.starts.push(time);
        if steps != 0 {
            sent.visits.push(p.flow.0);
        }
        time += p.size_bytes;
        if window == Some(p.flow.0) {
            future.push_back((time + 200, packet(next, p.flow.0, p.size_bytes)));
            next += 1;
        }
    }
    sent
}

#[test]
fn eightToOne() {
    let sent = run(30, &[8, 1], &[(0, 0, 20, 1500), (100, 1, 1, 1500)], None);
    assert_eq!(
        sent.order,
        [
            0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
        ]
    );
    assert_eq!(sent.starts[8], 12000);
}

#[test]
fn twoToOne() {
    let sent = run(30, &[2, 1], &[(0, 0, 8, 1500), (100, 1, 3, 1500)], None);
    assert_eq!(sent.order, [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]);
}

#[test]
fn threeEach() {
    let sent = run(30, &[1, 1], &[(0, 0, 12, 500), (100, 1, 6, 500)], None);
    assert_eq!(
        sent.order,
        [0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]
    );
}

#[test]
fn thirdJoins() {
    let sent = run(
        30,
        &[1; 3],
        &[(0, 0, 4, 750), (0, 1, 4, 750), (100, 2, 4, 750)],
        None,
    );
    assert_eq!(sent.order, [0, 0, 1, 1, 2, 2, 0, 0, 1, 1, 2, 2]);
}

#[test]
fn backlogged() {
    let sent = run(
        30,
        &[1; 3],
        &[(0, 0, 9, 500), (100, 1, 9, 500), (200, 2, 9, 500)],
        None,
    );
    assert_eq!(sent.visits, [0, 1, 2, 0, 1, 2, 0, 1, 2]);
}

#[test]
fn jumbo() {
    let sent = run(30, &[1, 1], &[(0, 0, 10, 1500), (100, 1, 1, 9000)], None);
    assert_eq!(sent.order, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]);
    assert_eq!(sent.starts[6], 6 * 1500);
}

#[test]
fn small() {
    for class in [0, 1] {
        let sent = run(
            40,
            &[1, 1],
            &[(0, 1 - class, 40, 500), (100, class, 1, 500)],
            Some(class),
        );
        assert_eq!(sent.order.len(), 40);
        assert_eq!(sent.order.iter().filter(|&&c| c == class).count(), 10);
    }
}

#[test]
fn drained() {
    let sent = run(
        30,
        &[1, 1],
        &[
            (0, 0, 1, 500),
            (0, 1, 3, 1500),
            (600, 0, 1, 1500),
            (600, 0, 1, 1000),
        ],
        None,
    );
    assert_eq!(sent.order, [0, 1, 0, 1, 0, 1]);
}

#[test]
fn empty() {
    let sent = run(30, &[1, 1], &[(0, 0, 6, 1500), (4600, 1, 2, 1000)], None);
    assert_eq!(sent.order, [0, 0, 0, 0, 1, 0, 1, 0]);
}

#[test]
fn paused() {
    let mut state = DrrSchedulerState {
        quanta_bytes: vec![1500; 2],
        current_class: 0,
        deficits_bytes: vec![0, 200],
    };
    let ps = [packet(0, 0, 1500), packet(1, 0, 1500), packet(2, 1, 1500)];
    let before = state.clone();
    assert_eq!(serve(&mut state, &ps, &ps[..2]), (ps[0], 2));
    assert_eq!(state, before);
}

#[test]
fn resumed() {
    let mut state = DrrSchedulerState {
        quanta_bytes: vec![1500; 2],
        current_class: 0,
        deficits_bytes: vec![0, 1000],
    };
    let ps = [packet(0, 0, 1500), packet(1, 1, 500), packet(2, 1, 1500)];
    assert_eq!(serve(&mut state, &ps, &ps), (ps[1], 1));
    assert_eq!(state.current_class, 1);
    assert_eq!(state.deficits_bytes, [0, 500]);
}

// Independent closed form from Drr.schedule, including the winning arrival.
fn reference(
    state: &mut DrrSchedulerState,
    waiting: &[PacketDescriptor],
    eligible: &[PacketDescriptor],
) -> (PacketDescriptor, u128) {
    let n = state.quanta_bytes.len() as u64;
    let cursor = state.current_class;
    let mut heads = vec![None; n as usize];
    for p in eligible {
        heads[(p.flow.0 % n) as usize].get_or_insert(*p);
    }
    let arrival = |i: usize| (i as u64 + n - cursor - 1) % n + 1;
    let (steps, winner) = heads
        .iter()
        .enumerate()
        .filter_map(|(i, head)| {
            let p = (*head)?;
            let missing = p.size_bytes.saturating_sub(state.deficits_bytes[i]);
            let grants = missing.div_ceil(state.quanta_bytes[i]);
            let moves = if i as u64 == cursor && grants == 0 {
                0
            } else {
                arrival(i) + grants.saturating_sub(1) * n
            };
            Some((moves, p))
        })
        .min_by_key(|&(moves, _)| moves)
        .unwrap();
    for (i, head) in heads.iter().enumerate() {
        if head.is_some_and(|p| p.size_bytes > state.deficits_bytes[i]) {
            state.deficits_bytes[i] += ((steps + n - arrival(i)) / n) * state.quanta_bytes[i];
        }
    }
    let selected = (cursor + steps) % n;
    state.current_class = selected;
    let credit = &mut state.deficits_bytes[selected as usize];
    *credit -= winner.size_bytes;
    if !waiting
        .iter()
        .any(|p| p.id != winner.id && p.flow.0 % n == selected)
    {
        *credit = 0;
    }
    (winner, steps.into())
}

#[test]
fn random_arrivals_and_pauses_match_the_closed_form() {
    let mut seed = 51_u64;
    let mut draw = |n| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };
    for n in 1..=8 {
        let mut state = DrrSchedulerState::new((0..n).map(|_| 1 + draw(3500)).collect());
        let mut expected = state.clone();
        let mut waiting: Vec<_> = (0..2 * n)
            .map(|id| packet(id, draw(2 * n), 1 + draw(9000)))
            .collect();
        for id in 2 * n..2 * n + 2048 {
            waiting.push(packet(id, draw(2 * n), 1 + draw(9000)));
            let paused = draw(1 << (2 * n)) & draw(1 << (2 * n));
            let eligible: Vec<_> = waiting
                .iter()
                .copied()
                .filter(|p| paused >> p.flow.0 & 1 == 0)
                .collect();
            if eligible.is_empty() {
                continue;
            }
            let choice = serve(&mut state, &waiting, &eligible);
            assert_eq!(choice, reference(&mut expected, &waiting, &eligible));
            assert_eq!(state, expected);
            waiting.retain(|p| p.id != choice.0.id);
        }
    }
}

#[test]
fn idle_preserves_the_last_sender() {
    let sent = run(
        30,
        &[1, 1],
        &[(0, 0, 1, 500), (600, 0, 1, 500), (600, 1, 1, 500)],
        None,
    );
    assert_eq!(sent.order, [0, 1, 0]);
}
