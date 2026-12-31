//! The shipped functions and the plain reference on the same random paths, state by state.

use std::collections::BTreeMap;

use super::super::{INFINITE, Phase};
use super::reference::{INF, Reference};
use super::sender::Sender;
use super::tcp::{N, Range, Receiver, Segment};

/// A path: one queue with a finite buffer, a fixed RTT, random losses and delays.
#[derive(Clone, Copy, Debug)]
pub struct Path {
    pub seed: u64,
    pub smss: u64,
    pub total: u64,
    pub initial_rtt: Option<u64>,
    /// Bytes per second.
    pub rate: u64,
    pub rtt: u64,
    pub buffer: u64,
    /// Lost packets and lost ACKs in 10000.
    pub loss: u64,
    pub ack_loss: u64,
    /// Up to this much more delay for each packet.
    pub jitter: u64,
    /// The rate changes to a random part of `rate` every so often.
    pub change: Option<u64>,
}

#[derive(Clone, Debug)]
pub enum Arrival {
    Data(N, N, u64),
    Ack(N, Vec<Range>, u64),
}

pub struct Random(u64);

impl Random {
    pub fn below(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_add(1);
        crate::splitmix::mix(self.0) % bound
    }
}

pub struct Network {
    path: Path,
    random: Random,
    free: u64,
    queue: BTreeMap<(u64, u64), Arrival>,
    count: u64,
    receiver: Receiver,
}

impl Network {
    pub fn new(path: Path) -> Self {
        Self {
            path,
            random: Random(crate::splitmix::mix(path.seed)),
            free: 0,
            queue: BTreeMap::new(),
            count: 0,
            receiver: Receiver::default(),
        }
    }

    fn put(&mut self, time: u64, arrival: Arrival) {
        self.count += 1;
        self.queue.insert((time, self.count), arrival);
    }

    pub fn send(&mut self, now: u64, segments: &[Segment]) {
        for g in segments {
            let rate = match self.path.change {
                Some(period) => {
                    let part = crate::splitmix::mix(self.path.seed ^ (now / period)) % 4 + 1;
                    self.path.rate * part / 4
                }
                None => self.path.rate,
            };
            let wait = self.free.max(now) - now;
            let queued = u128::from(wait) * u128::from(rate) / 1_000_000_000;
            let full = queued + g.size > self.path.buffer.into();
            if full || self.random.below(10_000) < self.path.loss {
                continue;
            }
            self.free = self.free.max(now) + (g.size * 1_000_000_000).div_ceil(rate.into()) as u64;
            let more = self.random.below(self.path.jitter + 1);
            let time = self.free + self.path.rtt / 2 + more;
            self.put(time, Arrival::Data(g.start, g.start + g.size, now));
        }
    }

    pub fn next_time(&self) -> Option<u64> {
        self.queue.keys().next().map(|key| key.0)
    }

    /// The next arrival. Data is answered here, and an ACK is returned.
    pub fn arrive(&mut self) -> Option<(N, Vec<Range>, u64)> {
        let ((now, _), arrival) = self.queue.pop_first()?;
        match arrival {
            Arrival::Data(start, stop, sent) => {
                self.receiver.receive(start, stop);
                if self.random.below(10_000) >= self.path.ack_loss {
                    let ack = Arrival::Ack(self.receiver.frontier, self.receiver.blocks(), sent);
                    self.put(now + self.path.rtt - self.path.rtt / 2, ack);
                }
                None
            }
            Arrival::Ack(edge, blocks, sent) => Some((edge, blocks, sent)),
        }
    }
}

/// The state of the shipped sender must be that of the reference.
fn compare(fast: &Sender, plain: &Reference) {
    let b = &fast.bbr;
    let (c, m) = (&plain.conn, &plain.model);
    assert_eq!(N::from(fast.flow.cwnd), plain.cwnd, "cwnd");
    macro_rules! same {
        ($side:ident: $($field:ident)*) => {
            $(assert_eq!(N::from(b.$field), $side.$field, stringify!($field));)*
        };
    }
    same!(c: delivered delivered_time first_send_time lost inflight app_limited cwnd_limited);
    same!(c: next_send pacing_rate send_quantum);
    assert_eq!(N::from(b.lifetime_min_rtt), c.min_rtt);
    same!(m: round_count next_round_delivered drain_start_round max_bw bw_previous bw_current);
    same!(m: bw_shortterm bw min_rtt min_rtt_stamp inflight_longterm inflight_shortterm);
    same!(m: bw_latest inflight_latest loss_round_delivered loss_events_in_round);
    same!(m: extra_acked_start extra_acked_delivered extra_acked full_bw full_bw_count);
    same!(m: bw_probe_up_acked probe_up_acked_per_inc bw_probe_up_rounds rounds_since_probe_up);
    same!(m: bw_probe_wait cycle_stamp picks prior_cwnd probe_rtt_cwnd);
    let flags = |values: [bool; 13]| values;
    assert_eq!(b.phase, m.phase);
    assert_eq!(
        flags([
            b.round_start,
            b.idle_restart,
            b.loss_round_start,
            b.is_loss_in_round,
            b.full_bw_reached,
            b.full_bw_now,
            b.is_bw_probe_stopping,
            b.check_probe_loss,
            b.prev_probe_too_high,
            b.prev_probe_precautionary,
            b.min_rtt_expired,
            b.probe_rtt_timed,
            b.probe_rtt_round_done,
        ]),
        flags([
            m.round_start,
            m.idle_restart,
            m.loss_round_start,
            m.is_loss_in_round,
            m.full_bw_reached,
            m.full_bw_now,
            m.is_bw_probe_stopping,
            m.check_probe_loss,
            m.prev_probe_too_high,
            m.prev_probe_precautionary,
            m.min_rtt_expired,
            m.probe_rtt_done_stamp.is_some(),
            m.probe_rtt_round_done,
        ])
    );
    if let Some(stamp) = m.probe_rtt_done_stamp {
        assert_eq!(N::from(b.probe_rtt_done_stamp), stamp);
    }
    // The ring of ten rounds.
    let mut ring = [0; 10];
    for &(round, value) in &m.extra_acked_filter {
        ring[(round % 10) as usize] = value;
    }
    assert_eq!(b.extra_acked_filter.map(N::from), ring);
    // The packets.
    let waiting = plain
        .packets
        .iter()
        .filter(|p| p.is_lost && !p.is_delivered);
    assert_eq!(b.waiting, waiting.count() as u64);
    for p in &plain.packets {
        let packet = fast.packets.get(p.start as u64 / fast.flow.smss);
        let times = [
            packet.send_time,
            packet.first_send_time,
            packet.delivered_time,
        ];
        assert_eq!(
            times.map(N::from),
            [p.send_time, p.first_send_time, p.delivered_time]
        );
        let volumes = [packet.delivered, packet.lost, packet.tx_in_flight()];
        assert_eq!(volumes.map(N::from), [p.delivered, p.lost, p.tx_in_flight]);
        assert_eq!(
            [
                packet.app_limited(),
                packet.is_delivered(),
                packet.is_lost(),
                packet.again()
            ],
            [p.app_limited, p.is_delivered, p.is_lost, p.again]
        );
    }
    let in_flight = plain
        .packets
        .iter()
        .filter(|p| !p.is_delivered && !p.is_lost);
    assert_eq!(c.inflight, in_flight.map(|p| p.stop - p.start).sum::<N>());
    assert_eq!(fast.tcp, plain.tcp);
    assert_eq!(fast.departure().map(N::from), plain.departure());
}

/// Run both senders over the path until the flow has ended. What was seen of the states, and the
/// number of events.
pub fn run(path: Path, limit: u64) -> ([u64; 7], u64, Sender) {
    let known = path.initial_rtt.map(N::from);
    let (seed, key) = (path.seed, path.seed ^ 0x55);
    let (mut fast, out) = Sender::begin(seed, key, path.smss, path.total, path.initial_rtt, 0);
    let (mut plain, same) =
        Reference::begin(seed, key, path.smss.into(), path.total.into(), known, 0);
    assert_eq!(out, same);
    let mut network = Network::new(path);
    network.send(0, &out);
    let mut seen = [0; 7];
    let mut events = 0;
    while fast.tcp.una < fast.tcp.total && events < limit {
        let timer = fast.tcp.timer.map(|t| t as u64);
        let own = [timer, fast.departure()].into_iter().flatten().min();
        let next = network.next_time();
        let arrival = next.is_some_and(|t| own.is_none_or(|own| t <= own));
        let now = if arrival { next } else { own }.expect("the flow stands still");
        let (out, same) = if arrival {
            let Some((edge, blocks, echo)) = network.arrive() else {
                continue;
            };
            let echo = N::from(echo);
            (
                fast.on_ack(edge, &blocks, echo, now),
                plain.on_ack(edge, &blocks, echo, now.into()),
            )
        } else if timer == Some(now) {
            (fast.on_timeout(now), plain.on_timeout(now.into()))
        } else {
            (fast.on_tick(now), plain.on_tick(now.into()))
        };
        assert_eq!(out, same, "{path:?} at {now}");
        compare(&fast, &plain);
        network.send(now, &out);
        seen[fast.bbr.phase as usize] += 1;
        events += 1;
    }
    assert!(fast.joined.is_some());
    (seen, events, fast)
}

pub fn random_path(seed: u64) -> Path {
    let mut random = Random(seed.wrapping_mul(0x9e37_79b9));
    let mut pick = |values: &[u64]| values[random.below(values.len() as u64) as usize];
    let smss = pick(&[1000, 1460, 4096, 9000]);
    let rate = pick(&[
        1_000_000,
        12_500_000,
        1_250_000_000,
        5_000_000_000,
        50_000_000_000,
    ]);
    let rtt = pick(&[10_000, 100_000, 1_000_000, 10_000_000, 40_000_000]);
    let bdp = (u128::from(rate) * u128::from(rtt) / 1_000_000_000) as u64;
    Path {
        seed,
        smss,
        total: smss * pick(&[1, 5, 60, 600, 1500]) + pick(&[0, 1, 300]),
        initial_rtt: [None, Some(rtt)][pick(&[0, 1]) as usize],
        rate,
        rtt,
        buffer: (bdp * pick(&[1, 5, 20, 100]) / 10).max(20 * smss),
        loss: pick(&[0, 0, 10, 100, 500]),
        ack_loss: pick(&[0, 0, 100, 2000]),
        jitter: pick(&[0, 0, 1, 20]) * (smss * 1_000_000_000 / rate),
        change: [None, Some(20 * rtt)][pick(&[0, 1]) as usize],
    }
}

#[test]
fn random_paths_agree_with_the_reference() {
    let mut events = 0;
    for seed in 0..80 {
        events += run(random_path(seed), 20_000).1;
    }
    assert!(events > 20_000, "{events}");
}

/// Long flows on slow paths, so that each state of ProbeBW and ProbeRTT comes.
#[test]
fn long_flows_reach_every_state() {
    let mut seen = [0; 7];
    for seed in 0..12 {
        let path = Path {
            seed,
            smss: 1000,
            total: 5_000_000,
            initial_rtt: None,
            rate: 250_000,
            rtt: [20_000_000, 40_000_000, 100_000_000][seed as usize % 3],
            buffer: [15_000, 40_000][seed as usize % 2],
            loss: [0, 0, 10, 30][seed as usize % 4],
            ack_loss: 0,
            jitter: 0,
            change: [None, Some(3_000_000_000)][(seed / 6) as usize],
        };
        let (states, _, sender) = run(path, 40_000);
        let bbr = sender.bbr;
        for (sum, count) in seen.iter_mut().zip(states) {
            *sum += count;
        }
        assert!(bbr.min_rtt < INFINITE && N::from(bbr.min_rtt) < INF);
    }
    for phase in [
        Phase::Startup,
        Phase::Drain,
        Phase::Down,
        Phase::Cruise,
        Phase::Refill,
        Phase::Up,
        Phase::ProbeRtt,
    ] {
        assert!(seen[phase as usize] > 0, "{phase:?}: {seen:?}");
    }
}
