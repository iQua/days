//! Random flows over a network that loses, delays, reorders and repeats packets.

use std::collections::BTreeMap;

use days_executor::falcon::{FalconReply, check_config};
use days_executor::validate::swift::validate_sender_config;

use crate::both::{Rx, Tx, config_of, control_of};
use crate::kernel::{self, compare_kernels};
use crate::reference::{Config, Data, Need, Recovery};

/// SplitMix64.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// From `low` to `high`, both included.
    fn range(&mut self, low: u64, high: u64) -> u64 {
        low + self.next() % (high - low + 1)
    }

    fn pick(&mut self, from: &[u64]) -> u128 {
        from[self.range(0, from.len() as u64 - 1) as usize].into()
    }

    fn percent(&mut self, chance: u64) -> bool {
        self.range(0, 99) < chance
    }
}

fn config(r: &mut Random) -> Config {
    let mtu = r.pick(&[1000, 1500, 4096]);
    let packets = r.pick(&[1, 2, 5, 40, 150, 700, 1500]);
    let max_cwnd_packets = r.pick(&[1, 3, 8, 64, 200, 1000]);
    let most = max_cwnd_packets * 65_536;
    let min_cwnd = r.pick(&[655, 6554, 65_536]);
    let flow_scale = r.pick(&[0, 5000]);
    Config {
        mtu,
        total: packets * mtu - r.pick(&[0, 1, 999]),
        min_rto: r.pick(&[20_000, 60_000, 200_000]),
        base_target: r.pick(&[3000, 12_000, 40_000]),
        hop: r.pick(&[0, 500]),
        hops: r.pick(&[1, 4]),
        // Swift scales nothing if there is only one window.
        flow_scale: if min_cwnd < most { flow_scale } else { 0 },
        min_cwnd,
        max_cwnd_packets,
        ai: r.pick(&[6554, 65_536]),
        beta: r.pick(&[26_214, 52_429]),
        max_cut: r.pick(&[16_384, 32_768]),
        ema: r.pick(&[8192, 65_536]),
        rx_target: r.pick(&[1, 16, 31]),
        first_fcwnd: (r.pick(&[1, 8, 32, 600]) * 65_536).min(most),
        first_ncwnd: (r.pick(&[1, 8, 64, 900]) * 65_536).min(most),
        recovery: if r.percent(60) {
            Recovery::RackTlp
        } else {
            Recovery::Distance
        },
        ooo_threshold: r.pick(&[0, 2, 60, 127]),
        rack_factor: r.pick(&[1, 16_384, 100_000]),
        tlp_factor: r.pick(&[1, 131_072]),
        min_tlp: r.pick(&[1, 5000, 50_000]),
        tx_window: r.pick(&[1, 5, 64, 100, 512, 1024]),
        rx_window: r.pick(&[1, 7, 64, 130, 512]),
        ar_threshold: r.pick(&[0, 65_536]),
        ar_rate: r.pick(&[0, 2, 4, 15]) as u32,
        ack_timeout: r.pick(&[1, 1000, 8000]),
        max_timeouts: r.pick(&[1, 3, 4_294_967_295]),
        max_early: r.pick(&[2, 6, 4_294_967_295]),
        rx_packets: r.pick(&[1, 4, 64, 200]),
        rx_bytes: mtu * r.pick(&[1, 3, 64, 200]),
        rx_service: r.pick(&[1_000_000_000, 40_000_000_000, 400_000_000_000]),
    }
}

#[derive(Clone, Copy)]
enum Arrival {
    Data(Data),
    Reply(u64, FalconReply),
}

/// What the flows have met, so that no rule stays without a case.
#[derive(Debug, Default)]
struct Seen {
    finished: u32,
    failed: u32,
    acks: u32,
    eacks: u32,
    nacks: u32,
    owns: u32,
    timeouts: u32,
    probes: u32,
    repeats: u32,
    wide: u32,
}

/// The largest windows on both sides.
fn wide(c: Config) -> Config {
    Config {
        total: 1500 * c.mtu,
        max_cwnd_packets: 1000,
        first_fcwnd: 900 * 65_536,
        first_ncwnd: 950 * 65_536,
        tx_window: 1024,
        rx_window: 512,
        ..c
    }
}

/// The two ends at the end of a flow. They keep their steps if `record` is set.
fn run(seed: u64, make: fn(Config) -> Config, record: bool, seen: &mut Seen) -> (Tx, Rx) {
    let mut r = Random(seed);
    let c = make(config(&mut r));
    assert_eq!(check_config(&control_of(&c), &config_of(&c)), Ok(()));
    let swift = validate_sender_config(&control_of(&c), c.hops as u32, 1 << 40);
    assert!(swift.is_ok(), "{swift:?}");
    let (mut tx, mut rx) = (Tx::new(c), Rx::new(c));
    if record {
        tx.steps = Some(kernel::start_sender(&tx.code, &tx.table));
        rx.steps = Some(kernel::start_receiver(&rx.code));
    }
    let loss = r.pick(&[0, 1, 5, 30]) as u64;
    let jitter = r.pick(&[0, 300, 20_000]) as u64;
    let frame_ns = r.pick(&[1, 80, 1000]) as u64;
    let mut network: BTreeMap<(u64, u64), Arrival> = BTreeMap::new();
    let mut order = 0;
    let mut card = 0;
    let mut now = 0;
    let mut label = 0;
    let mut ack = None;
    for _ in 0..6000 {
        let need = tx.plain.need(&c);
        if need == Need::Finished || need == Need::Exhausted {
            seen.finished += u32::from(need == Need::Finished);
            seen.failed += u32::from(need == Need::Exhausted);
            // A late reply changes nothing.
            if let Some(Arrival::Reply(t3, reply)) = network.values().last().copied() {
                tx.reply(t3, now + 1_000_000, reply);
            }
            break;
        }
        let turn = (need == Need::Send).then(|| card.max(tx.plain.turn_ns() as u64));
        let packet = network.first_key_value().map(|(at, _)| at.0);
        assert_eq!(rx.code.ack_timer_armed, ack.is_some());
        if !rx.code.ack_timer_armed {
            ack = rx.plain.ack_due.map(|t| t as u64);
            rx.code.ack_timer_armed = ack.is_some();
        }
        let timer = tx.plain.due_ns(&c).map(|t| t as u64);
        let next = [turn, packet, ack, timer].into_iter().flatten().min();
        now = now.max(next.expect("the flow has stopped"));
        let mut sent = Vec::new();
        let mut send = |r: &mut Random, what: Arrival| {
            let copies = if r.percent(loss) {
                0
            } else {
                1 + u64::from(r.percent(2))
            };
            for _ in 0..copies {
                order += 1;
                let at = now + 2000 + r.range(0, jitter);
                sent.push(((at, order), what));
            }
        };
        if packet.is_some_and(|at| at <= now) {
            match network.pop_first().unwrap().1 {
                Arrival::Data(p) => {
                    label += 1;
                    let (_, reply) = rx.data(now, p, label).unwrap();
                    if let Some(reply) = reply {
                        // The reply waits for its card.
                        let t3 = now + r.range(0, 500);
                        send(&mut r, Arrival::Reply(t3, reply));
                        count_reply(seen, reply);
                    }
                }
                Arrival::Reply(t3, reply) => {
                    tx.reply(t3, now, reply).unwrap();
                }
            }
        } else if ack.is_some_and(|at| at <= now) {
            ack = None;
            if let Some(reply) = rx.ack_timer(now) {
                count_reply(seen, reply);
                send(&mut r, Arrival::Reply(now, reply));
            }
        } else if timer.is_some_and(|at| at <= now) {
            let before: u128 = tx.plain.packets.iter().map(|p| p.timeouts).sum();
            tx.timer(now);
            let after: u128 = tx.plain.packets.iter().map(|p| p.timeouts).sum();
            seen.timeouts += (after - before) as u32;
        } else {
            let first = tx.plain.next();
            let p = tx.frame(now).unwrap();
            seen.probes += u32::from(p.er);
            seen.repeats += u32::from(p.psn < first);
            seen.wide += u32::from(tx.plain.packets.len() > 512);
            card = now + frame_ns;
            send(&mut r, Arrival::Data(p));
        }
        network.extend(sent);
    }
    (tx, rx)
}

fn count_reply(seen: &mut Seen, reply: FalconReply) {
    use days_executor::falcon::FalconReplyKind::{Ack, ExtendedAck, Nack};
    match reply.kind {
        Ack => seen.acks += 1,
        ExtendedAck => seen.eacks += 1,
        Nack => seen.nacks += 1,
    }
    seen.owns += u32::from(
        reply.kind == ExtendedAck
            && days_executor::falcon::reply_detail(reply.header.acknowledgment) == 1,
    );
}

#[test]
fn random_flows_agree_with_the_model() {
    let mut seen = Seen::default();
    for seed in 0..300 {
        run(seed, |c| c, false, &mut seen);
    }
    for seed in 300..330 {
        run(seed, wide, false, &mut seen);
    }
    println!("{seen:?}");
    for (what, times) in [
        ("finished", seen.finished),
        ("failed", seen.failed),
        ("ACK", seen.acks),
        ("EACK", seen.eacks),
        ("NACK", seen.nacks),
        ("OWN", seen.owns),
        ("timeout", seen.timeouts),
        ("probe", seen.probes),
        ("repeat", seen.repeats),
        ("more than 512 packets", seen.wide),
    ] {
        assert!(times > 10, "{what}: {times}");
    }
}

/// Replies that no receiver sent, from any state of a flow: the code refuses the same ones.
#[test]
fn random_replies_are_refused_alike() {
    use days_executor::SwiftAckHeader;
    use days_executor::falcon::{FalconReplyKind, reply_word};
    use days_executor::swift::pack_ack_meta;
    let (mut taken, mut refused) = (0, 0);
    for seed in 0..200 {
        let mut r = Random(1000 + seed);
        let c = config(&mut r);
        let mut tx = Tx::new(c);
        let mut now = 100;
        for _ in 0..200 {
            if tx.plain.need(&c) == Need::Send {
                tx.frame(now);
            }
            now += r.range(1, 400);
            if r.percent(40) {
                let next = tx.plain.next() as u64;
                let base = r.range(tx.code.window.base.saturating_sub(1), next + 1);
                let left = next.saturating_sub(base).min(63) + 1;
                let bits = r.next() & ((1 << left) - 1) >> 1;
                let kind = [
                    FalconReplyKind::Ack,
                    FalconReplyKind::ExtendedAck,
                    FalconReplyKind::Nack,
                ][r.range(0, 2) as usize];
                let extended = kind == FalconReplyKind::ExtendedAck;
                let t2 = r.range(now / 2, now - 1);
                let reply = FalconReply {
                    kind,
                    header: SwiftAckHeader {
                        acknowledgment: reply_word(base, u64::from(extended && r.percent(20))),
                        t1_ns: r.range(0, t2),
                        meta: pack_ack_meta(t2, r.range(0, 31) as u8, false),
                    },
                    bitmap: [if extended { bits } else { 0 }, 0],
                };
                let t3 = r.range(t2, now);
                match tx.reply(t3, now, reply) {
                    Some(_) => taken += 1,
                    None => refused += 1,
                }
            }
            if tx.plain.due_ns(&c).is_some_and(|due| due <= now.into()) {
                tx.timer(now);
            }
        }
    }
    assert!(taken > 1000 && refused > 100, "{taken} {refused}");
}

/// `kernels/falcon.inc`, compiled as C++, does the same steps with the same words.
#[test]
fn the_text_of_the_kernels_agrees() {
    let mut seen = Seen::default();
    let mut steps = Vec::new();
    for seed in 500..620 {
        let make: fn(Config) -> Config = if seed < 610 { |c| c } else { wide };
        let (tx, rx) = run(seed, make, true, &mut seen);
        steps.extend(tx.steps.unwrap());
        steps.extend(rx.steps.unwrap());
    }
    for times in [
        seen.eacks,
        seen.nacks,
        seen.owns,
        seen.timeouts,
        seen.probes,
        seen.failed,
    ] {
        assert!(times > 10, "{seen:?}");
    }
    compare_kernels(&steps);
}

/// The limit of RACK can lie beyond the last packet, and its place in the table before that of the
/// base. All packets in flight are below it then, also those at the start of the table.
#[test]
fn the_earliest_departure_below_a_limit_beyond_the_window() {
    use days_executor::falcon_window::{
        acknowledge_below, earliest_departure_below, new_window, send_first,
    };
    let mut window = new_window(64);
    for _ in 0..36 {
        send_first(&mut window, 1);
    }
    acknowledge_below(&mut window, 36);
    // Packet 64 has place 0. It has the earliest time, and packet 40 the next one.
    for psn in 36..100 {
        let time_ns = match psn {
            64 => 10,
            40 => 20,
            _ => 30,
        };
        send_first(&mut window, time_ns);
    }
    assert_eq!(earliest_departure_below(&window, 128), 10);
    assert_eq!(earliest_departure_below(&window, 100), 10);
    assert_eq!(earliest_departure_below(&window, 64), 20);
    assert_eq!(earliest_departure_below(&window, 40), 30);
}
