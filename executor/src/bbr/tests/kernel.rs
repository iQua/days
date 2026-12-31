//! The text of the kernels, compiled as C++, and the shipped functions on the same calls. After
//! each call, the whole state of the flow must be the same.

use std::fmt::Write;
use std::fs;
use std::process::{self, Command};

use super::super::{Bbr, Flow, Packets, Sample, initial_cwnd};
use super::random::{Path, random_path, run};
use super::sender::Call;

const FIELDS: [&str; 41] = [
    "delivered",
    "delivered_time",
    "first_send_time",
    "lost",
    "inflight",
    "app_limited",
    "cwnd_limited",
    "lifetime_min_rtt",
    "next_send",
    "pacing_rate",
    "send_quantum",
    "waiting",
    "round_count",
    "next_round_delivered",
    "drain_start_round",
    "max_bw",
    "bw_previous",
    "bw_current",
    "bw_shortterm",
    "bw",
    "min_rtt",
    "min_rtt_stamp",
    "inflight_longterm",
    "inflight_shortterm",
    "bw_latest",
    "inflight_latest",
    "loss_round_delivered",
    "loss_events_in_round",
    "extra_acked_start",
    "extra_acked_delivered",
    "extra_acked",
    "full_bw",
    "bw_probe_up_acked",
    "probe_up_acked_per_inc",
    "rounds_since_probe_up",
    "bw_probe_wait",
    "cycle_stamp",
    "picks",
    "prior_cwnd",
    "probe_rtt_done_stamp",
    "probe_rtt_cwnd",
];

const FLAGS: [&str; 13] = [
    "round_start",
    "idle_restart",
    "loss_round_start",
    "is_loss_in_round",
    "full_bw_reached",
    "full_bw_now",
    "is_bw_probe_stopping",
    "check_probe_loss",
    "prev_probe_too_high",
    "prev_probe_precautionary",
    "min_rtt_expired",
    "probe_rtt_timed",
    "probe_rtt_round_done",
];

const HEAD: &str = r"
#include <cstdio>
#include <vector>
typedef unsigned int uint;
typedef unsigned long ulong;
#define DAYS_BBR 1
#define BBR_FN static inline __attribute__((unused))
#define BBR_REF(type) type &
static ulong mulhi(ulong a, ulong b) { return (ulong)(((unsigned __int128)a * b) >> 64); }
static void u128_div_u64(ulong low, ulong high, ulong d, ulong &quotient, ulong &above) {
    unsigned __int128 q = (((unsigned __int128)high << 64) | low) / d;
    quotient = (ulong)q;
    above = (ulong)(q >> 64);
}
static ulong mix(ulong x) {
    x += 0x9e3779b97f4a7c15ul;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ul;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebul;
    return x ^ (x >> 31);
}
static ulong spray_hash2(ulong seed, ulong tag, ulong a, ulong b) {
    return mix(mix(mix(seed ^ tag) ^ a) ^ b);
}
";

const MAIN: &str = r#"
int main(int, char **args) {
    FILE *in = fopen(args[1], "r");
    BbrFlow flow;
    BbrState b;
    BbrSample sample;
    std::vector<BbrPacket> packets;
    ulong now = 0, x, y, z;
    char what;
    while (fscanf(in, " %c %lu %lu %lu", &what, &x, &y, &z) == 4) {
        switch (what) {
        case 'n':
            flow = BbrFlow{x, x ^ 0x55ul, y, z, bbr_initial_cwnd(y), false};
            packets.assign(z / y + 1, BbrPacket{});
            break;
        case 'i': b = bbr_new(flow.smss, x != 0, y, 0); break;
        case 'a': now = x; continue;
        case 'c': bbr_check_app_limited(b, flow, x != 0); break;
        case 's': sample = bbr_no_sample(); break;
        case 'd':
            for (ulong i = x; i < y; ++i) bbr_deliver_packet(b, flow, packets[i], sample, i, now);
            break;
        case 'r': bbr_sample_rtt(b, sample, x); break;
        case 'w': bbr_restore_cwnd(b, flow); break;
        case 'l':
            for (ulong i = bbr_max(b.examined, x); i < y; ++i)
                if ((packets[i].word & 14ul) == 0) bbr_lose_packet(b, flow, packets[i], i, now);
            b.examined = bbr_max(b.examined, y);
            break;
        case 'v': bbr_save_cwnd(b, flow); break;
        case 'f': flow.recovering = x != 0; break;
        case 'u': bbr_update_on_ack(b, flow, sample, x, now); break;
        case 't':
            for (ulong i = x; i < y; ++i)
                if ((packets[i].word & 6ul) == 0) bbr_lose_packet(b, flow, packets[i], i, now);
            bbr_window_of_timeout(b, flow);
            break;
        case 'p': bbr_send(b, flow, packets[y], y, z != 0, now); break;
        case 'e': bbr_note_full_window(b, flow); break;
        default: return 1;
        }
        if (what != 'n') show(flow, b, sample, what == 'p' ? packets[y].word : 0, now);
    }
    return 0;
}
"#;

fn mixed(digest: u64, value: u64) -> u64 {
    crate::splitmix::mix(digest ^ value)
}

macro_rules! words {
    ($b:expr; $($field:ident)*) => { [$($b.$field),*] };
}

/// The state after a call, in one number. `show` in the C++ takes the same values in the same order.
fn digest(flow: &Flow, b: &Bbr, sample: &Sample, word: u64) -> u64 {
    let numbers = words!(b; delivered delivered_time first_send_time lost inflight app_limited
        cwnd_limited lifetime_min_rtt next_send pacing_rate send_quantum waiting round_count
        next_round_delivered drain_start_round max_bw bw_previous bw_current bw_shortterm bw
        min_rtt min_rtt_stamp inflight_longterm inflight_shortterm bw_latest inflight_latest
        loss_round_delivered loss_events_in_round extra_acked_start extra_acked_delivered
        extra_acked full_bw bw_probe_up_acked probe_up_acked_per_inc rounds_since_probe_up
        bw_probe_wait cycle_stamp picks prior_cwnd probe_rtt_done_stamp probe_rtt_cwnd);
    let flags = words!(b; round_start idle_restart loss_round_start is_loss_in_round
        full_bw_reached full_bw_now is_bw_probe_stopping check_probe_loss prev_probe_too_high
        prev_probe_precautionary min_rtt_expired probe_rtt_timed probe_rtt_round_done);
    assert_eq!((numbers.len(), flags.len()), (FIELDS.len(), FLAGS.len()));
    let small = [
        b.full_bw_count.into(),
        b.bw_probe_up_rounds.into(),
        b.phase as u64,
        b.examined,
        flow.cwnd,
        sample.newly_acked,
        sample.rtt,
        sample.delivered,
        sample.lost,
        sample.rate,
        word,
        b.departure(),
    ];
    numbers
        .into_iter()
        .chain(b.extra_acked_filter)
        .chain(flags.map(u64::from))
        .chain(small)
        .fold(0, mixed)
}

/// The calls of one flow as text, and the state after each of them.
fn replay(path: Path, calls: &[Call], text: &mut String, expected: &mut Vec<u64>) {
    let mut flow = Flow {
        seed: path.seed,
        key: path.seed ^ 0x55,
        smss: path.smss,
        total: path.total,
        cwnd: initial_cwnd(path.smss),
        recovering: false,
    };
    let mut bbr = Bbr::new(path.smss, path.initial_rtt, 0);
    let mut packets = Packets::new();
    let mut sample = Sample::default();
    let mut now = 0;
    let (known, rtt) = (path.initial_rtt.is_some(), path.initial_rtt.unwrap_or(0));
    writeln!(text, "n {} {} {}", path.seed, path.smss, path.total).unwrap();
    writeln!(text, "s 0 0 0\ni {} {rtt} 0", u64::from(known)).unwrap();
    // The state of C++ has a meaning only after both lines.
    expected.extend([0, digest(&flow, &bbr, &sample, 0)]);
    for &call in calls {
        let mut word = 0;
        let (what, x, y, z) = match call {
            Call::At(time) => {
                now = time;
                writeln!(text, "a {time} 0 0").unwrap();
                continue;
            }
            Call::CheckLimited(all) => {
                bbr.check_if_application_limited(&flow, all);
                ('c', all.into(), 0, 0)
            }
            Call::NewSample => {
                sample = Sample::default();
                ('s', 0, 0, 0)
            }
            Call::Deliver(first, end) => {
                bbr.deliver(&flow, &mut packets, &mut sample, first, end, now);
                ('d', first, end, 0)
            }
            Call::Rtt(rtt) => {
                bbr.sample_rtt(&mut sample, rtt);
                ('r', rtt, 0, 0)
            }
            Call::Restore => {
                bbr.restore_cwnd(&mut flow);
                ('w', 0, 0, 0)
            }
            Call::Lose(first, end) => {
                bbr.lose_below(&flow, &mut packets, first, end, now);
                ('l', first, end, 0)
            }
            Call::Save => {
                bbr.save_cwnd(&flow);
                ('v', 0, 0, 0)
            }
            Call::Recovering(recovering) => {
                flow.recovering = recovering;
                ('f', recovering.into(), 0, 0)
            }
            Call::Update(found) => {
                bbr.update_on_ack(&mut flow, &mut sample, found, now);
                ('u', found, 0, 0)
            }
            Call::Timeout(first, end) => {
                bbr.on_timeout(&mut flow, &mut packets, first, end, now);
                ('t', first, end, 0)
            }
            Call::Send(first, index, again) => {
                bbr.send(&mut flow, &mut packets, first, index, again, now);
                word = packets.get(index).word;
                ('p', first, index, again.into())
            }
            Call::NoteFull => {
                bbr.note_full_window(&flow);
                ('e', 0, 0, 0)
            }
        };
        writeln!(text, "{what} {x} {y} {z}").unwrap();
        expected.push(digest(&flow, &bbr, &sample, word));
    }
}

#[test]
fn the_kernel_text_agrees_on_random_flows() {
    let (mut text, mut expected) = (String::new(), Vec::new());
    for seed in 0..60 {
        let path = random_path(seed);
        let sender = run(path, 6_000).2;
        replay(path, &sender.calls, &mut text, &mut expected);
    }
    // Slow and long, so that ProbeBW and ProbeRTT come.
    for seed in 0..3 {
        let path = Path {
            seed,
            smss: 1000,
            total: 5_000_000,
            initial_rtt: None,
            rate: 250_000,
            rtt: 40_000_000,
            buffer: 40_000,
            loss: 10 * seed,
            ack_loss: 0,
            jitter: 0,
            change: None,
        };
        let sender = run(path, 40_000).2;
        replay(path, &sender.calls, &mut text, &mut expected);
    }

    let mut show = String::from(
        "static void show(BbrFlow &flow, BbrState &b, BbrSample &s, ulong word, ulong) {\n\
         ulong d = 0;\n",
    );
    for field in FIELDS {
        writeln!(show, "d = mix(d ^ b.{field});").unwrap();
    }
    show.push_str("for (uint i = 0; i < 10; ++i) d = mix(d ^ b.extra_acked_filter[i]);\n");
    for flag in FLAGS {
        writeln!(show, "d = mix(d ^ (b.{flag} ? 1ul : 0ul));").unwrap();
    }
    for value in [
        "b.full_bw_count",
        "b.bw_probe_up_rounds",
        "b.phase",
        "b.examined",
        "flow.cwnd",
        "s.newly_acked",
        "s.rtt",
        "s.delivered",
        "s.lost",
        "s.rate",
        "word",
        "bbr_departure(b)",
    ] {
        writeln!(show, "d = mix(d ^ {value});").unwrap();
    }
    show.push_str("printf(\"%lu\\n\", d);\n}\n");

    let base = std::env::temp_dir().join(format!("days_bbr_{}", process::id()));
    let (source, input) = (base.with_extension("cpp"), base.with_extension("txt"));
    let kernel = include_str!("../../kernels/bbr.inc");
    fs::write(&source, [HEAD, kernel, &show, MAIN].concat()).unwrap();
    fs::write(&input, &text).unwrap();
    let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_owned());
    let built = Command::new(compiler)
        .args(["-std=c++17", "-O1", "-Wall", "-Werror", "-o"])
        .args([&base, &source])
        .status()
        .unwrap();
    assert!(built.success());
    let output = Command::new(&base).arg(&input).output().unwrap();
    assert!(output.status.success());
    let shown = String::from_utf8(output.stdout).unwrap();
    let shown: Vec<u64> = shown.lines().map(|line| line.parse().unwrap()).collect();
    assert_eq!(shown.len(), expected.len());
    let calls = text.lines().filter(|l| !l.starts_with(['a', 'n']));
    for (n, (call, (ours, theirs))) in calls.zip(expected.iter().zip(&shown)).enumerate() {
        assert!(*ours == 0 || ours == theirs, "call {n}: {call}");
    }
    assert!(expected.len() > 100_000, "{}", expected.len());
    for file in [base, source, input] {
        fs::remove_file(file).unwrap();
    }
}
