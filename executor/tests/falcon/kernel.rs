//! `executor/src/kernels/falcon.inc` against the Rust: the words of its records, and a C++ program
//! that does the steps of a flow.

use std::fmt::Write;
use std::fs;
use std::path::Path;
use std::process::{self, Command};

use days_executor::falcon::{
    FalconArrival, FalconConfig, FalconFrame, FalconReceiver, FalconRecovery, FalconRefusal,
    FalconReply, FalconReplyOutcome, FalconSender, due_ns,
};
use days_executor::swift::{SWIFT_Q16, SwiftScaleTable};

use crate::both::Step;

fn pair(low: u32, high: u32) -> u64 {
    u64::from(low) | u64::from(high) << 32
}

/// The record of a sender, in the order of the constants `FS_*`.
fn sender_words(s: &FalconSender) -> Vec<u64> {
    let (k, c, w) = (&s.control, &s.config, &s.window);
    let FalconConfig { recovery, .. } = *c;
    let options = u64::from(k.rx_target)
        | u64::from(c.ooo_threshold) << 8
        | u64::from(c.ar_rate) << 16
        | u64::from(recovery == FalconRecovery::RackTlp) << 24
        | u64::from(c.tx_window) << 32;
    let flags = u64::from(s.probed)
        | u64::from(s.probe) << 1
        | u64::from(s.failed) << 2
        | u64::from(k.has_sample) << 3
        | u64::from(k.ncwnd_direction) << 4;
    let mut words = vec![
        s.packets,
        k.mtu_bytes,
        k.total_bytes,
        k.base_target_ns + k.hop_ns * u64::from(k.forward_hops),
        k.min_cwnd_q16,
        k.max_cwnd_packets * SWIFT_Q16,
        pair(k.ai_q16, k.beta_q16),
        pair(k.max_cut_q16, k.ema_q16),
        k.min_rto_ns,
        options,
        pair(c.rack_factor_q16, c.tlp_factor_q16),
        c.min_tlp_ns,
        c.ar_threshold_q16,
        pair(c.max_timeouts, c.max_early),
        w.repeats.len() as u64,
        w.base,
        w.next,
        w.unacknowledged,
        w.lost,
        w.repeated,
        s.rack_xmit_ns,
        s.rack_limit,
        s.rack_sent_ns,
        s.rack_rto_ns,
        s.tlp_pto_ns,
        s.last_activity_ns,
        s.departures,
        flags,
        k.fcwnd_q16,
        k.ncwnd_q16,
        k.fabric_marker_ns,
        k.nic_marker_ns,
        k.inter_packet_gap_ns,
        k.last_send_ns,
        k.smoothed_rtt_ns,
        k.smoothed_delay_ns,
        k.rto_ns,
    ];
    assert_eq!(words.len(), 37);
    words.extend(w.open.iter().chain(&w.waiting));
    words.extend(w.repeats.iter().map(|r| pair(r.timeouts, r.early)));
    // Node 0 of the tree does not exist.
    words.extend(&w.departures);
    words
}

/// The record of a receiver, in the order of the constants `FR_*`.
fn receiver_words(r: &FalconReceiver) -> Vec<u64> {
    let (c, p) = (&r.config, &r.pool);
    let mut words = vec![
        r.packets,
        r.mtu_bytes,
        r.total_bytes,
        pair(r.ema_q16, c.rx_window),
        c.ack_timeout_ns,
        c.rx_packets,
        c.rx_bytes,
        c.rx_service_bps,
        p.ring.len() as u64,
        r.base,
        r.t1_ns,
        r.t2_ns,
        u64::from(r.label) | u64::from(r.own) << 32 | u64::from(r.ack_timer_armed) << 33,
        r.ack_due_ns.unwrap_or(u64::MAX),
        p.used_bytes,
        p.packets_ema_q16,
        p.bytes_ema_q16 as u64,
        (p.bytes_ema_q16 >> 64) as u64,
        p.last_finish_ns,
        pair(p.head, p.held),
    ];
    words.extend(r.arrived);
    words.push(r.ack_timer_payload.0);
    assert_eq!(words.len(), 29);
    words.extend(p.ring.iter().flat_map(|e| [e.finish_ns, e.bytes]));
    words
}

/// FNV-1a over words. A line for each step has the first words in clear, to find a difference.
fn line(result: &str, words: &[u64], clear: std::ops::Range<usize>) -> String {
    let hash = words.iter().fold(0xcbf2_9ce4_8422_2325_u64, |hash, word| {
        (hash ^ word).wrapping_mul(0x100_0000_01b3)
    });
    let mut line = format!("{result} | {hash}");
    for word in &words[clear] {
        write!(line, " {word}").unwrap();
    }
    line
}

fn sender_line(result: &str, s: &FalconSender) -> String {
    let due = due_ns(s).unwrap_or(u64::MAX);
    line(&format!("{result} {due}"), &sender_words(s), 15..37)
}

pub fn sender(s: &FalconSender) -> String {
    sender_line("t", s)
}

pub fn frame(result: &Result<FalconFrame, FalconRefusal>, s: &FalconSender) -> String {
    let result = match result {
        Err(refusal) => format!("refused {}", 1 + *refusal as u8),
        Ok(f) => format!(
            "{} {} {} {} {}",
            f.bytes,
            f.header.psn,
            u8::from(f.header.ack_request),
            u8::from(f.header.eack_request),
            u8::from(f.repeated)
        ),
    };
    sender_line(&result, s)
}

pub fn outcome(result: &Result<FalconReplyOutcome, FalconRefusal>, s: &FalconSender) -> String {
    let result = match result {
        Err(refusal) => format!("refused {}", 1 + *refusal as u8),
        Ok(o) => {
            let plb = o.plb.map_or("0 0 0 0".to_owned(), |e| {
                assert_eq!(e.packets_acked, o.packets_acked);
                format!(
                    "1 {} {} {}",
                    e.smoothed_delay_ns, e.delay_target_ns, e.old_window_q16
                )
            });
            format!("{} {} {plb}", o.packets_acked, u8::from(o.completed))
        }
    };
    sender_line(&result, s)
}

fn reply(reply: Option<&FalconReply>) -> String {
    match reply {
        None => "none".to_owned(),
        Some(r) => format!(
            "{} {} {} {} {} {}",
            r.kind as u8,
            r.header.acknowledgment,
            r.header.t1_ns,
            r.header.meta,
            r.bitmap[0],
            r.bitmap[1]
        ),
    }
}

pub fn ack(result: Option<&FalconReply>, r: &FalconReceiver) -> String {
    line(&reply(result), &receiver_words(r), 9..29)
}

pub fn arrival(result: &Result<FalconArrival, FalconRefusal>, r: &FalconReceiver) -> String {
    let result = match result {
        Err(refusal) => format!("refused {}", 1 + *refusal as u8),
        Ok(a) => format!(
            "{} {} {}",
            a.verdict as u8,
            u8::from(a.completed),
            reply(a.reply.as_ref())
        ),
    };
    line(&result, &receiver_words(r), 9..29)
}

fn load(what: char, words: &[u64]) -> String {
    let mut text = format!("{what} {}", words.len());
    for word in words {
        write!(text, " {word}").unwrap();
    }
    text
}

pub fn start_sender(s: &FalconSender, table: &SwiftScaleTable) -> Vec<Step> {
    vec![
        (load('S', &sender_words(s)), "S".to_owned()),
        (load('T', &table.entries), "T".to_owned()),
    ]
}

pub fn start_receiver(r: &FalconReceiver) -> Vec<Step> {
    vec![(load('R', &receiver_words(r)), "R".to_owned())]
}

const PROGRAM: &str = r#"
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <vector>
using uint = uint32_t;
using ulong = uint64_t;
#define FALCON_STATE
#define FALCON_LOCAL
#define FALCON_FN static inline
#define FALCON_MULHI(a, b) ((ulong)(((unsigned __int128)(a) * (b)) >> 64))
#define FALCON_CTZ(x) __builtin_ctzll(x)
#define FALCON_CLZ(x) __builtin_clzll(x)
#define DAYS_FALCON 1
"#;

const MAIN: &str = r#"
static ulong word() {
    ulong x;
    if (std::scanf("%" SCNu64, &x) != 1) throw 1;
    return x;
}
static std::vector<ulong> load() {
    std::vector<ulong> all(word());
    for (auto &x : all) x = word();
    return all;
}
static void print(const std::vector<ulong> &all, int from, int to) {
    ulong hash = 0xcbf29ce484222325ull;
    for (ulong x : all) hash = (hash ^ x) * 0x100000001b3ull;
    std::printf(" | %" PRIu64, hash);
    for (int n = from; n < to; ++n) std::printf(" %" PRIu64, all[n]);
    std::printf("\n");
}
static void print(const FalconReply &r) {
    if (r.kind == FALCON_NO_REPLY) {
        std::printf("none");
    } else {
        std::printf("%u %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64,
            r.kind, r.word, r.t1, r.meta, r.low, r.high);
    }
}
// The bin of `swift::scale_bin`. A device has this function already.
static ulong adder(const std::vector<ulong> &table, const std::vector<ulong> &s) {
    ulong w = s[FS_FCWND];
    if (w <= s[FS_MIN_CWND]) return table[0];
    if (w >= s[FS_MAX_CWND]) return table[129];
    ulong e = 63 - __builtin_clzll(w);
    if (e > 31) e = 31;
    ulong q = e == 0 ? 0 : e == 1 ? w - 2 : (w >> (e - 2)) & 3;
    return table[1 + 4 * e + q];
}
int main() {
    std::vector<ulong> s, r, table;
    char what;
    while (std::scanf(" %c", &what) == 1) {
        uint refused = 0;
        if (what == 'S' || what == 'R' || what == 'T') {
            (what == 'S' ? s : what == 'R' ? r : table) = load();
            std::printf("%c\n", what);
            continue;
        }
        ulong now = word();
        // The host posts at most one event between steps.
        if ((what == 'd' || what == 'a') && r[FR_ACK_DUE] != FALCON_NONE)
            r[FR_LABEL_FLAGS] |= FR_ACK_TIMER_ARMED;
        if (what == 'd') {
            ulong bytes = word(), psn = word(), ar = word(), er = word(), t1 = word();
            FalconArrival a;
            refused = falcon_on_data(r.data(), now, bytes, psn, ar, er, t1, word(), a);
            if (refused) std::printf("refused %u", refused);
            else { std::printf("%u %d ", a.verdict, a.completed); print(a.reply); }
        } else if (what == 'a') {
            if (word() != r[FR_ACK_TIMER_PAYLOAD]) throw 1;
            print(falcon_on_ack_timer(r.data(), now));
        } else if (what == 'f') {
            FalconFrame f;
            refused = falcon_on_frame(s.data(), now, f);
            if (refused) std::printf("refused %u", refused);
            else std::printf("%" PRIu64 " %" PRIu64 " %d %d %d", f.bytes, f.psn, f.ack_request,
                f.eack_request, f.repeated);
        } else if (what == 'r') {
            FalconReply p;
            p.kind = word(); p.word = word(); p.t1 = word(); p.meta = word();
            p.low = word(); p.high = word();
            FalconOutcome o;
            refused = falcon_on_reply(s.data(), adder(table, s), p, now, true, o);
            if (refused) std::printf("refused %u", refused);
            else std::printf("%" PRIu64 " %d %d %" PRIu64 " %" PRIu64 " %" PRIu64, o.acked,
                o.completed, o.plb, o.delay, o.target, o.window);
        } else {
            falcon_on_timer(s.data(), now);
            std::printf("t");
        }
        if (what == 'd' || what == 'a') {
            print(r, FR_BASE, FR_WORDS);
        } else {
            std::printf(" %" PRIu64, falcon_due(s.data()));
            print(s, FS_BASE, FS_WORDS);
        }
    }
}
"#;

pub fn compare_kernels(steps: &[Step]) {
    let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("falcon_{}", process::id()));
    let source = base.with_extension("cpp");
    let kernel = include_str!("../../src/kernels/falcon.inc");
    fs::write(&source, format!("{PROGRAM}{kernel}{MAIN}")).unwrap();
    let compiler = std::env::var("CXX").unwrap_or_else(|_| "c++".to_owned());
    let built = Command::new(&compiler)
        .args(["-std=c++17", "-O1", "-Wall", "-Werror", "-o"])
        .args([&base, &source])
        .status()
        .unwrap_or_else(|error| panic!("{compiler}: {error}"));
    assert!(built.success(), "{}", source.display());
    let given = base.with_extension("in");
    let input: String = steps
        .iter()
        .map(|(input, _)| format!("{input}\n"))
        .collect();
    fs::write(&given, input).unwrap();
    let output = Command::new(&base)
        .stdin(fs::File::open(&given).unwrap())
        .output()
        .unwrap();
    assert!(output.status.success());
    let output = String::from_utf8(output.stdout).unwrap();
    for (index, (line, (input, expected))) in output.lines().zip(steps).enumerate() {
        assert_eq!(line, expected, "step {index}: {input}");
    }
    assert_eq!(output.lines().count(), steps.len());
    for file in [&base, &source, &given] {
        fs::remove_file(file).unwrap();
    }
}
