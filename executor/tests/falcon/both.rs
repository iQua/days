//! Runs each step on the code and on the plain model, and compares the two states after it.

use days_executor::falcon::{
    FalconChoice, FalconConfig, FalconDataHeader, FalconReceiver, FalconRecovery, FalconRefusal,
    FalconReply, FalconReplyKind, FalconSender, FalconVerdict, choice, due_ns, new_receiver,
    new_sender, on_ack_timer, on_data, on_frame, on_reply, on_timer, reply_base, reply_detail,
};
use days_executor::falcon_window::{FalconPlace, FalconRepeats, place, place_of, tree_set};
use days_executor::roce_selective::{ring_set, ring_test};
use days_executor::swift::{
    SwiftScaleTable, ack_meta_level, ack_meta_time, build_scale_table, stamp_feedback_departure,
    turn_ns,
};
use days_executor::{PayloadId, SwiftGenerator};

use crate::kernel;
use crate::reference::{self as plain, Place, Recovery, dorc, dorrc};

pub fn control_of(c: &plain::Config) -> SwiftGenerator {
    SwiftGenerator {
        mtu_bytes: c.mtu as u64,
        total_bytes: c.total as u64,
        pacing_timer_payload: PayloadId(0),
        next_psn: 0,
        snd_una: 0,
        rto_ns: 0,
        min_rto_ns: c.min_rto as u64,
        rto_deadline_ns: 0,
        base_target_ns: c.base_target as u64,
        hop_ns: c.hop as u64,
        flow_scale_ns: c.flow_scale as u64,
        smoothed_rtt_ns: 0,
        smoothed_delay_ns: 0,
        fcwnd_q16: 0,
        ncwnd_q16: 0,
        fabric_marker_ns: 0,
        nic_marker_ns: 0,
        inter_packet_gap_ns: 0,
        last_send_ns: 0,
        min_cwnd_q16: c.min_cwnd as u64,
        max_cwnd_packets: c.max_cwnd_packets as u64,
        ai_q16: c.ai as u32,
        beta_q16: c.beta as u32,
        max_cut_q16: c.max_cut as u32,
        ema_q16: c.ema as u32,
        retransmit_count: 0,
        forward_hops: c.hops as u32,
        rx_target: c.rx_target as u8,
        ncwnd_direction: 0,
        has_sample: false,
        has_sent: false,
        in_retransmit: false,
        pacer_armed: false,
    }
}

pub fn config_of(c: &plain::Config) -> FalconConfig {
    FalconConfig {
        first_fcwnd_q16: c.first_fcwnd as u64,
        first_ncwnd_q16: c.first_ncwnd as u64,
        recovery: match c.recovery {
            Recovery::Distance => FalconRecovery::Distance,
            Recovery::RackTlp => FalconRecovery::RackTlp,
        },
        ooo_threshold: c.ooo_threshold as u32,
        rack_factor_q16: c.rack_factor as u32,
        tlp_factor_q16: c.tlp_factor as u32,
        min_tlp_ns: c.min_tlp as u64,
        tx_window: c.tx_window as u32,
        rx_window: c.rx_window as u32,
        ar_threshold_q16: c.ar_threshold as u64,
        ar_rate: c.ar_rate,
        ack_timeout_ns: c.ack_timeout as u64,
        max_timeouts: c.max_timeouts as u32,
        max_early: c.max_early as u32,
        rx_packets: c.rx_packets as u64,
        rx_bytes: c.rx_bytes as u64,
        rx_service_bps: c.rx_service as u64,
    }
}

/* The receiver */

const ACK_TIMER: PayloadId = PayloadId((1 << 32) + 7);

/// What a kernel gets, and the words that it must give back.
pub type Step = (String, String);

pub struct Rx {
    pub c: plain::Config,
    /// The steps for the kernels, if a test asks for them.
    pub steps: Option<Vec<Step>>,
    pub code: FalconReceiver,
    pub plain: plain::Receiver,
}

/// Reads a reply of the code as one of the model. The label travels beside the reply.
fn read_reply(reply: &FalconReply, label: u32) -> plain::Reply {
    let word = reply.header.acknowledgment;
    let bitmap = u128::from(reply.bitmap[0]) | u128::from(reply.bitmap[1]) << 64;
    plain::Reply {
        kind: match reply.kind {
            FalconReplyKind::Ack => plain::Kind::Back,
            FalconReplyKind::ExtendedAck => plain::Kind::Eack {
                bitmap,
                own: reply_detail(word) == 1,
            },
            FalconReplyKind::Nack => plain::Kind::Nack {
                psn: u128::from(reply_detail(word)),
            },
        },
        base: u128::from(reply_base(word)),
        t1: u128::from(reply.header.t1_ns),
        t2: u128::from(ack_meta_time(reply.header.meta)),
        level: u128::from(ack_meta_level(reply.header.meta)),
        label,
    }
}

impl Rx {
    pub fn new(c: plain::Config) -> Self {
        Self {
            c,
            steps: None,
            code: new_receiver(&control_of(&c), config_of(&c), ACK_TIMER),
            plain: plain::Receiver::default(),
        }
    }

    /// Base, bits above it from the base on, and the flag OWN.
    pub fn with(c: plain::Config, base: u128, bitmap: u64, own: bool) -> Self {
        let mut rx = Self::new(c);
        rx.code.base = base as u64;
        rx.plain.base = base;
        for bit in 0..64 {
            let set = bitmap >> bit & 1 == 1;
            rx.plain.arrived.push(set);
            if set {
                ring_set(&mut rx.code.arrived, base as u64 + bit);
            }
        }
        rx.code.own = own;
        rx.plain.own = own;
        rx
    }

    /// What has left the buffer before `now`. The code does it at the next arrival or reply.
    fn drain(&mut self, now: u64) {
        while self
            .plain
            .pool
            .held
            .first()
            .is_some_and(|p| p.0 < u128::from(now))
        {
            self.plain.pool.drain(&self.c);
        }
    }

    #[track_caller]
    fn compare(&self) {
        let (code, plain) = (&self.code, &self.plain);
        assert_eq!(u128::from(code.base), plain.base);
        for bit in 0..512 {
            let arrived = plain.arrived.get(bit).copied().unwrap_or(false);
            assert_eq!(ring_test(&code.arrived, code.base + bit as u64), arrived);
        }
        assert_eq!(
            (code.t1_ns as u128, code.t2_ns as u128, code.label, code.own),
            (plain.t1, plain.t2, plain.label, plain.own)
        );
        assert_eq!(code.ack_due_ns.map(u128::from), plain.ack_due);
        assert_eq!(code.ack_timer_payload, ACK_TIMER);
        let pool = &code.pool;
        let entry = |n: u32| {
            let at = (pool.head + n) as usize % pool.ring.len();
            (pool.ring[at].finish_ns as u128, pool.ring[at].bytes as u128)
        };
        let held: Vec<_> = (0..pool.held).map(entry).collect();
        assert_eq!(held, plain.pool.held);
        for n in pool.held..pool.ring.len() as u32 {
            assert_eq!(entry(n), (0, 0), "unused receive slot {n} from head");
        }
        assert_eq!(
            (
                pool.used_bytes as u128,
                pool.packets_ema_q16 as u128,
                pool.bytes_ema_q16,
                pool.last_finish_ns as u128,
            ),
            (
                plain.pool.used_bytes,
                plain.pool.packets_ema,
                plain.pool.bytes_ema,
                plain.pool.last_finish,
            )
        );
    }

    /// The same for the reply, which is compared too.
    #[track_caller]
    fn same_reply(&self, code: Option<FalconReply>, plain: Option<plain::Reply>) {
        assert_eq!(code.map(|r| read_reply(&r, self.code.label)), plain);
        self.compare();
    }

    #[track_caller]
    pub fn data(
        &mut self,
        now: u64,
        p: plain::Data,
        label: u32,
    ) -> Option<(plain::Verdict, Option<FalconReply>)> {
        self.drain(now);
        let given = format!(
            "d {now} {} {} {} {} {} {label}",
            p.bytes,
            p.psn,
            u8::from(p.ar),
            u8::from(p.er),
            p.t1
        );
        let header = FalconDataHeader {
            psn: p.psn as u32,
            ack_request: p.ar,
            eack_request: p.er,
            t1_ns: p.t1 as u64,
        };
        let code = on_data(&mut self.code, now, p.bytes as u64, header, label);
        if let Some(steps) = &mut self.steps {
            steps.push((given, kernel::arrival(&code, &self.code)));
        }
        let plain = self.plain.on_data(&self.c, u128::from(now), p, label);
        let Some((verdict, reply)) = plain else {
            assert_eq!(code, Err(FalconRefusal::Invalid));
            return None;
        };
        let code = code.expect("the code refuses a packet that the model takes");
        let same = match code.verdict {
            FalconVerdict::Accept => plain::Verdict::Accept,
            FalconVerdict::Duplicate => plain::Verdict::Duplicate,
            FalconVerdict::Outside => plain::Verdict::Outside,
            FalconVerdict::NoRoom => plain::Verdict::NoRoom,
        };
        assert_eq!(same, verdict);
        let last = verdict == plain::Verdict::Accept && self.plain.base == self.c.packets();
        assert_eq!(code.completed, last);
        self.same_reply(code.reply, reply);
        Some((verdict, code.reply))
    }

    #[track_caller]
    pub fn ack_timer(&mut self, now: u64) -> Option<FalconReply> {
        let code = on_ack_timer(&mut self.code, now);
        if let Some(steps) = &mut self.steps {
            steps.push((
                format!("a {now} {}", ACK_TIMER.0),
                kernel::ack(code.as_ref(), &self.code),
            ));
        }
        if self.plain.ack_due.is_some_and(|due| due <= u128::from(now)) {
            self.drain(now);
        }
        let plain = self.plain.on_ack_timer(&self.c, u128::from(now));
        self.same_reply(code, plain);
        code
    }
}

/* The sender */

pub struct Tx {
    pub c: plain::Config,
    pub steps: Option<Vec<Step>>,
    pub code: FalconSender,
    pub plain: plain::Sender,
    pub table: SwiftScaleTable,
}

impl Tx {
    pub fn new(c: plain::Config) -> Self {
        let table = build_scale_table(
            c.min_cwnd as u64,
            c.max_cwnd_packets as u64 * 65_536,
            c.flow_scale as u64,
        );
        let tx = Self {
            c,
            steps: None,
            code: new_sender(control_of(&c), config_of(&c)),
            plain: plain::Sender::new(&c),
            table,
        };
        tx.compare();
        tx
    }

    /// Both in the state of the model `plain`. It has no RACK timers.
    pub fn with(c: plain::Config, plain: plain::Sender) -> Self {
        let mut tx = Self::new(c);
        tx.plain = plain;
        let (code, plain) = (&mut tx.code, &tx.plain);
        code.window.base = plain.base as u64;
        code.window.next = plain.next() as u64;
        code.window.unacknowledged = dorc(&plain.packets) as u64;
        code.window.repeated = dorrc(&plain.packets) as u64;
        for (n, p) in plain.packets.iter().enumerate() {
            let psn = code.window.base + n as u64;
            let at = place_of(&code.window, psn);
            code.window.repeats[at] = FalconRepeats {
                timeouts: p.timeouts as u32,
                early: p.early as u32,
            };
            if p.place != Place::Acked {
                ring_set(&mut code.window.open, psn);
            }
            match p.place {
                Place::InFlight => tree_set(&mut code.window.departures, at, p.sent as u64),
                Place::Waiting { probe } => {
                    ring_set(&mut code.window.waiting, psn);
                    code.window.lost += 1;
                    code.probe |= probe;
                }
                Place::Acked => {}
            }
        }
        let k = plain.control;
        code.control.fcwnd_q16 = k.fcwnd as u64;
        code.control.ncwnd_q16 = k.ncwnd as u64;
        code.control.has_sample = k.has_sample;
        code.control.smoothed_rtt_ns = k.srtt as u64;
        code.control.smoothed_delay_ns = k.sdelay as u64;
        code.control.rto_ns = k.rto as u64;
        code.control.has_sent = plain.departures > 0;
        code.departures = plain.departures as u64;
        code.last_activity_ns = plain.last_activity as u64;
        code.tlp_pto_ns = plain.tlp_pto as u64;
        code.probed = plain.probed;
        tx.compare();
        tx
    }

    /// The timer of RACK that a packet in flight has.
    fn rack_due(&self, psn: u64, sent: u64) -> Option<u128> {
        let code = &self.code;
        (psn < code.rack_limit && sent <= code.rack_sent_ns)
            .then(|| u128::from(sent) + u128::from(code.rack_rto_ns))
    }

    #[track_caller]
    pub fn compare(&self) {
        let (code, plain) = (&self.code, &self.plain);
        let window = &code.window;
        assert_eq!(u128::from(window.base), plain.base);
        assert_eq!(u128::from(window.next), plain.next());
        assert_eq!(u128::from(window.unacknowledged), dorc(&plain.packets));
        assert_eq!(u128::from(window.repeated), dorrc(&plain.packets));
        let mut lost = 0;
        for (n, p) in plain.packets.iter().enumerate() {
            let psn = window.base + n as u64;
            match (place(window, psn), p.place) {
                (FalconPlace::Acknowledged, Place::Acked) => continue,
                (FalconPlace::Waiting, Place::Waiting { probe }) => {
                    lost += 1;
                    assert_eq!(probe, code.probe && n == 0, "probe {psn}");
                }
                (FalconPlace::InFlight(sent), Place::InFlight) => {
                    assert_eq!(u128::from(sent), p.sent);
                    assert_eq!(self.rack_due(psn, sent), p.rack_due, "RACK timer of {psn}");
                }
                other => panic!("packet {psn}: {other:?}"),
            }
            let repeats = window.repeats[place_of(window, psn)];
            assert_eq!(
                (u128::from(repeats.timeouts), u128::from(repeats.early)),
                (p.timeouts, p.early)
            );
        }
        assert_eq!(window.lost, lost);
        let k = &code.control;
        assert_eq!(
            plain::Control {
                fcwnd: k.fcwnd_q16.into(),
                ncwnd: k.ncwnd_q16.into(),
                fabric_marker: k.fabric_marker_ns.into(),
                nic_marker: k.nic_marker_ns.into(),
                decreasing: k.ncwnd_direction == 1,
                gap: k.inter_packet_gap_ns.into(),
                has_sample: k.has_sample,
                srtt: k.smoothed_rtt_ns.into(),
                sdelay: k.smoothed_delay_ns.into(),
                rto: k.rto_ns.into(),
            },
            plain.control
        );
        assert_eq!(u128::from(code.rack_xmit_ns), plain.rack_xmit);
        assert_eq!(u128::from(code.tlp_pto_ns), plain.tlp_pto);
        assert_eq!(u128::from(code.last_activity_ns), plain.last_activity);
        assert_eq!(u128::from(code.departures), plain.departures);
        assert_eq!(u128::from(k.last_send_ns), plain.last_send);
        assert_eq!((code.probed, code.failed), (plain.probed, plain.failed));
        assert_eq!(due_ns(code).map(u128::from), plain.due_ns(&self.c));
        let next = match choice(code) {
            FalconChoice::Nothing => plain::Choice::Nothing,
            FalconChoice::First => plain::Choice::First,
            FalconChoice::Again(psn) => plain::Choice::Again {
                psn: psn.into(),
                probe: code.probe && psn == window.base,
            },
        };
        assert_eq!(next, plain.choice(&self.c));
        assert_eq!(turn_ns(k).map(u128::from), Some(plain.turn_ns()));
    }

    #[track_caller]
    pub fn frame(&mut self, now: u64) -> Option<plain::Data> {
        let next = self.plain.next();
        let code = on_frame(&mut self.code, now);
        if let Some(steps) = &mut self.steps {
            steps.push((format!("f {now}"), kernel::frame(&code, &self.code)));
        }
        let plain = self.plain.on_frame(&self.c, u128::from(now));
        self.compare();
        let Some(data) = plain else {
            assert_eq!(code, Err(FalconRefusal::Invalid));
            return None;
        };
        let code = code.expect("the code refuses a packet that the model sends");
        assert_eq!(code.repeated, data.psn < next);
        let same = plain::Data {
            psn: code.header.psn.into(),
            bytes: code.bytes.into(),
            t1: code.header.t1_ns.into(),
            ar: code.header.ack_request,
            er: code.header.eack_request,
        };
        assert_eq!(same, data);
        plain
    }

    /// The reply left at `t3` and arrives at `now`. The model reads it as the receiver built it.
    #[track_caller]
    pub fn reply(&mut self, t3: u64, now: u64, reply: FalconReply) -> Option<Option<[u128; 4]>> {
        let read = read_reply(&reply, 0);
        let mut sent = reply;
        sent.header = stamp_feedback_departure(sent.header, t3).expect("the reply leaves");
        let before = self.plain.clone();
        let done = self.plain.base == self.c.packets();
        let code = on_reply(&mut self.code, &self.table, &sent, now, true);
        if let Some(steps) = &mut self.steps {
            let given = format!(
                "r {now} {} {} {} {} {} {}",
                sent.kind as u8,
                sent.header.acknowledgment,
                sent.header.t1_ns,
                sent.header.meta,
                sent.bitmap[0],
                sent.bitmap[1]
            );
            steps.push((given, kernel::outcome(&code, &self.code)));
        }
        let plain = self
            .plain
            .on_reply(&self.c, u128::from(t3), u128::from(now), read);
        self.compare();
        let Some(event) = plain else {
            assert_eq!(code, Err(FalconRefusal::Invalid));
            return None;
        };
        let code = code.expect("the code refuses a reply that the model takes");
        assert_eq!(
            u128::from(code.packets_acked),
            dorc(&before.packets) - dorc(&self.plain.packets)
        );
        assert_eq!(code.completed, !done && self.plain.base == self.c.packets());
        let numbers = event
            .filter(|event| !event.nack)
            .map(|event| before.control.plb_event(&self.c, event));
        let same = code.plb.map(|e| {
            [
                e.packets_acked.into(),
                e.smoothed_delay_ns.into(),
                e.delay_target_ns.into(),
                e.old_window_q16.into(),
            ]
        });
        assert_eq!(same, numbers);
        Some(numbers)
    }

    #[track_caller]
    pub fn timer(&mut self, now: u64) {
        on_timer(&mut self.code, now);
        if let Some(steps) = &mut self.steps {
            steps.push((format!("t {now}"), kernel::sender(&self.code)));
        }
        self.plain.on_timer(&self.c, u128::from(now));
        self.compare();
    }
}
