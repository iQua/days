//! A plain model of one Falcon connection, written from `proofs/Proof/Falcon/Spec.lean` line by
//! line: the window is a list, each step walks it, and each number has 128 bits. It shares no code
//! with `days_executor::falcon`, except the table of flow scaling of Swift.
//!
//! The turn of the sender at the card is not here: the caller asks `need` and `turn_ns`.

use days_executor::swift::{build_scale_table, lookup_flow_scale};

pub const Q16: u128 = 65_536;
const MAX_U64: u128 = u64::MAX as u128;

fn div_ceil(a: u128, b: u128) -> u128 {
    a.div_ceil(b)
}

fn clamp(x: u128, low: u128, high: u128) -> u128 {
    high.min(low.max(x))
}

/* Parameters */

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Recovery {
    Distance,
    RackTlp,
}

#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub mtu: u128,
    pub total: u128,
    pub min_rto: u128,
    pub base_target: u128,
    pub hop: u128,
    pub hops: u128,
    pub flow_scale: u128,
    pub min_cwnd: u128,
    pub max_cwnd_packets: u128,
    pub ai: u128,
    pub beta: u128,
    pub max_cut: u128,
    pub ema: u128,
    pub rx_target: u128,
    pub first_fcwnd: u128,
    pub first_ncwnd: u128,
    pub recovery: Recovery,
    pub ooo_threshold: u128,
    pub rack_factor: u128,
    pub tlp_factor: u128,
    pub min_tlp: u128,
    pub tx_window: u128,
    pub rx_window: u128,
    pub ar_threshold: u128,
    pub ar_rate: u32,
    pub ack_timeout: u128,
    pub max_timeouts: u128,
    pub max_early: u128,
    pub rx_packets: u128,
    pub rx_bytes: u128,
    pub rx_service: u128,
}

impl Config {
    pub fn packets(&self) -> u128 {
        div_ceil(self.total, self.mtu)
    }

    pub fn bytes_of(&self, psn: u128) -> u128 {
        self.mtu.min(self.total.saturating_sub(psn * self.mtu))
    }

    fn max_cwnd(&self) -> u128 {
        self.max_cwnd_packets * Q16
    }

    fn average(&self, old: u128, sample: u128) -> u128 {
        ((Q16 - self.ema) * old + self.ema * sample) / Q16
    }
}

/* Messages */

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Data {
    pub psn: u128,
    pub bytes: u128,
    pub t1: u128,
    pub ar: bool,
    pub er: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    Back,
    Eack { bitmap: u128, own: bool },
    Nack { psn: u128 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Reply {
    pub kind: Kind,
    pub base: u128,
    pub t1: u128,
    pub t2: u128,
    pub level: u128,
    pub label: u32,
}

/* The receiver */

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Pool {
    pub used_bytes: u128,
    pub packets_ema: u128,
    pub bytes_ema: u128,
    pub last_finish: u128,
    /// `(finish, bytes)`, oldest first.
    pub held: Vec<(u128, u128)>,
}

impl Pool {
    fn change(&mut self, c: &Config) {
        self.packets_ema = c.average(self.packets_ema, self.held.len() as u128 * Q16);
        self.bytes_ema = c.average(self.bytes_ema, self.used_bytes * Q16);
    }

    fn add(&mut self, c: &Config, now: u128, bytes: u128) {
        let service = div_ceil(8 * bytes * 1_000_000_000, c.rx_service);
        let finish = now.max(self.last_finish) + service;
        self.held.push((finish, bytes));
        self.used_bytes += bytes;
        self.change(c);
        self.last_finish = finish;
    }

    pub fn drain(&mut self, c: &Config) {
        if !self.held.is_empty() {
            let (_, bytes) = self.held.remove(0);
            self.used_bytes -= bytes;
            self.change(c);
        }
    }

    pub fn level(&self, c: &Config) -> u128 {
        let quantize = |ema: u128, cap: u128| (ema / (cap * 2048)).min(31);
        quantize(self.packets_ema, c.rx_packets).max(quantize(self.bytes_ema, c.rx_bytes))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Duplicate,
    Outside,
    NoRoom,
    Accept,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Receiver {
    pub base: u128,
    /// Entry `n`: the packet `base + n` has arrived.
    pub arrived: Vec<bool>,
    pub t1: u128,
    pub t2: u128,
    pub label: u32,
    pub own: bool,
    pub ack_due: Option<u128>,
    pub pool: Pool,
}

impl Receiver {
    fn reply(&self, c: &Config, kind: Kind) -> Reply {
        Reply {
            kind,
            base: self.base,
            t1: self.t1,
            t2: self.t2,
            level: self.pool.level(c),
            label: self.label,
        }
    }

    fn ack(&mut self, c: &Config, eack_request: bool) -> Reply {
        let kind = if eack_request || self.arrived.contains(&true) || self.own {
            let mut bitmap = 0;
            for (n, _) in self.arrived.iter().enumerate().filter(|(_, bit)| **bit) {
                if n < 128 {
                    bitmap |= 1 << n;
                }
            }
            Kind::Eack {
                bitmap,
                own: self.own,
            }
        } else {
            Kind::Back
        };
        let reply = self.reply(c, kind);
        self.own = false;
        self.ack_due = None;
        reply
    }

    fn answer(&mut self, c: &Config, now: u128, at_once: bool, er: bool) -> Option<Reply> {
        if at_once {
            Some(self.ack(c, er))
        } else {
            self.ack_due = Some(self.ack_due.unwrap_or(now + c.ack_timeout));
            None
        }
    }

    pub fn on_data(
        &mut self,
        c: &Config,
        now: u128,
        p: Data,
        label: u32,
    ) -> Option<(Verdict, Option<Reply>)> {
        if p.psn >= c.packets() || p.bytes != c.bytes_of(p.psn) || p.t1 > now {
            return None;
        }
        self.t1 = p.t1;
        self.t2 = now;
        self.label = label;
        let bit = |n: u128| self.arrived.get(n as usize).copied().unwrap_or(false);
        let verdict = if p.psn < self.base {
            Verdict::Duplicate
        } else if p.psn >= self.base + c.rx_window {
            Verdict::Outside
        } else if bit(p.psn - self.base) {
            Verdict::Duplicate
        } else if self.pool.held.len() as u128 + 1 > c.rx_packets
            || self.pool.used_bytes + p.bytes > c.rx_bytes
        {
            Verdict::NoRoom
        } else {
            Verdict::Accept
        };
        let reply = match verdict {
            Verdict::Duplicate => self.answer(c, now, p.er, p.er),
            Verdict::Outside => {
                self.own = true;
                self.answer(c, now, p.er, p.er)
            }
            Verdict::NoRoom => Some(self.reply(c, Kind::Nack { psn: p.psn })),
            Verdict::Accept => {
                let n = (p.psn - self.base) as usize;
                if self.arrived.len() <= n {
                    self.arrived.resize(n + 1, false);
                }
                self.arrived[n] = true;
                while self.arrived.first() == Some(&true) {
                    self.arrived.remove(0);
                    self.base += 1;
                }
                self.pool.add(c, now, p.bytes);
                self.answer(c, now, p.ar || p.er, p.er)
            }
        };
        Some((verdict, reply))
    }

    pub fn on_ack_timer(&mut self, c: &Config, now: u128) -> Option<Reply> {
        if self.ack_due.is_some_and(|due| due <= now) {
            Some(self.ack(c, false))
        } else {
            None
        }
    }
}

/* The congestion control */

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Control {
    pub fcwnd: u128,
    pub ncwnd: u128,
    pub fabric_marker: u128,
    pub nic_marker: u128,
    pub decreasing: bool,
    pub gap: u128,
    pub has_sample: bool,
    pub srtt: u128,
    pub sdelay: u128,
    pub rto: u128,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Event {
    pub nack: bool,
    pub rtt: u128,
    pub delay: u128,
    pub level: u128,
    pub acked: u128,
    pub now: u128,
}

pub fn pace(fcwnd: u128, rtt: u128) -> u128 {
    if fcwnd >= Q16 || rtt == 0 {
        0
    } else {
        div_ceil(rtt * Q16, fcwnd).min(MAX_U64)
    }
}

fn elapsed(marker: u128, now: u128, rtt: u128) -> bool {
    now >= marker && now - marker >= rtt
}

fn move_marker(marker: u128, now: u128, rtt: u128) -> u128 {
    if now >= marker && now - marker > rtt {
        now - rtt
    } else {
        marker
    }
}

impl Control {
    fn new(c: &Config) -> Self {
        Self {
            fcwnd: c.first_fcwnd,
            ncwnd: c.first_ncwnd,
            fabric_marker: 0,
            nic_marker: 0,
            decreasing: false,
            gap: 0,
            has_sample: false,
            srtt: 0,
            sdelay: 0,
            rto: c.min_rto,
        }
    }

    pub fn target(&self, c: &Config) -> u128 {
        let (least, most) = (c.min_cwnd as u64, c.max_cwnd() as u64);
        let table = build_scale_table(least, most, c.flow_scale as u64);
        let scale = lookup_flow_scale(&table, self.fcwnd as u64, least, most);
        c.base_target + c.hop * c.hops + u128::from(scale)
    }

    /// The four numbers that PLB reads: packets, smoothed delay, target, old window.
    pub fn plb_event(&self, c: &Config, e: Event) -> [u128; 4] {
        let sdelay = if self.has_sample {
            c.average(self.sdelay, e.delay)
        } else {
            e.delay
        };
        [e.acked, sdelay, self.target(c), self.fcwnd.min(self.ncwnd)]
    }

    fn fabric(&self, c: &Config, sdelay: u128, e: Event) -> (u128, u128) {
        let target = self.target(c);
        let raw = if sdelay <= target {
            if self.fcwnd >= Q16 {
                self.fcwnd + c.ai * e.acked * Q16 / self.fcwnd
            } else {
                self.fcwnd + c.ai * e.acked
            }
        } else if elapsed(self.fabric_marker, e.now, e.rtt) {
            let cut = (c.beta * (sdelay - target) / sdelay).min(c.max_cut);
            self.fcwnd * (Q16 - cut) / Q16
        } else {
            self.fcwnd
        };
        let next = clamp(raw, c.min_cwnd, c.max_cwnd());
        let marker = if next < self.fcwnd || next == c.min_cwnd {
            e.now
        } else {
            move_marker(self.fabric_marker, e.now, e.rtt)
        };
        (next, marker)
    }

    /// The least `ncwnd` is one packet.
    fn nic(&self, c: &Config, e: Event) -> (u128, bool, u128) {
        let passed = elapsed(self.nic_marker, e.now, e.rtt);
        let (raw, decreasing) = if e.level < c.rx_target {
            if self.decreasing || passed {
                (self.ncwnd + c.ai, false)
            } else {
                (self.ncwnd, self.decreasing)
            }
        } else if passed {
            let cut = (Q16 * (e.level - c.rx_target) / e.level).min(c.max_cut);
            (self.ncwnd * (Q16 - cut) / Q16, true)
        } else {
            (self.ncwnd, self.decreasing)
        };
        let next = clamp(raw, Q16, c.max_cwnd());
        let marker = if next != self.ncwnd || next == Q16 || next == c.max_cwnd() {
            e.now
        } else {
            move_marker(self.nic_marker, e.now, e.rtt)
        };
        (next, decreasing, marker)
    }

    fn nic_after_nack(&self, c: &Config, e: Event) -> (u128, bool, u128) {
        if !self.decreasing || elapsed(self.nic_marker, e.now, e.rtt) {
            let cut = self.ncwnd * (Q16 - c.max_cut) / Q16;
            (clamp(cut, Q16, c.max_cwnd()), true, e.now)
        } else {
            (self.ncwnd, self.decreasing, self.nic_marker)
        }
    }

    pub fn on_reply(&mut self, c: &Config, e: Event) {
        let [_, sdelay, _, _] = self.plb_event(c, e);
        let srtt = if self.has_sample {
            c.average(self.srtt, e.rtt)
        } else {
            e.rtt
        };
        let fabric = self.fabric(c, sdelay, e);
        let nic = if e.nack {
            self.nic_after_nack(c, e)
        } else {
            self.nic(c, e)
        };
        (self.fcwnd, self.fabric_marker) = fabric;
        (self.ncwnd, self.decreasing, self.nic_marker) = nic;
        self.gap = pace(self.fcwnd, e.rtt);
        self.has_sample = true;
        self.srtt = srtt;
        self.sdelay = sdelay;
    }

    pub fn on_repeat(&mut self, c: &Config, count: u128, now: u128) {
        let guard = if self.has_sample { self.srtt } else { self.rto };
        if count == 1 && elapsed(self.fabric_marker, now, guard) {
            let cut = self.fcwnd * (Q16 - c.max_cut) / Q16;
            self.fcwnd = clamp(cut, c.min_cwnd, c.max_cwnd());
            self.fabric_marker = now;
        } else if count >= 5 {
            self.fcwnd = c.min_cwnd;
            self.fabric_marker = now;
        }
        self.gap = pace(self.fcwnd, self.srtt);
        self.rto = (2 * self.srtt).max(c.min_rto);
    }
}

/* The sender */

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Place {
    InFlight,
    Waiting { probe: bool },
    Acked,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Packet {
    pub place: Place,
    pub sent: u128,
    pub rack_due: Option<u128>,
    pub timeouts: u128,
    pub early: u128,
}

impl Packet {
    fn repeats(&self) -> u128 {
        self.timeouts + self.early
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Cause {
    Timeout,
    Early,
    Probe,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Choice {
    Again { psn: u128, probe: bool },
    First,
    Nothing,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Need {
    Finished,
    Exhausted,
    Rest,
    Send,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Sender {
    pub base: u128,
    pub packets: Vec<Packet>,
    pub control: Control,
    pub rack_xmit: u128,
    pub rack_rto: u128,
    pub tlp_pto: u128,
    pub last_activity: u128,
    pub probed: bool,
    pub departures: u128,
    pub last_send: u128,
    pub failed: bool,
}

pub fn limit(window: u128) -> u128 {
    (window / Q16).max(1)
}

pub fn dorc(packets: &[Packet]) -> u128 {
    packets.iter().filter(|p| p.place != Place::Acked).count() as u128
}

pub fn dorrc(packets: &[Packet]) -> u128 {
    let repeated = |p: &&Packet| p.place == Place::InFlight && p.repeats() >= 1;
    packets.iter().filter(repeated).count() as u128
}

impl Sender {
    pub fn new(c: &Config) -> Self {
        Self {
            base: 0,
            packets: Vec::new(),
            control: Control::new(c),
            rack_xmit: 0,
            rack_rto: 0,
            tlp_pto: 0,
            last_activity: 0,
            probed: false,
            departures: 0,
            last_send: 0,
            failed: false,
        }
    }

    pub fn next(&self) -> u128 {
        self.base + self.packets.len() as u128
    }

    pub fn choice(&self, c: &Config) -> Choice {
        let fcwnd = limit(self.control.fcwnd);
        let ncwnd = limit(self.control.ncwnd);
        for (n, p) in self.packets.iter().enumerate() {
            if let Place::Waiting { probe } = p.place {
                let psn = self.base + n as u128;
                return if psn < self.base + fcwnd && dorrc(&self.packets) < ncwnd {
                    Choice::Again { psn, probe }
                } else {
                    Choice::Nothing
                };
            }
        }
        let next = self.next();
        if next < c.packets()
            && next < self.base + fcwnd.min(c.tx_window)
            && dorc(&self.packets) < ncwnd
        {
            Choice::First
        } else {
            Choice::Nothing
        }
    }

    pub fn need(&self, c: &Config) -> Need {
        if c.packets() <= self.base {
            Need::Finished
        } else if self.failed {
            Need::Exhausted
        } else if self.choice(c) == Choice::Nothing {
            Need::Rest
        } else {
            Need::Send
        }
    }

    pub fn turn_ns(&self) -> u128 {
        if self.departures == 0 {
            0
        } else {
            self.last_send + self.control.gap
        }
    }

    pub fn ack_request(&self, c: &Config, psn: u128, probe: bool) -> bool {
        probe
            || psn + 1 == c.packets()
            || self.control.fcwnd <= c.ar_threshold
            || (self.departures + 1).is_multiple_of(1 << c.ar_rate)
    }

    pub fn on_frame(&mut self, c: &Config, now: u128) -> Option<Data> {
        let (psn, probe) = match self.choice(c) {
            Choice::Nothing => return None,
            Choice::First => (self.next(), false),
            Choice::Again { psn, probe } => (psn, probe),
        };
        let data = Data {
            psn,
            bytes: c.bytes_of(psn),
            t1: now,
            ar: self.ack_request(c, psn, probe),
            er: probe,
        };
        if psn == self.next() {
            self.packets.push(Packet {
                place: Place::InFlight,
                sent: now,
                rack_due: None,
                timeouts: 0,
                early: 0,
            });
        } else {
            let packet = &mut self.packets[(psn - self.base) as usize];
            packet.place = Place::InFlight;
            packet.sent = now;
        }
        self.last_activity = now;
        self.probed = false;
        self.departures += 1;
        self.last_send = now;
        Some(data)
    }

    fn lose(&mut self, c: &Config, cause: Cause, now: u128, test: impl Fn(u128, &Packet) -> bool) {
        if self.failed {
            return;
        }
        let base = self.base;
        let picked =
            |(n, p): (usize, &Packet)| p.place == Place::InFlight && test(base + n as u128, p);
        let lost: Vec<bool> = self.packets.iter().enumerate().map(picked).collect();
        for (p, _) in self.packets.iter().zip(&lost).filter(|(_, lost)| **lost) {
            let used_up = if cause == Cause::Timeout {
                c.max_timeouts <= p.timeouts
            } else {
                c.max_early <= p.early
            };
            if used_up {
                self.failed = true;
                return;
            }
        }
        for (p, _) in self
            .packets
            .iter_mut()
            .zip(&lost)
            .filter(|(_, lost)| **lost)
        {
            self.control.on_repeat(c, p.repeats() + 1, now);
            p.place = Place::Waiting {
                probe: cause == Cause::Probe,
            };
            p.rack_due = None;
            if cause == Cause::Timeout {
                p.timeouts += 1;
            } else {
                p.early += 1;
            }
        }
    }

    fn after_eack(&mut self, c: &Config, bitmap: u128, own: bool, rtt: u128, now: u128) {
        let base = self.base;
        match c.recovery {
            Recovery::Distance => self.lose(c, Cause::Early, now, |psn, p| {
                let below =
                    bitmap != 0 && psn + c.ooo_threshold < base + u128::from(bitmap.ilog2());
                (own || below) && p.sent + rtt <= now
            }),
            Recovery::RackTlp => {
                let (xmit, rto) = (self.rack_xmit, self.rack_rto);
                let sees = |psn: u128, p: &Packet| psn < base + 128 && p.sent <= xmit;
                self.lose(c, Cause::Early, now, |psn, p| {
                    sees(psn, p) && p.sent + rto <= now
                });
                for (n, p) in self.packets.iter_mut().enumerate() {
                    if p.place == Place::InFlight && sees(base + n as u128, p) {
                        p.rack_due = Some(p.sent + rto);
                    }
                }
            }
        }
    }

    /// `None` for a refusal, else the newly acknowledged packets and the event of the controller.
    pub fn on_reply(&mut self, c: &Config, t3: u128, now: u128, r: Reply) -> Option<Option<Event>> {
        let bits = match r.kind {
            Kind::Eack { bitmap, .. } => bitmap,
            _ => 0,
        };
        let fits = r.t1 <= r.t2
            && r.t2 <= t3
            && t3 <= now
            && r.base <= self.next()
            && (self.next() - r.base >= 128 || bits < 1 << (self.next() - r.base))
            && r.level <= 31;
        if !fits {
            return None;
        }
        if self.failed || c.packets() <= self.base {
            return Some(None);
        }
        self.last_activity = now;
        self.probed = false;
        if r.base < self.base {
            return Some(None);
        }
        let before = dorc(&self.packets);
        self.packets.drain(..(r.base - self.base) as usize);
        for (n, p) in self.packets.iter_mut().enumerate() {
            if n < 128 && bits >> n & 1 == 1 {
                p.place = Place::Acked;
                p.rack_due = None;
            }
        }
        let acked = before - dorc(&self.packets);
        self.base = r.base;
        if c.packets() <= self.base {
            return Some(None);
        }
        let rtt = now - r.t1;
        let event = Event {
            nack: matches!(r.kind, Kind::Nack { .. }),
            rtt,
            delay: rtt - (t3 - r.t2),
            level: r.level,
            acked,
            now,
        };
        self.control.on_reply(c, event);
        self.rack_xmit = self.rack_xmit.max(r.t1);
        self.rack_rto = rtt + div_ceil(self.control.srtt * c.rack_factor, Q16);
        self.tlp_pto = div_ceil(self.control.srtt * c.tlp_factor, Q16).max(c.min_tlp);
        if let Kind::Eack { bitmap, own } = r.kind {
            self.after_eack(c, bitmap, own, rtt, now);
        }
        Some(Some(event))
    }

    fn probe_due(&self, c: &Config) -> Option<u128> {
        let probes = c.recovery == Recovery::RackTlp
            && self.control.has_sample
            && !self.probed
            && !self.packets.is_empty();
        probes.then(|| self.last_activity + self.tlp_pto)
    }

    pub fn due_ns(&self, c: &Config) -> Option<u128> {
        if self.failed {
            return None;
        }
        let mut due: Vec<u128> = self.probe_due(c).into_iter().collect();
        for p in self.packets.iter().filter(|p| p.place == Place::InFlight) {
            due.push(p.sent + self.control.rto);
            due.extend(p.rack_due);
        }
        due.into_iter().min()
    }

    pub fn on_timer(&mut self, c: &Config, now: u128) {
        // The timeout and the probe are those from before this step.
        let (rto, base) = (self.control.rto, self.base);
        let probe = self.probe_due(c).is_some_and(|due| due <= now);
        self.lose(c, Cause::Early, now, |_, p| {
            p.rack_due.is_some_and(|due| due <= now)
        });
        self.lose(c, Cause::Timeout, now, |_, p| p.sent + rto <= now);
        if probe {
            self.lose(c, Cause::Probe, now, |psn, _| psn == base);
            self.probed = true;
        }
    }
}
