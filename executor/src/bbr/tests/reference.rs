//! `proofs/Proof/Bbr/Spec.lean` as plain Rust: numbers that never overflow, a list of packets that
//! each step reads whole, and the order of the specification.

use super::super::Phase;
use super::super::{TAG_ROUNDS, TAG_WAIT};
use super::tcp::{Mode, N, Range, Segment, Tcp, beyond, is_lost, octets, update};
use crate::spray::hash_words;

pub const INF: N = u64::MAX as N;
const SECOND: N = 1_000_000_000;

fn up(a: N, b: N) -> N {
    if b == 0 { 0 } else { a.div_ceil(b) }
}

fn down(a: N, b: N) -> N {
    a.checked_div(b).unwrap_or(0)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Packet {
    pub start: N,
    pub stop: N,
    pub send_time: N,
    pub first_send_time: N,
    pub delivered_time: N,
    pub delivered: N,
    pub lost: N,
    pub tx_in_flight: N,
    pub app_limited: bool,
    pub is_delivered: bool,
    pub is_lost: bool,
    pub again: bool,
}

impl Packet {
    fn in_flight(&self) -> bool {
        !self.is_delivered && !self.is_lost
    }

    fn size(&self) -> N {
        self.stop - self.start
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Conn {
    pub delivered: N,
    pub delivered_time: N,
    pub first_send_time: N,
    pub lost: N,
    pub inflight: N,
    pub app_limited: N,
    pub cwnd_limited: N,
    pub min_rtt: N,
    pub next_send: N,
    pub pacing_rate: N,
    pub send_quantum: N,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Model {
    pub phase: Phase,
    pub round_count: N,
    pub round_start: bool,
    pub next_round_delivered: N,
    pub idle_restart: bool,
    pub drain_start_round: N,
    pub max_bw: N,
    pub bw_previous: N,
    pub bw_current: N,
    pub bw_shortterm: N,
    pub bw: N,
    pub min_rtt: N,
    pub min_rtt_stamp: N,
    pub inflight_longterm: N,
    pub inflight_shortterm: N,
    pub bw_latest: N,
    pub inflight_latest: N,
    pub loss_round_delivered: N,
    pub loss_round_start: bool,
    pub is_loss_in_round: bool,
    pub loss_events_in_round: N,
    pub extra_acked_start: N,
    pub extra_acked_delivered: N,
    /// `(round, value)`, the latest first.
    pub extra_acked_filter: Vec<(N, N)>,
    pub extra_acked: N,
    pub full_bw_reached: bool,
    pub full_bw_now: bool,
    pub full_bw: N,
    pub full_bw_count: N,
    pub is_bw_probe_stopping: bool,
    pub check_probe_loss: bool,
    pub prev_probe_too_high: bool,
    pub prev_probe_precautionary: bool,
    pub bw_probe_up_acked: N,
    pub probe_up_acked_per_inc: N,
    pub bw_probe_up_rounds: N,
    pub rounds_since_probe_up: N,
    pub bw_probe_wait: N,
    pub cycle_stamp: N,
    pub picks: N,
    pub prior_cwnd: N,
    pub min_rtt_expired: bool,
    pub probe_rtt_done_stamp: Option<N>,
    pub probe_rtt_round_done: bool,
    pub probe_rtt_cwnd: N,
}

#[derive(Clone, Debug, Default)]
pub struct Sample {
    pub has_data: bool,
    pub newly_acked: N,
    pub rtt: Option<N>,
    pub prior_delivered: N,
    pub prior_lost: N,
    pub tx_in_flight: N,
    pub app_limited: bool,
    pub send_elapsed: N,
    pub ack_elapsed: N,
    pub last_acked_id: N,
    pub delivered: N,
    pub lost: N,
    pub rate: N,
}

#[derive(Clone, Debug)]
pub struct Reference {
    pub seed: u64,
    pub key: u64,
    pub tcp: Tcp,
    pub cwnd: N,
    pub packets: Vec<Packet>,
    pub conn: Conn,
    pub model: Model,
}

/// `windowMax`.
pub fn window_max(filter: &[(N, N)], time: N, value: N, len: N) -> Vec<(N, N)> {
    let mut kept: Vec<_> = filter
        .iter()
        .copied()
        .filter(|e| time < e.0 + len)
        .collect();
    match kept.first_mut() {
        Some(first) if first.0 == time => first.1 = first.1.max(value),
        _ => kept.insert(0, (time, value)),
    }
    kept
}

fn too_high(lost: N, tx_in_flight: N) -> bool {
    2 * tx_in_flight < 100 * lost
}

impl Reference {
    pub fn begin(
        seed: u64,
        key: u64,
        smss: N,
        total: N,
        srtt: Option<N>,
        now: N,
    ) -> (Self, Vec<Segment>) {
        let known = srtt.unwrap_or(INF);
        let conn = Conn {
            delivered: 0,
            delivered_time: 0,
            first_send_time: 0,
            lost: 0,
            inflight: 0,
            app_limited: 0,
            cwnd_limited: 0,
            min_rtt: known,
            next_send: 0,
            pacing_rate: 0,
            send_quantum: 0,
        };
        let model = Model {
            phase: Phase::Startup,
            round_count: 0,
            round_start: false,
            next_round_delivered: 0,
            idle_restart: false,
            drain_start_round: 0,
            max_bw: 0,
            bw_previous: 0,
            bw_current: 0,
            bw_shortterm: INF,
            bw: 0,
            min_rtt: known,
            min_rtt_stamp: now,
            inflight_longterm: INF,
            inflight_shortterm: INF,
            bw_latest: 0,
            inflight_latest: 0,
            loss_round_delivered: 0,
            loss_round_start: false,
            is_loss_in_round: false,
            loss_events_in_round: 0,
            extra_acked_start: now,
            extra_acked_delivered: 0,
            extra_acked_filter: Vec::new(),
            extra_acked: 0,
            full_bw_reached: false,
            full_bw_now: false,
            full_bw: 0,
            full_bw_count: 0,
            is_bw_probe_stopping: false,
            check_probe_loss: false,
            prev_probe_too_high: false,
            prev_probe_precautionary: false,
            bw_probe_up_acked: 0,
            probe_up_acked_per_inc: INF,
            bw_probe_up_rounds: 0,
            rounds_since_probe_up: 0,
            bw_probe_wait: 0,
            cycle_stamp: 0,
            picks: 0,
            prior_cwnd: 0,
            min_rtt_expired: false,
            probe_rtt_done_stamp: None,
            probe_rtt_round_done: false,
            probe_rtt_cwnd: INF,
        };
        let mut s = Self {
            seed,
            key,
            tcp: Tcp::new(smss, total),
            cwnd: 0,
            packets: Vec::new(),
            conn,
            model,
        };
        s.cwnd = s.initial_cwnd();
        s.init_pacing_rate(srtt.unwrap_or(1_000_000));
        s.set_send_quantum();
        let out = s.finish(now, false);
        (s, out)
    }

    fn initial_cwnd(&self) -> N {
        (10 * self.tcp.smss).min((2 * self.tcp.smss).max(14_600))
    }

    fn min_pipe(&self) -> N {
        4 * self.tcp.smss
    }

    fn recovering(&self) -> bool {
        self.tcp.mode() != Mode::Ordinary
    }

    fn bdp_of(&self, bw: N) -> N {
        if self.model.min_rtt == INF {
            0
        } else {
            up(bw * self.model.min_rtt, SECOND)
        }
    }

    fn bdp_multiple(&self, bw: N, gain: N) -> N {
        if self.model.min_rtt == INF {
            self.initial_cwnd()
        } else {
            gain * self.bdp_of(bw) / 100
        }
    }

    fn quantization_budget(&self, cap: N) -> N {
        let up = if self.model.phase == Phase::Up {
            2 * self.tcp.smss
        } else {
            0
        };
        cap.max(3 * self.conn.send_quantum).max(self.min_pipe()) + up
    }

    fn inflight_for(&self, bw: N, gain: N) -> N {
        self.quantization_budget(self.bdp_multiple(bw, gain))
    }

    fn target(&self) -> N {
        self.bdp_of(self.model.bw).min(self.cwnd)
    }

    fn headroom(&self) -> N {
        let long = self.model.inflight_longterm;
        if long == INF {
            INF
        } else {
            long.saturating_sub(self.tcp.smss.max(15 * long / 100))
                .max(self.min_pipe())
        }
    }

    fn cwnd_limited(&self) -> bool {
        self.conn.delivered <= self.conn.cwnd_limited
    }

    fn mark_app_limited(&mut self) {
        self.conn.app_limited = (self.conn.delivered + self.conn.inflight).max(1);
    }

    fn check_app_limited(&mut self) {
        if self.tcp.total <= self.tcp.nxt
            && self.conn.inflight < self.cwnd
            && !self.packets.iter().any(|p| p.is_lost && !p.is_delivered)
        {
            self.mark_app_limited();
        }
    }

    fn save_cwnd(&mut self) {
        self.model.prior_cwnd = if !self.recovering() && self.model.phase != Phase::ProbeRtt {
            self.cwnd
        } else {
            self.model.prior_cwnd.max(self.cwnd)
        };
    }

    fn restore_cwnd(&mut self) {
        self.cwnd = self.cwnd.max(self.model.prior_cwnd);
    }

    fn start_round(&mut self) {
        self.model.next_round_delivered = self.conn.delivered;
    }

    fn reset_full_bw(&mut self, baseline: N) {
        self.model.full_bw = baseline;
        self.model.full_bw_count = 0;
        self.model.full_bw_now = false;
    }

    fn start_down(&mut self, now: N) {
        let m = &mut self.model;
        m.is_loss_in_round = false;
        m.loss_events_in_round = 0;
        m.bw_latest = 0;
        m.inflight_latest = 0;
        m.probe_up_acked_per_inc = INF;
        let draw = |tag| N::from(hash_words(self.seed, tag, &[self.key, m.picks as u64]));
        m.rounds_since_probe_up = draw(TAG_ROUNDS) % 2;
        m.bw_probe_wait = 2 * SECOND + draw(TAG_WAIT) % SECOND;
        m.picks += 1;
        m.cycle_stamp = now;
        m.is_bw_probe_stopping = true;
        m.phase = Phase::Down;
        self.start_round();
    }

    fn start_refill(&mut self) {
        let m = &mut self.model;
        m.bw_shortterm = INF;
        m.inflight_shortterm = INF;
        m.bw_probe_up_rounds = 0;
        m.bw_probe_up_acked = 0;
        m.prev_probe_precautionary = false;
        m.is_bw_probe_stopping = false;
        m.phase = Phase::Refill;
        self.start_round();
    }

    fn raise_slope(&mut self) {
        let growth = 1 << self.model.bw_probe_up_rounds;
        self.model.bw_probe_up_rounds = (self.model.bw_probe_up_rounds + 1).min(30);
        self.model.probe_up_acked_per_inc = (self.cwnd / growth).max(self.tcp.smss);
    }

    fn start_up(&mut self, rs: &Sample) {
        self.start_round();
        self.reset_full_bw(rs.rate);
        self.model.phase = Phase::Up;
        self.raise_slope();
    }

    fn update_rate_sample(&mut self, rs: &mut Sample, now: N, p: &Packet) {
        let c = &mut self.conn;
        let newest = p.send_time > c.first_send_time
            || (p.send_time == c.first_send_time && p.stop > rs.last_acked_id);
        rs.newly_acked += p.size();
        c.delivered += p.size();
        c.delivered_time = now;
        if p.in_flight() {
            c.inflight = c.inflight.saturating_sub(p.size());
        }
        if !rs.has_data || newest {
            c.first_send_time = p.send_time;
            rs.has_data = true;
            rs.prior_delivered = p.delivered;
            rs.prior_lost = p.lost;
            rs.tx_in_flight = p.tx_in_flight;
            rs.app_limited = p.app_limited;
            rs.send_elapsed = p.send_time - p.first_send_time;
            rs.ack_elapsed = now - p.delivered_time;
            rs.last_acked_id = p.stop;
        }
    }

    fn generate_rate_sample(&mut self, rs: &mut Sample) {
        let c = &mut self.conn;
        if c.app_limited != 0 && c.delivered > c.app_limited {
            c.app_limited = 0;
        }
        if !rs.has_data {
            return;
        }
        let interval = rs.send_elapsed.max(rs.ack_elapsed);
        rs.delivered = c.delivered - rs.prior_delivered;
        rs.lost = c.lost - rs.prior_lost;
        if !(interval < c.min_rtt || interval == 0) {
            rs.rate = rs.delivered * SECOND / interval;
        }
    }

    fn handle_lost_packet(&mut self, now: N, p: &Packet) {
        self.conn.lost += p.size();
        self.conn.inflight = self.conn.inflight.saturating_sub(p.size());
        if !self.model.is_loss_in_round {
            self.model.loss_round_delivered = self.conn.delivered;
            self.save_cwnd();
        }
        self.model.is_loss_in_round = true;
        self.model.loss_events_in_round += 1;
        if !self.model.check_probe_loss {
            return;
        }
        let lost = self.conn.lost - p.lost;
        if !too_high(lost, p.tx_in_flight) {
            return;
        }
        let before =
            (p.tx_in_flight.saturating_sub(p.size())).saturating_sub(lost.saturating_sub(p.size()));
        let at_loss = 100 * before / 98;
        self.model.prev_probe_too_high = true;
        self.model.check_probe_loss = false;
        if !p.app_limited {
            self.model.inflight_longterm = at_loss.max(7 * self.target() / 10);
        }
        if self.model.phase == Phase::Up {
            self.start_down(now);
        }
    }

    fn mark_lost(&mut self, q: impl Fn(&Packet) -> bool, now: N) {
        let victims: Vec<Packet> = self
            .packets
            .iter()
            .copied()
            .filter(|p| p.in_flight() && q(p))
            .collect();
        for p in &mut self.packets {
            if p.in_flight() && q(p) {
                p.is_lost = true;
            }
        }
        for p in &victims {
            self.handle_lost_packet(now, p);
        }
    }

    fn update_latest_delivery_signals(&mut self, rs: &Sample) {
        let m = &mut self.model;
        m.loss_round_start = false;
        m.bw_latest = m.bw_latest.max(rs.rate);
        m.inflight_latest = m.inflight_latest.max(rs.delivered);
        if rs.has_data && rs.prior_delivered >= m.loss_round_delivered {
            m.loss_round_delivered = self.conn.delivered;
            m.loss_round_start = true;
        }
    }

    fn update_congestion_signals(&mut self, rs: &Sample) {
        if rs.has_data && rs.prior_delivered >= self.model.next_round_delivered {
            self.start_round();
            self.model.round_count += 1;
            self.model.rounds_since_probe_up += 1;
            self.model.round_start = true;
        } else {
            self.model.round_start = false;
        }
        let m = &mut self.model;
        if rs.rate > 0 && (rs.rate >= m.max_bw || !rs.app_limited) {
            m.bw_current = m.bw_current.max(rs.rate);
            m.max_bw = m.bw_previous.max(m.bw_current);
        }
        if m.loss_round_start {
            if !matches!(m.phase, Phase::Startup | Phase::Refill | Phase::Up) && m.is_loss_in_round
            {
                let bw = if m.bw_shortterm == INF {
                    m.max_bw
                } else {
                    m.bw_shortterm
                };
                let volume = if m.inflight_shortterm == INF {
                    self.cwnd
                } else {
                    m.inflight_shortterm
                };
                m.bw_shortterm = m.bw_latest.max(7 * bw / 10);
                m.inflight_shortterm = m.inflight_latest.max(7 * volume / 10);
            }
            m.is_loss_in_round = false;
        }
    }

    fn update_ack_aggregation(&mut self, rs: &Sample, now: N) {
        let m = &mut self.model;
        let mut expected = m.bw * (now - m.extra_acked_start) / SECOND;
        if m.extra_acked_delivered <= expected {
            m.extra_acked_start = now;
            m.extra_acked_delivered = 0;
            expected = 0;
        }
        m.extra_acked_delivered += rs.newly_acked;
        let extra = m
            .extra_acked_delivered
            .saturating_sub(expected)
            .min(self.cwnd);
        let len = if m.full_bw_reached { 10 } else { 1 };
        m.extra_acked_filter = window_max(&m.extra_acked_filter, m.round_count, extra, len);
        m.extra_acked = m.extra_acked_filter.iter().map(|e| e.1).max().unwrap_or(0);
    }

    fn check_full_bw_reached(&mut self, rs: &Sample) {
        if self.model.full_bw_now || !self.model.round_start || rs.app_limited {
            return;
        }
        if 4 * rs.rate >= 5 * self.model.full_bw {
            self.reset_full_bw(rs.rate);
        } else {
            self.model.full_bw_count += 1;
            self.model.full_bw_now = self.model.full_bw_count >= 3;
            self.model.full_bw_reached |= self.model.full_bw_now;
        }
    }

    fn check_startup_done(&mut self, rs: &Sample) {
        if !self.model.full_bw_reached
            && self.model.loss_round_start
            && self.recovering()
            && self.model.loss_events_in_round >= 6
            && too_high(rs.lost, rs.tx_in_flight)
        {
            self.model.full_bw_reached = true;
            self.model.inflight_longterm =
                self.bdp_of(self.model.bw).max(self.model.inflight_latest);
        }
        if self.model.phase == Phase::Startup && self.model.full_bw_reached {
            self.model.phase = Phase::Drain;
            self.model.drain_start_round = self.model.round_count;
        }
    }

    fn check_drain_done(&mut self, now: N) {
        if self.model.phase == Phase::Drain
            && (self.conn.inflight <= self.inflight_for(self.model.bw, 100)
                || self.model.round_count > self.model.drain_start_round + 3)
        {
            self.start_down(now);
        }
    }

    fn adapt_long_term_model(&mut self, rs: &Sample) -> bool {
        let ending = self.model.is_bw_probe_stopping && self.model.round_start;
        let probe_bw = matches!(
            self.model.phase,
            Phase::Down | Phase::Cruise | Phase::Refill | Phase::Up
        );
        if ending {
            self.model.check_probe_loss = false;
            self.model.is_bw_probe_stopping = false;
        }
        if ending && probe_bw && !rs.app_limited {
            self.model.bw_previous = self.model.bw_current;
            self.model.bw_current = 0;
        }
        if ending
            && probe_bw
            && self.model.prev_probe_precautionary
            && !self.model.prev_probe_too_high
        {
            self.start_refill();
            return true;
        }
        if too_high(rs.lost, rs.tx_in_flight) || self.model.inflight_longterm == INF {
            return false;
        }
        self.model.inflight_longterm = self.model.inflight_longterm.max(rs.tx_in_flight);
        if self.model.phase == Phase::Up
            && self.cwnd_limited()
            && self.cwnd >= self.model.inflight_longterm
        {
            let m = &mut self.model;
            let acked = m.bw_probe_up_acked + rs.newly_acked;
            let delta = down(acked, m.probe_up_acked_per_inc);
            m.bw_probe_up_acked = acked - delta * m.probe_up_acked_per_inc;
            m.inflight_longterm += delta * self.tcp.smss;
            if m.round_start {
                self.raise_slope();
            }
        }
        false
    }

    fn time_to_probe(&self, now: N) -> bool {
        now > self.model.cycle_stamp + self.model.bw_probe_wait
            || self.model.rounds_since_probe_up >= up(self.target(), self.tcp.smss).min(63)
    }

    fn update_probe_bw_cycle_phase(&mut self, rs: &Sample, found: N, now: N) {
        if !rs.has_data || !self.model.full_bw_reached || self.adapt_long_term_model(rs) {
            return;
        }
        match self.model.phase {
            Phase::Down | Phase::Cruise if self.time_to_probe(now) => self.start_refill(),
            Phase::Down => {
                if self.conn.inflight <= self.headroom()
                    && self.conn.inflight <= self.inflight_for(self.model.max_bw, 100)
                {
                    self.model.phase = Phase::Cruise;
                }
            }
            Phase::Refill if self.model.round_start => {
                self.model.check_probe_loss = true;
                self.start_up(rs);
            }
            Phase::Up => {
                let go = if self.model.prev_probe_too_high
                    && found + self.tcp.smss > self.model.inflight_longterm
                {
                    self.model.prev_probe_precautionary = true;
                    true
                } else if self.cwnd_limited() && self.cwnd >= self.model.inflight_longterm {
                    self.reset_full_bw(rs.rate);
                    false
                } else {
                    self.model.full_bw_now
                };
                if go {
                    self.model.prev_probe_too_high = false;
                    self.start_down(now);
                }
            }
            _ => {}
        }
    }

    fn update_min_rtt(&mut self, rs: &Sample, now: N) {
        let expired = now > self.model.min_rtt_stamp + 10 * SECOND;
        self.model.min_rtt_expired = expired;
        if expired {
            self.model.probe_rtt_cwnd = self.bdp_multiple(self.model.bw, 50);
        }
        if let Some(rtt) = rs.rtt {
            if rtt < self.model.min_rtt || expired {
                self.model.min_rtt = rtt;
                self.model.min_rtt_stamp = now;
            }
        }
    }

    fn probe_rtt_cwnd(&self) -> N {
        self.bdp_multiple(self.model.bw, 50)
            .min(self.model.probe_rtt_cwnd)
            .max(self.min_pipe())
    }

    fn check_probe_rtt_done(&mut self, now: N) {
        if self.model.probe_rtt_done_stamp.is_none_or(|t| now <= t) {
            return;
        }
        self.model.min_rtt_stamp = now;
        self.restore_cwnd();
        self.model.bw_shortterm = INF;
        self.model.inflight_shortterm = INF;
        if self.model.full_bw_reached {
            self.start_down(now);
            self.model.phase = Phase::Cruise;
        } else {
            self.model.phase = Phase::Startup;
        }
    }

    fn check_probe_rtt(&mut self, rs: &Sample, now: N) {
        if self.model.phase != Phase::ProbeRtt
            && self.model.min_rtt_expired
            && !self.model.idle_restart
        {
            self.save_cwnd();
            self.model.phase = Phase::ProbeRtt;
            self.model.probe_rtt_done_stamp = None;
            self.model.is_bw_probe_stopping = true;
            self.start_round();
        }
        if self.model.phase == Phase::ProbeRtt {
            self.mark_app_limited();
            if self.model.probe_rtt_done_stamp.is_none() {
                if self.conn.inflight <= self.probe_rtt_cwnd() {
                    self.model.probe_rtt_done_stamp = Some(now + SECOND / 5);
                    self.model.probe_rtt_round_done = false;
                    self.start_round();
                }
            } else {
                self.model.probe_rtt_round_done |= self.model.round_start;
                if self.model.probe_rtt_round_done {
                    self.check_probe_rtt_done(now);
                }
            }
        }
        if rs.delivered > 0 {
            self.model.idle_restart = false;
        }
    }

    fn init_pacing_rate(&mut self, rtt: N) {
        self.conn.pacing_rate = 277 * (self.initial_cwnd() * SECOND) / (100 * rtt);
    }

    fn set_pacing_rate(&mut self, gain: N) {
        let rate = (gain * self.model.bw * 99 / 10_000).max(1);
        if self.model.full_bw_reached || rate > self.conn.pacing_rate {
            self.conn.pacing_rate = rate;
        }
    }

    fn set_send_quantum(&mut self) {
        let quantum = (self.conn.pacing_rate * 1_000_000 / SECOND).min(65_536);
        self.conn.send_quantum = quantum.max(2 * self.tcp.smss);
    }

    fn update_cwnd(&mut self, rs: &Sample) {
        let gain = match self.model.phase {
            Phase::Up => 225,
            Phase::ProbeRtt => 50,
            _ => 200,
        };
        let most = self
            .quantization_budget(self.bdp_multiple(self.model.bw, gain) + self.model.extra_acked);
        let mut w = if self.model.full_bw_reached {
            (self.cwnd + rs.newly_acked).min(most)
        } else if self.cwnd < most || self.conn.delivered < self.initial_cwnd() {
            self.cwnd + rs.newly_acked
        } else {
            self.cwnd
        };
        w = w.max(self.min_pipe());
        if self.model.phase == Phase::ProbeRtt {
            w = w.min(self.probe_rtt_cwnd());
        }
        let cap = match self.model.phase {
            Phase::Down | Phase::Refill | Phase::Up => self.model.inflight_longterm,
            Phase::Cruise | Phase::ProbeRtt => self.headroom(),
            Phase::Startup | Phase::Drain => INF,
        };
        self.cwnd = w.min(cap.min(self.model.inflight_shortterm).max(self.min_pipe()));
    }

    fn update_on_ack(&mut self, rs: &mut Sample, found: N, now: N) {
        self.generate_rate_sample(rs);
        let first = self.model.min_rtt == INF;
        self.update_latest_delivery_signals(rs);
        self.update_congestion_signals(rs);
        self.update_ack_aggregation(rs, now);
        self.check_full_bw_reached(rs);
        self.check_startup_done(rs);
        self.check_drain_done(now);
        self.update_probe_bw_cycle_phase(rs, found, now);
        self.update_min_rtt(rs, now);
        self.check_probe_rtt(rs, now);
        if self.model.loss_round_start {
            self.model.bw_latest = rs.rate;
            self.model.inflight_latest = rs.delivered;
            self.model.loss_events_in_round = 0;
        }
        self.model.bw = self.model.max_bw.min(self.model.bw_shortterm);
        if let (true, Some(rtt)) = (first, rs.rtt) {
            self.init_pacing_rate(rtt);
        }
        self.set_pacing_rate(match self.model.phase {
            Phase::Startup => 277,
            Phase::Drain => 50,
            Phase::Down => 90,
            Phase::Up => 125,
            _ => 100,
        });
        self.set_send_quantum();
        self.update_cwnd(rs);
    }

    /// The next segment, as a whole packet.
    pub fn next(&self) -> Option<(Tcp, Segment)> {
        self.tcp.next().map(|(tcp, g)| {
            let stop = g.start + g.size;
            let start = (stop - 1) / self.tcp.smss * self.tcp.smss;
            let segment = Segment {
                start,
                size: stop - start,
                again: g.again,
            };
            (tcp, segment)
        })
    }

    fn room(&self) -> bool {
        self.conn.inflight + self.tcp.smss <= self.cwnd
    }

    fn due(&self) -> N {
        up(self.conn.next_send, 1024)
    }

    pub fn departure(&self) -> Option<N> {
        (self.room() && self.next().is_some()).then(|| self.due())
    }

    fn transmit(&mut self, tcp: Tcp, g: Segment, now: N) {
        if self.conn.inflight == 0 && self.conn.app_limited != 0 {
            self.model.idle_restart = true;
            self.model.extra_acked_start = now;
            match self.model.phase {
                Phase::Down | Phase::Cruise | Phase::Refill | Phase::Up => {
                    self.set_pacing_rate(100)
                }
                Phase::ProbeRtt => self.check_probe_rtt_done(now),
                _ => {}
            }
        }
        let from = if self.due() < now {
            now * 1024
        } else {
            self.conn.next_send
        };
        self.conn.next_send = from + up(g.size * SECOND * 1024, self.conn.pacing_rate).max(1024);
        if self.conn.inflight == 0 {
            self.conn.first_send_time = now;
            self.conn.delivered_time = now;
        }
        if !self
            .packets
            .iter()
            .any(|p| p.start == g.start && p.in_flight())
        {
            self.conn.inflight += g.size;
        }
        self.packets.retain(|p| p.start != g.start);
        self.packets.push(Packet {
            start: g.start,
            stop: g.start + g.size,
            send_time: now,
            first_send_time: self.conn.first_send_time,
            delivered_time: self.conn.delivered_time,
            delivered: self.conn.delivered,
            lost: self.conn.lost,
            tx_in_flight: self.conn.inflight,
            app_limited: self.conn.app_limited != 0,
            is_delivered: false,
            is_lost: false,
            again: g.again,
        });
        self.packets.sort_by_key(|p| p.start);
        self.tcp = tcp;
    }

    fn finish(&mut self, now: N, restart: bool) -> Vec<Segment> {
        let mut out = Vec::new();
        if let Some((tcp, g)) = self.next() {
            if self.room() && self.due() <= now {
                self.transmit(tcp, g, now);
                out.push(g);
            }
        }
        if !self.room() {
            self.conn.cwnd_limited = self.conn.delivered + self.conn.inflight;
        }
        self.tcp.set_timer(now, restart, &out);
        out
    }

    pub fn on_tick(&mut self, now: N) -> Vec<Segment> {
        if self.departure() == Some(now) {
            self.finish(now, false)
        } else {
            Vec::new()
        }
    }

    pub fn on_ack(&mut self, edge: N, blocks: &[Range], echo: N, now: N) -> Vec<Segment> {
        self.check_app_limited();
        let found = self.conn.inflight;
        let before = self.tcp.mode();
        let una = self.tcp.una.max(edge.min(self.tcp.nxt));
        let advanced = self.tcp.una < una;
        let sacked = update(una, self.tcp.nxt, &self.tcp.sacked, blocks);
        let is_new = octets(&beyond(una, &self.tcp.sacked)) < octets(&sacked);
        let mut rs = Sample::default();
        for index in 0..self.packets.len() {
            let p = self.packets[index];
            let arrived = p.stop <= una || sacked.iter().any(|r| r.0 <= p.start && p.stop <= r.1);
            if !p.is_delivered && arrived {
                self.update_rate_sample(&mut rs, now, &p);
                self.packets[index].is_delivered = true;
            }
        }
        self.packets.retain(|p| una < p.stop);
        let sample = now.saturating_sub(echo).max(1);
        if rs.has_data {
            rs.rtt = Some(sample);
            self.conn.min_rtt = self.conn.min_rtt.min(sample);
        }
        if advanced {
            self.tcp.estimate(sample);
        }
        self.tcp.una = una;
        self.tcp.sacked = sacked;
        if before != Mode::Ordinary && self.tcp.recover <= una {
            self.tcp.in_recovery = false;
            self.restore_cwnd();
        }
        let (smss, sacked) = (self.tcp.smss, self.tcp.sacked.clone());
        self.mark_lost(|p| !p.again && is_lost(smss, &sacked, p.start), now);
        if before != Mode::Recovery
            && self.tcp.mode() == Mode::Ordinary
            && is_new
            && is_lost(smss, &sacked, una)
        {
            self.save_cwnd();
            self.tcp.enter_recovery();
        }
        self.update_on_ack(&mut rs, found, now);
        self.finish(now, advanced)
    }

    pub fn on_timeout(&mut self, now: N) -> Vec<Segment> {
        if self.tcp.timer != Some(now) {
            return Vec::new();
        }
        self.check_app_limited();
        self.mark_lost(|_| true, now);
        self.save_cwnd();
        self.cwnd = self.conn.inflight + self.tcp.smss;
        self.tcp.in_recovery = false;
        self.tcp.recover = self.tcp.nxt;
        self.tcp.sacked.clear();
        self.tcp.high_rxt = self.tcp.una;
        self.tcp.back_off();
        self.finish(now, true)
    }
}
