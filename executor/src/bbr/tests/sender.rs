//! A sender that runs the shipped functions of BBR beside the TCP part of `tcp.rs`. The calls stand
//! where the sender with SACK must make them.

use super::super::{Bbr, Flow, Packets, Sample, initial_cwnd, whole_packet};
use super::joined::Joined;
use super::tcp::{Mode, N, Range, Segment, Tcp, beyond, holes, is_lost, octets, update};

/// A call of a function of BBR, for the comparison with the kernels.
#[derive(Clone, Copy, Debug)]
pub enum Call {
    At(u64),
    CheckLimited(bool),
    NewSample,
    Deliver(u64, u64),
    Rtt(u64),
    Restore,
    Lose(u64, u64),
    Save,
    Recovering(bool),
    Update(u64),
    Timeout(u64, u64),
    Send(u64, u64, bool),
    NoteFull,
}

#[derive(Clone, Debug)]
pub struct Sender {
    pub tcp: Tcp,
    pub flow: Flow,
    pub bbr: Bbr,
    pub packets: Packets,
    pub calls: Vec<Call>,
    /// The sender of the engines, until a test changes the state by hand.
    pub joined: Option<Joined>,
}

impl Sender {
    pub fn begin(
        seed: u64,
        key: u64,
        smss: u64,
        total: u64,
        initial_rtt: Option<u64>,
        now: u64,
    ) -> (Self, Vec<Segment>) {
        let mut sender = Self {
            tcp: Tcp::new(smss.into(), total.into()),
            flow: Flow {
                seed,
                key,
                smss,
                total,
                cwnd: initial_cwnd(smss),
                recovering: false,
            },
            bbr: Bbr::new(smss, initial_rtt, now),
            packets: Packets::new(),
            calls: Vec::new(),
            joined: None,
        };
        let out = sender.finish(now, false);
        let joined = Joined::begin(seed, key, smss, total, initial_rtt, now);
        joined.agrees(&sender).unwrap();
        sender.joined = Some(joined);
        (sender, out)
    }

    /// The packet with the octet `offset`.
    fn index(&self, offset: N) -> u64 {
        offset as u64 / self.flow.smss
    }

    /// The first packet that begins at or beyond `offset`. The last packet of a flow can be short.
    fn index_after(&self, offset: N) -> u64 {
        (offset as u64).div_ceil(self.flow.smss)
    }

    pub fn departure(&self) -> Option<u64> {
        (self.bbr.has_room(&self.flow) && self.tcp.next().is_some()).then(|| self.bbr.departure())
    }

    fn finish(&mut self, now: u64, restart: bool) -> Vec<Segment> {
        let mut out = Vec::new();
        self.calls.push(Call::At(now));
        if self.bbr.has_room(&self.flow) && self.bbr.departure() <= now {
            if let Some((tcp, g)) = self.tcp.next() {
                let (index, size) = whole_packet(g.start as u64, g.size as u64, self.flow.smss);
                let first = self.index(self.tcp.una);
                self.calls.push(Call::Send(first, index, g.again));
                self.bbr.send(
                    &mut self.flow,
                    &mut self.packets,
                    first,
                    index,
                    g.again,
                    now,
                );
                self.tcp = tcp;
                out.push(Segment {
                    start: N::from(index * self.flow.smss),
                    size: size.into(),
                    again: g.again,
                });
            }
        }
        self.calls.push(Call::NoteFull);
        self.bbr.note_full_window(&self.flow);
        self.tcp.set_timer(now.into(), restart, &out);
        out
    }

    /// The same event for the sender of the engines.
    fn beside(
        &mut self,
        joined: Option<Joined>,
        out: &[Segment],
        event: impl FnOnce(&mut Joined) -> Vec<Segment>,
    ) {
        if let Some(mut joined) = joined {
            assert_eq!(event(&mut joined), out);
            joined.agrees(self).unwrap();
            self.joined = Some(joined);
        }
    }

    fn take_joined(&mut self) -> Option<Joined> {
        self.joined
            .take()
            .filter(|joined| joined.agrees(self).is_ok())
    }

    pub fn on_tick(&mut self, now: u64) -> Vec<Segment> {
        let joined = self.take_joined();
        let out = self.tick(now);
        self.beside(joined, &out, |joined| joined.on_tick(now));
        out
    }

    pub fn on_ack(&mut self, edge: N, blocks: &[Range], echo: N, now: u64) -> Vec<Segment> {
        let joined = self.take_joined();
        let out = self.ack(edge, blocks, echo, now);
        self.beside(joined, &out, |joined| {
            joined.on_ack(edge, blocks, echo, now)
        });
        out
    }

    pub fn on_timeout(&mut self, now: u64) -> Vec<Segment> {
        if self.tcp.timer != Some(now.into()) {
            return Vec::new();
        }
        let joined = self.take_joined();
        let out = self.timeout(now);
        self.beside(joined, &out, |joined| joined.on_timeout(now));
        out
    }

    fn tick(&mut self, now: u64) -> Vec<Segment> {
        if self.departure() == Some(now) {
            self.finish(now, false)
        } else {
            Vec::new()
        }
    }

    fn all_sent(&self) -> bool {
        self.tcp.total <= self.tcp.nxt
    }

    fn ack(&mut self, edge: N, blocks: &[Range], echo: N, now: u64) -> Vec<Segment> {
        self.calls.push(Call::At(now));
        self.calls.push(Call::CheckLimited(self.all_sent()));
        self.bbr
            .check_if_application_limited(&self.flow, self.all_sent());
        let found = self.bbr.inflight;
        let before = self.tcp.mode();
        let old = self.tcp.una;
        let una = old.max(edge.min(self.tcp.nxt));
        let advanced = old < una;
        let sacked = update(una, self.tcp.nxt, &self.tcp.sacked, blocks);
        let rest = beyond(una, &self.tcp.sacked);
        let is_new = octets(&rest) < octets(&sacked);

        // The packets below SND.UNA, and those in the parts of each block that no block had.
        self.calls.push(Call::NewSample);
        let mut sample = Sample::default();
        let mut parts = vec![(old, una)];
        for range in &sacked {
            let inside: Vec<Range> = rest
                .iter()
                .copied()
                .filter(|r| range.0 <= r.0 && r.1 <= range.1)
                .collect();
            parts.extend(holes(range.1, range.0, &inside));
        }
        for part in parts {
            let (first, end) = (self.index_after(part.0), self.index_after(part.1));
            self.calls.push(Call::Deliver(first, end));
            self.bbr
                .deliver(&self.flow, &mut self.packets, &mut sample, first, end, now);
        }
        let rtt = N::from(now).saturating_sub(echo).max(1);
        self.calls.push(Call::Rtt(rtt as u64));
        self.bbr.sample_rtt(&mut sample, rtt as u64);
        if advanced {
            self.tcp.estimate(rtt);
        }
        self.tcp.una = una;
        self.tcp.sacked = sacked;

        if before != Mode::Ordinary && self.tcp.recover <= una {
            self.tcp.in_recovery = false;
            self.flow.recovering = false;
            self.calls.extend([Call::Recovering(false), Call::Restore]);
            self.bbr.restore_cwnd(&mut self.flow);
        }

        let first = self.index_after(una);
        let mut end = first;
        while end < self.index_after(self.tcp.nxt)
            && is_lost(
                self.tcp.smss,
                &self.tcp.sacked,
                N::from(end * self.flow.smss),
            )
        {
            end += 1;
        }
        self.calls.push(Call::Lose(first, end));
        self.bbr
            .lose_below(&self.flow, &mut self.packets, first, end, now);

        if before != Mode::Recovery
            && self.tcp.mode() == Mode::Ordinary
            && is_new
            && is_lost(self.tcp.smss, &self.tcp.sacked, una)
        {
            self.calls.extend([Call::Save, Call::Recovering(true)]);
            self.bbr.save_cwnd(&self.flow);
            self.tcp.enter_recovery();
            self.flow.recovering = true;
        }
        self.calls.push(Call::Update(found));
        self.bbr
            .update_on_ack(&mut self.flow, &mut sample, found, now);
        self.finish(now, advanced)
    }

    fn timeout(&mut self, now: u64) -> Vec<Segment> {
        self.calls.push(Call::At(now));
        self.calls.push(Call::CheckLimited(self.all_sent()));
        self.bbr
            .check_if_application_limited(&self.flow, self.all_sent());
        let (first, end) = (self.index(self.tcp.una), self.index_after(self.tcp.nxt));
        self.calls
            .extend([Call::Timeout(first, end), Call::Recovering(true)]);
        self.bbr
            .on_timeout(&mut self.flow, &mut self.packets, first, end, now);
        self.tcp.in_recovery = false;
        self.tcp.recover = self.tcp.nxt;
        self.flow.recovering = true;
        self.tcp.sacked.clear();
        self.tcp.high_rxt = self.tcp.una;
        self.tcp.back_off();
        self.finish(now, true)
    }
}
