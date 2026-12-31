//! The sender of the event engines, `crate::sack::bbr`, beside the test's own sender. It takes the
//! same events, and must send the same segments and reach the same state.

use super::sender::Sender;
use super::tcp::{Mode, N, Range, Segment};
use crate::sack::bbr::{self as join, BbrSender};
use crate::sack::{self, SackAck, SackBlocks, SackSender, TimerAction};
use crate::{PayloadId, TcpGenerator};

#[derive(Clone, Debug)]
pub struct Joined {
    tcp: TcpGenerator,
    board: SackSender,
    row: BbrSender,
    timer: Option<N>,
    /// Where the next departure event is.
    event: Option<u64>,
}

fn seen(out: &[sack::Segment]) -> Vec<Segment> {
    out.iter()
        .map(|g| Segment {
            start: g.start.into(),
            size: g.size.into(),
            again: g.again,
        })
        .collect()
}

impl Joined {
    /// As a flow starts in the engines: its first packet leaves with the starting event.
    pub fn begin(seed: u64, key: u64, smss: u64, total: u64, rtt: Option<u64>, now: u64) -> Self {
        let mut joined = Self {
            tcp: TcpGenerator::new(total, smss, 40, join::initial_control(smss)),
            board: SackSender::new(),
            row: BbrSender::new(seed, key, smss, rtt, PayloadId(9)),
            timer: None,
            event: None,
        };
        let mut stage = joined.clone();
        let mut out = Vec::new();
        joined.tcp.next_sequence = smss.min(total);
        joined.tcp.bytes_in_flight = joined.tcp.next_sequence;
        join::begin(
            &mut joined.tcp,
            &mut joined.board,
            &mut joined.row,
            now,
            &mut out,
        );
        assert!(out.is_empty());
        joined.after(now, TimerAction::Restart);
        // A stage of a collective has sent nothing when it starts.
        join::begin(
            &mut stage.tcp,
            &mut stage.board,
            &mut stage.row,
            now,
            &mut out,
        );
        assert_eq!(out.len(), 1);
        assert_eq!((out[0].start, out[0].size), (0, smss.min(total)));
        stage.after(now, TimerAction::Restart);
        assert_eq!(
            (stage.tcp, &stage.board, &stage.row),
            (joined.tcp, &joined.board, &joined.row)
        );
        joined
    }

    /// The timer as `scalar::tcp::arm` starts it, and the event of the departure.
    fn after(&mut self, now: u64, action: TimerAction) {
        if action != TimerAction::Keep {
            self.timer = None;
        }
        if self.timer.is_none() && self.tcp.bytes_in_flight != 0 {
            self.timer = Some(N::from(now) + N::from(self.tcp.rto_ns));
        }
        if let Some(due) = join::arm(&self.tcp, &self.board, &mut self.row) {
            assert!(self.event.is_none_or(|event| event <= now), "two events");
            assert!(due >= now);
            self.event = Some(due);
        }
        if let Some(due) = join::departure(&self.tcp, &self.board, &self.row) {
            assert_eq!(self.event, Some(due), "no event at the departure");
        }
    }

    pub fn on_tick(&mut self, now: u64) -> Vec<Segment> {
        let mut out = Vec::new();
        let action = join::on_tick(&mut self.tcp, &mut self.board, &mut self.row, now, &mut out);
        self.after(now, action);
        seen(&out)
    }

    pub fn on_ack(&mut self, edge: N, blocks: &[Range], echo: N, now: u64) -> Vec<Segment> {
        let mut option = SackBlocks::default();
        for block in blocks {
            option.ranges[option.count] = sack::Range {
                start: block.0 as u64,
                end: block.1 as u64,
            };
            option.count += 1;
        }
        let ack = SackAck {
            edge: edge as u64,
            echoed_sent_time_ns: echo as u64,
            ece: false,
            blocks: option,
        };
        let mut out = Vec::new();
        let action = join::on_ack(
            &mut self.tcp,
            &mut self.board,
            &mut self.row,
            &ack,
            now,
            &mut out,
        );
        self.after(now, action);
        seen(&out)
    }

    pub fn on_timeout(&mut self, now: u64) -> Vec<Segment> {
        let mut out = Vec::new();
        join::on_timeout(&mut self.tcp, &mut self.board, &mut self.row, now, &mut out);
        self.after(now, TimerAction::Restart);
        seen(&out)
    }

    /// Whether the state is that of `plain`. The reason if not.
    pub fn agrees(&self, plain: &Sender) -> Result<(), String> {
        let (tcp, other) = (&self.tcp, &plain.tcp);
        let mode = match sack::mode(tcp) {
            sack::Mode::Ordinary => Mode::Ordinary,
            sack::Mode::Recovery => Mode::Recovery,
            sack::Mode::AfterTimeout => Mode::AfterTimeout,
        };
        let numbers = [
            tcp.highest_ack,
            tcp.next_sequence,
            tcp.srtt_ns,
            tcp.rtt_var_ns,
            tcp.rto_ns,
        ];
        let others = [other.una, other.nxt, other.srtt, other.rttvar, other.rto];
        if numbers.map(N::from) != others || mode != other.mode() || self.timer != other.timer {
            return Err(format!("{tcp:?} {:?} / {other:?}", self.timer));
        }
        let ranges: Vec<Range> = (0..self.board.ranges.len())
            .map(|i| self.board.ranges.get(i))
            .map(|r| (r.start.into(), r.end.into()))
            .collect();
        if ranges != other.sacked {
            return Err(format!("{ranges:?} / {:?}", other.sacked));
        }
        let board = [self.board.high_rxt, self.board.rescue].map(N::from);
        if mode == Mode::Recovery && board != [other.high_rxt, other.rescue]
            || mode == Mode::AfterTimeout && board[0] != other.high_rxt
        {
            return Err(format!("{:?} / {other:?}", self.board));
        }
        let crate::TcpCongestionControl::Reno(control) = tcp.control else {
            return Err("another controller".into());
        };
        let window = control.cwnd_bytes;
        if window != plain.flow.cwnd || self.row.state != plain.bbr {
            return Err(format!("{:#?} / {:#?}", self.row.state, plain.bbr));
        }
        let smss = plain.flow.smss;
        if self.row.first != (other.una as u64).div_ceil(smss)
            || self.row.end != (other.nxt as u64).div_ceil(smss)
        {
            return Err(format!("{}..{}", self.row.first, self.row.end));
        }
        for index in self.row.first..self.row.end {
            let (left, right) = (self.row.packets.get(index), plain.packets.get(index));
            if left != right {
                return Err(format!("packet {index}: {left:?} / {right:?}"));
            }
        }
        let due = join::departure(tcp, &self.board, &self.row);
        if due != plain.departure() {
            return Err(format!("departure {due:?} / {:?}", plain.departure()));
        }
        Ok(())
    }
}
