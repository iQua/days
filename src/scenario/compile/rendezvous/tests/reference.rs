//! NCCL's rule at the two ends of a connection, as counters: `Receiver.step` and `Sender.step` of
//! `Spec.lean`, line by line. [`counters`] runs a whole collective with them.

use std::collections::{BTreeMap, BTreeSet};

use super::super::{Config, Message};
use super::timing::{Delays, Row, Times};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Action {
    Cts(u32),
    Copy(u32, u64),
    Send(u32),
}

/// Moves `front` over the numbers that follow it in `seen` and removes them.
fn drain(front: &mut u32, seen: &mut Vec<u32>) {
    while let Some(index) = seen.iter().position(|&number| number == *front) {
        seen.remove(index);
        *front += 1;
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Receiver {
    pub(super) opened: bool,
    pub(super) posted: u32,
    pub(super) arrived: Vec<u32>,
    pub(super) consumed: u32,
    pub(super) copying: bool,
}

#[derive(Clone, Copy)]
pub(super) enum ReceiverEvent {
    Enter,
    Delivered(u32),
    Copied,
}

impl Receiver {
    pub(super) fn step(
        &mut self,
        config: &Config,
        count: u32,
        event: ReceiverEvent,
    ) -> Vec<Action> {
        match event {
            ReceiverEvent::Enter => self.opened = true,
            ReceiverEvent::Delivered(chunk) => {
                if chunk < self.consumed || chunk >= self.posted || self.arrived.contains(&chunk) {
                    return Vec::new();
                }
                self.arrived.insert(0, chunk);
            }
            ReceiverEvent::Copied => {
                let Some(index) = self.arrived.iter().position(|&c| c == self.consumed) else {
                    return Vec::new();
                };
                if !self.copying {
                    return Vec::new();
                }
                self.arrived.remove(index);
                self.consumed += 1;
                self.copying = false;
            }
        }
        let mut actions = Vec::new();
        if config.consume_ns == 0 {
            drain(&mut self.consumed, &mut self.arrived);
        } else if !self.copying && self.arrived.contains(&self.consumed) {
            self.copying = true;
            actions.push(Action::Copy(self.consumed, config.consume_ns));
        }
        while self.opened && self.posted < count && self.posted < self.consumed + config.slots {
            actions.push(Action::Cts(self.posted));
            self.posted += 1;
        }
        actions
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Sender {
    pub(super) ready: u32,
    pub(super) granted: Vec<u32>,
    pub(super) started: u32,
    pub(super) acked: Vec<u32>,
    pub(super) done: u32,
}

#[derive(Clone, Copy)]
pub(super) enum SenderEvent {
    Data(u32),
    Cts(u32),
    Acked(u32),
}

impl Sender {
    pub(super) fn step(&mut self, config: &Config, count: u32, event: SenderEvent) -> Vec<Action> {
        match event {
            SenderEvent::Data(ready) => self.ready = self.ready.max(ready.min(count)),
            SenderEvent::Cts(chunk) => {
                if chunk < self.started || chunk >= count || self.granted.contains(&chunk) {
                    return Vec::new();
                }
                self.granted.insert(0, chunk);
            }
            SenderEvent::Acked(chunk) => {
                if chunk < self.done || chunk >= self.started || self.acked.contains(&chunk) {
                    return Vec::new();
                }
                self.acked.insert(0, chunk);
                drain(&mut self.done, &mut self.acked);
            }
        }
        let mut actions = Vec::new();
        while self.started < self.ready && self.started < self.done + config.slots {
            let next = self.started;
            let Some(index) = self.granted.iter().position(|&chunk| chunk == next) else {
                break;
            };
            self.granted.remove(index);
            actions.push(Action::Send(next));
            self.started += 1;
        }
        actions
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Event {
    /// Nothing has happened: messages that wait for nothing are ready.
    Begin,
    Enter(u32),
    Cts(u32, u32),
    Delivered(u32, u32),
    Copied(u32, u32),
    Acked(u32, u32),
    MessageDelivered(u32),
    MessageAcked(u32),
}

/// One connection with the messages on it: their numbers and their ends in chunks.
struct Line {
    ends: (u32, u32),
    messages: Vec<(u32, u32)>,
    count: u32,
    receiver: Receiver,
    sender: Sender,
}

/// Runs the collective: a message is ready when what it waits for is complete at its rank, and a
/// connection when all its messages up to that one are.
pub(super) fn counters(
    config: &Config,
    messages: &[Message],
    delays: &Delays<'_>,
    enter: impl Fn(u32) -> u64,
) -> Times {
    let mut lines = Vec::<Line>::new();
    let mut numbers = BTreeMap::new();
    let mut line_of = vec![None; messages.len()];
    let mut events = BTreeSet::from([(0, Event::Begin)]);
    for (index, message) in messages.iter().enumerate() {
        for rank in [message.source, message.target] {
            events.insert((enter(rank), Event::Enter(rank)));
        }
        if !message.routed {
            continue;
        }
        let key = (message.channel, message.source, message.target);
        let number = *numbers.entry(key).or_insert_with(|| {
            lines.push(Line {
                ends: (message.source, message.target),
                messages: Vec::new(),
                count: 0,
                receiver: Receiver::default(),
                sender: Sender::default(),
            });
            lines.len() - 1
        });
        let line = &mut lines[number];
        line.count += message.bytes.div_ceil(config.chunk_bytes) as u32;
        line.messages.push((index as u32, line.count));
        line_of[index] = Some(number);
    }

    let mut entered = BTreeSet::new();
    let mut ready = vec![false; messages.len()];
    let (mut delivered, mut acked) = (vec![None; messages.len()], vec![None; messages.len()]);
    let mut rows = BTreeMap::<(u32, u32), Row>::new();
    while let Some((now, event)) = events.pop_first() {
        let mut actions = Vec::new();
        match event {
            Event::Begin => {}
            Event::Enter(rank) => {
                entered.insert(rank);
                for (number, line) in lines.iter_mut().enumerate() {
                    if line.ends.1 == rank {
                        let step = line.receiver.step(config, line.count, ReceiverEvent::Enter);
                        actions.push((number, step));
                    }
                }
            }
            Event::Cts(number, chunk) => {
                let line = &mut lines[number as usize];
                let step = line
                    .sender
                    .step(config, line.count, SenderEvent::Cts(chunk));
                actions.push((number as usize, step));
            }
            Event::Delivered(number, chunk) => {
                let line = &mut lines[number as usize];
                let event = ReceiverEvent::Delivered(chunk);
                actions.push((
                    number as usize,
                    line.receiver.step(config, line.count, event),
                ));
            }
            Event::Copied(number, _) => {
                let line = &mut lines[number as usize];
                let step = line
                    .receiver
                    .step(config, line.count, ReceiverEvent::Copied);
                actions.push((number as usize, step));
            }
            Event::Acked(number, chunk) => {
                let line = &mut lines[number as usize];
                let step = line
                    .sender
                    .step(config, line.count, SenderEvent::Acked(chunk));
                actions.push((number as usize, step));
            }
            Event::MessageDelivered(message) => delivered[message as usize] = Some(now),
            Event::MessageAcked(message) => acked[message as usize] = Some(now),
        }
        // `Receiver.has` and `Sender.has`
        for line in &lines {
            for &(message, end) in &line.messages {
                if end <= line.receiver.consumed {
                    delivered[message as usize].get_or_insert(now);
                }
                if end <= line.sender.done {
                    acked[message as usize].get_or_insert(now);
                }
            }
        }
        for (index, message) in messages.iter().enumerate() {
            let waits = (!message.entry || entered.contains(&message.source))
                && message.local.iter().all(|&m| acked[m as usize].is_some())
                && message
                    .inbound
                    .iter()
                    .all(|&m| delivered[m as usize].is_some());
            if ready[index] || !waits {
                continue;
            }
            ready[index] = true;
            if line_of[index].is_none() {
                let (deliver, ack) = (delays.message)(index as u32);
                events.insert((now + deliver, Event::MessageDelivered(index as u32)));
                events.insert((now + deliver + ack, Event::MessageAcked(index as u32)));
            }
        }
        for (number, line) in lines.iter_mut().enumerate() {
            let first = line.messages.iter().take_while(|(m, _)| ready[*m as usize]);
            if let Some(&(_, end)) = first.last() {
                let step = line.sender.step(config, line.count, SenderEvent::Data(end));
                actions.push((number, step));
            }
        }
        for (number, step) in actions {
            let number = number as u32;
            for action in step {
                let (Action::Cts(chunk) | Action::Copy(chunk, _) | Action::Send(chunk)) = action;
                let (cts, data, ack) = (delays.chunk)(number, chunk);
                let row = rows.entry((number, chunk)).or_default();
                match action {
                    Action::Cts(_) => {
                        row.posted = now;
                        events.insert((now + cts, Event::Cts(number, chunk)));
                    }
                    Action::Copy(_, ns) => {
                        row.copy = now;
                        events.insert((now + ns, Event::Copied(number, chunk)));
                    }
                    Action::Send(_) => {
                        row.started = now;
                        events.insert((now + data, Event::Delivered(number, chunk)));
                        events.insert((now + data + ack, Event::Acked(number, chunk)));
                    }
                }
            }
        }
    }
    let complete = |times: Vec<Option<u64>>| times.into_iter().map(Option::unwrap).collect();
    Times {
        rows: rows.into_iter().collect(),
        delivered: complete(delivered),
        acked: complete(acked),
    }
}
