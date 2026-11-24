//! The round protocol between partition runners (P17 partition design §2.4 to §2.6).
//!
//! Runners are actors: each owns its partition, and the only things that cross between them are
//! round messages, which carry the frames. After each round every runner sends one message to
//! every other runner: its status, the least time it can next execute or has sent (its local
//! minimum and its frames' least times), and the frame for that runner. Every runner then holds
//! the same k messages, so each computes the same next frontier with no coordinator. The setup
//! exchange (index 0) carries the initial minima; exchange `r + 1` follows round `r`.
//!
//! That the least of the runners' minima is the post-exchange frontier is ruling R11(a), proved
//! as `minimumLPFrontier_after_completeCanonicalExchange` in
//! `lean/DaysExecutor/PartitionFrontier.lean`.
//!
//! A runner that fails tells every peer at once with a `Failed` message (any exchange index), so
//! no peer waits on it; capacity faults travel in the round's own messages, so every runner sees
//! the same set at the same exchange and aborts the attempt there (ruling R4(a)).

use crossbeam::channel::{Receiver, Sender};

use crate::partition::frame::Frame;
use crate::scalar::ExecutionError;

/// A cross-partition channel whose round batch exceeded its capacity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct CapacityFault {
    pub(crate) channel: usize,
    /// The records the channel's batch needed.
    pub(crate) records: u64,
}

pub(crate) enum RoundStatus {
    Running,
    /// This runner failed; every runner stops.
    Failed,
    /// This runner's capacity faults of the round, ascending by channel.
    Capacity(Vec<CapacityFault>),
}

pub(crate) struct RoundMessage {
    pub(crate) exchange: u64,
    pub(crate) source: usize,
    pub(crate) status: RoundStatus,
    /// The least time the source can next execute or has sent this round.
    pub(crate) minimum_ns: Option<u64>,
    /// The source's frame for the receiver (`None` at setup and from a failed runner).
    pub(crate) frame: Option<Frame>,
}

/// What an exchange gave a runner.
pub(crate) enum Exchanged {
    /// The next frontier (the least minimum over every runner), and the frames sent to this
    /// runner, ascending by source.
    Continue {
        frontier_ns: Option<u64>,
        frames: Vec<Frame>,
    },
    /// Every runner's capacity faults of the round, ascending by channel: abort the attempt.
    Capacity(Vec<CapacityFault>),
    /// A peer failed: stop.
    PeerFailed,
}

/// One runner's links: its inbox, and a sender to every other runner's inbox.
pub(crate) struct PeerLinks {
    me: usize,
    inbox: Receiver<RoundMessage>,
    /// Indexed by partition; `None` at this runner's own index, so the inbox disconnects once
    /// every peer is gone.
    peers: Vec<Option<Sender<RoundMessage>>>,
    /// Messages of a later exchange that arrived early: a peer may finish exchange `e` and send
    /// `e + 1` before a third peer's `e` arrives here.
    early: Vec<RoundMessage>,
}

impl PeerLinks {
    /// Links for `partitions` runners, one per partition, ascending.
    pub(crate) fn mesh(partitions: usize) -> Vec<Self> {
        let (senders, receivers): (Vec<_>, Vec<_>) = (0..partitions)
            .map(|_| crossbeam::channel::unbounded())
            .unzip();
        receivers
            .into_iter()
            .enumerate()
            .map(|(me, inbox)| Self {
                me,
                inbox,
                peers: senders
                    .iter()
                    .enumerate()
                    .map(|(peer, sender)| (peer != me).then(|| sender.clone()))
                    .collect(),
                early: Vec::new(),
            })
            .collect()
    }

    pub(crate) fn partition(&self) -> usize {
        self.me
    }

    /// Tells every peer this runner failed. Send errors are ignored: a peer that is gone has
    /// stopped already.
    pub(crate) fn broadcast_failure(&self, exchange: u64) {
        for peer in self.peers.iter().flatten() {
            let _ = peer.send(RoundMessage {
                exchange,
                source: self.me,
                status: RoundStatus::Failed,
                minimum_ns: None,
                frame: None,
            });
        }
    }

    /// Sends this runner's message of `exchange` to every peer, with `frames[peer]` as its frame,
    /// and receives every peer's.
    pub(crate) fn exchange(
        &mut self,
        exchange: u64,
        status: RoundStatus,
        minimum_ns: Option<u64>,
        mut frames: Vec<Option<Frame>>,
    ) -> Result<Exchanged, ExecutionError> {
        let mut faults = match &status {
            RoundStatus::Capacity(faults) => faults.clone(),
            RoundStatus::Running | RoundStatus::Failed => Vec::new(),
        };
        for (peer, sender) in self.peers.iter().enumerate() {
            let Some(sender) = sender else {
                continue;
            };
            let frame = frames.get_mut(peer).and_then(Option::take);
            let status = match &status {
                RoundStatus::Running => RoundStatus::Running,
                RoundStatus::Failed => RoundStatus::Failed,
                RoundStatus::Capacity(faults) => RoundStatus::Capacity(faults.clone()),
            };
            // A peer that is gone has failed (its failure message is already queued here):
            // the receive below decides.
            let _ = sender.send(RoundMessage {
                exchange,
                source: self.me,
                status,
                minimum_ns,
                frame,
            });
        }

        let mut gathered = Gathered {
            exchange,
            me: self.me,
            received: (0..self.peers.len()).map(|_| None).collect(),
            count: 0,
            failed: false,
            later: Vec::new(),
        };
        for message in std::mem::take(&mut self.early) {
            gathered.take(message)?;
        }
        let peers = self.peers.len() - 1;
        while gathered.count < peers && !gathered.failed {
            let message = self
                .inbox
                .recv()
                .map_err(|_| ExecutionError::WorkerChannelDisconnected)?;
            gathered.take(message)?;
        }
        let Gathered {
            received,
            failed,
            later,
            ..
        } = gathered;
        self.early = later;
        if failed || matches!(status, RoundStatus::Failed) {
            return Ok(Exchanged::PeerFailed);
        }

        let mut frontier_ns = minimum_ns;
        let mut inbound = Vec::new();
        for message in received.into_iter().flatten() {
            frontier_ns = match (frontier_ns, message.minimum_ns) {
                (Some(left), Some(right)) => Some(left.min(right)),
                (left, right) => left.or(right),
            };
            if let RoundStatus::Capacity(peer_faults) = message.status {
                faults.extend(peer_faults);
            }
            if let Some(frame) = message.frame {
                inbound.push(frame);
            }
        }
        if !faults.is_empty() {
            faults.sort_unstable();
            return Ok(Exchanged::Capacity(faults));
        }
        Ok(Exchanged::Continue {
            frontier_ns,
            frames: inbound,
        })
    }
}

/// The messages of one exchange as they arrive.
struct Gathered {
    exchange: u64,
    me: usize,
    received: Vec<Option<RoundMessage>>,
    count: usize,
    failed: bool,
    later: Vec<RoundMessage>,
}

impl Gathered {
    fn take(&mut self, message: RoundMessage) -> Result<(), ExecutionError> {
        if matches!(message.status, RoundStatus::Failed) {
            self.failed = true;
            return Ok(());
        }
        if message.exchange > self.exchange {
            self.later.push(message);
            return Ok(());
        }
        if message.exchange < self.exchange || message.source == self.me {
            return Err(ExecutionError::WorkerChannelDisconnected);
        }
        let slot = self
            .received
            .get_mut(message.source)
            .ok_or(ExecutionError::WorkerChannelDisconnected)?;
        if slot.replace(message).is_some() {
            return Err(ExecutionError::WorkerChannelDisconnected);
        }
        self.count += 1;
        Ok(())
    }
}
