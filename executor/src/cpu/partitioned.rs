//! Each CPU partition's runner drives a static worker pool restricted to that partition's LPs.
//!
//! The runner is the pool's coordinator and also its owner of every foreign LP: the placement
//! puts each LP of another partition on owner index `workers`, so a worker's envelopes for it
//! reach the runner as an ordinary batch (an export), and the runner hands the round's imports to
//! the workers as ordinary batches, counted in the next command. Workers and rounds are those of
//! an unpartitioned run (`rounds`); only messages cross threads.
//!
//! After each round the runner builds one frame per other partition from its exports (by
//! channel, in emission order), exchanges round messages with every other runner, imports the
//! frames it received, and starts the next round at the frontier every runner computed alike.

use std::collections::BTreeMap;
use std::time::Instant;

use super::pool::{Clock, Collect, CoordinatorChannels, Pool, coordinator};
use super::rounds::{
    Batch, Coordinator, command_all, command_round, earlier, empty_batch, take_replies,
};
use super::*;
use crate::partition::codec::{decode_channel_record, encode_channel_record};
use crate::partition::frame::{Frame, FrameBuilder};
use crate::partition::protocol::{CapacityFault, Exchanged, PeerLinks, RoundStatus};
use crate::partition::run::{PartitionOutcome, PartitionRoundRecord, RunnerError, elapsed_ns};
use crate::partition::slice::RunResultSlice;
use crate::partition::{FrameRecord, PartitionClock, PartitionMap};
use crate::result::{sort_planes, sort_rows};

/// What one CPU partition runs.
pub(crate) struct CpuPartitionTask<'task> {
    pub(crate) image: &'task SimulationImage,
    pub(crate) map: &'task PartitionMap,
    pub(crate) config: CpuConfig,
    pub(crate) observation_mode: ObservationMode,
    pub(crate) run_end: u128,
    pub(crate) minimum_lookahead_ns: Option<u64>,
    pub(crate) round_records: bool,
    pub(crate) timing: bool,
    /// The records each cross channel may carry in one round (test-only), and raised floors.
    pub(crate) cross_channel_capacity: Option<u64>,
    pub(crate) capacity_floors: &'task BTreeMap<usize, u64>,
}

pub(crate) enum RunnerEnd {
    Done(Box<PartitionOutcome>, Option<PartitionClock>),
    /// Every partition's capacity faults of the aborted attempt.
    Capacity(Vec<CapacityFault>),
}

/// The cross channels a partition produces: `(source LP, target LP) -> channel`, sorted.
struct CrossChannels {
    entries: Vec<(u64, u64, usize)>,
}

impl CrossChannels {
    fn new(image: &SimulationImage, map: &PartitionMap, me: usize) -> Result<Self, ExecutionError> {
        let owner = |node: NodeId| {
            node_slot(image, node)
                .map(|slot| map.owner(slot))
                .ok_or(ExecutionError::UnknownNode(node))
        };
        let mut entries = Vec::new();
        for (channel, descriptor) in image.channels.iter().enumerate() {
            if owner(descriptor.source)? == me && owner(descriptor.target)? != me {
                entries.push((descriptor.source.0, descriptor.target.0, channel));
            }
        }
        entries.sort_unstable();
        if entries
            .windows(2)
            .any(|pair| (pair[0].0, pair[0].1) == (pair[1].0, pair[1].1))
        {
            return Err(ExecutionError::InvalidPartition(
                "a partitioned run requires one channel per source-target LP pair",
            ));
        }
        Ok(Self { entries })
    }

    fn channel(&self, source: NodeId, target: NodeId) -> Result<usize, ExecutionError> {
        self.entries
            .binary_search_by(|entry| (entry.0, entry.1).cmp(&(source.0, target.0)))
            .map(|index| self.entries[index].2)
            .map_err(|_| ExecutionError::InvalidFrame("a cross-partition event has no channel"))
    }
}

/// Runs one CPU partition to the end, an abort, or a failure.
pub(crate) fn run_cpu_partition(
    task: &CpuPartitionTask<'_>,
    links: &mut PeerLinks,
    mut tap: impl Collect,
) -> Result<RunnerEnd, RunnerError> {
    let me = links.partition();
    let own = |error: ExecutionError| RunnerError::own(0, error.into());
    let setup = (|| {
        if task.image.has_spray() {
            return Err(ExecutionError::InvalidPartition(
                if task.image.has_adaptive() {
                    "partitioned CPU execution does not support Adaptive routing"
                } else {
                    "partitioned CPU execution does not support per-packet spraying"
                },
            ));
        }
        let (shards, placement, seeded_events) = place_static_ownership(
            task.image,
            task.config,
            task.observation_mode,
            true,
            |slot| task.map.owner(slot) == me,
        )?;
        let cross = CrossChannels::new(task.image, task.map, me)?;
        Ok((shards, placement, cross, seeded_events))
    })();
    let (shards, placement, cross, seeded_events) = match setup {
        Ok(setup) => setup,
        Err(error) => {
            links.broadcast_failure(0);
            return Err(own(error));
        }
    };
    let workers = task.config.workers;
    let config = CpuConfig {
        round_records: if task.round_records {
            CpuRoundRecords::PerRound
        } else {
            CpuRoundRecords::Totals
        },
        ..task.config
    };
    let observation_mode = task.observation_mode;

    let outcome = crossbeam::scope(|scope| {
        let (exports_tx, exports) = unbounded();
        let clock = Clock(None);
        let exports_tx = Some(exports_tx);
        let pool = Pool::start(
            scope, shards, &placement, config, clock, exports_tx, &mut tap,
        );
        let mut runner = Runner {
            task,
            me,
            workers,
            placement: &placement,
            cross: &cross,
            inboxes: &pool.inboxes,
            exports: &exports,
            state: coordinator(workers, workers + 1),
            channels: CoordinatorChannels::new(&pool, config, clock, None, ()),
            links,
            exchange: 0,
            spare: Vec::new(),
            frame_buffers: Vec::new(),
        };
        let result = if task.timing {
            runner.drive::<true>(tap)
        } else {
            runner.drive::<false>(tap)
        };
        let exchange = runner.exchange;
        drop(runner);
        match result {
            Ok(mut end) => {
                if let Driven::Done { records, .. } = &mut end {
                    let watched = pool.watched();
                    let watched =
                        watched.map_err(|error| RunnerError::own(exchange, error.into()))?;
                    // The audit after an import: per round, the least time over the workers.
                    for worker in watched {
                        for (record, round) in records.iter_mut().zip(worker) {
                            record.post_import_minimum_ns =
                                earlier(record.post_import_minimum_ns, round.first_ns);
                        }
                    }
                }
                Ok(end)
            }
            Err(Failure::Own(error)) => {
                let error = pool.first_error(error);
                Err(RunnerError::own(exchange, error.into()))
            }
            Err(Failure::Peer) => Err(RunnerError::peer(exchange)),
        }
    });
    let end = match outcome {
        Ok(end) => end?,
        Err(_) => {
            links.broadcast_failure(u64::MAX);
            return Err(own(ExecutionError::WorkerChannelDisconnected));
        }
    };
    Ok(match end {
        Driven::Done {
            lps,
            rounds,
            events,
            cross_records,
            records,
            clock,
        } => {
            let slice = collect_slice(task.image, lps, observation_mode, me).map_err(own)?;
            RunnerEnd::Done(
                Box::new(PartitionOutcome {
                    memory: Default::default(),
                    slice,
                    seeded_events,
                    rounds,
                    events,
                    cross_records,
                    records,
                    relaunches: 0,
                }),
                clock,
            )
        }
        Driven::Capacity(faults) => RunnerEnd::Capacity(faults),
    })
}

enum Driven<'image> {
    Done {
        lps: Vec<CpuLp<'image>>,
        rounds: u64,
        events: u128,
        cross_records: u128,
        records: Vec<PartitionRoundRecord>,
        clock: Option<PartitionClock>,
    },
    Capacity(Vec<CapacityFault>),
}

enum Failure {
    /// This partition failed; its peers have been told.
    Own(ExecutionError),
    /// A peer failed.
    Peer,
}

struct Runner<'run, 'image> {
    task: &'run CpuPartitionTask<'image>,
    me: usize,
    workers: usize,
    placement: &'run StaticPlacement,
    cross: &'run CrossChannels,
    inboxes: &'run [Sender<Batch>],
    exports: &'run Receiver<Batch>,
    state: Coordinator<CpuLp<'image>>,
    channels: CoordinatorChannels<'run, 'image, 'static, ()>,
    links: &'run mut PeerLinks,
    /// The next exchange's index.
    exchange: u64,
    /// Emptied export batches, for the next imports. At most two per worker.
    spare: Vec<Batch>,
    frame_buffers: Vec<Vec<u64>>,
}

impl<'image> Runner<'_, 'image> {
    fn fail(&self, error: ExecutionError) -> Failure {
        self.links.broadcast_failure(self.exchange);
        Failure::Own(error)
    }

    fn drive<const TIMING: bool>(
        &mut self,
        #[cfg_attr(not(feature = "viz"), allow(unused_mut, unused_variables))] mut tap: impl Collect,
    ) -> Result<Driven<'image>, Failure> {
        take_replies(&mut self.state, &mut self.channels).map_err(|error| self.fail(error))?;
        let minimum = self.least_ns();
        let mut frontier = match self.exchange(RoundStatus::Running, minimum, Vec::new(), None)? {
            Exchanged::Continue { frontier_ns, .. } => frontier_ns,
            Exchanged::Capacity(_) => {
                return Err(self.fail(ExecutionError::WorkerChannelDisconnected));
            }
            Exchanged::PeerFailed => return Err(Failure::Peer),
        };

        let mut records = Vec::new();
        let (mut round, mut events_total, mut cross_records) = (0_u64, 0_u128, 0_u128);
        let mut clock = PartitionClock::default();
        let loop_started = (TIMING
            && frontier.is_some_and(|frontier| u128::from(frontier) < self.task.run_end))
        .then(Instant::now);
        let lookahead_ns = self.task.minimum_lookahead_ns;
        while let Some((frontier_ns, exclusive_horizon_ns)) =
            next_horizon(&[frontier], lookahead_ns, self.task.run_end)
        {
            let events_before = self.state.totals.events;
            command_round(
                &mut self.state,
                &mut self.channels,
                frontier_ns,
                exclusive_horizon_ns as u64,
            )
            .map_err(|error| self.fail(error))?;
            let events = (self.state.totals.events - events_before) as u64;
            let minimum = self.least_ns();
            let export_batches = std::mem::take(&mut self.state.batches[self.workers]);
            let exchange_started = TIMING.then(Instant::now);
            let wait_before = clock.exchange_wait_ns;
            let exports = self.collect_exports(export_batches, round)?;
            let (frames, faults) = self.build_frames(&exports, round)?;
            drop(exports);
            #[cfg(feature = "viz")]
            let mut sent = None;
            let frame_records = frames
                .iter()
                .flatten()
                .map(|frame| {
                    let header = frame.header();
                    #[cfg(feature = "viz")]
                    {
                        sent = earlier(sent, header.min_time_ns);
                    }
                    FrameRecord {
                        source: header.source,
                        target: header.target,
                        segments: header.segments,
                        records: header.records,
                        fnv1a64: if self.task.round_records {
                            frame.fnv1a64()
                        } else {
                            0
                        },
                    }
                })
                .collect::<Vec<_>>();
            cross_records += frame_records
                .iter()
                .map(|frame| u128::from(frame.records))
                .sum::<u128>();
            let status = if faults.is_empty() {
                RoundStatus::Running
            } else {
                RoundStatus::Capacity(faults)
            };
            #[cfg(feature = "viz")]
            tap.production(
                round,
                frontier_ns,
                exclusive_horizon_ns,
                events,
                // The frame counts omit messages between LPs on this rank.
                Some(self.channels.sent),
                sent,
            );
            match self.exchange(
                status,
                minimum,
                frames,
                TIMING.then_some(&mut clock.exchange_wait_ns),
            )? {
                Exchanged::Continue {
                    frontier_ns,
                    frames,
                } => {
                    // Continue proves all peers produced this round. A later
                    // import or Finish failure invalidates the entire attempt.
                    #[cfg(feature = "viz")]
                    tap.complete(round);
                    frontier = frontier_ns;
                    self.import(frames, round)?;
                }
                Exchanged::Capacity(faults) => return Ok(Driven::Capacity(faults)),
                Exchanged::PeerFailed => return Err(Failure::Peer),
            }
            if let Some(started) = exchange_started {
                let waited = clock.exchange_wait_ns - wait_before;
                clock.exchange_host_ns += elapsed_ns(started).saturating_sub(waited);
            }
            events_total += u128::from(events);
            if self.task.round_records {
                records.push(PartitionRoundRecord {
                    frontier_ns,
                    exclusive_horizon_ns,
                    events,
                    frames: frame_records,
                    post_import_minimum_ns: None,
                });
            }
            round = round
                .checked_add(1)
                .ok_or_else(|| self.fail(ExecutionError::CounterOverflow(NodeId(0))))?;
        }
        if let Some(started) = loop_started {
            clock.loop_wall_ns = elapsed_ns(started);
        }

        command_all(&mut self.state, &mut self.channels, None).map_err(|error| self.fail(error))?;
        take_replies(&mut self.state, &mut self.channels).map_err(|error| self.fail(error))?;
        Ok(Driven::Done {
            lps: std::mem::take(&mut self.state.lps),
            rounds: round,
            events: events_total,
            cross_records,
            records,
            clock: TIMING.then_some(clock),
        })
    }

    /// The least time that is pending at a worker or was sent in the last round.
    fn least_ns(&self) -> Option<u64> {
        self.state.least_ns.iter().copied().fold(None, earlier)
    }

    fn exchange(
        &mut self,
        status: RoundStatus,
        minimum_ns: Option<u64>,
        frames: Vec<Option<Frame>>,
        wait_ns: Option<&mut u64>,
    ) -> Result<Exchanged, Failure> {
        let exchange = self.exchange;
        self.exchange += 1;
        self.links
            .exchange(exchange, status, minimum_ns, frames, wait_ns)
            .map_err(|error| self.fail(error))
    }

    /// The round's `batches` export batches from the workers, concatenated in arrival order.
    /// Each channel's records sit in one batch in emission order (one producer LP, drained by one
    /// worker), so the order between batches reaches no frame.
    fn collect_exports(
        &mut self,
        batches: u64,
        round: u64,
    ) -> Result<Vec<RemoteEnvelope>, Failure> {
        let mut exports = Vec::new();
        for _ in 0..batches {
            match self.exports.recv() {
                Ok(mut batch) if batch.round == round && batch.side.is_none() => {
                    exports.append(&mut batch.envelopes);
                    if self.spare.len() < 2 * self.workers {
                        self.spare.push(batch);
                    }
                }
                _ => return Err(self.fail(ExecutionError::WorkerChannelDisconnected)),
            }
        }
        Ok(exports)
    }

    /// One frame per other partition (header only when nothing crosses to it), and the channels
    /// whose batch exceeds its capacity.
    fn build_frames(
        &mut self,
        exports: &[RemoteEnvelope],
        round: u64,
    ) -> Result<(Vec<Option<Frame>>, Vec<CapacityFault>), Failure> {
        let partitions = self.task.map.partitions();
        let mut order = Vec::with_capacity(exports.len());
        for (index, envelope) in exports.iter().enumerate() {
            let target = envelope.event.target;
            let slot = node_slot(self.task.image, target)
                .ok_or_else(|| self.fail(ExecutionError::UnknownNode(target)))?;
            let partition = self.task.map.owner(slot);
            if partition == self.me {
                return Err(self.fail(ExecutionError::UnknownNode(target)));
            }
            let channel = self
                .cross
                .channel(envelope.event.key.origin_node, target)
                .map_err(|error| self.fail(error))?;
            order.push((partition, channel, index));
        }
        // Stable: a channel's records keep their emission order.
        order.sort_by_key(|(partition, channel, _)| (*partition, *channel));
        let mut frames = (0..partitions).map(|_| None).collect::<Vec<_>>();
        let mut faults = Vec::new();
        let mut cursor = 0;
        for (target, frame) in frames.iter_mut().enumerate() {
            if target == self.me {
                continue;
            }
            let buffer = self.frame_buffers.pop().unwrap_or_default();
            let mut builder = FrameBuilder::new(round, self.me, target, buffer);
            let mut run = (usize::MAX, 0_u64);
            while let Some(&(partition, channel, index)) = order.get(cursor) {
                if partition != target {
                    break;
                }
                let envelope = exports[index];
                let record = encode_channel_record(envelope.event, envelope.packet)
                    .map_err(|error| self.fail(error))?;
                builder
                    .push(channel, &record)
                    .map_err(|error| self.fail(error))?;
                run = if run.0 == channel {
                    (channel, run.1 + 1)
                } else {
                    (channel, 1)
                };
                let last_of_channel = order
                    .get(cursor + 1)
                    .is_none_or(|next| (next.0, next.1) != (partition, channel));
                if last_of_channel {
                    if let Some(capacity) = self.capacity(channel) {
                        if run.1 > capacity {
                            faults.push(CapacityFault::Channel {
                                channel,
                                records: run.1,
                            });
                        }
                    }
                }
                cursor += 1;
            }
            *frame = Some(builder.finish());
        }
        Ok((frames, faults))
    }

    fn capacity(&self, channel: usize) -> Option<u64> {
        let base = self.task.cross_channel_capacity?;
        Some(
            self.task
                .capacity_floors
                .get(&channel)
                .copied()
                .unwrap_or(0)
                .max(base),
        )
    }

    /// Decodes the frames sent to this partition and hands their records to the owning workers
    /// as one batch per worker, counted in the next command.
    fn import(&mut self, frames: Vec<Frame>, round: u64) -> Result<(), Failure> {
        let mut batches = (0..self.workers).map(|_| None).collect::<Vec<_>>();
        for frame in frames {
            let header = frame.header();
            if header.target != self.me || header.round != round {
                return Err(self.fail(ExecutionError::InvalidFrame(
                    "a frame reached the wrong partition or round",
                )));
            }
            for (channel, records) in frame.segments() {
                let target = self
                    .task
                    .image
                    .channels
                    .get(channel)
                    .map(|descriptor| descriptor.target)
                    .ok_or_else(|| self.fail(ExecutionError::InvalidFrame("unknown channel")))?;
                let (worker, _) = node_slot(self.task.image, target)
                    .and_then(|slot| self.placement.locate(slot))
                    .filter(|(worker, _)| *worker < self.workers)
                    .ok_or_else(|| {
                        self.fail(ExecutionError::InvalidFrame(
                            "a frame names an LP this partition does not own",
                        ))
                    })?;
                let batch: &mut Batch = batches[worker]
                    .get_or_insert_with(|| self.spare.pop().unwrap_or_else(empty_batch));
                for record in records.as_chunks::<CHANNEL_RECORD_WORDS>().0 {
                    let (event, packet) =
                        decode_channel_record(record, target).map_err(|error| self.fail(error))?;
                    batch.envelopes.push(RemoteEnvelope { event, packet });
                }
            }
            self.frame_buffers.push(frame.into_words());
        }
        for (worker, batch) in batches.into_iter().enumerate() {
            let Some(mut batch) = batch else {
                continue;
            };
            batch.round = round;
            self.inboxes[worker]
                .send(batch)
                .map_err(|_| self.fail(ExecutionError::WorkerChannelDisconnected))?;
            self.state.batches[worker] += 1;
        }
        Ok(())
    }
}

use crate::partition::CHANNEL_RECORD_WORDS;

/// The partition's share of the run's complete state.
fn collect_slice(
    image: &SimulationImage,
    lps: Vec<CpuLp<'_>>,
    observation_mode: ObservationMode,
    partition: usize,
) -> Result<RunResultSlice, ExecutionError> {
    let mut gathered = end::gather_lps(image, lps)?;
    sort_rows(&mut gathered.departures);
    sort_rows(&mut gathered.arrivals);
    let mut diagnostics = DiagnosticPlanes {
        tcp_transitions: gathered.tcp_transitions,
        aqm_transitions: gathered.aqm_transitions,
        mechanism_transitions: gathered.mechanism_transitions,
    };
    sort_planes(&mut diagnostics);
    Ok(RunResultSlice {
        partition,
        host_states: gathered
            .host_states
            .into_iter()
            .enumerate()
            .filter_map(|(slot, state)| state.map(|state| (slot, state)))
            .collect(),
        switch_states: gathered
            .switch_states
            .into_iter()
            .enumerate()
            .filter_map(|(slot, state)| state.map(|state| (slot, state)))
            .collect(),
        summary: gathered.summary,
        resident_packets: gathered.resident_packets,
        tcp_segment_ledger: gathered.tcp_segment_ledger,
        observed_packets: gathered.observed_packets.into_values().collect(),
        departures: gathered.departures,
        arrivals: gathered.arrivals,
        diagnostics: (observation_mode == ObservationMode::Full).then_some(diagnostics),
        pending_events: gathered.pending_events,
    })
}
