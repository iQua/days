//! Each CPU partition's runner drives a static worker pool restricted to that partition's LPs.
//!
//! The runner is the pool's coordinator and also its owner of every foreign LP: the placement
//! puts each LP of another partition on owner index `workers`, so a worker's envelopes for it
//! reach the runner as an ordinary owner batch (an export), and the runner hands the round's
//! imports to the workers as ordinary owner batches from source `workers`, counted in the next
//! command's expected batches. The worker loop is unchanged; only messages cross threads.
//!
//! After each round the runner builds one frame per other partition from its exports (by
//! channel, in emission order), exchanges round messages with every other runner, imports the
//! frames it received, and starts the next round at the frontier every runner computed alike.

use std::collections::BTreeMap;
use std::time::Instant;

use super::*;
use crate::partition::codec::{decode_channel_record, encode_channel_record};
use crate::partition::frame::{Frame, FrameBuilder};
use crate::partition::protocol::{CapacityFault, Exchanged, PeerLinks, RoundStatus};
use crate::partition::run::{PartitionOutcome, PartitionRoundRecord, RunnerError, elapsed_ns};
use crate::partition::slice::RunResultSlice;
use crate::partition::{FrameRecord, PartitionClock, PartitionMap};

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
    #[cfg(feature = "viz")] mut tap: impl crate::viz::Collect,
) -> Result<RunnerEnd, RunnerError> {
    let me = links.partition();
    let own = |error: ExecutionError| RunnerError::own(0, error.into());
    let setup = (|| {
        if task.image.has_spray() {
            return Err(ExecutionError::InvalidPartition(
                "partitioned CPU execution does not support per-packet spraying",
            ));
        }
        let (lps, seeded_events) = build_owned_lps(task.image, task.observation_mode, |slot| {
            task.map.owner(slot) == me
        })?;
        let (shards, placement) = place_static_ownership(lps, task.image, task.config, true)?;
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
    let worker_config = CpuConfig {
        round_records: CpuRoundRecords::Totals,
        ..task.config
    };
    let observation_mode = task.observation_mode;

    let outcome = crossbeam::scope(|scope| {
        let (reply_tx, reply_rx) = bounded(workers.saturating_mul(2).max(1));
        let (runner_tx, runner_rx) = unbounded();
        let mut routes = Vec::with_capacity(workers + 1);
        let mut ingresses = Vec::with_capacity(workers);
        for _ in 0..workers {
            let (remote_tx, remote_rx) = unbounded();
            routes.push(StaticOwnerRoute { remote: remote_tx });
            ingresses.push(Some(StaticOwnerIngress { remote: remote_rx }));
        }
        routes.push(StaticOwnerRoute { remote: runner_tx });
        let mut commands = Vec::with_capacity(workers);
        for shard in shards {
            let worker = shard.worker;
            let (command_tx, command_rx) = bounded(1);
            commands.push(command_tx);
            let worker_reply = reply_tx.clone();
            let worker_ingress = ingresses[worker]
                .take()
                .expect("each partition worker owns one ingress receiver");
            let worker_routes = routes.clone();
            let worker_placement = &placement;
            #[cfg(feature = "viz")]
            let drain = tap.worker(worker);
            scope.spawn(move |_| {
                let loop_fn = if shard.hpcc_enabled {
                    owned_worker_loop::<true, false>
                } else {
                    owned_worker_loop::<false, false>
                };
                let outcome = catch_unwind(AssertUnwindSafe(|| {
                    loop_fn(
                        shard,
                        command_rx,
                        worker_ingress,
                        &worker_routes,
                        worker_placement,
                        &worker_reply,
                        worker_config,
                        observation_mode,
                        #[cfg(feature = "viz")]
                        drain,
                    )
                }));
                if outcome.is_err() {
                    let _ = worker_reply.send(OwnedWorkerReply::Failed {
                        error: ExecutionError::WorkerPanicked { worker },
                    });
                }
            });
        }
        drop(reply_tx);
        let ingress = StaticOwnerIngress { remote: runner_rx };
        let mut runner = Runner {
            task,
            me,
            workers,
            placement: &placement,
            cross: &cross,
            routes: &routes,
            ingress: &ingress,
            commands: &commands,
            replies: &reply_rx,
            links,
            exchange: 0,
            import_buffers: (0..workers).map(|_| Vec::new()).collect(),
            frame_buffers: Vec::new(),
        };
        let result = if task.timing {
            runner.drive::<true>(
                #[cfg(feature = "viz")]
                tap,
            )
        } else {
            runner.drive::<false>(
                #[cfg(feature = "viz")]
                tap,
            )
        };
        let exchange = runner.exchange;
        drop(runner);
        drop(commands);
        match result {
            Ok(end) => Ok(end),
            Err(Failure::Own(error)) => {
                let error = drain_owned_worker_errors(&reply_rx, error);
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
    routes: &'run [StaticOwnerRoute],
    ingress: &'run StaticOwnerIngress,
    commands: &'run [Sender<OwnedWorkerCommand>],
    replies: &'run Receiver<OwnedWorkerReply<'image>>,
    links: &'run mut PeerLinks,
    /// The next exchange's index.
    exchange: u64,
    /// Emptied import buffers the workers handed back, at most two per worker.
    import_buffers: Vec<Vec<Vec<RemoteEnvelope>>>,
    frame_buffers: Vec<Vec<u64>>,
}

impl<'image> Runner<'_, 'image> {
    fn fail(&self, error: ExecutionError) -> Failure {
        self.links.broadcast_failure(self.exchange);
        Failure::Own(error)
    }

    fn drive<const TIMING: bool>(
        &mut self,
        #[cfg(feature = "viz")] mut tap: impl crate::viz::Collect,
    ) -> Result<Driven<'image>, Failure> {
        #[cfg(feature = "viz")]
        fn collecting<T: crate::viz::Collect>(_: &T) -> bool {
            T::ENABLED
        }
        let workers = self.workers;
        let mut minimum = None;
        let mut ready = vec![false; workers];
        for _ in 0..workers {
            match receive_owned_reply(self.replies, 0) {
                Ok(OwnedWorkerReply::Ready { worker, minimum_ns }) if !ready[worker] => {
                    ready[worker] = true;
                    minimum = min_time(minimum, minimum_ns);
                }
                Ok(OwnedWorkerReply::Failed { error }) | Err(error) => return Err(self.fail(error)),
                Ok(_) => return Err(self.fail(ExecutionError::WorkerChannelDisconnected)),
            }
        }
        let mut frontier = match self.exchange(RoundStatus::Running, minimum, Vec::new(), None)? {
            Exchanged::Continue { frontier_ns, .. } => frontier_ns,
            Exchanged::Capacity(_) => {
                return Err(self.fail(ExecutionError::WorkerChannelDisconnected));
            }
            Exchanged::PeerFailed => return Err(Failure::Peer),
        };

        let mut expected = vec![0_u64; workers];
        let mut completed = vec![false; workers];
        let mut records = Vec::new();
        let (mut round, mut events_total, mut cross_records) = (0_u64, 0_u128, 0_u128);
        let mut clock = PartitionClock::default();
        let loop_started = (TIMING
            && frontier.is_some_and(|frontier| u128::from(frontier) < self.task.run_end))
        .then(Instant::now);
        while let Some(frontier_ns) = frontier {
            if u128::from(frontier_ns) >= self.task.run_end {
                break;
            }
            let lookahead = self.task.minimum_lookahead_ns;
            let lookahead_end = lookahead.map_or(TIME_AFTER_U64_MAX, |delay| {
                (u128::from(frontier_ns) + u128::from(delay)).min(TIME_AFTER_U64_MAX)
            });
            let exclusive_horizon_ns = self.task.run_end.min(lookahead_end);
            for (worker, command) in self.commands.iter().enumerate() {
                send_command(
                    command,
                    OwnedWorkerCommand::RunRound {
                        exclusive_horizon_ns,
                        #[cfg(feature = "viz")]
                        sample: false,
                        expected_inbound_batches: expected[worker],
                    },
                )
                .map_err(|error| self.fail(error))?;
            }
            expected.fill(0);
            completed.fill(false);
            let (mut minimum, mut events, mut export_batches) = (None, 0_u64, 0_u64);
            #[cfg(feature = "viz")]
            let mut messages = Some(0_u64);
            for _ in 0..workers {
                match receive_owned_reply(self.replies, self.task.config.spin_before_park) {
                    Ok(OwnedWorkerReply::RoundComplete {
                        worker,
                        round: reply_round,
                        executed,
                        outbound_owners,
                        minimum_ns,
                        ..
                    }) if reply_round == round && !completed[worker] => {
                        completed[worker] = true;
                        minimum = min_time(minimum, minimum_ns);
                        // The frame counts omit messages between LPs on this rank.
                        #[cfg(feature = "viz")]
                        if collecting(&tap) {
                            messages = messages.and_then(|sum| match &executed {
                                ExecutedLps::Tally(tally) => sum.checked_add(tally.messages),
                                ExecutedLps::PerLp(lps) => lps
                                    .iter()
                                    .try_fold(sum, |n, lp| n.checked_add(lp.messages_exchanged)),
                            });
                        }
                        let worker_events = match executed {
                            ExecutedLps::Tally(tally) => tally.events,
                            ExecutedLps::PerLp(lps) => {
                                lps.iter().map(|lp| lp.work.events_processed).sum()
                            }
                        };
                        events = events
                            .checked_add(worker_events)
                            .ok_or_else(|| self.fail(ExecutionError::CounterOverflow(NodeId(0))))?;
                        outbound_owners.for_each(|owner| match expected.get_mut(owner) {
                            Some(count) => *count += 1,
                            None => export_batches += 1,
                        });
                    }
                    Ok(OwnedWorkerReply::Failed { error }) | Err(error) => {
                        return Err(self.fail(error));
                    }
                    Ok(_) => return Err(self.fail(ExecutionError::WorkerChannelDisconnected)),
                }
            }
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
                    if collecting(&tap) {
                        // Presence follows the record count, even at u64::MAX.
                        sent = min_time(sent, header.min_time_ns);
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
                messages,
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
                    self.import(frames, round, &mut expected)?;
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

        for (worker, command) in self.commands.iter().enumerate() {
            send_command(
                command,
                OwnedWorkerCommand::Finish {
                    expected_inbound_batches: expected[worker],
                },
            )
            .map_err(|error| self.fail(error))?;
        }
        let mut lps = Vec::new();
        let mut finished = vec![false; workers];
        for _ in 0..workers {
            match receive_owned_reply(self.replies, 0) {
                Ok(OwnedWorkerReply::Finished {
                    worker,
                    lps: worker_lps,
                    #[cfg(feature = "planner-test-hooks")]
                    post_merge_minima,
                    ..
                }) if !finished[worker] => {
                    finished[worker] = true;
                    lps.extend(worker_lps);
                    // The post-import audit: per round, the least over the workers.
                    #[cfg(feature = "planner-test-hooks")]
                    for (record, minimum) in records.iter_mut().zip(post_merge_minima) {
                        record.post_import_minimum_ns =
                            min_time(record.post_import_minimum_ns, minimum);
                    }
                }
                Ok(OwnedWorkerReply::Failed { error }) | Err(error) => {
                    return Err(self.fail(error));
                }
                Ok(_) => return Err(self.fail(ExecutionError::WorkerChannelDisconnected)),
            }
        }
        Ok(Driven::Done {
            lps,
            rounds: round,
            events: events_total,
            cross_records,
            records,
            clock: TIMING.then_some(clock),
        })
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
    /// worker), so the order between batches reaches no frame. Handed-back import buffers are
    /// kept as they arrive.
    fn collect_exports(
        &mut self,
        batches: u64,
        round: u64,
    ) -> Result<Vec<RemoteEnvelope>, Failure> {
        let mut exports = Vec::new();
        let mut received = 0;
        loop {
            // Every message already queued, then (until the round's exports are in) a wait: the
            // handed-back buffers never pile up, even over rounds that export nothing.
            let message = match self.ingress.remote.try_recv() {
                Ok(message) => message,
                Err(TryRecvError::Empty) if received == batches => break,
                Err(TryRecvError::Empty) => self
                    .ingress
                    .remote
                    .recv()
                    .map_err(|_| self.fail(ExecutionError::WorkerChannelDisconnected))?,
                Err(TryRecvError::Disconnected) => {
                    return Err(self.fail(ExecutionError::WorkerChannelDisconnected));
                }
            };
            match message {
                OwnerMessage::Returned { owner, buffer } => {
                    if let Some(kept) = self.import_buffers.get_mut(owner) {
                        if kept.len() < 2 {
                            kept.push(buffer);
                        }
                    }
                }
                OwnerMessage::Batch(batch) if batch.round == round => {
                    let StaticOwnerBatch {
                        source,
                        mut envelopes,
                        ..
                    } = batch;
                    exports.append(&mut envelopes);
                    if let Some(route) = self.routes.get(source) {
                        let _ = route.remote.send(OwnerMessage::Returned {
                            owner: self.workers,
                            buffer: envelopes,
                        });
                    }
                    received += 1;
                }
                OwnerMessage::SprayChoices(_)
                | OwnerMessage::Batch(_)
                | OwnerMessage::Hpcc { .. } => {
                    return Err(self.fail(ExecutionError::WorkerChannelDisconnected));
                }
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
    /// as one batch per worker, counted in the next command's expected batches.
    fn import(
        &mut self,
        frames: Vec<Frame>,
        round: u64,
        expected: &mut [u64],
    ) -> Result<(), Failure> {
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
                let batch: &mut Vec<RemoteEnvelope> = batches[worker]
                    .get_or_insert_with(|| self.import_buffers[worker].pop().unwrap_or_default());
                for record in records.as_chunks::<CHANNEL_RECORD_WORDS>().0 {
                    let (event, packet) =
                        decode_channel_record(record, target).map_err(|error| self.fail(error))?;
                    batch.push(RemoteEnvelope { event, packet });
                }
            }
            self.frame_buffers.push(frame.into_words());
        }
        for (worker, batch) in batches.into_iter().enumerate() {
            let Some(envelopes) = batch else {
                continue;
            };
            self.routes[worker]
                .remote
                .send(OwnerMessage::Batch(StaticOwnerBatch {
                    round,
                    source: self.workers,
                    envelopes,
                }))
                .map_err(|_| self.fail(ExecutionError::WorkerChannelDisconnected))?;
            expected[worker] += 1;
        }
        Ok(())
    }
}

use crate::partition::CHANNEL_RECORD_WORDS;

fn min_time(left: Option<u64>, right: Option<u64>) -> Option<u64> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.min(right)),
        (left, right) => left.or(right),
    }
}

/// The partition's share of the run's complete state.
fn collect_slice(
    image: &SimulationImage,
    lps: Vec<CpuLp<'_>>,
    observation_mode: ObservationMode,
    partition: usize,
) -> Result<RunResultSlice, ExecutionError> {
    let gathered = gather_lps(image, lps)?;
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
        resident_packets: gathered.resident_packets.into_values().collect(),
        tcp_segment_ledger: gathered.tcp_segment_ledger.into_values().collect(),
        observed_packets: gathered.observed_packets.into_values().collect(),
        departures: gathered.departures,
        arrivals: gathered.arrivals,
        diagnostics: (observation_mode == ObservationMode::Full).then_some(DiagnosticPlanes {
            tcp_transitions: gathered.tcp_transitions,
            aqm_transitions: gathered.aqm_transitions,
            mechanism_transitions: gathered.mechanism_transitions,
        }),
        pending_events: gathered.pending_events,
    })
}

/// Checks a CPU kind's configuration for a partitioned run: the static unclassified pool.
pub(crate) fn validate_partition_config(config: CpuConfig) -> Result<(), ExecutionError> {
    validate_config(config)?;
    if config.granularity != ChunkGranularity::Static || config.straggler_threshold_events.is_some()
    {
        return Err(ExecutionError::InvalidPartition(
            "a CPU partition runs the static, unclassified pool",
        ));
    }
    Ok(())
}
