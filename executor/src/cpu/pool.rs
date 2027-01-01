//! The threads, channels and clock of the worker pool, and what a caller may see of a run beside
//! its result: progress, records of the rounds, the viewer. Tests also inject faults here.
//!
//! What a round does is in `rounds`. Aeneas translates that file and not this one.

use super::rounds::{
    Batch, Command, Coordinator, CoordinatorLinks, Inbound, Reply, Report, RoundReply, WorkerLinks,
    coordinate, least_pending, open_worker, work,
};
use super::*;
use crossbeam::thread::{Scope, ScopedJoinHandle};

#[cfg(feature = "viz")]
pub(crate) use crate::viz::{Collect, Drain};
/// Without the viewer, the taps are `()` and nothing calls them.
#[cfg(not(feature = "viz"))]
pub(crate) trait Collect: Send {
    fn worker(&mut self, _worker: usize) -> impl Drain + Send + 'static {}
}
#[cfg(not(feature = "viz"))]
impl Collect for () {}
#[cfg(not(feature = "viz"))]
pub(crate) trait Drain {}
#[cfg(not(feature = "viz"))]
impl Drain for () {}

/// What the viewer adds to a command: the workers show it their processes after this round.
#[cfg(feature = "viz")]
type Request = bool;
#[cfg(not(feature = "viz"))]
type Request = ();
/// What the viewer adds to a reply: the events that the worker sent to other processes.
#[cfg(feature = "viz")]
type Sent = u64;
#[cfg(not(feature = "viz"))]
type Sent = ();

type ToWorker = (Command, Request);
type FromWorker<'image> = Line<(Reply<CpuLp<'image>>, Sent)>;

/// A message with cache lines of its own. The coordinator reads the reply of every worker in every
/// round; where replies share lines, rounds of a few events take up to 30% longer.
#[repr(align(64))]
struct Line<T>(T);

/// Reads zero unless a caller asked for times.
#[derive(Clone, Copy)]
pub(super) struct Clock(pub(super) Option<Instant>);

impl Clock {
    #[inline(always)]
    fn now(&self) -> u64 {
        self.0.map_or(0, elapsed_ns)
    }
}

/// One round of one worker, as a caller that asked for records sees it.
pub(super) struct WatchedRound {
    /// The least pending time at the start of the round.
    pub(super) first_ns: Option<u64>,
    /// The processes that ran.
    ran: Vec<LpRoundWork>,
    sent: u64,
}

/// What a caller asked for beside the simulation. A run without it pays one test per round and per
/// process that runs.
struct Watch {
    worker: usize,
    fault: Option<CpuFaultInjection>,
    sent_bound: Option<usize>,
    rounds: Vec<WatchedRound>,
}

impl Watch {
    fn new(worker: usize, config: CpuConfig) -> Option<Box<Self>> {
        let fault = config
            .fault_injection
            .filter(|fault| fault.worker == worker);
        let sent_bound = config.max_outbox_events_per_lp;
        let records = config.round_records == CpuRoundRecords::PerRound;
        (records || fault.is_some() || sent_bound.is_some()).then(|| {
            Box::new(Self {
                worker,
                fault,
                sent_bound,
                rounds: Vec::new(),
            })
        })
    }

    #[cold]
    fn open(&mut self, first_ns: Option<u64>) {
        self.rounds.push(WatchedRound {
            first_ns,
            ran: Vec::new(),
            sent: 0,
        });
    }

    #[cold]
    fn ran(&mut self, work: LpRoundWork, sent: u64) -> Result<(), ExecutionError> {
        let (worker, round) = (self.worker, self.rounds.len() as u64 - 1);
        if let Some(fault) = self.fault {
            if fault.round == round && work.events_processed > fault.after_events {
                match fault.kind {
                    CpuFaultKind::Failure => {
                        return Err(ExecutionError::WorkerFailed { worker, round });
                    }
                    CpuFaultKind::Panic => panic!("injected CPU worker panic"),
                }
            }
        }
        if let Some(capacity) = self.sent_bound {
            if sent > capacity as u64 {
                let node = work.node;
                return Err(ExecutionError::OutboxCapacityExceeded { node, capacity });
            }
        }
        if let Some(current) = self.rounds.last_mut() {
            current.ran.push(work);
            current.sent += sent;
        }
        Ok(())
    }
}

/// The pause between two polls. The system may have put a thread with work on the core of one that
/// polls, so a waiting thread offers its core once every 128 polls. Without this, a run on a machine
/// with fast and slow cores took up to twice as long.
#[inline(always)]
fn pause(poll: u32) {
    if poll.is_multiple_of(128) {
        std::thread::yield_now();
    } else {
        spin_loop();
    }
}

fn receive_spin_then_park<T>(
    receiver: &Receiver<T>,
    spin_before_park: u32,
) -> Result<T, RecvError> {
    for poll in 1..=spin_before_park {
        match receiver.try_recv() {
            Ok(value) => return Ok(value),
            Err(TryRecvError::Empty) => pause(poll),
            Err(TryRecvError::Disconnected) => return receiver.recv(),
        }
    }
    receiver.recv()
}

/// Clears a merged batch for reuse. A buffer far larger than its batch is cut, so a burst does not
/// pin memory after it.
fn emptied(mut batch: Batch) -> Batch {
    let used = batch.envelopes.len().max(256);
    batch.envelopes.clear();
    if batch.envelopes.capacity() > 16 * used {
        batch.envelopes.shrink_to(8 * used);
    }
    batch
}

struct WorkerChannels<'image, T> {
    commands: Receiver<ToWorker>,
    inbox: Receiver<Batch>,
    /// One route to every worker, and in a partition one more to the runner.
    routes: Vec<Sender<Batch>>,
    replies: Sender<FromWorker<'image>>,
    spin_before_park: u32,
    /// Polls left before this worker parks. Refilled once per round.
    polls: u32,
    clock: Clock,
    watch: Option<Box<Watch>>,
    #[cfg_attr(not(feature = "viz"), allow(dead_code))]
    tap: T,
    #[cfg_attr(not(feature = "viz"), allow(dead_code))]
    request: Request,
    sent: Sent,
}

impl<T: Drain> WorkerChannels<'_, T> {
    #[inline(always)]
    fn commanded(&mut self, (command, request): ToWorker) -> Inbound {
        self.request = request;
        Inbound::Command(command)
    }
}

impl<T: Drain> WorkerLinks for WorkerChannels<'_, T> {
    fn next(&mut self) -> Option<Inbound> {
        loop {
            // A closed inbox cannot happen while this worker holds a route to itself.
            if let Ok(batch) = self.inbox.try_recv() {
                return Some(Inbound::Batch(batch));
            }
            match self.commands.try_recv() {
                Ok(command) => return Some(self.commanded(command)),
                Err(TryRecvError::Empty) => {}
                Err(TryRecvError::Disconnected) => return None,
            }
            if self.polls == 0 {
                break;
            }
            self.polls -= 1;
            pause(self.polls);
        }
        let mut select = Select::new();
        let inbox = select.recv(&self.inbox);
        select.recv(&self.commands);
        let selected = select.select();
        if selected.index() == inbox {
            selected.recv(&self.inbox).ok().map(Inbound::Batch)
        } else {
            let command = selected.recv(&self.commands).ok()?;
            Some(self.commanded(command))
        }
    }

    #[inline(always)]
    fn send(&mut self, owner: usize, batch: Batch) -> bool {
        self.routes[owner].send(batch).is_ok()
    }

    #[inline(always)]
    fn reply(&mut self, reply: RoundReply) -> bool {
        self.polls = self.spin_before_park;
        #[cfg(feature = "viz")]
        self.tap.reply(reply.round);
        let reply = (Reply::Round(reply), std::mem::take(&mut self.sent));
        self.replies.send(Line(reply)).is_ok()
    }

    #[inline(always)]
    fn emptied(&mut self, batch: Batch) -> Batch {
        emptied(batch)
    }

    #[inline(always)]
    fn now(&mut self) -> u64 {
        self.clock.now()
    }

    #[inline(always)]
    fn started(&mut self, first_ns: Option<u64>) {
        #[cfg(feature = "viz")]
        self.tap.root(first_ns);
        if let Some(watch) = &mut self.watch {
            watch.open(first_ns);
        }
    }

    #[inline(always)]
    fn ran(
        &mut self,
        node: NodeId,
        events: u64,
        continuations: u64,
        sent: u64,
    ) -> Result<(), ExecutionError> {
        #[cfg(feature = "viz")]
        {
            self.sent += sent;
        }
        match &mut self.watch {
            Some(watch) => watch.ran(
                LpRoundWork {
                    node,
                    events_processed: events,
                    same_time_continuations: continuations,
                },
                sent,
            ),
            None => Ok(()),
        }
    }

    #[cfg(feature = "viz")]
    #[inline(always)]
    fn tap(&mut self) -> &mut impl Drain {
        &mut self.tap
    }

    #[cfg(feature = "viz")]
    #[inline(always)]
    fn sample<'a, 'b: 'a>(
        &mut self,
        lps: impl Iterator<Item = (NodeDescriptor, &'a TransitionState<'b>)>,
    ) {
        if self.request {
            self.tap.sample(lps);
        }
    }
}

/// What the coordinator keeps of one round for a caller that asked for records.
struct RoundLine {
    first_ns: u64,
    horizon_ns: u64,
    events: u64,
    wall_ns: u64,
}

pub(super) struct CoordinatorChannels<'run, 'image, 'sink, C> {
    commands: &'run [Sender<ToWorker>],
    replies: &'run Receiver<FromWorker<'image>>,
    spin_before_park: u32,
    clock: Clock,
    progress: Option<RoundProgress<'sink>>,
    /// The start of the current round and the rounds before it.
    lines: Option<(Instant, Vec<RoundLine>)>,
    #[cfg_attr(not(feature = "viz"), allow(dead_code))]
    tap: C,
    request: Request,
    /// The events that crossed between processes in this round.
    #[cfg_attr(not(feature = "viz"), allow(dead_code))]
    pub(super) sent: Sent,
    #[cfg(feature = "viz")]
    round: u64,
}

impl<'run, 'image, 'sink, C: Collect> CoordinatorChannels<'run, 'image, 'sink, C> {
    pub(super) fn new(
        pool: &'run Pool<'_, 'image>,
        config: CpuConfig,
        clock: Clock,
        progress: Option<RoundProgress<'sink>>,
        tap: C,
    ) -> Self {
        let records = config.round_records == CpuRoundRecords::PerRound;
        Self {
            commands: &pool.commands,
            replies: &pool.replies,
            spin_before_park: config.spin_before_park,
            clock,
            progress,
            lines: records.then(|| (Instant::now(), Vec::new())),
            tap,
            request: Request::default(),
            sent: Sent::default(),
            #[cfg(feature = "viz")]
            round: 0,
        }
    }
}

impl<'image, C: Collect> CoordinatorLinks<CpuLp<'image>>
    for CoordinatorChannels<'_, 'image, '_, C>
{
    #[inline(always)]
    fn command(&mut self, worker: usize, command: Command) -> bool {
        if worker == 0 {
            if let Some((started, _)) = &mut self.lines {
                *started = Instant::now();
            }
            #[cfg(feature = "viz")]
            {
                self.sent = 0;
                let runs = matches!(command, Command::Run { .. });
                self.request = runs && self.tap.request(Instant::now());
            }
        }
        let sent = self.commands[worker].send((command, self.request)).is_ok();
        #[cfg(feature = "viz")]
        if worker + 1 == self.commands.len() {
            self.tap.flush();
        }
        sent
    }

    #[inline(always)]
    fn next(&mut self) -> Option<Reply<CpuLp<'image>>> {
        let replied = receive_spin_then_park(self.replies, self.spin_before_park);
        let Line((reply, _sent)) = replied.ok()?;
        #[cfg(feature = "viz")]
        {
            self.sent += _sent;
        }
        Some(reply)
    }

    fn completed(&mut self, first_ns: u64, horizon_ns: u64, events: u64) {
        if let Some(progress) = &mut self.progress {
            progress.completed(u128::from(horizon_ns), events);
        }
        if let Some((started, lines)) = &mut self.lines {
            lines.push(RoundLine {
                first_ns,
                horizon_ns,
                events,
                wall_ns: elapsed_ns(*started),
            });
        }
        #[cfg(feature = "viz")]
        {
            let horizon_ns = u128::from(horizon_ns);
            self.tap.completed();
            self.tap
                .merged(self.round, first_ns, horizon_ns, events, self.sent);
            self.round += 1;
        }
    }

    #[inline(always)]
    fn now(&mut self) -> u64 {
        self.clock.now()
    }
}

/// The whole life of one worker. Its last message is its report or the error that ended it.
fn worker_thread<'image, T: Drain>(
    shard: WorkerShard<'image>,
    placement: &StaticPlacement,
    mut channels: WorkerChannels<'image, T>,
) -> Vec<WatchedRound> {
    let worker = shard.worker;
    let (hpcc, spray) = (shard.hpcc_enabled, shard.image.spray.is_some());
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        #[cfg(target_os = "linux")]
        if let Some(cpu) = shard.cpu {
            pin::bind(cpu)?;
        }
        let mut lps = start::build_owned_lps(shard.image, shard.observation_mode, shard.shares)?;
        // Opening rebuilt the packet store here. Only the event queue and pins still
        // use the coordinator's memory. Replace them one process at a time.
        for (i, lp) in lps.iter_mut().enumerate() {
            debug_assert_eq!(placement.locate(lp.lp_slot), Some((worker, i)));
            lp.futures = lp.futures.clone();
            lp.pinned_packets = lp.pinned_packets.clone();
        }
        let mut state = open_worker(worker, channels.routes.len(), lps)?;
        let least_ns = least_pending(&mut state);
        // The rounds are counted, not the entry of every process before them.
        state.counters.probes = 0;
        let ready = Reply::Ready { worker, least_ns };
        let _ = channels.replies.send(Line((ready, Sent::default())));
        // Select once for the life of the worker. Validation refuses HPCC with spraying.
        let run = match (hpcc, spray, shard.port_options) {
            (true, _, true) => work::<true, false, true, _, _>,
            (true, _, false) => work::<true, false, false, _, _>,
            (false, true, true) => work::<false, true, true, _, _>,
            (false, true, false) => work::<false, true, false, _, _>,
            (false, false, true) => work::<false, false, true, _, _>,
            (false, false, false) => work::<false, false, false, _, _>,
        };
        run(&mut state, placement, &mut channels)?;
        #[cfg(feature = "viz")]
        channels
            .tap
            .sample(state.lps.iter().map(|lp| (lp.node, &lp.transitions)));
        state.counters.envelopes = state.outgoing.envelopes;
        Ok(Report {
            worker,
            lps: state.lps,
            counters: state.counters,
        })
    }));
    let failed = |error| Line((Reply::Failed(Box::new(error)), Sent::default()));
    let last = match outcome {
        Ok(Ok(report)) => Line((Reply::Finished(Box::new(report)), Sent::default())),
        Ok(Err(error)) => failed(error),
        Err(_) => {
            // An injected panic also tests that its own report wins over a disconnect.
            if channels
                .watch
                .as_ref()
                .is_some_and(|watch| watch.fault.is_some())
            {
                let disconnected = failed(ExecutionError::WorkerChannelDisconnected);
                let _ = channels.replies.send(disconnected);
            }
            failed(ExecutionError::WorkerPanicked { worker })
        }
    };
    let _ = channels.replies.send(last);
    channels.watch.map_or_else(Vec::new, |watch| watch.rounds)
}

/// The worker threads of a run and the ends of their channels.
pub(super) struct Pool<'scope, 'image> {
    commands: Vec<Sender<ToWorker>>,
    replies: Receiver<FromWorker<'image>>,
    /// The inboxes of the workers. Only the runner of a partition sends to them from outside.
    pub(super) inboxes: Vec<Sender<Batch>>,
    threads: Vec<ScopedJoinHandle<'scope, Vec<WatchedRound>>>,
}

impl<'scope, 'image> Pool<'scope, 'image> {
    /// Starts one thread for every shard. `exports` takes what a partition sends to others.
    pub(super) fn start<'env>(
        scope: &'scope Scope<'env>,
        shards: Vec<WorkerShard<'image>>,
        placement: &'env StaticPlacement,
        config: CpuConfig,
        clock: Clock,
        exports: Option<Sender<Batch>>,
        tap: &mut impl Collect,
    ) -> Self
    where
        'image: 'env,
    {
        let workers = shards.len();
        let (reply_tx, replies) = bounded(workers.saturating_mul(2).max(1));
        let (inboxes, receivers): (Vec<_>, Vec<_>) = (0..workers).map(|_| unbounded()).unzip();
        let mut commands = Vec::with_capacity(workers);
        let mut threads = Vec::with_capacity(workers);
        for (shard, inbox) in shards.into_iter().zip(receivers) {
            let (command_tx, command_rx) = bounded(1);
            commands.push(command_tx);
            let routes: Vec<_> = inboxes.iter().cloned().chain(exports.clone()).collect();
            let channels = WorkerChannels {
                commands: command_rx,
                inbox,
                routes,
                replies: reply_tx.clone(),
                spin_before_park: config.spin_before_park,
                polls: config.spin_before_park,
                clock,
                watch: Watch::new(shard.worker, config),
                tap: tap.worker(shard.worker),
                request: Request::default(),
                sent: Sent::default(),
            };
            threads.push(scope.spawn(move |_| worker_thread(shard, placement, channels)));
        }
        Self {
            commands,
            replies,
            inboxes,
            threads,
        }
    }

    /// The error that explains a failed run best. Waits until every worker has ended.
    pub(super) fn first_error(self, initial: ExecutionError) -> ExecutionError {
        drop(self.commands);
        let mut selected = initial;
        while let Ok(Line((reply, _))) = self.replies.recv() {
            if let Reply::Failed(error) = reply {
                selected = prefer_worker_error(selected, *error);
            }
        }
        selected
    }

    /// What the workers kept of their rounds. They have sent their last messages.
    pub(super) fn watched(self) -> Result<Vec<Vec<WatchedRound>>, ExecutionError> {
        let lost = |_| ExecutionError::WorkerChannelDisconnected;
        let threads = self.threads.into_iter();
        threads.map(|thread| thread.join().map_err(lost)).collect()
    }
}

/// The state of a coordinator before the first round. The owners are its workers and, in a
/// partition, the runner.
pub(super) fn coordinator<'image>(workers: usize, owners: usize) -> Coordinator<CpuLp<'image>> {
    Coordinator {
        least_ns: vec![None; workers],
        batches: vec![0; owners],
        replied: vec![false; workers],
        round: 0,
        before_ns: None,
        events: 0,
        active: 0,
        lps: Vec::new(),
        totals: CpuRunTotals::default(),
    }
}

/// Runs the shards to `run_end` on one thread each. This thread coordinates.
#[allow(clippy::too_many_arguments)]
pub(super) fn run<'image>(
    image: &'image SimulationImage,
    config: CpuConfig,
    run_end: u128,
    lookahead_ns: Option<u64>,
    shards: Vec<WorkerShard<'image>>,
    placement: &StaticPlacement,
    observation_mode: ObservationMode,
    progress: Option<RoundProgress<'_>>,
    mut tap: impl Collect,
) -> Result<CpuRun, ExecutionError> {
    let workers = config.workers;
    #[cfg(target_os = "linux")]
    let mut shards = shards;
    #[cfg(target_os = "linux")]
    let pin_workers = pin::assign(config.pin_workers, &mut shards)?;
    #[cfg(not(target_os = "linux"))]
    let pin_workers = false;
    let clock = Clock(config.timings.then(Instant::now));
    crossbeam::scope(|scope| {
        let pool = Pool::start(scope, shards, placement, config, clock, None, &mut tap);
        let mut state = coordinator(workers, workers);
        let mut channels = CoordinatorChannels::new(&pool, config, clock, progress, tap);
        let result = coordinate(&mut state, &mut channels, lookahead_ns, run_end);
        let lines = channels.lines;
        if let Err(error) = result {
            return Err(pool.first_error(error));
        }
        let watched = pool.watched()?;
        let mut totals = state.totals;
        let crossings = u128::from(totals.rounds) * workers as u128;
        totals.worker_wake_messages = crossings;
        totals.worker_completion_messages = crossings;
        totals.pool_messages = 2 * crossings + totals.owner_delivery_messages;
        totals.worker_idle_ns =
            (totals.round_wall_time_ns * workers as u128).saturating_sub(totals.worker_busy_ns);
        Ok(CpuRun {
            pin_workers,
            result: end::assemble_result(image, state.lps, observation_mode)?,
            totals,
            rounds: lines.map(|(_, lines)| round_records(lines, watched)),
        })
    })
    .map_err(|_| ExecutionError::WorkerChannelDisconnected)?
}

/// Joins what the coordinator and the workers kept of each round.
fn round_records(lines: Vec<RoundLine>, workers: Vec<Vec<WatchedRound>>) -> Vec<CpuRoundMetrics> {
    let mut workers: Vec<_> = workers.into_iter().map(Vec::into_iter).collect();
    let mut before_ns = None;
    let join = |line: RoundLine| {
        let (mut lp_work, mut sent) = (Vec::new(), 0);
        for round in workers.iter_mut().filter_map(Iterator::next) {
            lp_work.extend(round.ran);
            sent += round.sent;
        }
        lp_work.sort_unstable_by_key(|work| work.node);
        let most = lp_work.iter().map(|work| work.events_processed).max();
        let advance_ns =
            line.horizon_ns - before_ns.replace(line.horizon_ns).unwrap_or(line.first_ns);
        CpuRoundMetrics {
            semantic: RoundMetrics {
                frontier_ns: line.first_ns,
                exclusive_horizon_ns: u128::from(line.horizon_ns),
                horizon_advance_ns: u128::from(advance_ns),
                events_processed: line.events,
                active_lp_count: lp_work.len(),
                parallel_efficiency: efficiency_of(
                    u128::from(line.events),
                    most.unwrap_or(0),
                    lp_work.len(),
                ),
                lp_work,
                messages_exchanged: sent,
            },
            round_wall_time_ns: line.wall_ns,
        }
    };
    lines.into_iter().map(join).collect()
}

#[cfg(test)]
#[test]
fn an_emptied_batch_keeps_its_buffer_unless_far_larger_than_the_batch() {
    let image = super::target_interleaved_outbox_image();
    let envelope = RemoteEnvelope {
        event: image.initial_events[0],
        packet: image.initial_packets[0],
    };
    // (envelopes, capacity before, least and most capacity after)
    for (length, capacity, least, most) in [
        (1_000, 10_000, 10_000, 10_000),
        (1_000, 40_000, 8_000, 16_000),
        (1, 4_000, 4_000, 4_000),
        (1, 10_000, 2_048, 4_096),
    ] {
        let mut batch = rounds::empty_batch();
        batch.envelopes.reserve_exact(capacity);
        batch.envelopes.resize(length, envelope);
        let kept = emptied(batch).envelopes;
        assert!(kept.is_empty());
        assert!(
            (least..=most).contains(&kept.capacity()),
            "{length} envelopes in a buffer for {capacity} left one for {}",
            kept.capacity()
        );
    }
}

#[cfg(test)]
#[test]
fn messages_keep_their_size() {
    assert!(size_of::<Batch>() <= 40);
    assert_eq!(size_of::<FromWorker<'static>>(), 64);
    assert_eq!(align_of::<FromWorker<'static>>(), 64);
}

#[cfg(all(test, not(feature = "viz")))]
#[test]
fn plain_workers_skip_optional_port_dispatches() {
    struct Counts(Sender<(u64, u64, u64)>);
    struct WorkerCounts(Sender<(u64, u64, u64)>);
    impl Collect for Counts {
        fn worker(&mut self, _: usize) -> impl Drain + Send + 'static {
            WorkerCounts(self.0.clone())
        }
    }
    impl Drain for WorkerCounts {}
    impl Drop for WorkerCounts {
        fn drop(&mut self) {
            let (total, enabled) = crate::scalar::PORT_DISPATCHES.get();
            let checks = crate::scalar::REPLY_CHECKS.get();
            let _ = self.0.send((total, enabled, checks));
        }
    }

    let (send, receive) = unbounded();
    let image = super::target_interleaved_outbox_image();
    let config = CpuConfig {
        workers: 2,
        ..CpuConfig::default()
    };
    let run = run_tapped(
        &image,
        None,
        config,
        ObservationMode::Summary,
        None,
        Counts(send),
    )
    .unwrap();
    let counts: Vec<_> = receive.iter().collect();
    assert_eq!(counts.len(), config.workers);
    assert!(run.totals.events > 0);
    assert_eq!(
        counts.iter().map(|c| u128::from(c.0)).sum::<u128>(),
        run.totals.events
    );
    assert_eq!(counts.iter().map(|c| c.1).sum::<u64>(), 0);
    assert_eq!(counts.iter().map(|c| c.2).sum::<u64>(), 0);
}

#[cfg(test)]
#[test]
fn a_worker_that_cannot_open_a_process_stops_the_pool() {
    struct Workers<'a>(&'a mut usize);
    impl Collect for Workers<'_> {
        fn worker(&mut self, _: usize) -> impl Drain + Send + 'static {
            *self.0 += 1;
        }
    }

    let mut image = super::target_interleaved_outbox_image();
    image.initial_packets[0].size_bytes = u64::MAX;
    image.switch_states[0].queues[0]
        .queue
        .extend(image.initial_packets.iter().map(|p| p.id));
    let config = CpuConfig {
        workers: 3,
        ..CpuConfig::default()
    };
    let mut started = 0;
    let result = run_tapped(
        &image,
        None,
        config,
        ObservationMode::Summary,
        None,
        Workers(&mut started),
    );
    assert_eq!(started, config.workers);
    assert!(matches!(result, Err(ExecutionError::CounterOverflow(_))));
}
