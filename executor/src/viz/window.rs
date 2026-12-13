//! Sample only owner state already maintained by the ordinary CPU executor.
use std::time::Instant;

/// Completed bytes are a delta. All other values are gauges at the right cut.
/// A group sums completed bytes, takes both queue maxima and ORs the masks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WindowSample {
    pub completed_bytes: u128,
    pub wait: u128,
    pub waiting: u64,
    pub in_service: u8,
    pub paused: u8,
}

#[derive(Clone, Debug)]
pub struct WindowRecord {
    pub attempt: u32,
    pub first: u64,
    pub next: u64,
    pub f: u64,
    pub h: u128,
    pub events: u128,
    pub messages: u128,
    /// Scheduled intermediate cuts coalesced because no buffer was free.
    pub skipped: u64,
    pub digest: u64,
    pub rows: Vec<WindowSample>,
    pub completed: Instant,
}

/// DVIZ2 hashes the unpadded window body, excluding the digest itself.
#[allow(clippy::too_many_arguments)]
pub fn window_digest(
    mut seed: u64,
    first: u64,
    next: u64,
    f: u64,
    h: u128,
    events: u128,
    messages: u128,
    skipped: u64,
    rows: &[WindowSample],
) -> u64 {
    let mut add = |bytes: &[u8]| {
        for &b in bytes {
            seed = (seed ^ u64::from(b)).wrapping_mul(0x100000001b3);
        }
    };
    add(&first.to_le_bytes());
    add(&next.to_le_bytes());
    add(&f.to_le_bytes());
    add(&h.to_le_bytes());
    add(&events.to_le_bytes());
    add(&messages.to_le_bytes());
    add(&skipped.to_le_bytes());
    for row in rows {
        add(&row.completed_bytes.to_le_bytes());
        add(&row.wait.to_le_bytes());
        add(&row.waiting.to_le_bytes());
        add(&[row.in_service, row.paused]);
    }
    seed
}

use super::{Collect, Drain, Reply, Storage, VizObserver, filled, mask, storage};
use crate::scalar::TransitionState;
use crate::{CpuConfig, CpuRun, ExecutionError, LinkId, NodeDescriptor, NodeKind, SimulationImage};
use std::sync::Arc;
use std::time::Duration;

type Samples = Vec<(LinkId, WindowSample)>;
struct Owner(Arc<Vec<Reply<Samples>>>, usize);

// All event hooks are the ordinary Drain defaults. Workers read their own
// state only when requested, before the existing completion or Finish reply.
impl Drain for Owner {
    fn sample<'a, 'b: 'a>(
        &mut self,
        owners: impl Iterator<Item = (NodeDescriptor, &'a TransitionState<'b>)>,
    ) {
        self.0[self.1].with(|rows| {
            rows.clear();
            rows.extend(owners.filter_map(|(node, state)| sample(node, state)));
        });
    }
}

fn sample(node: NodeDescriptor, state: &TransitionState<'_>) -> Option<(LinkId, WindowSample)> {
    let (link, wait, waiting, service, paused) = match node.kind {
        NodeKind::Host => {
            let host = state.host_state_ref(node).ok()?;
            let wait = host.queue.iter().try_fold(0u128, |bytes, &id| {
                Some(bytes + u128::from(state.packet_descriptor(id).ok()?.size_bytes))
            })?;
            (
                host.egress_link,
                wait,
                host.queue.len(),
                host.in_service,
                host.pfc
                    .as_ref()
                    .map_or(0, |p| mask(&p.paused_by_controller)),
            )
        }
        NodeKind::Switch => {
            let q = state.switch_state_ref(node).ok()?.queues.first()?;
            (
                q.egress_link?,
                u128::from(state.viz_wait()),
                q.queue.len(),
                q.in_service,
                q.pfc.as_ref().map_or(0, |p| mask(&p.paused_by_controller)),
            )
        }
    };
    Some((
        link,
        WindowSample {
            completed_bytes: state.viz_departed(),
            wait,
            waiting: waiting as u64,
            in_service: u8::from(service.is_some()),
            paused,
        },
    ))
}

struct Windows<'a> {
    observer: &'a mut VizObserver,
    owners: Arc<Vec<Reply<Samples>>>,
    links: Vec<LinkId>,
    previous: Vec<u128>,
    last: Option<Instant>,
    requested: bool,
    missed: bool,
    pending: WindowRecord,
}

pub(super) fn run(
    image: &SimulationImage,
    cut: Option<u64>,
    config: CpuConfig,
    observer: &mut VizObserver,
) -> Result<CpuRun, ExecutionError> {
    let Some(mut windows) = Windows::new(image, cut, config.workers, observer) else {
        observer.invalidate(3);
        return crate::run_cpu(image, cut, config);
    };
    let result = crate::cpu::observed(image, cut, config, &mut windows);
    if result.is_err() {
        windows.observer.invalidate(2);
    } else if windows.pending.first < windows.pending.next {
        windows.publish(true);
    }
    result
}

impl Windows<'_> {
    fn new<'a>(
        image: &SimulationImage,
        cut: Option<u64>,
        workers: usize,
        observer: &'a mut VizObserver,
    ) -> Option<Windows<'a>> {
        let n = image.host_states.len().checked_add(
            image
                .switch_states
                .iter()
                .filter(|s| s.queues.first().is_some_and(|q| q.egress_link.is_some()))
                .count(),
        )?;
        let mut bytes = Storage(observer.storage(n, 0)?);
        bytes.add::<LinkId>(n)?;
        bytes.add::<u128>(n)?;
        bytes.add::<(Vec<Reply<Samples>>, usize, usize)>(1)?;
        bytes.add::<(Reply<Samples>, Samples, Owner)>(workers)?;
        bytes.add::<(LinkId, WindowSample)>(n.checked_mul(workers)?)?;
        if bytes.0 > observer.headroom || bytes.0 > storage::available()? {
            return None;
        }
        let mut links = Vec::new();
        links.try_reserve_exact(n).ok()?;
        links.extend(image.host_states.iter().map(|h| h.egress_link));
        links.extend(
            image
                .switch_states
                .iter()
                .filter_map(|s| s.queues.first()?.egress_link),
        );
        links.sort_unstable();
        let previous = filled(n, 0)?;
        let mut owners = Vec::new();
        owners.try_reserve_exact(workers).ok()?;
        for _ in 0..workers {
            let mut samples = Vec::new();
            samples.try_reserve_exact(n).ok()?;
            owners.push(Reply::new(samples)?);
        }
        let l = image
            .channels
            .iter()
            .map(|c| c.min_delay_ns)
            .min()
            .unwrap_or(0);
        let end = (u128::from(image.stop_time_ns) + 1).min(cut.map_or(1 << 64, u128::from));
        if !observer.begin(0, &links, l, end, 0) {
            return None;
        }
        Some(Windows {
            observer,
            owners: Arc::new(owners),
            links,
            previous,
            last: None,
            requested: false,
            missed: false,
            pending: WindowRecord {
                attempt: 0,
                first: 0,
                next: 0,
                f: 0,
                h: 0,
                events: 0,
                messages: 0,
                skipped: 0,
                digest: 0,
                rows: Vec::new(),
                completed: Instant::now(),
            },
        })
    }

    fn publish(&mut self, terminal: bool) {
        let Some(mut rows) = self.observer.window_buffer(terminal) else {
            self.missed = true;
            return;
        };
        rows.fill(WindowSample::default());
        let mut count = 0;
        for owner in self.owners.iter() {
            owner.with(|samples| {
                for &(link, s) in samples.iter() {
                    let Ok(i) = self.links.binary_search(&link) else {
                        continue;
                    };
                    let row = &mut rows[self.observer.group(i)];
                    row.completed_bytes += s.completed_bytes;
                    row.wait = row.wait.max(s.wait);
                    row.waiting = row.waiting.max(s.waiting);
                    row.paused |= s.paused;
                    row.in_service |= s.in_service;
                    count += 1;
                }
            });
        }
        if count != self.links.len() {
            self.observer.invalidate(3);
            return;
        }
        for (row, previous) in rows.iter_mut().zip(&mut self.previous) {
            let total = row.completed_bytes;
            row.completed_bytes -= *previous;
            *previous = total;
        }
        let w = &mut self.pending;
        self.observer.publish_window(WindowRecord {
            rows,
            completed: Instant::now(),
            ..*w
        });
        w.first = w.next;
        w.events = 0;
        w.messages = 0;
        w.skipped = 0;
    }
}

impl Collect for &mut Windows<'_> {
    const ENABLED: bool = true;
    fn worker(&mut self, worker: usize) -> impl Drain + Send + 'static {
        Owner(self.owners.clone(), worker)
    }
    fn request(&mut self, now: Instant) -> bool {
        self.requested = self
            .last
            .is_none_or(|last| now.duration_since(last) >= Duration::from_millis(33));
        if self.requested {
            self.last = Some(now);
        }
        self.requested
    }
    fn merged(&mut self, round: u64, f: u64, h: u128, events: u64, messages: u64) {
        let w = &mut self.pending;
        if w.first == round {
            w.f = f;
        }
        w.next = round + 1;
        w.h = h;
        w.events += u128::from(events);
        w.messages += u128::from(messages);
        // Count a skipped cut only when it becomes interior. Finish can
        // publish the last cut from reserved credit even under backpressure.
        w.skipped += u64::from(std::mem::take(&mut self.missed));
        if self.requested {
            self.publish(false);
        }
    }
}

#[test]
fn cadence_and_reserved_finish_cover_full_ring_without_a_sleep() {
    use super::Record;
    let mut image = crate::safe_horizon::tests::idle_cost_image(0, 10);
    image.host_states[1].egress_link = LinkId(1);
    let (tap, mut rx) = VizObserver::with_slots(vec![vec![0, 1]], 1);
    let mut tap = tap.with_windows().with_host_headroom(1 << 20);
    let mut windows = &mut Windows::new(&image, None, 1, &mut tap).unwrap();
    let start = Instant::now();
    for (round, ms, requested) in [
        (0, 0, true),
        (1, 32, false),
        (2, 33, true),
        (3, 66, true),
        (4, 67, false),
    ] {
        assert_eq!(
            windows.request(start + Duration::from_millis(ms)),
            requested
        );
        if requested || round == 4 {
            windows.owners[0].with(|samples| {
                samples.clear();
                for i in 0..2 {
                    samples.push((
                        LinkId(i),
                        WindowSample {
                            completed_bytes: u128::from(round + 1),
                            waiting: u64::from(i + 1),
                            wait: u128::from(20 - i),
                            in_service: i as u8,
                            paused: 1 << i,
                        },
                    ));
                }
            });
        }
        windows.merged(round, round, u128::from(round) + 1, 2, 1);
    }
    windows.publish(true);
    assert!(matches!(rx.try_recv(), Some(Record::Start { .. })));
    let Some(Record::Window(a)) = rx.try_recv() else {
        panic!("missing first window")
    };
    assert_eq!((a.first, a.next, a.rows[0].completed_bytes), (0, 1, 2));
    let Some(Record::Window(b)) = rx.try_recv() else {
        panic!("missing reserved Finish")
    };
    assert_eq!(
        (b.first, b.next, b.f, b.h, b.events, b.messages, b.skipped),
        (1, 5, 1, 5, 8, 4, 2)
    );
    assert_eq!(
        b.rows,
        [WindowSample {
            completed_bytes: 8,
            waiting: 2,
            wait: 20,
            in_service: 1,
            paused: 3
        }]
    );
    assert!(rx.try_recv().is_none());
}
