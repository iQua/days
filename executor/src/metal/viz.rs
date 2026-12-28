//! Direct Metal Summary observation. Exact v1 uses the build-assembled observed
//! library and an extended LP plane. Coarse v2 reuses the ordinary pipelines
//! with a standalone Summary finalize kernel and four trailing control words.
use super::*;
use crate::viz::{VizObserver, WindowRecord, WindowSample};
use objc2_metal::MTLResource;

static OBSERVED: PipelineCache = [const { Mutex::new(None) }; 32];
static WINDOW_DIRECT: PipelineCache = [const { Mutex::new(None) }; 32];

pub(super) fn compile(
    device: &ProtocolObject<dyn MTLDevice>,
    observed: bool,
    credit: bool,
    selective: bool,
    spray: bool,
    swift: bool,
    hpcc: bool,
) -> Result<Retained<ProtocolObject<dyn MTLLibrary>>, MetalError> {
    if !observed {
        return compile_library(
            device,
            LibraryKind::Ordinary,
            credit,
            selective,
            spray,
            swift,
            hpcc,
        );
    }
    let source = include_str!(concat!(env!("OUT_DIR"), "/observed_metal_kernels.metal"));
    let mut prefix = String::new();
    if credit {
        prefix.push_str("#define DAYS_CREDIT 1\n");
    }
    if selective {
        prefix.push_str("#define DAYS_SELECTIVE 1\n");
    }
    if spray {
        prefix.push_str("#define DAYS_SPRAY 1\n");
    }
    if swift {
        prefix.push_str("#define DAYS_SWIFT 1\n");
    }
    if hpcc {
        prefix.push_str("#define DAYS_HPCC 1\n");
    }
    let active_source;
    let source = if prefix.is_empty() {
        source
    } else {
        active_source = format!("{prefix}{source}");
        &active_source
    };
    device
        .newLibraryWithSource_options_error(&NSString::from_str(source), None)
        .map_err(|error| {
            MetalError::Unavailable(format!("observed MSL: {}", error.localizedDescription()))
        })
}

fn observed(
    credit: bool,
    selective: bool,
    spray: bool,
    swift: bool,
    hpcc: bool,
) -> Result<Arc<DirectMetal>, MetalError> {
    let selective = selective || spray;
    let mut cached = OBSERVED[pipeline_cache_slot(credit, selective, spray, swift, hpcc)]
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let direct = match cached.as_ref() {
        Some(direct) => direct.clone(),
        None => {
            let direct = Arc::new(DirectMetal::new(
                credit,
                selective,
                spray,
                swift,
                hpcc,
                LibraryKind::Observed,
            )?);
            *cached = Some(direct.clone());
            direct
        }
    };
    Ok(direct)
}

fn window_direct(
    credit: bool,
    selective: bool,
    spray: bool,
    swift: bool,
    hpcc: bool,
) -> Result<Arc<DirectMetal>, MetalError> {
    let selective = selective || spray;
    let mut cached = WINDOW_DIRECT[pipeline_cache_slot(credit, selective, spray, swift, hpcc)]
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Some(direct) = cached.as_ref() {
        return Ok(direct.clone());
    }
    let ordinary =
        MetalExecutor::cached(credit, selective, spray, swift, hpcc, LibraryKind::Ordinary)?.direct;
    let library = ordinary
        .device
        .newLibraryWithSource_options_error(&NSString::from_str(include_str!("window.metal")), None)
        .map_err(|error| {
            MetalError::Unavailable(format!("window MSL: {}", error.localizedDescription()))
        })?;
    let finalize = create_pipeline(&ordinary.device, &library, MetalKernel::Finalize, None)?;
    let mut pipelines = ordinary.pipelines.clone();
    pipelines[MetalKernel::Finalize as usize] = finalize;
    let direct = DirectMetal {
        device: ordinary.device.clone(),
        queue: ordinary.queue.clone(),
        initialization_timings: ordinary.initialization_timings,
        pipelines,
        hpcc_table: ordinary.hpcc_table.clone(),
    };
    direct.check_limits(None, None)?;
    let direct = Arc::new(direct);
    *cached = Some(direct.clone());
    Ok(direct)
}

pub(crate) fn run(
    image: &SimulationImage,
    cut: Option<u64>,
    config: MetalConfig,
    tap: &mut VizObserver,
) -> Result<MetalRun, MetalError> {
    let mut session = Session {
        tap,
        attempt: 0,
        seed: 0,
        shape: None,
        senders: Vec::new(),
        previous: Vec::new(),
        success: false,
    };
    if session.tap.metal_budget().unwrap_or(0) == 0 {
        session.tap.invalidate(3);
        return run_metal(image, cut, config);
    }
    let device = MTLCreateSystemDefaultDevice()
        .ok_or_else(|| MetalError::Unavailable("system default device is unavailable".into()))?;
    check_gpu_family(&device)?;
    let result = MetalExecutor::run_with_observations_mode(
        Driver {
            device: &device,
            pipelines: None,
            session: Some(&mut session),
        },
        image,
        cut,
        config,
        ObservationMode::Summary,
        &CapacityWarmStart::default(),
        None,
    );
    session.success = result.is_ok();
    result
}

struct Session<'a> {
    tap: &'a mut VizObserver,
    attempt: u32,
    seed: u64,
    shape: Option<Shape>,
    senders: Vec<u32>,
    previous: Vec<u128>,
    success: bool,
}

impl Drop for Session<'_> {
    fn drop(&mut self) {
        if !self.success {
            self.tap.invalidate(2);
        }
    }
}

const LP: usize = 18;
const OWNER: usize = 11;
const HEADER: usize = 6;
const ROW: usize = 4;
const SLOTS: usize = MAX_ENCODED_PAIRS_PER_WAVE;
const PARAM_LOOKAHEAD: usize = 9;
const CONTROL_HORIZON_LO: usize = 5;
const CONTROL_TARGET: usize = CONTROL_STORAGE_WORDS;
const CONTROL_FIRST_FRONTIER: usize = CONTROL_STORAGE_WORDS + 1;
const CONTROL_MESSAGES_LO: usize = CONTROL_STORAGE_WORDS + 2;
const CONTROL_VIZ_WORDS: usize = CONTROL_STORAGE_WORDS + 4;

// Relative to the first word after the simulation's LP array, see viz.metal.
// In window mode only `links`, `rows`, `prefix_words`, `words` and `host` apply.
#[derive(Clone, Copy, Default)]
struct Shape {
    links: usize,
    rows: usize,
    commands: usize,
    ranges: usize,
    slots: usize,
    stride: usize,
    prefix_words: usize,
    words: usize,
    host: usize,
}

fn u128_at(words: &[u64], i: usize) -> u128 {
    u128::from(words[i]) | (u128::from(words[i + 1]) << 64)
}

fn ingresses<'a>(
    image: &'a SimulationImage,
    node: &crate::NodeDescriptor,
) -> &'a [crate::PfcIngressState] {
    if node.kind != NodeKind::Switch {
        return &[];
    }
    image.switch_states[node.state_slot as usize]
        .queues
        .first()
        .and_then(|q| q.pfc_state())
        .map_or(&[], |p| &p.ingresses)
}

impl Shape {
    fn new(image: &SimulationImage, tap: &VizObserver, retries: usize) -> Option<Self> {
        let links = crate::viz::egress_links(image).count();
        let (rows, mut host) = tap.metal_storage(links, retries)?;
        // Budget the temporary sorted link list alongside persistent host state.
        host = host.checked_add(
            std::alloc::Layout::array::<crate::LinkId>(links)
                .ok()?
                .size(),
        )?;
        if tap.windows {
            host = host.checked_add(std::alloc::Layout::array::<u32>(links).ok()?.size())?;
            host = host.checked_add(std::alloc::Layout::array::<u128>(rows).ok()?.size())?;
            return Some(Self {
                links,
                rows,
                prefix_words: CONTROL_STORAGE_WORDS,
                words: CONTROL_VIZ_WORDS,
                host,
                ..Default::default()
            });
        }
        let n = image.nodes.len();
        let mut monitors = 0usize;
        for node in &image.nodes {
            monitors = monitors.checked_add(ingresses(image, node).len())?;
        }
        let commands = 3usize.checked_add(n.checked_mul(OWNER)?)?;
        let ranges = commands.checked_add(monitors.checked_mul(2)?)?;
        let slots = ranges
            .checked_add(rows)?
            .checked_add(1)?
            .checked_add(links)?
            .checked_add(monitors)?;
        let stride = HEADER.checked_add(rows.checked_mul(ROW)?)?;
        let prefix_words = n.max(1).checked_mul(LP_STATE_WORDS)?;
        let words = prefix_words
            .checked_add(slots)?
            .checked_add(stride.checked_mul(SLOTS)?)?;
        std::alloc::Layout::array::<u64>(words).ok()?;
        Some(Self {
            links,
            rows,
            commands,
            ranges,
            slots,
            stride,
            prefix_words,
            words,
            host,
        })
    }
}

impl Session<'_> {
    fn retry(&mut self) {
        if self.tap.metal_budget().is_some() {
            self.previous.fill(0);
            self.tap.metal_retry(self.seed);
            self.attempt += 1;
        }
    }

    fn prepare(
        &mut self,
        device: &ProtocolObject<dyn MTLDevice>,
        buffers: &MetalBuffers,
        image: &SimulationImage,
        config: MetalConfig,
        planned: usize,
    ) -> Option<(Shape, SharedBuffer)> {
        let grant = self.tap.metal_budget()?;
        let shape = match self.shape {
            Some(shape) => shape,
            None => Shape::new(image, self.tap, config.max_capacity_retries)?,
        };
        let target = if self.tap.windows { 0 } else { LP };
        let length = shape.words.checked_mul(8)?;
        if length > device.maxBufferLength() || shape.prefix_words != buffers.planes[target].words {
            return None;
        }
        let bytes = device
            .heapBufferSizeAndAlignWithLength_options(length, MTLResourceOptions::StorageModeShared)
            .size
            .max(length);
        let available = config
            .max_device_bytes?
            .checked_sub(planned)?
            .min(
                (device.recommendedMaxWorkingSetSize() as usize)
                    .checked_sub(device.currentAllocatedSize())?,
            )
            .min(
                grant
                    .min(crate::viz::available()?)
                    .checked_sub(shape.host)?,
            );
        if bytes > available {
            return None;
        }
        let plane = SharedBuffer::zeroed(device, ZeroPlane::words(shape.words)).ok()?;
        if plane.raw.allocatedSize() > available {
            return None;
        }
        let mut links = Vec::new();
        if self.shape.is_none() || !self.tap.windows {
            links.try_reserve_exact(shape.links).ok()?;
            links.extend(crate::viz::egress_links(image));
            links.sort_unstable();
        }
        if self.shape.is_none() {
            let l = buffers.planes[1].word(PARAM_LOOKAHEAD);
            let end = u128_at(buffers.planes[0].as_slice(), CONTROL_RUN_END_LO);
            self.seed = self
                .tap
                .prepare(&links, l, end, 0, config.max_capacity_retries)?;
            if self.tap.windows {
                self.senders.try_reserve_exact(links.len()).ok()?;
                for &link in &links {
                    self.senders
                        .push(u32::try_from(image.links[link.0 as usize].source.0).ok()?);
                }
                self.previous.try_reserve_exact(shape.rows).ok()?;
                self.previous.resize(shape.rows, 0);
            }
            self.shape = Some(shape);
        }
        // SAFETY: fresh, unbound, CPU-visible buffer exclusively held here.
        let storage = unsafe {
            std::slice::from_raw_parts_mut(plane.raw.contents().cast::<u64>().as_ptr(), plane.words)
        };
        if self.tap.windows {
            storage[..shape.prefix_words].copy_from_slice(buffers.planes[0].as_slice());
        } else {
            initialize(
                &mut storage[shape.prefix_words..],
                shape,
                image,
                &links,
                self.tap,
            )?;
        }
        Some((shape, plane))
    }
}

// Two passes over the contributions construct row ranges in place. Decrement
// the end cursors during insertion, leaving the row starts for the device.
fn initialize(
    base: &mut [u64],
    s: Shape,
    image: &SimulationImage,
    links: &[crate::LinkId],
    tap: &VizObserver,
) -> Option<()> {
    base[..3].copy_from_slice(&[s.rows as u64, s.ranges as u64, s.slots as u64]);
    let row = |id| Some(s.ranges + tap.group(links.binary_search(&id).ok()?));
    let mut command = s.commands;
    for (i, node) in image.nodes.iter().enumerate() {
        let owner = 3 + i * OWNER;
        let slot = node.state_slot as usize;
        let (queue, limit) = match node.kind {
            NodeKind::Host => (&image.host_states[slot].queue, NONE),
            NodeKind::Switch => {
                let Some(q) = image.switch_states[slot].queues.first() else {
                    continue;
                };
                let limit = match q.drop_mark {
                    crate::DropMarkPolicy::EcnRamp(p) => p.capacity_bytes,
                    _ => NONE,
                };
                (&q.queue, limit)
            }
        };
        base[owner + 2] = crate::viz::queued_bytes(image, queue)?;
        base[owner + 3] = limit;
        base[owner + 8] = command as u64;
        for ingress in ingresses(image, node) {
            base[row(ingress.controlled_link)?] += 1;
            command += 2;
        }
        base[owner + 9] = command as u64;
    }
    for event in &image.initial_events {
        if event.kind == EventKind::TxComplete {
            base[3 + event.target.0 as usize * OWNER] = event.key.time_ns;
        }
    }
    for i in 0..s.links {
        base[s.ranges + tap.group(i)] += 1;
    }
    let mut end = s.ranges + s.rows + 1;
    for count in &mut base[s.ranges..=s.ranges + s.rows] {
        end += *count as usize;
        *count = end as u64;
    }
    if end != s.slots {
        return None;
    }
    let mut push = |cursor: usize, member: u64| {
        base[cursor] -= 1;
        base[base[cursor] as usize] = member;
    };
    for &link in links {
        push(row(link)?, image.links[link.0 as usize].source.0);
    }
    command = s.commands;
    for node in &image.nodes {
        for ingress in ingresses(image, node) {
            push(row(ingress.controlled_link)?, command as u64);
            command += 2;
        }
    }
    Some(())
}

// Defer pipeline selection until the exact ordinary plan and observer
// allocation are known. An initial refusal loads only the ordinary library.
pub(super) struct Driver<'a, 'tap> {
    pub(super) device: &'a ProtocolObject<dyn MTLDevice>,
    pipelines: Option<Arc<DirectMetal>>,
    session: Option<&'a mut Session<'tap>>,
}

impl Driver<'_, '_> {
    pub(super) fn ordinary(direct: &Arc<DirectMetal>) -> Driver<'_, '_> {
        Driver {
            device: &direct.device,
            pipelines: Some(direct.clone()),
            session: None,
        }
    }

    pub(super) fn limit(&self, planning: &mut MetalConfig) {
        if let Some(direct) = &self.pipelines {
            planning.max_device_bytes = Some(direct.device_memory_limit(planning.max_device_bytes));
            return;
        }
        let recommended = self.device.recommendedMaxWorkingSetSize() as usize;
        planning.max_device_bytes = Some(
            planning
                .max_device_bytes
                .unwrap_or(usize::MAX)
                .min(recommended),
        );
    }

    pub(super) fn retry(&mut self) {
        if let Some(session) = &mut self.session {
            session.retry();
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn execute(
        &mut self,
        mut buffers: MetalBuffers,
        image: &SimulationImage,
        config: MetalConfig,
        planned: usize,
        kernel: RoundKernel,
        high_water: &mut Option<MetalPipeline>,
        progress: &mut Option<&mut dyn crate::Progress>,
    ) -> Result<(MetalBuffers, MetalTiming, &DirectMetal), MetalError> {
        let tag = buffers.planes[1].word(PARAM_PFC_OFFSET);
        let credit = crate::device_credit::credit_region_offset(tag).is_some();
        let spray = image.has_spray();
        let selective = image.has_selective_roce() || spray;
        let swift = crate::device_mechanism::mechanism_flags(image)
            & crate::device_mechanism::MECHANISM_SWIFT
            != 0;
        let hpcc = buffers.hpcc_offset.is_some();
        let prepared = self.session.as_mut().and_then(|session| {
            let allocation = session.prepare(self.device, &buffers, image, config, planned)?;
            if self.pipelines.is_none() {
                let direct = if session.tap.windows {
                    window_direct(credit, selective, spray, swift, hpcc)
                } else {
                    observed(credit, selective, spray, swift, hpcc)
                };
                self.pipelines = Some(
                    direct
                        .map_err(|e| {
                            eprintln!("Metal visualization unavailable: {e}");
                        })
                        .ok()?,
                );
            }
            session
                .tap
                .metal_start(session.attempt)
                .then_some((session, allocation))
        });
        let Some((session, (shape, mut plane))) = prepared else {
            if let Some(session) = self.session.take() {
                session.tap.invalidate(3);
            }
            // The executor may have been initialized for a different protocol library.
            let ordinary = MetalExecutor::cached(
                credit,
                selective,
                spray,
                swift,
                hpcc,
                LibraryKind::Ordinary,
            )?;
            let direct = self.pipelines.insert(ordinary.direct);
            let timing = direct.run(&buffers, config, kernel, high_water, progress, ())?;
            return Ok((buffers, timing, direct));
        };
        let direct = self.pipelines.as_deref().unwrap();
        let target = if session.tap.windows { 0 } else { LP };
        std::mem::swap(&mut plane, &mut buffers.planes[target]);
        let timing = if session.tap.windows {
            let reader = WindowReader {
                tap: session.tap,
                senders: &session.senders,
                previous: &mut session.previous,
                next: 0,
                events: 0,
                messages: 0,
                last: None,
                missed_at: None,
                skipped: 0,
            };
            direct.run(&buffers, config, kernel, high_water, progress, reader)?
        } else {
            let reader = Reader {
                tap: session.tap,
                shape,
                next: 0,
                total: 0,
                completed: 0,
                last: None,
            };
            direct.run(&buffers, config, kernel, high_water, progress, reader)?
        };
        std::mem::swap(&mut plane, &mut buffers.planes[target]);
        // SAFETY: all commands retired at the normal last wait. Copy just the
        // simulation prefix back to its untouched ordinary plane for screening.
        unsafe {
            std::ptr::copy_nonoverlapping(
                plane.raw.contents().cast::<u64>().as_ptr(),
                buffers.planes[target].raw.contents().cast::<u64>().as_ptr(),
                shape.prefix_words,
            );
        }
        Ok((buffers, timing, direct))
    }
}

pub(super) trait Wave {
    fn completed(&mut self, _buffers: &MetalBuffers, _start: Instant) {}
}
impl Wave for () {}

fn host_wait(queue_meta: &[u64], base: usize, queue_records: &SharedBuffer) -> u128 {
    let count = queue_meta[base + 3] as usize;
    if count == 0 {
        return 0;
    }
    let offset = queue_meta[base] as usize;
    let cap = (queue_meta[base + 1] as usize).max(1);
    let mut pos = queue_meta[base + 2] as usize;
    let mut bytes = 0u128;
    for _ in 0..count {
        bytes += u128::from(queue_records.word((offset + pos) * EVENT_WORDS + 9));
        pos += 1;
        if pos == cap {
            pos = 0;
        }
    }
    bytes
}

fn paused_mask(lp: usize, pfc_offset: Option<usize>, scheduler: &[u64]) -> u8 {
    let Some(pfc_offset) = pfc_offset else {
        return 0;
    };
    let row = scheduler[pfc_offset + lp];
    if row == NONE {
        return 0;
    }
    let row = row as usize;
    let words = scheduler[row + 2] as usize;
    let base = scheduler[row + 3] as usize;
    (0..8).fold(0u8, |mask, p| {
        let slice = &scheduler[base + p * words..base + (p + 1) * words];
        mask | (u8::from(slice.iter().any(|&w| w != 0)) << p)
    })
}

fn lp_events(lp: &[u64]) -> u128 {
    lp.as_chunks::<LP_STATE_WORDS>()
        .0
        .iter()
        .map(|row| u128::from(row[1]))
        .sum()
}

struct WindowReader<'a> {
    tap: &'a mut VizObserver,
    senders: &'a [u32],
    previous: &'a mut [u128],
    next: u64,
    events: u128,
    messages: u128,
    last: Option<Instant>,
    missed_at: Option<u64>,
    skipped: u64,
}

impl Wave for WindowReader<'_> {
    fn completed(&mut self, buffers: &MetalBuffers, _start: Instant) {
        let control = buffers.planes[0].as_slice();
        let done = control[CONTROL_DONE] != 0;
        let error = control[CONTROL_ERROR] != 0;
        let continuation = control[CONTROL_CONTINUATION] != 0;
        let rounds = control[CONTROL_ROUNDS];
        if error || continuation || rounds <= self.next || self.tap.metal_budget().is_none() {
            return;
        }
        let now = Instant::now();
        if !crate::viz::window_due(&mut self.last, now) && !done {
            return;
        }
        if self.missed_at.is_some_and(|at| rounds > at) {
            self.skipped += 1;
            self.missed_at = None;
        }
        let Some(mut rows) = self.tap.window_buffer(done) else {
            self.missed_at = Some(rounds);
            return;
        };
        let events =
            lp_events(&buffers.planes[LP].as_slice()[..buffers.node_count * LP_STATE_WORDS]);
        let messages = u128_at(control, CONTROL_MESSAGES_LO);
        let (Some(delta_events), Some(delta_messages)) = (
            events.checked_sub(self.events),
            messages.checked_sub(self.messages),
        ) else {
            self.tap.invalidate(3);
            return;
        };
        let f = control[CONTROL_FIRST_FRONTIER];
        let h = u128_at(control, CONTROL_HORIZON_LO);
        let node_state = buffers.planes[2].as_slice();
        let queue_meta = buffers.planes[9].as_slice();
        let queue_records = &buffers.planes[10];
        let summary = buffers.planes[14].as_slice();
        let scheduler = buffers.planes[27].as_slice();
        let pfc_offset =
            crate::device_credit::pfc_region_offset(buffers.planes[1].word(PARAM_PFC_OFFSET));
        rows.fill(WindowSample::default());
        for (i, &lp) in self.senders.iter().enumerate() {
            let lp = lp as usize;
            let nbase = lp * NODE_WORDS;
            let qbase = lp * QUEUE_META_WORDS;
            let wait = if node_state[nbase] == NodeKind::Host as u64 {
                host_wait(queue_meta, qbase, queue_records)
            } else {
                u128::from(queue_meta[qbase + 4])
            };
            rows[self.tap.group(i)].merge(WindowSample {
                completed_bytes: u128_at(summary, lp * SUMMARY_COUNTERS * 2 + 6),
                wait,
                waiting: queue_meta[qbase + 3],
                in_service: u8::from(node_state[nbase + 4] != 0),
                paused: paused_mask(lp, pfc_offset, scheduler),
            });
        }
        if crate::viz::window_deltas(&mut rows, self.previous).is_none() {
            self.tap.invalidate(3);
            return;
        }
        self.tap.publish_window(WindowRecord {
            attempt: 0,
            first: self.next,
            next: rounds,
            f,
            h,
            events: delta_events,
            messages: delta_messages,
            skipped: std::mem::take(&mut self.skipped),
            digest: 0,
            rows,
            completed: now,
        });
        self.next = rounds;
        self.events = events;
        self.messages = messages;
        self.missed_at = None;
        if !done {
            // SAFETY: wave completed at waitUntilCompleted; no command buffer is active.
            unsafe {
                *buffers.planes[0]
                    .raw
                    .contents()
                    .cast::<u64>()
                    .as_ptr()
                    .add(CONTROL_TARGET) = rounds;
            }
        }
    }
}

struct Reader<'a> {
    tap: &'a mut VizObserver,
    shape: Shape,
    next: u64,
    total: u128,
    completed: u128,
    last: Option<Instant>,
}
impl Wave for Reader<'_> {
    fn completed(&mut self, buffers: &MetalBuffers, start: Instant) {
        let end = Instant::now();
        let rounds = buffers.planes[0].word(CONTROL_ROUNDS);
        let s = self.shape;
        let (lp, base) = buffers.planes[LP].as_slice().split_at(s.prefix_words);
        // Include work from unfinished LPs. An empty continuation can
        // finalize a round in a later wave than its last productive drain.
        let total = lp_events(lp);
        if total < self.total
            || !(self.next..=self.next.saturating_add(SLOTS as u64)).contains(&rounds)
        {
            self.tap.invalidate(3);
            return;
        }
        while self.next < rounds {
            let pos = s.slots + (self.next as usize % SLOTS) * s.stride;
            let slot = &base[pos..pos + s.stride];
            self.completed += u128::from(slot[4]);
            if self.completed > self.total {
                self.last = Some(start);
            }
            let Some(last) = self.last else {
                self.tap.invalidate(3);
                return;
            };
            if self.completed > total || slot[0] != self.next {
                self.tap.invalidate(3);
                return;
            }
            self.tap.metal_publish(slot, end, last);
            self.next += 1;
        }
        if total > self.total {
            self.last = Some(start);
        }
        self.total = total;
    }
}
