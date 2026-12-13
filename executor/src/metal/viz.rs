//! Direct Metal Summary observation. Only the observed pipelines read the
//! suffix of the LP plane. Keep that allocation alive until the final wave
//! retires and release it before any gather or capacity replan.
use super::*;
use crate::viz::VizObserver;
use objc2_metal::MTLResource;

#[path = "source.rs"]
mod source;

static OBSERVED: Mutex<Option<Arc<DirectMetal>>> = Mutex::new(None);

pub(super) fn compile(
    device: &ProtocolObject<dyn MTLDevice>,
    observed: bool,
) -> Result<Retained<ProtocolObject<dyn MTLLibrary>>, MetalError> {
    if !observed {
        return compile_library(device, false);
    }
    let source = source::observed(include_str!("../metal_kernels.metal").to_owned())?;
    #[cfg(feature = "metal-test-hooks")]
    let source = format!(
        "#define DAYS_DOMINANT_ARENA_HIGH_WATER 1\n#define DAYS_RESUME_SCAN_COUNT 1\n#define DAYS_MERGE_AUDIT 1\n{source}"
    );
    device
        .newLibraryWithSource_options_error(&NSString::from_str(&source), None)
        .map_err(|error| {
            MetalError::Unavailable(format!("observed MSL: {}", error.localizedDescription()))
        })
}

fn observed() -> Result<Arc<DirectMetal>, MetalError> {
    let mut cached = OBSERVED
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    let direct = match cached.as_ref() {
        Some(direct) => direct.clone(),
        None => {
            let direct = Arc::new(DirectMetal::new(true)?);
            *cached = Some(direct.clone());
            direct
        }
    };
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
        cut,
        attempt: 0,
        seed: 0,
        shape: None,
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
    );
    session.success = result.is_ok();
    result
}

struct Session<'a> {
    tap: &'a mut VizObserver,
    cut: Option<u64>,
    attempt: u32,
    seed: u64,
    shape: Option<Shape>,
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

// Relative to the first word after the simulation's LP array, see viz.metal.
// Offsets use u64 words. The lookup table contains one sender per direction
// and one independent contribution for each downstream controller.
#[derive(Clone, Copy)]
struct Shape {
    links: usize,
    rows: usize,
    commands: usize,
    ranges: usize,
    slots: usize,
    stride: usize,
    lp_words: usize,
    words: usize,
    host: usize,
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
        .and_then(|q| q.pfc.as_ref())
        .map_or(&[], |p| &p.ingresses)
}

impl Shape {
    fn new(image: &SimulationImage, tap: &VizObserver, retries: usize) -> Option<Self> {
        let n = image.nodes.len();
        let mut monitors = 0usize;
        let mut links = image.host_states.len();
        for node in &image.nodes {
            monitors = monitors.checked_add(ingresses(image, node).len())?;
            if node.kind == NodeKind::Switch
                && image.switch_states[node.state_slot as usize]
                    .queues
                    .first()
                    .is_some_and(|q| q.egress_link.is_some())
            {
                links = links.checked_add(1)?;
            }
        }
        let (rows, mut host) = tap.metal_storage(links, retries)?;
        // The sorted link list lives only during setup. Budget it alongside
        // all slots and the complete shared allocation, on every attempt.
        host = host.checked_add(
            std::alloc::Layout::array::<crate::LinkId>(links)
                .ok()?
                .size(),
        )?;
        let commands = 3usize.checked_add(n.checked_mul(OWNER)?)?;
        let ranges = commands.checked_add(monitors.checked_mul(2)?)?;
        let slots = ranges
            .checked_add(rows)?
            .checked_add(1)?
            .checked_add(links)?
            .checked_add(monitors)?;
        let stride = HEADER.checked_add(rows.checked_mul(ROW)?)?;
        let lp_words = n.max(1).checked_mul(LP_STATE_WORDS)?;
        let words = lp_words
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
            lp_words,
            words,
            host,
        })
    }
}

impl Session<'_> {
    fn retry(&mut self) {
        if self.tap.metal_budget().is_some() {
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
        let length = shape.words.checked_mul(8)?;
        if length > device.maxBufferLength() || shape.lp_words != buffers.planes[LP].words {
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
        links.try_reserve_exact(shape.links).ok()?;
        for node in buffers.planes[2]
            .as_slice()
            .as_chunks::<NODE_WORDS>()
            .0
            .iter()
            .take(image.nodes.len())
        {
            if node[1] != NONE {
                links.push(crate::LinkId(node[1]));
            }
        }
        if links.len() != shape.links {
            return None;
        }
        links.sort_unstable();
        if self.shape.is_none() {
            let l = image
                .channels
                .iter()
                .map(|c| c.min_delay_ns)
                .min()
                .unwrap_or(0);
            let end =
                (u128::from(image.stop_time_ns) + 1).min(self.cut.map_or(1 << 64, u128::from));
            self.seed = self
                .tap
                .metal_prepare(&links, l, end, config.max_capacity_retries)?;
            self.shape = Some(shape);
        }
        // SAFETY: fresh, unbound, CPU-visible buffer exclusively held here.
        let storage = unsafe {
            std::slice::from_raw_parts_mut(plane.raw.contents().cast::<u64>().as_ptr(), plane.words)
        };
        initialize(
            &mut storage[shape.lp_words..],
            shape,
            image,
            &links,
            self.tap,
        )?;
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
    let row = |id| Some(s.ranges + tap.metal_row(links.binary_search(&id).ok()?));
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
        base[owner + 2] = queue.iter().try_fold(0u64, |total, id| {
            let pos = image
                .initial_packets
                .binary_search_by_key(id, |p| p.id)
                .ok()?;
            total.checked_add(image.initial_packets[pos].size_bytes)
        })?;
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
        base[s.ranges + tap.metal_row(i)] += 1;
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

    pub(super) fn execute(
        &mut self,
        mut buffers: MetalBuffers,
        image: &SimulationImage,
        config: MetalConfig,
        planned: usize,
        kernel: RoundKernel,
        high_water: &mut Option<MetalPipeline>,
    ) -> Result<(MetalBuffers, MetalTiming, &DirectMetal), MetalError> {
        let prepared = self.session.as_mut().and_then(|session| {
            let allocation = session.prepare(self.device, &buffers, image, config, planned)?;
            if self.pipelines.is_none() {
                self.pipelines = Some(
                    observed()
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
                self.pipelines = Some(MetalExecutor::new()?.direct);
            }
            let direct = self.pipelines.as_deref().unwrap();
            let timing = direct.run(&buffers, config, kernel, high_water, ())?;
            return Ok((buffers, timing, direct));
        };
        let direct = self.pipelines.as_deref().unwrap();
        std::mem::swap(&mut plane, &mut buffers.planes[LP]);
        let reader = Reader {
            tap: session.tap,
            shape,
            next: 0,
            total: 0,
            completed: 0,
            last: None,
        };
        let timing = direct.run(&buffers, config, kernel, high_water, reader)?;
        std::mem::swap(&mut plane, &mut buffers.planes[LP]);
        // SAFETY: all commands retired at the normal last wait. Copy just the
        // simulation prefix back to its untouched ordinary plane for screening.
        unsafe {
            std::ptr::copy_nonoverlapping(
                plane.raw.contents().cast::<u64>().as_ptr(),
                buffers.planes[LP].raw.contents().cast::<u64>().as_ptr(),
                shape.lp_words,
            );
        }
        Ok((buffers, timing, direct))
    }
}

pub(super) trait Wave {
    fn completed(&mut self, _buffers: &MetalBuffers, _start: Instant) {}
}
impl Wave for () {}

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
        let (lp, base) = buffers.planes[LP].as_slice().split_at(s.lp_words);
        // Include work from unfinished LPs. An empty continuation can
        // finalize a round in a later wave than its last productive drain.
        let total = lp
            .as_chunks::<LP_STATE_WORDS>()
            .0
            .iter()
            .map(|row| u128::from(row[1]))
            .sum();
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
