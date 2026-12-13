//! One admission decision for all CPU ranks, before capacity-sized setup.
use super::{
    Batch, Delta, Layout, Partition, Pool, Production, Rank, Reply, Sample, SimulationImage,
    VizObserver, Worker,
};
use crate::{LinkId, NodeId, PayloadId};

#[derive(Default)]
pub(super) struct Storage(pub(super) usize);

impl Storage {
    pub(super) fn add<T>(&mut self, count: usize) -> Option<()> {
        let bytes = std::alloc::Layout::array::<T>(count).ok()?.size();
        self.0 = self.0.checked_add(bytes)?;
        Some(())
    }
}

// A one-element array keeps the handle pointer-sized for lock-free handoff.
// Vec's exact fallible reservation avoids the unstable Box::try_new API.
pub(super) fn boxed<T>(value: T) -> Option<Box<[T; 1]>> {
    let mut one = Vec::new();
    one.try_reserve_exact(1).ok()?;
    one.push(value);
    one.into_boxed_slice().try_into().ok()
}

pub(super) fn admit(
    image: &SimulationImage,
    observer: &VizObserver,
    workers: &[usize],
    k: usize,
) -> Option<()> {
    let bytes = required(image, observer, workers, k)?;
    (bytes <= observer.headroom && bytes <= available()?).then_some(())
}

fn required(
    image: &SimulationImage,
    observer: &VizObserver,
    workers: &[usize],
    k: usize,
) -> Option<usize> {
    let links = image.host_states.len().checked_add(
        image
            .switch_states
            .iter()
            .filter(|s| s.queues.first().is_some_and(|q| q.egress_link.is_some()))
            .count(),
    )?;
    let mut bytes = Storage(observer.storage(links, k)?);
    bytes.add::<Layout>(1)?;
    bytes.add::<Vec<Pool>>(1)?;
    bytes.add::<usize>(6)?; // strong and weak counts on three shared headers
    bytes.add::<Option<usize>>(image.nodes.len())?;
    bytes.add::<Option<usize>>(image.links.len())?;
    // Conservatively charge temporary sender and link tables even while
    // workers run. The projection can still overlap these allocations.
    bytes.add::<(LinkId, NodeId, Option<PayloadId>, Sample, u64)>(image.nodes.len())?;
    bytes.add::<(LinkId, Sample, u64, u64, usize, bool)>(links)?;
    bytes.add::<Partition>(k)?;
    bytes.add::<Pool>(workers.len())?;
    bytes.add::<[Production; 2]>(workers.len())?;
    bytes.add::<Vec<Batch>>(workers.len())?;
    bytes.add::<Rank<'_, '_>>(workers.len())?;
    bytes.add::<usize>(workers.len())?;
    let total = workers.iter().try_fold(0usize, |a, &n| a.checked_add(n))?;
    bytes.add::<Worker>(total)?;
    bytes.add::<[Reply<Batch>; 2]>(total)?;
    let batches = total.checked_mul(3)?;
    bytes.add::<Batch>(batches)?;
    let entries = batches.checked_mul(links)?;
    bytes.add::<Delta>(entries)?;
    bytes.add::<usize>(entries)?;
    bytes.add::<(u32, u32)>(entries)?;
    Some(bytes.0)
}

#[cfg(target_os = "macos")]
pub(crate) fn available() -> Option<usize> {
    // Mach HOST_VM_INFO64 starts with free, active and inactive page counts.
    // The host send right acquired here is released on every return path.
    unsafe extern "C" {
        fn mach_host_self() -> u32;
        fn mach_port_deallocate(task: u32, name: u32) -> i32;
        static mach_task_self_: u32;
        fn host_statistics64(host: u32, flavor: i32, info: *mut u32, count: *mut u32) -> i32;
        fn getpagesize() -> i32;
    }
    let mut words = [0u32; 64];
    let mut count = words.len() as u32;
    // SAFETY: the kernel receives the advertised writable buffer in 32-bit
    // units. The right belongs to this task and is deallocated exactly once.
    let (status, page) = unsafe {
        let host = mach_host_self();
        let status = host_statistics64(host, 4, words.as_mut_ptr(), &mut count);
        mach_port_deallocate(mach_task_self_, host);
        (status, getpagesize())
    };
    if status != 0 || count < 3 {
        return None;
    }
    (words[0] as usize)
        .checked_add(words[2] as usize)?
        .checked_mul(usize::try_from(page).ok()?)
}

#[cfg(target_os = "linux")]
pub(crate) fn available() -> Option<usize> {
    let info = std::fs::read_to_string("/proc/meminfo").ok()?;
    let kb = info.lines().find_map(|s| s.strip_prefix("MemAvailable:"))?;
    let mut free = kb
        .split_whitespace()
        .next()?
        .parse::<usize>()
        .ok()?
        .checked_mul(1024)?;
    if let Ok(limit) = std::fs::read_to_string("/sys/fs/cgroup/memory.max") {
        if limit.trim() != "max" {
            let used = std::fs::read_to_string("/sys/fs/cgroup/memory.current").ok()?;
            free = free.min(
                limit
                    .trim()
                    .parse::<usize>()
                    .ok()?
                    .saturating_sub(used.trim().parse().ok()?),
            );
        }
    }
    Some(free)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
pub(crate) fn available() -> Option<usize> {
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::safe_horizon::tests::idle_cost_image;

    #[test]
    fn all_worker_batches_and_slots_must_fit_before_start() {
        let image = idle_cost_image(0, 100);
        let (tap, _rx) = VizObserver::with_slots(vec![], 64);
        let one = required(&image, &tap, &[1], 0).unwrap();
        let two = required(&image, &tap, &[2], 0).unwrap();
        let n = image.host_states.len();
        let worker = 3
            * (size_of::<Batch>()
                + n * (size_of::<Delta>() + size_of::<usize>() + size_of::<(u32, u32)>()));
        assert!(two >= one + worker);
        assert!(required(&image, &tap, &[1, 1], 2).unwrap() > two);
        assert!(required(&image, &tap, &[usize::MAX, 1], 2).is_none());
        let tap = tap.with_host_headroom(one);
        assert!(admit(&image, &tap, &[1], 0).is_some());
        assert!(admit(&image, &tap, &[2], 0).is_none());
        let tap = tap.with_host_headroom(one - 1);
        assert!(admit(&image, &tap, &[1], 0).is_none());
    }
}
