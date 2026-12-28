//! Optional Linux worker placement. Plan the whole pool before starting any worker.

use std::cmp::Reverse;
use std::collections::BTreeMap;

use super::{CpuPinning, ExecutionError};

#[cfg(target_os = "linux")]
use rustix::thread::{CpuSet, sched_getaffinity, sched_setaffinity};

#[cfg(target_os = "linux")]
fn read_cpu(cpu: usize, file: &str) -> Option<usize> {
    let path = format!("/sys/devices/system/cpu/cpu{cpu}/{file}");
    let text = std::fs::read_to_string(path).ok()?;
    // The first CPU in a sibling or cache list identifies the entire group.
    text.trim().split([',', '-']).next()?.parse().ok()
}

#[cfg(target_os = "linux")]
fn allowed(mask: &CpuSet) -> impl Iterator<Item = usize> + '_ {
    (0..CpuSet::MAX_CPU).filter(|&cpu| mask.is_set(cpu))
}

#[cfg(target_os = "linux")]
pub(super) fn physical_cores() -> Option<usize> {
    let mask = sched_getaffinity(None).ok()?;
    let cores: std::collections::BTreeSet<_> = allowed(&mask)
        .map(|cpu| read_cpu(cpu, "topology/thread_siblings_list"))
        .collect::<Option<_>>()?;
    (!cores.is_empty()).then_some(cores.len())
}

fn targets(
    policy: CpuPinning,
    workers: usize,
    topology: Option<(usize, Vec<usize>)>,
) -> Result<Vec<usize>, ExecutionError> {
    match (policy, topology) {
        (CpuPinning::Never, _) => Ok(Vec::new()),
        (CpuPinning::Auto, Some((cores, cpus))) if workers == cores => Ok(cpus),
        (CpuPinning::Auto, _) => Ok(Vec::new()),
        (CpuPinning::Always, Some((_, cpus))) if !cpus.is_empty() => Ok(cpus),
        (CpuPinning::Always, _) => Err(ExecutionError::InvalidCpuConfig(
            "cannot pin workers without a readable CPU affinity mask and cache topology",
        )),
    }
}

#[cfg(target_os = "linux")]
pub(super) fn bind(cpu: usize) -> Result<(), ExecutionError> {
    let mut mask = CpuSet::new();
    mask.set(cpu);
    sched_setaffinity(None, &mask).map_err(|_| {
        ExecutionError::InvalidCpuConfig("the operating system refused to pin a CPU worker")
    })
}

#[cfg(target_os = "linux")]
pub(super) fn assign(
    policy: CpuPinning,
    shards: &mut [super::WorkerShard<'_>],
) -> Result<bool, ExecutionError> {
    if policy == CpuPinning::Never {
        return Ok(false);
    }
    let mask = sched_getaffinity(None).ok();
    let topology = mask
        .as_ref()
        .and_then(|mask| order(allowed(mask), cfg!(target_arch = "aarch64"), read_cpu));
    let cpus = targets(policy, shards.len(), topology)?;
    let Some(mask) = mask.filter(|_| !cpus.is_empty()) else {
        return Ok(false);
    };
    // Check permission without narrowing the mask the workers inherit.
    if sched_setaffinity(None, &mask).is_err() {
        if policy == CpuPinning::Auto {
            return Ok(false);
        }
        return Err(ExecutionError::InvalidCpuConfig(
            "the operating system refused to set CPU affinity",
        ));
    }
    for (shard, cpu) in shards.iter_mut().zip(cpus.into_iter().cycle()) {
        shard.cpu = Some(cpu);
    }
    Ok(true)
}

fn order(
    allowed: impl Iterator<Item = usize>,
    has_capacity: bool,
    read: impl Fn(usize, &str) -> Option<usize>,
) -> Option<(usize, Vec<usize>)> {
    let mut siblings = BTreeMap::new();
    let mut groups = BTreeMap::new();
    let mut keys = Vec::new();
    for cpu in allowed {
        let core = read(cpu, "topology/thread_siblings_list")?;
        let socket = read(cpu, "topology/physical_package_id")?;
        if read(cpu, "cache/index3/level")? != 3 {
            return None;
        }
        let cache = read(cpu, "cache/index3/shared_cpu_list")?;
        let speed = if has_capacity {
            read(cpu, "cpu_capacity")?
        } else {
            0
        };
        // Count only allowed siblings. Equal ranks interleave L3 groups on a socket.
        let thread = siblings.entry(core).or_insert(0);
        let rank = groups.entry((*thread, speed, socket, cache)).or_insert(0);
        keys.push((*thread, Reverse(speed), socket, *rank, cache, cpu));
        *thread += 1;
        *rank += 1;
    }
    keys.sort_unstable();
    Some((siblings.len(), keys.into_iter().map(|key| key.5).collect()))
}

#[cfg(test)]
mod tests {
    use super::{CpuPinning, order, targets};

    #[test]
    fn only_one_worker_per_allowed_core_pins_automatically() {
        let topology = order([0, 1, 24, 27].into_iter(), false, four_caches);
        for workers in [2, 3, 4] {
            let auto = targets(CpuPinning::Auto, workers, topology.clone()).unwrap();
            assert_eq!(!auto.is_empty(), workers == 3);
            assert!(
                targets(CpuPinning::Never, workers, topology.clone())
                    .unwrap()
                    .is_empty()
            );
            assert!(
                !targets(CpuPinning::Always, workers, topology.clone())
                    .unwrap()
                    .is_empty()
            );
        }
        assert!(targets(CpuPinning::Auto, 3, None).unwrap().is_empty());
        assert!(targets(CpuPinning::Always, 3, None).is_err());
        assert_eq!(
            super::super::CpuConfig::default().pin_workers,
            CpuPinning::Never
        );
    }

    fn four_caches(cpu: usize, file: &str) -> Option<usize> {
        match file {
            "topology/thread_siblings_list" => Some(cpu % 24),
            "topology/physical_package_id" => Some(0),
            "cache/index3/level" => Some(3),
            "cache/index3/shared_cpu_list" => Some(cpu % 24 / 6 * 6),
            _ => None,
        }
    }

    #[test]
    fn spread_workers_across_four_caches_before_using_siblings() {
        let (_, cpus) = order(0..48, false, four_caches).unwrap();
        assert_eq!(cpus.len(), 48);
        for (i, cpu) in cpus.into_iter().enumerate() {
            assert_eq!(cpu, i / 24 * 24 + i % 4 * 6 + i % 24 / 4);
        }
    }

    #[test]
    fn fill_one_socket_then_the_other_before_smt() {
        let two_sockets = |cpu, file: &str| match file {
            "topology/thread_siblings_list" => Some(cpu % 20),
            "topology/physical_package_id" => Some(cpu % 20 / 10),
            "cache/index3/shared_cpu_list" => Some(cpu % 20 / 10 * 10),
            _ => four_caches(cpu, file),
        };
        assert_eq!(
            order(0..40, false, two_sockets).unwrap().1,
            (0..40).collect::<Vec<_>>()
        );
        let one_socket = (0..10).chain(20..30);
        assert_eq!(
            order(one_socket.clone(), false, two_sockets).unwrap().1,
            one_socket.collect::<Vec<_>>()
        );
    }

    #[test]
    fn prefer_the_fast_cores() {
        let (_, cpus) = order(0..20, true, |cpu, file| match file {
            "cpu_capacity" => Some([718, 997, 731, 1017][cpu / 5]),
            "cache/index3/shared_cpu_list" => Some(cpu / 10 * 10),
            _ => four_caches(cpu, file),
        })
        .unwrap();
        assert_eq!(&cpus[..10], &[15, 16, 17, 18, 19, 5, 6, 7, 8, 9]);
    }

    #[test]
    fn restricted_mask_can_expose_only_the_second_sibling() {
        let allowed = [0, 1, 6, 24, 31, 36];
        assert_eq!(
            order(allowed.into_iter(), false, four_caches).unwrap(),
            (5, vec![0, 6, 36, 1, 31, 24])
        );
    }

    #[test]
    fn one_allowed_cpu() {
        assert_eq!(order(37..38, false, four_caches).unwrap(), (1, vec![37]));
    }

    #[test]
    fn incomplete_topology_disables_the_whole_assignment() {
        for missing in [
            "topology/thread_siblings_list",
            "topology/physical_package_id",
            "cache/index3/level",
            "cache/index3/shared_cpu_list",
        ] {
            assert!(
                order(0..48, false, |cpu, file| {
                    if cpu == 30 && file == missing {
                        None
                    } else {
                        four_caches(cpu, file)
                    }
                })
                .is_none()
            );
        }
        assert!(order(0..20, true, four_caches).is_none());
        assert!(
            order(0..4, false, |cpu, file| {
                if file == "cache/index3/level" {
                    Some(2)
                } else {
                    four_caches(cpu, file)
                }
            })
            .is_none()
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn binding_leaves_the_coordinator_free() {
        use rustix::thread::{CpuSet, sched_getaffinity};

        let before = sched_getaffinity(None).unwrap();
        let cpu = (0..CpuSet::MAX_CPU)
            .find(|&cpu| before.is_set(cpu))
            .unwrap();
        std::thread::spawn(move || {
            super::bind(cpu).unwrap();
            let worker = sched_getaffinity(None).unwrap();
            assert!(worker.is_set(cpu));
            assert_eq!(worker.count(), 1);
        })
        .join()
        .unwrap();
        assert_eq!(sched_getaffinity(None).unwrap(), before);
        if let Some((cores, cpus)) = order(
            super::allowed(&before),
            cfg!(target_arch = "aarch64"),
            super::read_cpu,
        ) {
            assert_eq!(super::physical_cores(), Some(cores));
            assert_eq!(cpus.len(), before.count() as usize);
            assert!(cpus.into_iter().all(|cpu| before.is_set(cpu)));
        }
    }
}
