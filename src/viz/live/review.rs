//! Reproduce the stalled writer and the live writer's first allocation failure
//! on the 24-GPU rail input. Only the writer thread can arm the allocator.
use super::*;
use days_executor::{CpuFaultInjection, CpuFaultKind, run_scalar};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

const RAIL: &str = "viz/recorder/rail.toml";
const ROWS: usize = 96;
const BUDGET: usize = 16 << 20;

thread_local! {
    static FAIL_SIZE: Cell<usize> = const { Cell::new(0) };
}
struct FailOnce;
#[global_allocator]
static ALLOCATOR: FailOnce = FailOnce;

// SAFETY: A matching request on the armed thread gets one null pointer.
// All other requests, including deallocations, go straight to System.
unsafe impl GlobalAlloc for FailOnce {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if FAIL_SIZE
            .try_with(|s| {
                if s.get() != layout.size() {
                    return false;
                }
                s.set(0);
                true
            })
            .unwrap_or(false)
        {
            return std::ptr::null_mut();
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

fn allocation_probe(path: &str, after: usize, bytes: usize) {
    let (image, dict) = prepare(Path::new(path), None, None, Backend::Cpu(16)).unwrap();
    let (tap, rx) = VizObserver::channel(vec![], 16);
    let mut tap = tap.with_host_headroom(BUDGET);
    let cpu = std::thread::scope(|scope| {
        let reader = scope.spawn(move || {
            let mut frames = 0;
            let mut invalidation = None;
            if after == 0 {
                FAIL_SIZE.set(bytes);
            }
            let result = drain(rx, dict, 1, false, |batch| {
                if batch[6] == 6 {
                    invalidation = Some((
                        u64::from_le_bytes(batch[24..32].try_into().unwrap()),
                        u32::from_le_bytes(batch[32..36].try_into().unwrap()),
                    ));
                }
                frames += 1;
                if frames == after {
                    FAIL_SIZE.set(bytes);
                }
                Ok(())
            });
            let remaining = FAIL_SIZE.replace(0);
            (result, invalidation, frames, remaining)
        });
        let config = CpuConfig {
            workers: 16,
            ..Default::default()
        };
        let cpu = viz::run_cpu(&image, None, config, Some(&mut tap)).unwrap();
        tap.confirm(&cpu.result);
        drop(tap);
        let (status, invalidation, frames, remaining) = reader.join().unwrap();
        if after == 0 {
            assert_eq!(remaining, 0);
            assert!(status.is_err());
            assert_eq!(frames, 0);
        } else if after == 1 {
            assert_eq!(remaining, 0, "writer did not attempt its fallible reserve");
            assert!(status.is_err());
            assert_eq!(invalidation, Some((1, 3)));
            assert_eq!(frames, 2);
        } else {
            assert!(remaining > 0, "row storage allocated again after ROUND 0");
            status.unwrap();
        }
        cpu
    });
    assert_eq!(cpu.result, run_scalar(&image, None).unwrap());
}

#[test]
fn row_reserve_failure_after_dict_preserves_summary() {
    allocation_probe(RAIL, 1, ROWS * size_of::<Sample>());
}

#[test]
fn snapshot_and_encoding_reserve_failures_preserve_summary() {
    allocation_probe(RAIL, 1, ROWS * size_of::<State>());
    // Rail's DICT is larger than the batch target and is reused for all batches.
    let (_, dict) = prepare(Path::new(RAIL), None, None, Backend::Cpu(16)).unwrap();
    let mut batch = Batch::default();
    batch.append(0, Body::Dict(dict)).unwrap();
    allocation_probe(RAIL, 0, batch.bytes.len());
    // The small DICT needs a separate growth after the first handoff.
    allocation_probe(
        "viz/recorder/pulse.toml",
        1,
        BATCH_TARGET + 52 + 96 + 80 * 6,
    );
}

#[test]
fn row_storage_is_reused_after_round_zero() {
    allocation_probe(RAIL, 2, ROWS * size_of::<Sample>());
}

#[test]
fn blocked_writer_discards_the_backlog_at_sequence_two() {
    let (image, dict) = prepare(Path::new(RAIL), None, None, Backend::Cpu(1)).unwrap();
    let config = CpuConfig {
        workers: 1,
        fault_injection: Some(CpuFaultInjection {
            worker: 0,
            round: 200,
            after_events: 0,
            kind: CpuFaultKind::Failure,
        }),
        ..Default::default()
    };
    // A delayed reader can legitimately see discard before the first
    // handoff. Require the blocked-ROUND-0 schedule at least once.
    for _ in 0..3 {
        let frames = std::thread::scope(|scope| {
            let (release, wait) = std::sync::mpsc::sync_channel(0);
            let (tap, rx) = VizObserver::channel(vec![], 4);
            let mut tap = tap.with_host_headroom(BUDGET);
            let dict = dict.clone();
            let started = std::sync::Arc::new(std::sync::Barrier::new(2));
            let ready = started.clone();
            let reader = scope.spawn(move || {
                let mut frames = Vec::new();
                ready.wait();
                let status = drain(rx, dict, 1, false, |mut batch| {
                    while !batch.is_empty() {
                        let len = u32::from_le_bytes(batch[8..12].try_into().unwrap()) as usize;
                        let seq = u64::from_le_bytes(batch[24..32].try_into().unwrap());
                        frames.push((batch[6], batch[7], seq));
                        if batch[6] == 6 {
                            assert_eq!(u32::from_le_bytes(batch[32..36].try_into().unwrap()), 2);
                        }
                        batch = &batch[len..];
                    }
                    if frames.len() == 2 {
                        wait.recv_timeout(Duration::from_secs(10)).unwrap();
                    }
                    Ok(())
                });
                assert!(status.is_err());
                frames
            });
            started.wait();
            assert!(viz::run_cpu(&image, None, config, Some(&mut tap)).is_err());
            drop(tap);
            let _ = release.send(());
            reader.join().unwrap()
        });
        if frames.is_empty() || frames == [(1, 1, 0), (6, 1, 1)] {
            continue;
        }
        assert_eq!(frames, [(1, 1, 0), (2, 1, 1), (6, 1, 2)]);
        return;
    }
    panic!("writer never reached ROUND 0 before discard");
}

#[test]
fn invalidate_reuses_the_sequence_of_the_first_unsent_record() {
    // Exercise a discard after encoding but before the next handoff.
    let mut input = wire::Decoder::default();
    let mut batch = Batch::default();
    input
        .push(include_bytes!("../../../viz/golden/pulse.bin"), |r| {
            if batch.next < 4 {
                batch.append(0, r.body).unwrap();
                if batch.next == 2 {
                    batch.bytes.clear();
                    batch.sent = 2;
                }
            }
        })
        .unwrap();
    assert_eq!(batch.next, 4);
    let mut calls = 0;
    let result = batch.invalidate(2, &mut |bytes| {
        calls += 1;
        assert_eq!(bytes.len(), 36);
        assert_eq!(bytes[6], 6);
        assert_eq!(u64::from_le_bytes(bytes[24..32].try_into().unwrap()), 2);
        Ok(())
    });
    assert!(result.is_err());
    assert_eq!(calls, 1);
}
