//! A small decision must not clone historical stages or rebuild fabric declarations.
#![cfg(feature = "serving")]

mod serving_helpers;

use days::serving::graft::Graft;
use days_executor::{Backend, validate};
use serving_helpers::{MINI, kv};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;
thread_local! {
    static COUNTERS: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}
fn record(bytes: usize) {
    let _ = COUNTERS.try_with(|c| {
        let (n, b) = c.get();
        c.set((n + 1, b + bytes));
    });
}

// SAFETY: forward the exact allocation requests to System and count on the test thread.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record(layout.size());
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record(size);
        unsafe { System.realloc(ptr, layout, size) }
    }
}
#[global_allocator]
static ALLOCATOR: Counting = Counting;

#[test]
fn a_graft_only_lowers_the_incoming_work() {
    let mut run = Graft::new(MINI, None, &[], 9000, 1000).unwrap();
    let standalone = run.lower_fragment(&kv(0, 4, 9040, 1)).unwrap();
    COUNTERS.with(|c| c.set((0, 0)));
    validate(&standalone, Backend::Scalar).unwrap();
    let (validation_calls, validation_bytes) = COUNTERS.with(Cell::get);
    println!("validation allocations={validation_calls} bytes={validation_bytes}");
    let mut samples = Vec::new();
    for stream in 1..=128 {
        let w = kv(0, 4, 9040, stream);
        COUNTERS.with(|c| c.set((0, 0)));
        run.graft(1000, &w).unwrap();
        let snapshot = COUNTERS.with(Cell::get);
        if [1, 16, 128].contains(&stream) {
            println!(
                "stream={stream} allocations={} bytes={}",
                snapshot.0, snapshot.1
            );
            samples.push(snapshot);
        }
    }
    // The receiver slice grows with the number of queue pairs. Flow, event and stage
    // buffers grow geometrically. Historical generators must not be cloned or revalidated.
    let (calls, bytes) = samples[1];
    let (later_calls, later_bytes) = samples[2];
    assert!(later_calls <= calls + 16);
    assert!(later_bytes <= bytes + 40_000);
    // Charge the mandatory validation separately. The remaining 60 kB covers the
    // transport TOML, three stages and their channels. Copying even this tiny
    // fabric's switch and PFC tables every time exceeds that allowance.
    assert!(calls <= validation_calls + 160);
    assert!(bytes <= validation_bytes + 60_000);
}

#[test]
fn reading_markers_only_allocates_the_returned_observations() {
    use days::serving::*;
    use days_executor::run_scalar;
    let pool = |rank| Pool {
        ranks: vec![vec![rank]],
        max_num_seqs: 1,
        max_num_batched_tokens: 1,
        kv_blocks: 1,
        times: IterationTable::constant(100).unwrap(),
    };
    let cfg = Config {
        decision_ns: 5_000,
        stop_ns: 50_000,
        prefill: pool(0),
        decode: pool(4),
        routing: PrefillRouting::RoundRobin,
        placement: Placement::RoundRobin,
        kv_bytes_per_token: 9_000,
        kv_transport: serving_helpers::transport(),
        moe: None,
    };
    let mut fabric = PacketFabric::new(MINI, &cfg, |image, stop| {
        let result = run_scalar(image, Some(stop)).unwrap();
        COUNTERS.with(|c| c.set((0, 0)));
        Ok(result)
    })
    .unwrap();
    for i in 1..=8 {
        fabric
            .graft(&Fragment {
                id: i,
                instance: 0,
                start_ns: (i as u64 - 1) * 5_000,
                compute_ns: 100,
                batch: vec![],
                workload: kv(0, 4, 9000, i as u32),
                step_marker: 0,
                kv_markers: vec![(i as u64, 2)],
            })
            .unwrap();
        let events = fabric.advance(i as u64 * 5_000).unwrap();
        let (calls, bytes) = COUNTERS.with(Cell::get);
        assert_eq!(events.len(), 2);
        assert_eq!(calls, 1);
        assert_eq!(bytes, events.capacity() * size_of::<Observation>());
    }
    assert!(fabric.advance(45_000).unwrap().is_empty());
    assert_eq!(COUNTERS.with(Cell::get), (0, 0));
}

fn private_config() -> days::serving::Config {
    use days::serving::*;

    let pool = |rank| Pool {
        ranks: vec![vec![rank]],
        max_num_seqs: 8,
        max_num_batched_tokens: 65_536,
        kv_blocks: 4096,
        times: IterationTable::constant(3).unwrap(),
    };
    Config {
        decision_ns: 10,
        stop_ns: 200,
        prefill: pool(0),
        decode: pool(1),
        routing: PrefillRouting::RoundRobin,
        placement: Placement::RoundRobin,
        kv_bytes_per_token: 1024,
        kv_transport: serving_helpers::transport(),
        moe: None,
    }
}

#[test]
fn kv_storage_scales_with_the_number_of_flows() {
    use days::serving::*;

    let measure = |width| {
        let mut cfg = private_config();
        cfg.prefill.ranks = vec![(0..width).collect()];
        cfg.decode.ranks = vec![(width..2 * width).collect()];
        let trace: Vec<_> = (0..8)
            .map(|id| Request {
                id,
                arrival_ns: 0,
                prompt_tokens: 16,
                output_tokens: 2,
            })
            .collect();
        COUNTERS.with(|c| c.set((0, 0)));
        let log = run(&cfg, &trace, &mut StubFabric::default()).unwrap();
        let counts = COUNTERS.with(Cell::get);
        println!("width={width} allocations={counts:?}");
        assert_eq!(
            log.fragments[0].workload.operations.len(),
            1 + 8 * (width as usize + 1)
        );
        counts
    };
    let single = measure(1);
    let small = measure(8);
    let large = measure(64);
    // The original one-rank transfer needs 132 allocations and 36,687 bytes.
    assert!(single.0 <= 132 && single.1 <= 37 * 1024);
    assert!(small.0 <= 16 * single.0 && small.1 <= 16 * single.1);
    assert!(large.0 <= 16 * small.0 && large.1 <= 16 * small.1);
}

#[test]
fn private_pages_cost_the_same_for_short_and_long_prompts() {
    use days::serving::*;

    let cfg = private_config();
    let measure = |prompt_tokens| {
        let trace: Vec<_> = (0..64)
            .map(|id| Request {
                id,
                arrival_ns: 0,
                prompt_tokens,
                output_tokens: 1,
            })
            .collect();
        COUNTERS.with(|c| c.set((0, 0)));
        let log = run(&cfg, &trace, &mut StubFabric::default()).unwrap();
        let counts = COUNTERS.with(Cell::get);
        assert_eq!(log.fragments.len(), 8);
        counts
    };
    assert_eq!(size_of::<Request>(), 32);
    let short = measure(16);
    let long = measure(8192);
    println!("private pages short={short:?} long={long:?}");
    assert_eq!(short, long);
    // Includes the instance array. Even an otherwise empty cache must not
    // allocate a tree or grow every instance when no request names a prefix.
    assert!(short.0 <= 221 && short.1 <= 48 * 1024);
}

#[test]
fn a_newcomer_can_join_a_resident_without_an_extra_allocation() {
    use days::serving::*;

    let cfg = private_config();
    let measure = |outputs| {
        let request = |id, output_tokens| Request {
            id,
            arrival_ns: id * 13,
            prompt_tokens: 16,
            output_tokens,
        };
        let trace = [request(0, outputs), request(1, 2)];
        COUNTERS.with(|c| c.set((0, 0)));
        let log = run(&cfg, &trace, &mut StubFabric::default()).unwrap();
        let counts = COUNTERS.with(Cell::get);
        assert_eq!(log.fragments.len(), 4);
        assert_eq!(log.fragments[3].batch.len(), outputs as usize - 1);
        counts
    };
    // KV for the newcomer arrives at 27, just as the first decode ends.
    // One final step suffices whether the first job has finished or joins it.
    assert_eq!(measure(3), measure(2));
}
