//! A DRR egress on one route must not allocate hop tables for disjoint FIFO routes.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use days::scenario::compile_config;
use days_executor::{Backend, SchedulerKind, SimulationImage, validate};

struct CountingAllocator;

thread_local! {
    static ALLOCATIONS: Cell<u64> = const { Cell::new(0) };
}

fn count_allocation() {
    ALLOCATIONS.with(|count| count.set(count.get() + 1));
}

// SAFETY: All allocations and deallocations use System with the caller's original arguments.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count_allocation();
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        count_allocation();
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        count_allocation();
        unsafe { System.realloc(ptr, layout, new_size) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

fn mixed_scheduler_image() -> SimulationImage {
    let template = include_str!("fixtures/p18_validator_backlog.toml");
    let (fabric, rest) = template.split_once("[link]").unwrap();
    let (_, traffic) = rest.split_once("[[flow]]").unwrap();
    let mut edges = vec![[0, 4], [4, 5], [5, 1], [2, 6]];
    edges.extend((6..37).map(|node| [node, node + 1]));
    edges.push([37, 3]);

    let fabric = fabric
        .replace(
            "edges = [[0, 2], [2, 3], [3, 1]]",
            &format!("edges = {edges:?}"),
        )
        .replace("hosts = [0, 1]", "hosts = [0, 1, 2, 3]");
    let first_flow = format!("[[flow]]{traffic}");
    let other_flows = first_flow
        .replace("graph = [[0, 1]]", "graph = [[2, 3]]")
        .repeat(4096);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("mixed.toml");
    std::fs::write(&path, format!("{fabric}{first_flow}{other_flows}")).unwrap();
    let image = compile_config(path).unwrap();
    assert_eq!(image.flows.len(), 4097);
    let egress = image.flows[0].route[1];
    assert!(
        image.flows[1..]
            .iter()
            .all(|flow| !flow.route.contains(&egress))
    );
    image
}

fn enable_drr(image: &mut SimulationImage) {
    let egress = image.flows[0].route[1];
    let owner = image.links[egress.0 as usize].source;
    let slot = image.nodes[owner.0 as usize].state_slot as usize;
    let queue = image.switch_states[slot]
        .queues
        .iter_mut()
        .find(|queue| queue.egress_link == Some(egress))
        .unwrap();
    assert_eq!(queue.scheduler, SchedulerKind::Fifo);
    queue.scheduler = SchedulerKind::deficit_round_robin(vec![1]);
}

fn validation_allocations(image: &SimulationImage) -> u64 {
    let before = ALLOCATIONS.with(Cell::get);
    validate(image, Backend::Scalar).expect("mixed-scheduler image must validate");
    ALLOCATIONS.with(Cell::get) - before
}

#[test]
fn drr_does_not_allocate_hop_tables_for_disjoint_flows() {
    let mut image = mixed_scheduler_image();
    let fifo = validation_allocations(&image);
    enable_drr(&mut image);
    let drr = validation_allocations(&image);
    eprintln!("mixed-scheduler validation allocations: FIFO={fifo}, DRR={drr}");
    assert!(
        drr <= fifo + 64,
        "one DRR egress added more than 64 allocations"
    );
}

#[test]
fn mixed_checkpoint_keeps_the_live_timer_validation_allocation_budget() {
    let mut image =
        compile_config("configs/benchmarks/lookahead/rq9_mixed_k16.toml").expect("fixture lowers");
    let cut = image.initial_events[0].key.time_ns + 1;
    let prefix = days_executor::run_scalar(&image, Some(cut)).expect("first sends run");
    image.host_states = prefix.host_states;
    image.switch_states = prefix.switch_states;
    image.initial_events = prefix.pending_events;
    image.initial_packets = prefix.resident_packets;
    let allocations = validation_allocations(&image);
    // Measured on the frozen validator with the same 1,024-flow fixture and checkpoint.
    assert!(
        allocations <= 30_085,
        "mixed checkpoint made {allocations} allocations"
    );
}
