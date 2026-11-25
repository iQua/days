//! Instruction budgets for checkpoint validation as queues, events, classes and receiver tables grow.
#![cfg(all(target_os = "macos", target_arch = "aarch64"))]

use std::fmt::Write as _;
use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, ObservationMode, SimulationImage, ValidatedImage,
    run_scalar_with_observations,
};

#[path = "support/validator_drr_scaling.rs"]
mod drr;
#[path = "support/validator_pfc_scaling.rs"]
mod pfc;
#[path = "support/validator_receiver_scaling.rs"]
mod receivers;

fn instructions() -> u64 {
    unsafe extern "C" {
        fn proc_pid_rusage(pid: i32, flavor: i32, buffer: *mut u64) -> i32;
    }
    const RUSAGE_INFO_V4: i32 = 4;
    let mut usage = [0_u64; 64];
    // SAFETY: the buffer is aligned and larger than Darwin's rusage_info_v4.
    let status = unsafe {
        proc_pid_rusage(
            std::process::id() as i32,
            RUSAGE_INFO_V4,
            usage.as_mut_ptr(),
        )
    };
    assert_eq!(status, 0);
    // A 16-byte UUID and 29 u64 fields precede ri_instructions.
    usage[31]
}

fn checkpoint(base: &SimulationImage, horizon_ns: u64) -> SimulationImage {
    let run = run_scalar_with_observations(base, Some(horizon_ns), ObservationMode::Summary)
        .expect("Scalar checkpoint");
    let mut image = base.clone();
    image.initial_packets = run.resident_packets;
    image.initial_events = run.pending_events;
    image.host_states = run.host_states;
    image.switch_states = run.switch_states;
    image
}

fn validation_instructions(image: SimulationImage) -> u64 {
    let before = instructions();
    let validated = ValidatedImage::new(image, Backend::Cuda).expect("checkpoint resumes");
    let count = instructions() - before;
    drop(validated);
    count
}

fn backlog_scenario() -> SimulationImage {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/p18_validator_backlog.toml");
    compile_config(fixture).expect("PFC backlog scenario")
}

fn check_checkpoint_queue() {
    let base = backlog_scenario();
    let small = checkpoint(&base, 10_000);
    let large = checkpoint(&base, 40_000);
    let small_queued = small.host_states[0].queue.len();
    let large_queued = large.host_states[0].queue.len();
    assert!(small_queued > 900 && (3 * small_queued..=4 * small_queued).contains(&large_queued));
    let small_count = validation_instructions(small);
    let large_count = validation_instructions(large);
    assert!(
        small_count > 0 && large_count < 8 * small_count,
        "validation of {small_queued} and {large_queued} waiting packets used {small_count} and {large_count} instructions"
    );
}

/// Any number of alternating control edges may be in flight on one lane. The last resume
/// reconciles an empty ingress with an unpaused upstream queue.
fn pfc_controls(count: u64) -> SimulationImage {
    use days_executor::{
        Event, EventKey, PacketDescriptor, PacketKind, PayloadId, PfcHeader, event_phase,
    };

    let mut image = backlog_scenario();
    let ingress = image
        .switch_states
        .iter()
        .flat_map(|state| &state.queues)
        .filter_map(|queue| queue.pfc.as_ref())
        .flat_map(|pfc| &pfc.ingresses)
        .next()
        .expect("controlled ingress");
    let lane = image.channels[ingress.control_channel_index as usize];
    let controlled_link = ingress.controlled_link;
    for seq in 0..count {
        let id = PayloadId::from_node_sequence(lane.source, image.nodes.len() as u64, seq).unwrap();
        image.initial_packets.push(PacketDescriptor {
            id,
            flow: image.flows[0].id,
            size_bytes: 64,
            ecn_marked: false,
            kind: PacketKind::Pfc(PfcHeader {
                controlled_link,
                priority: 3,
                pause: seq % 2 == 0,
            }),
        });
        image.initial_events.push(Event {
            key: EventKey {
                time_ns: 1,
                phase: event_phase(EventKind::RemoteArrival),
                origin_node: lane.source,
                origin_seq: seq,
            },
            target: lane.target,
            kind: EventKind::RemoteArrival,
            payload: id,
        });
    }
    let slot = image.nodes[lane.source.0 as usize].state_slot as usize;
    image.switch_states[slot].next_origin_seq = count;
    image
}

/// Each independent root issues one timer on the same host. The rest of the topology is fixed.
fn compute_timers(count: usize) -> SimulationImage {
    let mut scenario = String::from(
        r#"
seed = 17
edges = [[0, 1]]
hosts = [0, 1]
duration = 1.0

[switch]
port_rate = 1000000000
capacity = 8
discipline = "FIFO"
drop = "TailDrop"
"#,
    );
    for index in 0..count {
        writeln!(
            scenario,
            "\n[[compute]]\nname = \"root{index}\"\nhosts = [0]\nduration_ns = 5000"
        )
        .unwrap();
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("compute.toml");
    std::fs::write(&path, scenario).unwrap();
    let image = compile_config(path).expect("independent compute stages");
    assert_eq!(image.initial_events.len(), count);
    assert!(
        image
            .initial_events
            .iter()
            .all(|event| event.kind == EventKind::PacingTimer)
    );
    image
}

/// The minimum of four borrowed Scalar validations, excluding image construction and teardown.
fn scalar_instructions(image: &SimulationImage) -> u64 {
    (0..4)
        .map(|_| {
            let start = instructions();
            days_executor::validate(image, Backend::Scalar).expect("scaling fixture must validate");
            instructions() - start
        })
        .min()
        .unwrap()
}

fn fourfold_budget(name: &str, (small, large): (SimulationImage, SimulationImage)) -> bool {
    let small = scalar_instructions(&small);
    let large = scalar_instructions(&large);
    eprintln!("{name}: {small} -> {large} instructions");
    small > 0 && 2 * large <= 9 * small
}

// These budgets use the same process-wide instruction counter and must run sequentially.
#[test]
fn validation_scales_with_checkpoint_state() {
    check_checkpoint_queue();
    let small = validation_instructions(pfc_controls(2048));
    let large = validation_instructions(pfc_controls(8192));
    assert!(
        small > 0 && large < 8 * small,
        "validating 2048 and 8192 in-flight PFC frames used {small} and {large} instructions"
    );
    let small = validation_instructions(compute_timers(1024));
    let large = validation_instructions(compute_timers(4096));
    assert!(
        small > 0 && large < 8 * small,
        "validating 1024 and 4096 pending compute timers used {small} and {large} instructions"
    );
    // Evaluate every workload even when one misses its budget so each failure is visible.
    let budgets = [
        fourfold_budget("DRR classes and residents", drr::images()),
        fourfold_budget("PFC monitors and events", pfc::images()),
        fourfold_budget("TCP flows and receivers", receivers::images()),
        fourfold_budget("DCQCN flows and receivers", receivers::dcqcn_images()),
    ];
    assert!(
        budgets.into_iter().all(|passed| passed),
        "fourfold validation growth exceeded 4.5x"
    );
}
