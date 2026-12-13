//! Imported timeout residue remains schedulable even when a later arm reuses its identity.

#[path = "support/continuation.rs"]
mod continuation;

use days_executor::{
    Backend, CpuConfig, Event, EventKind, FlowGeneratorKind, RunResult, SimulationImage, run_cpu,
    run_scalar, validate,
};

const DEADLINE: u64 = 1_000_000_045;

fn checkpoint(mut image: SimulationImage, result: RunResult) -> SimulationImage {
    image.initial_packets = result.resident_packets;
    image.initial_events = result.pending_events;
    image.host_states = result.host_states;
    image.switch_states = result.switch_states;
    image
}

fn duplicate_import() -> (SimulationImage, Event) {
    let mut image = continuation::tcp_service_continuation_image();
    image.stop_time_ns = DEADLINE + 100;
    let FlowGeneratorKind::Tcp(tcp) = &mut image.host_states[0].generators[0].kind else {
        unreachable!();
    };
    tcp.total_bytes = 2 * tcp.mss_bytes;
    let prefix = run_scalar(&image, Some(1)).unwrap();
    let mut image = checkpoint(image, prefix);
    // ACK 1 rearms this attempt at 45 ns. Two imported events with the same identity
    // have earlier keys than the event that the rearm will create.
    let mut imported = *image
        .initial_events
        .iter()
        .find(|e| e.kind == EventKind::RetransmissionTimeout)
        .unwrap();
    imported.key.time_ns = DEADLINE;
    imported.key.origin_seq = image.host_states[0].next_origin_seq;
    let mut later = imported;
    later.key.origin_seq += 1;
    image.host_states[0].next_origin_seq += 2;
    image.initial_events.extend([imported, later]);
    image.initial_events.sort_by_key(|e| e.key);
    (image, imported)
}

fn check(image: &SimulationImage, end: Option<u64>) -> RunResult {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        validate(image, backend).unwrap();
    }
    let expected = run_scalar(image, end).unwrap();
    for workers in [1, 2] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        assert_eq!(run_cpu(image, end, config).unwrap().result, expected);
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    for streams_enabled in [false, true] {
        let config = days_executor::MetalConfig {
            streams_enabled,
            ..Default::default()
        };
        assert_eq!(
            days_executor::run_metal(image, end, config).unwrap().result,
            expected
        );
    }
    #[cfg(feature = "cuda")]
    for streams_enabled in [false, true] {
        let config = days_executor::CudaConfig {
            streams_enabled,
            ..Default::default()
        };
        assert_eq!(
            days_executor::run_cuda(image, end, config).unwrap().result,
            expected
        );
    }
    expected
}

#[test]
fn ack_cancels_first_matching_import_and_drains_both_later_events() {
    let (image, first) = duplicate_import();
    let armed = check(&image, Some(46));
    assert_eq!(
        armed
            .pending_events
            .iter()
            .filter(|e| e.kind == EventKind::RetransmissionTimeout)
            .count(),
        3
    );
    let cancelled = check(&image, Some(87));
    assert_eq!(cancelled.pending_events.len(), 2);
    assert!(cancelled.pending_events.iter().all(|e| e.key > first.key));
    // Restart with the three matching records already present. A new heap layout
    // must retain exactly the same two keys after ACK 2.
    let restart = checkpoint(image.clone(), armed);
    assert_eq!(
        check(&restart, Some(87)).pending_events,
        cancelled.pending_events
    );
    assert!(check(&image, None).pending_events.is_empty());
}

#[test]
fn first_matching_import_fires_once_when_second_segment_is_lost() {
    let (mut image, first) = duplicate_import();
    // Leave segment 2 in the ledger but remove its transmission. Without ACK 2
    // the first imported timeout must fire and both later copies must be no-ops.
    assert_eq!(image.host_states[0].queue.pop_front(), Some(first.payload));
    let before = check(&image, Some(DEADLINE));
    assert_eq!(before.pending_events.len(), 3);
    assert_eq!(before.pending_events[0], first);
    let fired = check(&image, Some(DEADLINE + 1));
    assert_eq!(fired.summary.sourced_packets, 2);
    let done = check(&image, None);
    assert!(done.pending_events.is_empty());
}
