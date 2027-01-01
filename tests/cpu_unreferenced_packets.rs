//! A CPU logical process releases a packet that it hands over without a transmission.
//!
//! A pause, a resume, a credit return and a stage notify reach the next node by an event alone:
//! their sender never transmits them, so no completion releases them. The receiver has its own
//! copy. At the end of a run, no logical process may hold a packet that neither its state nor a
//! pending event refers to.
//!
//! This binary runs one test, because the count behind the test hook is process-wide.
//!
//! Run `cargo test -p days-sh --features test --test cpu_unreferenced_packets`.
#![cfg(feature = "test")]

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    CpuConfig, MechanismTransitionRecord, ObservationMode, PacketKind, PfcControlAction, RunResult,
    SimulationImage, run_cpu, run_scalar_with_observations,
    take_unreferenced_cpu_packets_for_testing,
};

/// Whether pauses and resumes arrived.
fn pauses(_: &SimulationImage, run: &RunResult) -> bool {
    let records = &run.diagnostics.as_ref().unwrap().mechanism_transitions;
    [PfcControlAction::Pause, PfcControlAction::Resume]
        .into_iter()
        .all(|action| {
            records.iter().any(|record| {
                matches!(record, MechanismTransitionRecord::PfcControl(c) if c.action == action)
            })
        })
}

/// Whether credits returned: each link starts with 4 units, and every flow sends at least 8.
fn returns(_: &SimulationImage, run: &RunResult) -> bool {
    let sourced: u64 = run.host_states.iter().map(|h| h.sourced_packets).sum();
    let received: u64 = run.host_states.iter().map(|h| h.received_packets).sum();
    sourced >= 4 * 8 && received == sourced
}

/// Whether the notify that is scheduled at the start was sent.
fn notifies(image: &SimulationImage, run: &RunResult) -> bool {
    (image.initial_packets.iter()).any(|packet| packet.kind == PacketKind::StageNotify)
        && run.pending_events.is_empty()
}

#[test]
fn a_packet_handed_over_without_a_transmission_is_released() {
    type Sends = fn(&SimulationImage, &RunResult) -> bool;
    let scenarios: [(&str, &str, Sends); 4] = [
        (
            "pause and resume on switch links",
            "configs/roce/roce_lossless_pfc.toml",
            pauses,
        ),
        (
            "pause and resume on host links",
            "configs/host_pfc/host_pfc_incast_lossless.toml",
            pauses,
        ),
        ("credit return", "tests/credit_witness.toml", returns),
        (
            "stage notify",
            "tests/fixtures/notifications/notify_round_bound.toml",
            notifies,
        ),
    ];
    let mut left = Vec::new();
    for (name, path, sends) in scenarios {
        let image = compile_config(Path::new(env!("CARGO_MANIFEST_DIR")).join(path))
            .unwrap_or_else(|error| panic!("{path} lowers: {error}"));
        let scalar = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
        assert!(sends(&image, &scalar), "{path} has no {name}");
        let config = CpuConfig {
            workers: 4,
            ..CpuConfig::default()
        };
        take_unreferenced_cpu_packets_for_testing();
        run_cpu(&image, None, config).unwrap();
        let count = take_unreferenced_cpu_packets_for_testing();
        println!("{name}: {count} packets left");
        if count > 0 {
            left.push((name, count));
        }
    }
    assert!(left.is_empty(), "packets without a reference: {left:?}");
}
