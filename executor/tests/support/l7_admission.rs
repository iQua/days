//! Decision 526 admission checks, including the cached device entry path.
use days_executor::{
    Backend, CpuConfig, RunImage, RunResult, SimulationImage, ValidatedImage, run_cpu, run_scalar,
    validate,
};

const BACKENDS: [Backend; 5] = [
    Backend::Scalar,
    Backend::Cpu { workers: 1 },
    Backend::Cpu { workers: 2 },
    Backend::Metal,
    Backend::Cuda,
];

pub fn reject(image: &SimulationImage, invariant: &str) {
    for backend in BACKENDS {
        let error = validate(image, backend).expect_err("constructed checkpoint was accepted");
        assert!(
            error.to_string().contains(invariant),
            "{backend:?}: {error}"
        );
        assert_eq!(
            ValidatedImage::new(image.clone(), backend).unwrap_err(),
            error
        );
    }
}

// This support module is shared by test targets with different fixtures.
#[allow(dead_code)]
pub fn reject_ready(image: &SimulationImage) {
    reject(image, "pending TxReady");
}

/// Test the unsupported import, then use the raw Scalar oracle to build
/// its admitted sibling after the complete service instant.
#[allow(dead_code)]
pub fn after_ready(image: SimulationImage, end: u64) -> SimulationImage {
    reject_ready(&image);
    let next = scalar_prefix(image, end);
    assert_admitted(&next);
    next
}

pub fn checkpoint(image: SimulationImage, end: u64) -> SimulationImage {
    validate(&image, Backend::Scalar).unwrap();
    scalar_prefix(image, end)
}

fn scalar_prefix(mut image: SimulationImage, end: u64) -> SimulationImage {
    let prefix = run_scalar(&image, Some(end)).unwrap();
    image.host_states = prefix.host_states;
    image.switch_states = prefix.switch_states;
    image.initial_events = prefix.pending_events;
    image.initial_packets = prefix.resident_packets;
    image
}

fn assert_admitted(image: &SimulationImage) {
    for backend in BACKENDS {
        validate(image, backend).unwrap();
        let cached = RunImage::from(ValidatedImage::new(image.clone(), backend).unwrap());
        cached.validate_for(backend).unwrap();
    }
}

/// Exercise every positive sibling at an empty cut and across successive
/// event times. Feed all four tables straight back in, including the FEL.
fn assert_scalar_closure(image: &SimulationImage) {
    let mut cut = checkpoint(image.clone(), 0);
    assert_admitted(&cut);
    for _ in 0..4 {
        let Some(event) = cut.initial_events.first() else {
            break;
        };
        let end = event.key.time_ns.saturating_add(1);
        cut = checkpoint(cut, end);
        assert_admitted(&cut);
    }
}

pub fn resume(image: &SimulationImage, end: Option<u64>) -> RunResult {
    assert_admitted(image);
    assert_scalar_closure(image);
    let expected = run_scalar(image, end).unwrap();
    assert_admitted(&SimulationImage {
        host_states: expected.host_states.clone(),
        switch_states: expected.switch_states.clone(),
        initial_packets: expected.resident_packets.clone(),
        initial_events: expected.pending_events.clone(),
        ..image.clone()
    });
    for workers in [1, 2] {
        let config = CpuConfig {
            workers,
            ..CpuConfig::default()
        };
        let actual = run_cpu(image, end, config).unwrap().result;
        assert_eq!(actual, expected, "CPU {workers} at {end:?}");
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_eq!(
        days_executor::run_metal(image, end, Default::default())
            .unwrap()
            .result,
        expected
    );
    #[cfg(feature = "cuda")]
    assert_eq!(
        days_executor::run_cuda(image, end, Default::default())
            .unwrap()
            .result,
        expected
    );
    expected
}
