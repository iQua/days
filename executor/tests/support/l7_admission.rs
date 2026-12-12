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

pub fn checkpoint(mut image: SimulationImage, end: u64) -> SimulationImage {
    validate(&image, Backend::Scalar).unwrap();
    let prefix = run_scalar(&image, Some(end)).unwrap();
    image.host_states = prefix.host_states;
    image.switch_states = prefix.switch_states;
    image.initial_events = prefix.pending_events;
    image.initial_packets = prefix.resident_packets;
    image
}

pub fn resume(image: &SimulationImage, end: Option<u64>) -> RunResult {
    for backend in BACKENDS {
        validate(image, backend).unwrap();
        let cached = RunImage::from(ValidatedImage::new(image.clone(), backend).unwrap());
        cached.validate_for(backend).unwrap();
    }
    let expected = run_scalar(image, end).unwrap();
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
