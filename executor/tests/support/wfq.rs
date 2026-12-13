//! WFQ admission must agree on direct validation, construction and backend changes.

use days_executor::{Backend, RunImage, SimulationImage, ValidatedImage, validate};

pub fn assert_host_only(image: &SimulationImage) {
    let cached = RunImage::from(ValidatedImage::new(image.clone(), Backend::Scalar).unwrap());
    for workers in [1, 2] {
        cached.validate_for(Backend::Cpu { workers }).unwrap();
    }
    for device in [Backend::Metal, Backend::Cuda] {
        let error = validate(image, device).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("WFQ requires exact unbounded arithmetic"),
            "{device}: {error}"
        );
        assert_eq!(
            ValidatedImage::new(image.clone(), device).unwrap_err(),
            error
        );
        assert_eq!(cached.validate_for(device).unwrap_err(), error);
    }
}
