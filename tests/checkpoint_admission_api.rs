//! Checkpoint admission at the device readback and Scalar certificate boundaries.

use std::error::Error;

use days::scenario::compile_config;
use days_executor::{
    Backend, CaptureRequest, NodeKind, ObservationMode, RunImage, ValidatedImage, ValidationError,
    ensure_from_zero_image, run_scalar_with_certificate_capture, run_scalar_with_observations,
    taildrop_transitions_csv, validate,
};

const FIFO: &str = "configs/leanguard/sched_fifo.toml";
const BACKENDS: [Backend; 5] = [
    Backend::Scalar,
    Backend::Cpu { workers: 1 },
    Backend::Cpu { workers: 2 },
    Backend::Metal,
    Backend::Cuda,
];

#[test]
fn taking_owned_states_invalidates_even_a_rewrapped_verdict() {
    let image = compile_config(FIFO).unwrap();
    let mut borrowed = RunImage::from(&image);
    let tables = borrowed.take_states();
    assert_eq!(borrowed.image(), &image);
    for backend in BACKENDS {
        borrowed.validate_for(backend).unwrap();
        let mut owned = RunImage::from(ValidatedImage::new(image.clone(), backend).unwrap());
        owned.validate_for(backend).unwrap();
        assert_eq!(owned.take_states(), tables);

        let RunImage::Validated(inner) = owned else {
            unreachable!()
        };
        let rewrapped = RunImage::from(*inner);
        for requested in BACKENDS {
            let error = validate(rewrapped.image(), requested).unwrap_err();
            assert_eq!(rewrapped.validate_for(requested), Err(error));
        }
    }
}

#[test]
fn taildrop_export_checks_switch_slots_in_both_supplied_tables() {
    let image = compile_config(FIFO).unwrap();
    let (mut result, capture) =
        run_scalar_with_certificate_capture(&image, None, CaptureRequest::taildrop_only()).unwrap();
    taildrop_transitions_csv(&capture, &result, &image).unwrap();

    let mut invalid = image.clone();
    invalid.switch_states.clear();
    assert!(taildrop_transitions_csv(&capture, &result, &invalid).is_err());
    result.switch_states.clear();
    assert!(taildrop_transitions_csv(&capture, &result, &image).is_err());
}

#[test]
fn capture_validates_host_and_switch_slots_before_indexing() {
    let image = compile_config(FIFO).unwrap();
    ensure_from_zero_image(&image).unwrap();
    let (captured, _) =
        run_scalar_with_certificate_capture(&image, None, CaptureRequest::both()).unwrap();
    let ordinary = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    assert_eq!(captured, ordinary);

    for kind in [NodeKind::Host, NodeKind::Switch] {
        let mut invalid = image.clone();
        let node = invalid
            .nodes
            .iter_mut()
            .find(|node| node.kind == kind)
            .unwrap();
        node.state_slot = u32::MAX;
        let expected = validate(&invalid, Backend::Scalar).unwrap_err();
        let admission = ensure_from_zero_image(&invalid).unwrap_err();
        let capture = run_scalar_with_certificate_capture(&invalid, None, CaptureRequest::both())
            .unwrap_err();
        assert_eq!(capture, admission);
        assert_eq!(
            capture
                .source()
                .and_then(|e| e.downcast_ref::<ValidationError>()),
            Some(&expected)
        );
    }
}
