#![cfg(all(
    feature = "metal",
    target_vendor = "apple",
    target_pointer_width = "64"
))]

#[path = "support/continuation.rs"]
mod continuation;

use days_executor::{
    Backend, ConstantGenerator, EventKind, FlowGeneratorKind, GeneratorTermination, MetalConfig,
    MetalError, ObservationMode, PacketKind, RateGenerator, event_phase,
    run_metal_with_observations, run_scalar_rounds_with_observations, run_scalar_with_observations,
    validate,
};

#[test]
fn rate_source_at_max_stop_counts_the_zero_tick() {
    let mut image = continuation::tcp_service_continuation_image();
    image.stop_time_ns = u64::MAX - 1;
    image.initial_packets[0].kind = PacketKind::Data;
    image.initial_packets[0].size_bytes = 1;
    image.host_states[1].tcp_receivers.clear();
    image.channels.truncate(1);
    image.initial_events[0].kind = EventKind::PacingTimer;
    image.initial_events[0].key.phase = event_phase(EventKind::PacingTimer);
    image.host_states[0].generators[0].kind = FlowGeneratorKind::Rate(RateGenerator {
        first_pacing_time_ns: 0,
        pacing_interval_ns: 1,
        packet_size_bytes: 1,
        total_bytes: 10,
        rate_numerator_bits_per_second: 8_000_000_000,
        rate_denominator: 1,
        credit_quanta: 0,
    });
    assert!(
        validate(&image, Backend::Metal)
            .unwrap_err()
            .to_string()
            .contains("service and timer horizon")
    );
    // Keep the full-domain sizing check independent of execution admission.
    let full = days_executor::size_default_device_plan(&image).unwrap();
    image.stop_time_ns -= 10 * image.links[0].delay_ns(1).unwrap() + 1;
    validate(&image, Backend::Metal).unwrap();
    assert_eq!(
        days_executor::size_default_device_plan(&image).unwrap(),
        full
    );
    let mode = ObservationMode::Summary;
    let mut scalar = run_scalar_with_observations(&image, None, mode).unwrap();
    scalar.diagnostics = None;
    assert_eq!(scalar.summary.received_packets, 10);
    let metal = run_metal_with_observations(&image, None, MetalConfig::default(), mode)
        .expect("the finite source must finish at the admission boundary");
    assert_eq!(metal.result, scalar);
}

#[test]
fn oversized_queue_is_refused_before_host_materialization() {
    let mut image = continuation::tcp_service_continuation_image();
    // A packet every ns on a 100 Gb/s link needs 2 ns of serialization. The
    // default planner charges 2^57 source queue records, each 14 u64s. The
    // word count fits usize, but the byte count exceeds isize::MAX.
    image.stop_time_ns = 1 << 57;
    image.initial_packets[0].kind = PacketKind::Data;
    image.initial_packets[0].size_bytes = 16;
    image.host_states[1].tcp_receivers.clear();
    image.channels.truncate(1);
    image.host_states[0].generators[0].kind = FlowGeneratorKind::Constant(ConstantGenerator {
        first_departure_ns: 0,
        interval_ns: 1,
        packet_size_bytes: 16,
        termination: GeneratorTermination::DurationNs(image.stop_time_ns),
    });
    validate(&image, Backend::Metal).unwrap();
    let mode = ObservationMode::Summary;
    run_scalar_rounds_with_observations(&image, Some(1), mode).unwrap();

    let config = MetalConfig {
        max_device_bytes: Some(1),
        ..MetalConfig::default()
    };
    let result = run_metal_with_observations(&image, Some(1), config, mode);
    assert!(
        matches!(
            result,
            Err(MetalError::DeviceMemoryExceeded { .. } | MetalError::Validation(_))
        ),
        "an infeasible plan must return a typed error"
    );
}

#[cfg(feature = "planner-test-hooks")]
#[test]
fn empty_inbound_plan_charges_physical_upload_words() {
    let mut image = continuation::tcp_service_continuation_image();
    image.flows.clear();
    image.initial_events.clear();
    image.initial_packets.clear();
    image.channels.clear();
    image.host_states[0].generators.clear();
    image.host_states[1].tcp_receivers.clear();
    let plan = days_executor::size_metal_plan_for_testing(
        &image,
        None,
        MetalConfig::default(),
        ObservationMode::Summary,
    )
    .unwrap();
    // SharedBuffer::new and SharedBuffer::zeroed upload at least one word
    // for every plane. Admission must account for the same physical bytes.
    let upload_bytes: usize = plan
        .planes
        .iter()
        .map(|plane| plane.words.max(1) * std::mem::size_of::<u64>())
        .sum();
    let empty: Vec<_> = plan
        .planes
        .iter()
        .filter(|plane| plane.words == 0)
        .map(|plane| plane.name)
        .collect();
    assert_eq!(plan.total_device_bytes, upload_bytes, "omitted {empty:?}");
}
