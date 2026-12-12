#![cfg(all(feature = "test", feature = "metal", target_vendor = "apple"))]

use days_executor::{
    MetalConfig, ObservationMode, size_default_device_plan, size_metal_plan_for_testing,
};

#[test]
fn sizing_report_includes_all_event_slots_for_roce() {
    let path =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("configs/p15/roce_lossless_pfc.toml");
    let image = days::scenario::compile_config(&path).unwrap();
    let reported = size_default_device_plan(&image).unwrap();
    let planned = size_metal_plan_for_testing(
        &image,
        None,
        MetalConfig::default(),
        ObservationMode::Summary,
    )
    .unwrap();
    // Event counts are shared capacity semantics, independent of
    // backend-specific layout differences such as indirect-dispatch words.
    let slots = |arenas: days_executor::DeviceEventArenaSizing| {
        (
            arenas.fallback_heap_event_slots,
            arenas.channel_stream_event_slots,
        )
    };
    assert_eq!(
        slots(reported.event_arenas),
        slots(planned.event_arenas),
        "device-sizing-report should count reserved RoCE fallback and channel slots (reported {} bytes, Metal {} bytes)",
        reported.total_device_bytes,
        planned.total_device_bytes,
    );
}
