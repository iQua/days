use assert_cmd::cargo::cargo_bin_cmd;

#[test]
fn k48_wide_sizing_dry_run_is_host_only_and_reproduces_load30_arenas() {
    let fixture = "configs/benchmarks/width_via_load_k48_h16/\
                   fattree_k48_h16_load_30_sustained.toml";
    let output = cargo_bin_cmd!("device-sizing-report")
        .arg(fixture)
        .output()
        .expect("sizing dry-run must launch");
    assert!(
        output.status.success(),
        "sizing dry-run failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("sizing report must be UTF-8");
    assert!(stdout.contains(
        "record=device_sizing_protocol \
         mode=host_arithmetic_only allocates_device=false executes_simulation=false plane_count=29"
    ));
    assert_eq!(
        stdout
            .lines()
            .filter(|line| line.starts_with("record=device_sizing_plane "))
            .count(),
        29
    );
    let plane_names = stdout
        .lines()
        .filter(|line| line.starts_with("record=device_sizing_plane "))
        .map(|line| {
            line.split_whitespace()
                .find_map(|field| field.strip_prefix("name="))
                .expect("plane record must name the plane")
        })
        .collect::<Vec<_>>();
    assert_eq!(
        plane_names,
        [
            "control",
            "params",
            "node_state",
            "generators",
            "flows",
            "routes",
            "links",
            "fel_meta",
            "fel_records",
            "queue_meta",
            "queue_records",
            "in_service",
            "outbox",
            "worklist",
            "summary",
            "observed",
            "departures",
            "arrivals",
            "lp_state",
            "remote_meta",
            "remote_staging",
            "observation_meta",
            "inbound_meta",
            "inbound_producers",
            "merge_cursors",
            "stream_state",
            "stream_records",
            "scheduler_state",
            "tcp_state",
        ]
    );
    // P18 ring writes: the 2,907,067,776-byte staging plane is the one-word placeholder.
    assert!(
        stdout.contains("record=device_sizing_plane index=20 name=remote_staging words=1 bytes=8 ")
    );
    // Open-loop flows keep the 7-word receiver and 6-word ledger metadata rows.
    // This image has no ledger records, stages or RoCE receivers.
    const FLOWS: usize = 11_060 / 2;
    assert!(stdout.contains(&format!(
        "record=device_sizing_plane index=28 name=tcp_state words={} bytes={} ",
        13 * FLOWS,
        13 * FLOWS * 8
    )));
    // T21 fix 2 appended the per-round FEL root cache to `stream_state`: two words per LP. O2.12
    // additionally sizes stream records at their exact 11/5/10-word physical widths. The literals
    // below exclude the root-cache region so that its size remains image-derived.
    const LOWERED_LPS: usize = 147_456;
    let round_scratch_bytes = days_executor::device_sizing::round_scratch_words(LOWERED_LPS)
        .expect("round scratch must size")
        * std::mem::size_of::<u64>();
    // P17 merge: the LP stream lists in `stream_state` no longer store the generator stream ids,
    // one word for each of the image's 5,530 generator streams (one per flow, above).
    let p17_generator_id_bytes = FLOWS * std::mem::size_of::<u64>();
    // P18 ring writes: a streams plan stages nothing, so `stream_state` no longer holds one channel
    // id per staging slot. The plan staged 30,281,956 records (363,383,472 words of 12-word
    // records in the `remote_staging` plane at `5c7629ff`).
    const STAGING_SLOTS: usize = 363_383_472 / 12;
    let p18_staging_id_bytes = STAGING_SLOTS * std::mem::size_of::<u64>();
    assert!(stdout.contains(&format!(
        "record=device_sizing_arena \
         legacy_heap_event_slots=32775270 fallback_heap_event_slots=152986 \
         channel_stream_event_slots=2355300 service_stream_event_slots=294912 \
         generator_stream_event_slots=11060 heap_arena_bytes=21853024 \
         stream_arena_bytes={} total_event_arena_bytes={} \
         legacy_heap_arena_bytes=3675548832",
        490_621_544_usize + round_scratch_bytes - p17_generator_id_bytes - p18_staging_id_bytes,
        512_474_568_usize + round_scratch_bytes - p17_generator_id_bytes - p18_staging_id_bytes,
    )));
    assert!(stdout.contains("record=device_sizing_total plane_count=29 total_device_bytes="));
}

#[cfg(all(feature = "test", feature = "metal", target_vendor = "apple"))]
mod roce_event_slots {
    use days_executor::{
        MetalConfig, ObservationMode, size_default_device_plan, size_metal_plan_for_testing,
    };

    #[test]
    fn sizing_report_includes_all_event_slots_for_roce() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("configs/roce/roce_lossless_pfc.toml");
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
}
