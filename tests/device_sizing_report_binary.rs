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
    // Direct ring writes reduce the 2,907,067,776-byte staging plane to one word.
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
    // The baseline counts 11 words per channel record, 5 per service record and 10
    // per generator record. Derive round scratch separately from the LP count,
    // including two words per LP for cached event queue roots.
    const LOWERED_LPS: usize = 147_456;
    let round_scratch_bytes = days_executor::device_sizing::round_scratch_words(LOWERED_LPS)
        .expect("round scratch must size")
        * std::mem::size_of::<u64>();
    // Static LP stream lists omit one ID word for each of the 5,530 generator streams.
    let generator_id_bytes = FLOWS * std::mem::size_of::<u64>();
    // Direct ring writes omit one channel ID per staging slot in `stream_state`.
    // The baseline has 363,383,472 words / 12 words per record = 30,281,956 slots.
    const STAGING_SLOTS: usize = 363_383_472 / 12;
    let staging_id_bytes = STAGING_SLOTS * std::mem::size_of::<u64>();
    assert!(stdout.contains(&format!(
        "record=device_sizing_arena \
         legacy_heap_event_slots=32775270 fallback_heap_event_slots=152986 \
         channel_stream_event_slots=2355300 service_stream_event_slots=294912 \
         generator_stream_event_slots=11060 heap_arena_bytes=21853024 \
         stream_arena_bytes={} total_event_arena_bytes={} \
         legacy_heap_arena_bytes=3675548832",
        490_621_544_usize + round_scratch_bytes - generator_id_bytes - staging_id_bytes,
        512_474_568_usize + round_scratch_bytes - generator_id_bytes - staging_id_bytes,
    )));
    assert!(stdout.contains("record=device_sizing_total plane_count=29 total_device_bytes="));
}

#[cfg(all(feature = "test", feature = "metal", target_vendor = "apple"))]
mod roce_event_slots {
    use days_executor::{
        MetalConfig, ObservationMode, size_default_device_plan, size_metal_plan_for_testing,
    };

    #[test]
    fn sizing_report_includes_all_event_slots_for_queue_pairs() {
        for file in [
            "configs/roce/roce_lossless_pfc.toml",
            "configs/roce/falcon.toml",
            "tests/falcon/alltoall.toml",
            "configs/tcp_bbr.toml",
            "tests/bbr/shared.toml",
        ] {
            let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(file);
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
                    arenas.legacy_heap_event_slots,
                    arenas.fallback_heap_event_slots,
                    arenas.channel_stream_event_slots,
                )
            };
            assert_eq!(
                slots(reported.event_arenas),
                slots(planned.event_arenas),
                "{file}: device-sizing-report should count reserved fallback and channel slots (reported {} bytes, Metal {} bytes)",
                reported.total_device_bytes,
                planned.total_device_bytes,
            );
        }
    }
}
