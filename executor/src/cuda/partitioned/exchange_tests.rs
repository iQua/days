//! Host-only partition planning, staging and retry tests.
use super::*;

#[test]
fn single_device_recording_has_identity_flow_rows_and_no_peers() {
    let image = crate::stage_sizing::tests::local_request_reply_image();
    let map = PartitionMap::single(image.nodes.len());
    let mut plan = CudaPlan::new_partitioned(
        &image,
        None,
        CudaConfig::default(),
        ObservationMode::Summary,
        &mut Default::default(),
        &mut Default::default(),
        PlanOwnership::new(&map, 0),
    )
    .unwrap();
    let common = plan.params.clone();
    let (_, layout, _) = prepare_exchange(&image, &map, 0, &mut plan).unwrap();
    assert_eq!(plan.params[..common.len()], common);
    assert_eq!(layout.slot_count, 0);
    assert!(layout.exports.is_empty());
    let rows = FlowRows::from_params(&plan.params);
    assert!(rows.is_partitioned());
    for flow in 0..image.flows.len() {
        assert_eq!(rows.source(flow), Some(flow));
        assert_eq!(rows.target(flow), Some(flow));
    }
}

// CPU exports at the final import of notify_round_bound (cut 2) and the Scalar
// checkpoint of rail_mini_tcp_allgather (30_733 to 31_234, LP 0 pinned to 1).
fn cpu_exports() -> [Frame; 2] {
    let fresh = Frame::parse(vec![
        1, 0, 0, 1, 1, 1, 58, 0, 0, 1, 58, 0, 0, 1, 0, 0, 1000, 11, 0, 0, 0,
    ])
    .unwrap();
    let burst = Frame::parse(vec![
        1, 0, 0, 1, 1, 2, 31653, 0, 8, 2, 31653, 0, 8, 68, 711, 49, 2535, 2, 191535, 27133, 0,
        32373, 0, 8, 71, 743, 49, 9000, 2, 194070, 28420, 0,
    ])
    .unwrap();
    assert_eq!(fresh.fnv1a64(), 16129614986456113815);
    assert_eq!(burst.fnv1a64(), 13645501555072946145);
    [fresh, burst]
}

// Only the inbound channel table and LP ownership participate in host staging.
fn import_fixture(capacities: Vec<u64>) -> (SimulationImage, PartitionMap, PlaneLayout) {
    let mut image = crate::stage_sizing::tests::local_request_reply_image();
    image.channels = vec![image.channels[0]; capacities.len()];
    let map = PartitionMap::from_owners(vec![0, 1], 2).unwrap();
    let layout = PlaneLayout {
        slot_count: capacities.iter().filter(|&&c| c != NONE).count(),
        import_records_capacity: capacities.iter().filter(|&&c| c != NONE).sum::<u64>() as usize
            * CHANNEL_RECORD_WORDS,
        import_capacities: capacities,
        import_table_offset: 0,
        import_cursors: vec![0; 2],
        import_nodes: Vec::new(),
        import_words: Vec::new(),
        staged_rows: 0..0,
        exports: Vec::new(),
        owned_count: 1,
    };
    (image, map, layout)
}

#[test]
fn cpu_exports_report_inbox_demand_before_staging() {
    for frame in cpu_exports() {
        let (stream, payload) = frame.segments().next().unwrap();
        let demand = frame.header().records as usize;
        let stage = |capacity: usize| {
            let mut capacities = vec![NONE; stream + 1];
            capacities[stream] = capacity as u64;
            let (image, map, mut layout) = import_fixture(capacities);
            let fault = layout
                .stage_import(std::slice::from_ref(&frame), &image, &map)
                .unwrap();
            if capacity >= demand {
                assert!(fault.is_none());
                assert_eq!(&layout.import_words[layout.staged_rows.end..], payload);
            } else {
                assert_eq!(layout.import_words.capacity(), 0);
                assert!(layout.staged_rows.is_empty());
            }
            fault
        };
        for capacity in [0, 1, 2] {
            let Some(failure) = stage(capacity) else {
                assert!(capacity >= demand);
                continue;
            };
            let error = CudaError::CapacityExceeded {
                arena: CudaArena::ChannelInbox,
                node: None,
                flow: None,
                stream: Some(stream),
                capacity,
                demand,
            };
            assert_eq!(failure.error, error);
            let fault = DeviceFault {
                partition: 1,
                rank: u64::MAX,
                failure,
            };
            let mut retry = DeviceRetry::new(CudaConfig {
                max_channel_events_per_stream: Some(capacity),
                max_capacity_retries: 1,
                ..CudaConfig::default()
            })
            .unwrap();
            let mut planned = retry.clone();
            assert_eq!(
                planned.channel_floors.channel(stream, capacity),
                Some(capacity)
            );
            retry.apply(Some(planned), fault.clone()).unwrap();
            let &[record] = retry.trace() else {
                panic!("expected one retry")
            };
            assert_eq!(
                (record.stream, record.capacity, record.demand),
                (Some(stream), capacity, demand)
            );
            let grown = retry.channel_floors.channel(stream, capacity).unwrap();
            assert_eq!(grown, record.grown_capacity);
            assert!(stage(grown).is_none());

            let mut strict = DeviceRetry::new(CudaConfig {
                max_capacity_retries: 0,
                ..CudaConfig::default()
            })
            .unwrap();
            assert_eq!(strict.apply(None, fault), Err(error));
            assert!(strict.trace().is_empty());
        }
    }
}

#[test]
fn oversize_is_per_stream_and_never_masks_bad_frames() {
    let [fresh, burst] = cpu_exports();
    // There is ample aggregate room, but stream 8 has only one slot.
    let (image, map, mut layout) = import_fixture(vec![10, 0, 0, 0, 0, 0, 0, 0, 1]);
    let fault = layout
        .stage_import(std::slice::from_ref(&burst), &image, &map)
        .unwrap()
        .unwrap();
    assert!(matches!(
        fault.error,
        CudaError::CapacityExceeded {
            stream: Some(8),
            ..
        }
    ));
    assert!(layout.import_words.is_empty());

    let mut combined = fresh.into_words();
    combined[4] = 2;
    combined[5] = 3;
    combined.extend_from_slice(&burst.words()[FRAME_HEADER_WORDS..]);
    let frames = [Frame::parse(combined).unwrap()];
    let (image, map, mut layout) = import_fixture(vec![0; 9]);
    let fault = layout.stage_import(&frames, &image, &map).unwrap().unwrap();
    assert!(matches!(
        fault.error,
        CudaError::CapacityExceeded {
            stream: Some(0),
            ..
        }
    ));
    assert_eq!(fault.channel_faults.demand(8, 0), 2);

    // The first segment overflows. An unknown or non-inbound second channel must
    // still be a hard error, even when the first one would have caused a retry.
    for capacities in [vec![0], vec![0, 0, 0, 0, 0, 0, 0, 0, NONE]] {
        let (image, map, mut layout) = import_fixture(capacities);
        assert!(matches!(
            layout.stage_import(&frames, &image, &map),
            Err(ExecutionError::InvalidFrame(_))
        ));
        assert!(layout.import_words.is_empty());
    }
}
