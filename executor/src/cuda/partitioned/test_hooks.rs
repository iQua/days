//! Partition exchange observations and device fixtures for CUDA tests.

use super::*;

pub(super) const CONTROL_WORDS: usize = 3;
const C_PART_EXPORT_VISITS: usize = C_PART_TRANSITIONS + 1;
const C_PART_IMPORT_VISITS: usize = C_PART_EXPORT_VISITS + 1;
const C_PART_COPY_VISITS: usize = C_PART_IMPORT_VISITS + 1;

#[derive(Default)]
pub(super) struct ExchangeVisits {
    staged_segments: u64,
}

impl ExchangeVisits {
    pub(super) fn reset(&mut self, control: &mut [u64], inbound: &[Frame]) {
        control[C_PART_EXPORT_VISITS..=C_PART_COPY_VISITS].fill(0);
        self.staged_segments = inbound.iter().map(|f| f.header().segments).sum();
    }
}

impl DeviceRunner<'_, '_> {
    /// Compare the kernels' visited channels with the segment counts on the wire.
    pub(super) fn audit_exchange_visits(
        &self,
        partition: &DevicePartition,
        frames: &[FrameRecord],
    ) -> Result<(), Failure> {
        let exported: u64 = frames.iter().map(|f| f.segments).sum();
        let actual = (
            partition.control[C_PART_EXPORT_VISITS],
            partition.control[C_PART_COPY_VISITS],
            partition.control[C_PART_IMPORT_VISITS],
        );
        let expected = (exported, exported, partition.visits.staged_segments);
        if actual != expected {
            return Err(self.own(
                CudaError::Validation(format!(
                    "partition {} after {} rounds: (export discovery, payload copy, import) channel visits {actual:?}, frame segments {expected:?}",
                    partition.partition, partition.rounds
                )),
                u64::MAX,
            ));
        }
        Ok(())
    }
}

/// Stage the peer frames in a fresh partition, launch only its import, and return the stream
/// ids appended to the specified LP's active list in device publication order.
#[doc(hidden)]
pub fn imported_channels_on_device_for_testing(
    image: &SimulationImage,
    map: &PartitionMap,
    node: NodeId,
    frames: &[Frame],
) -> Result<Vec<u64>, CudaError> {
    let config = CudaConfig {
        max_channel_events_per_stream: Some(2),
        ..CudaConfig::default()
    };
    let direct = direct_cuda(config.device_index)?;
    let held = direct.hold_partitioned_module(None)?;
    let me = map.owner(node.0 as usize);
    let mut plan = CudaPlan::new_partitioned(
        image,
        None,
        config,
        ObservationMode::Summary,
        &mut Default::default(),
        &mut Default::default(),
        PlanOwnership::new(map, me),
    )?;
    let (mut plane, mut layout) = partition_plane(image, map, me, &mut plan)?;
    if let Some(failure) = layout
        .stage_import(frames, image, map)
        .map_err(|error| CudaError::Validation(error.to_string()))?
    {
        return Err(failure.error);
    }
    let start = layout.import_table_offset;
    plane[start..start + layout.import_words.len()].copy_from_slice(&layout.import_words);
    plan.control
        .resize(C_PART_EXPORT_WORDS + layout.exports.len(), 0);
    plan.control[C_PART_ARMED] = 1;
    let meta = plan.stream_layout.lp_stream_meta_offset + node.0 as usize * LP_STREAM_META_WORDS;
    let active = plan.stream_state[meta + 2] as usize;
    let before = plan.stream_state[meta + 3] as usize;
    let buffers = CudaBuffers::upload(&direct.stream, plan, direct.provisioning, Some(plane))?;
    launch(
        &direct.stream,
        &held.module.import,
        &buffers,
        LaunchConfig {
            grid_dim: (1, 1, 1),
            block_dim: (LANES as u32, 1, 1),
            shared_mem_bytes: 0,
        },
    )
    .map_err(|error| driver_error("import order test launch", error))?;
    let control = screen_plane_words(
        &direct.stream,
        buffers.planes[0].slice(..),
        "import control",
    )?;
    if control[CONTROL_ERROR] != 0 {
        return Err(decode_device_error(&control));
    }
    let state = &buffers.planes[25];
    let count = screen_plane_words(
        &direct.stream,
        state.slice(meta + 3..meta + 4),
        "active count",
    )?;
    let added = active + before * ACTIVE_STREAM_ENTRY_WORDS
        ..active + count[0] as usize * ACTIVE_STREAM_ENTRY_WORDS;
    let entries = screen_plane_words(
        &direct.stream,
        state.slice(added),
        "imported active entries",
    )?;
    Ok(entries
        .as_chunks::<ACTIVE_STREAM_ENTRY_WORDS>()
        .0
        .iter()
        .map(|entry| entry[0])
        .collect())
}

/// Test-only: packs one frame on device `device_index` with the partitioned module's
/// `days_partition_end`, from shadow rings holding `segments` (`(channel, record words)`, each a
/// whole number of channel records, ascending by channel), as round `round` of partition `source`
/// for partition `target`. Returns the frame's words.
#[doc(hidden)]
pub fn pack_frame_on_device_for_testing(
    device_index: usize,
    round: u64,
    source: usize,
    target: usize,
    segments: &[(usize, Vec<u64>)],
) -> Result<Vec<u64>, CudaError> {
    let direct = direct_cuda(device_index)?;
    let held = direct.hold_partitioned_module(None)?;
    let channels = segments
        .iter()
        .map(|(channel, _)| channel + 1)
        .max()
        .unwrap_or(1);
    let records = segments
        .iter()
        .map(|(_, words)| words.len() / CHANNEL_RECORD_WORDS)
        .collect::<Vec<_>>();
    // `stream_state`: per channel `{offset, capacity, head 0, count 0}`, the batch words, then the
    // round scratch (the sweep partials stay zero: no pending time).
    let batch_offset = channels * ARENA_META_WORDS;
    let scratch_offset = batch_offset + channels * CHANNEL_BATCH_WORDS;
    let scratch_words = crate::device_sizing::round_scratch_words(0)
        .ok_or_else(|| CudaError::Validation("round scratch overflows".into()))?;
    let mut stream_state = vec![0_u64; scratch_offset + scratch_words];
    let mut stream_records = Vec::new();
    for ((channel, words), count) in segments.iter().zip(&records) {
        stream_state[channel * ARENA_META_WORDS] = stream_records.len() as u64;
        stream_state[channel * ARENA_META_WORDS + 1] = *count as u64;
        stream_state[batch_offset + channel * CHANNEL_BATCH_WORDS] = *count as u64;
        stream_records.extend_from_slice(words);
    }
    let mut params = vec![0_u64; 34];
    params[13] = u64::MAX;
    params[24] = batch_offset as u64;
    params[30] = scratch_offset as u64;
    params[PARAM_PFC_OFFSET] = NONE;
    let mut control = vec![0_u64; C_PART_EXPORT_WORDS + 1];
    control[CONTROL_ROUNDS] = round + 1;
    let list_offset = PP_HEADER_WORDS + PP_EXPORT_DEST_WORDS;
    let frame_offset = list_offset + segments.len();
    let frame_words = FRAME_HEADER_WORDS
        + records
            .iter()
            .map(|count| SEGMENT_HEADER_WORDS + count * CHANNEL_RECORD_WORDS)
            .sum::<usize>();
    let mut plane = vec![0_u64; frame_offset + frame_words];
    plane[PP_ME] = source as u64;
    plane[PP_EXPORT_DEST_COUNT] = 1;
    plane[PP_EXPORT_DEST_OFFSET] = PP_HEADER_WORDS as u64;
    plane[PP_HEADER_WORDS..PP_HEADER_WORDS + PP_EXPORT_DEST_WORDS].copy_from_slice(&[
        target as u64,
        list_offset as u64,
        segments.len() as u64,
        frame_offset as u64,
        0, // The fixture only runs the export, so its bitmap starts at word zero.
    ]);
    let mut bitmap = vec![0; segments.len().div_ceil(64).max(1)];
    for (index, ((channel, _), count)) in segments.iter().zip(&records).enumerate() {
        plane[list_offset + index] = *channel as u64;
        if *count != 0 {
            bitmap[index / 64] |= 1 << (index % 64);
        }
    }
    let mut host_planes = (0..30).map(|_| vec![0_u64]).collect::<Vec<_>>();
    host_planes[0] = control;
    host_planes[1] = params;
    host_planes[19] = bitmap;
    host_planes[25] = stream_state;
    host_planes[26] = stream_records;
    host_planes[29] = plane;
    let planes = host_planes
        .into_iter()
        .map(|words| {
            CudaBuffer::from_host(&direct.stream, words, direct.provisioning)
                .map_err(|error| driver_error("frame test plane", error))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut arguments = direct.stream.launch_builder(&held.module.end);
    for plane in &planes {
        arguments.arg(plane);
    }
    unsafe {
        arguments.launch(LaunchConfig {
            grid_dim: (1, 1, 1),
            block_dim: (LANES as u32, 1, 1),
            shared_mem_bytes: 0,
        })
    }
    .map_err(|error| driver_error("frame test launch", error))?;
    let control = screen_plane_words(&direct.stream, planes[0].slice(..), "frame test control")?;
    if control[CONTROL_ERROR] != 0 {
        return Err(decode_device_error(&control));
    }
    let length = control[C_PART_EXPORT_WORDS] as usize;
    screen_plane_words(
        &direct.stream,
        planes[29].slice(frame_offset..frame_offset + length),
        "frame test frame",
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::partition::{PartitionKind, PartitionPolicy, PartitionedConfig, run_partitioned};

    #[test]
    fn requested_device_rounds_match_the_single_cpu_and_direct_device_runs() {
        let image = crate::stage_sizing::tests::local_request_reply_image();
        for cut in [Some(0), Some(5), None] {
            let mut config =
                PartitionedConfig::cpu(1, PartitionPolicy::Lpt, crate::CpuConfig::default());
            let run = |config: &PartitionedConfig| {
                run_partitioned(&image, cut, config, ObservationMode::Summary).unwrap()
            };
            config.round_records = true;
            let cpu = run(&config);
            config.kinds[0] = PartitionKind::Cuda {
                config: CudaConfig::default(),
            };
            config.timing = true;
            let recorded = run(&config);
            config.round_records = false;
            let direct = run(&config);
            assert_eq!(recorded.rounds, cpu.rounds);
            assert_eq!(recorded.result, cpu.result);
            assert_eq!(recorded.result, direct.result);
            // Only the partition runner reports the memory of its one partition.
            let mut totals = recorded.totals;
            assert_eq!(totals.partition_memory.len(), 1);
            totals.partition_memory.clear();
            assert_eq!(totals, direct.totals);
            assert!(direct.rounds.is_empty());
        }
    }

    #[test]
    fn mixed_import_retries_at_shutdown_and_before_the_next_round() {
        use crate::partition::frame::tests::{REQUEST_REPLY_NS, late_request_reply};

        let image = late_request_reply(crate::Backend::Cuda, REQUEST_REPLY_NS);
        let start = image.initial_events[0].key.time_ns;
        // The first cut imports the CPU request at shutdown. The other two exercise
        // ordinary import, then the CUDA reply at the stop, pending and drained.
        for cut in [Some(start + 1), Some(image.stop_time_ns), None] {
            let mut config =
                PartitionedConfig::cpu(2, PartitionPolicy::Lpt, crate::CpuConfig::default());
            config.round_records = true;
            let run = |config: &PartitionedConfig| {
                run_partitioned(&image, cut, config, ObservationMode::Summary)
            };
            let cpu = run(&config).unwrap();
            let device = |budget| PartitionKind::Cuda {
                config: CudaConfig {
                    max_channel_events_per_stream: Some(0),
                    max_capacity_retries: budget,
                    ..CudaConfig::default()
                },
            };
            config.kinds[1] = device(0);
            assert!(matches!(
                run(&config),
                Err(PartitionError::Cuda(CudaError::CapacityExceeded {
                    arena: CudaArena::ChannelInbox,
                    stream: Some(0),
                    capacity: 0,
                    demand: 1,
                    ..
                }))
            ));
            config.kinds[1] = device(16);
            let mixed = run(&config).unwrap();
            assert_eq!(mixed.device_retry_trace[0].stream, Some(0));
            assert_eq!(mixed.rounds.len() as u64, mixed.totals.rounds);
            assert_eq!(mixed.rounds, cpu.rounds);
            for round in &mixed.rounds {
                assert_eq!(round.post_import_minimum_ns, Some(round.frontier_ns));
            }
            assert_eq!(
                mixed.result.into_run_result(&image).unwrap(),
                crate::run_scalar(&image, cut).unwrap()
            );
        }
    }
}
