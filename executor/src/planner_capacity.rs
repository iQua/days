//! Linear-pass lookup tables shared by the production device planners.

use std::collections::HashMap;

use crate::{
    EventKind, FlowGeneratorKind, GeneratorStatus, NodeId, NodeKind, PacketKind, SimulationImage,
    TcpGenerator, device_sizing::paced_single_source_queue_bound,
};

use crate::device_event_record::{EVENT_WORDS, stored_event_words, stream_event_class};
use crate::device_sizing::{
    ACTIVE_STREAM_ENTRY_WORDS, ARENA_META_WORDS, CHANNEL_BATCH_WORDS, INBOUND_META_WORDS,
    LP_STREAM_META_WORDS, OUTBOUND_ENTRY_WORDS, OUTBOUND_META_WORDS, TCP_RANGE_WORDS,
    materialize_minimum_packet_sizes, update_minimum_packet_size,
};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct StreamLayout {
    pub(crate) stream_count: usize,
    pub(crate) channel_count: usize,
    pub(crate) service_stream_base: usize,
    pub(crate) generator_stream_base: usize,
    pub(crate) lp_stream_meta_offset: usize,
    pub(crate) lp_stream_ids_offset: usize,
    pub(crate) lp_active_ids_offset: usize,
    pub(crate) outbound_meta_offset: usize,
    pub(crate) outbound_entries_offset: usize,
    pub(crate) channel_batch_offset: usize,
    pub(crate) staging_channel_offset: usize,
    pub(crate) channel_high_water_offset: usize,
    pub(crate) round_scratch_offset: usize,
}

/// Keep only the capacity inputs and adjacency lists until admission. The
/// stream plane also needs the root keys from the freshly packed FEL.
#[derive(Default)]
pub(crate) struct StreamState {
    pub words: usize,
    pub channel_caps: Vec<usize>,
    pub service_caps: Vec<usize>,
    pub generator_capacity: usize,
    pub lp_streams: Vec<Vec<u64>>,
    pub outbound: Vec<Vec<(u64, u64)>>,
}

impl StreamState {
    pub(crate) fn pack(
        self,
        layout: StreamLayout,
        fel_meta: &[u64],
        fel_records: &[u64],
    ) -> Vec<u64> {
        const NONE: u64 = u64::MAX;
        let Self {
            words,
            channel_caps,
            service_caps,
            generator_capacity,
            lp_streams,
            outbound,
        } = self;
        let StreamLayout {
            stream_count,
            channel_count,
            service_stream_base,
            generator_stream_base,
            lp_stream_meta_offset,
            lp_stream_ids_offset,
            lp_active_ids_offset,
            outbound_meta_offset,
            outbound_entries_offset,
            channel_batch_offset,
            ..
        } = layout;
        let mut state = vec![0; words];
        let capacities = channel_caps
            .into_iter()
            .chain(service_caps)
            .chain(std::iter::repeat_n(
                generator_capacity,
                stream_count - generator_stream_base,
            ));
        let mut offset = 0;
        for (stream, capacity) in capacities.enumerate() {
            let base = stream * ARENA_META_WORDS;
            state[base] = offset as u64;
            state[base + 1] = capacity as u64;
            offset += capacity
                * stored_event_words(stream_event_class(
                    stream,
                    service_stream_base,
                    generator_stream_base,
                ));
        }
        let mut declared_cursor = lp_stream_ids_offset;
        let mut active_cursor = lp_active_ids_offset;
        for (node, streams) in lp_streams.iter().enumerate() {
            let meta = lp_stream_meta_offset + node * LP_STREAM_META_WORDS;
            state[meta] = declared_cursor as u64;
            state[meta + 1] = streams.len() as u64;
            state[meta + 2] = active_cursor as u64;
            let prefix =
                &streams[..streams.partition_point(|&id| id < generator_stream_base as u64)];
            state[declared_cursor..declared_cursor + prefix.len()].copy_from_slice(prefix);
            declared_cursor += prefix.len();
            let fel_count = fel_meta[node * ARENA_META_WORDS + 3];
            if fel_count != 0 {
                state[active_cursor] = NONE;
                let root = fel_meta[node * ARENA_META_WORDS] as usize * EVENT_WORDS;
                state[active_cursor + 1..active_cursor + ACTIVE_STREAM_ENTRY_WORDS]
                    .copy_from_slice(&fel_records[root..root + 4]);
                state[meta + 3] = 1;
            }
            active_cursor += (streams.len() + 1) * ACTIVE_STREAM_ENTRY_WORDS;
        }

        let mut outbound_cursor = outbound_entries_offset;
        for (node, entries) in outbound.iter().enumerate() {
            let meta = outbound_meta_offset + node * OUTBOUND_META_WORDS;
            state[meta] = outbound_cursor as u64;
            state[meta + 1] = entries.len() as u64;
            for &(target, channel) in entries {
                state[outbound_cursor] = target;
                state[outbound_cursor + 1] = channel;
                outbound_cursor += OUTBOUND_ENTRY_WORDS;
            }
        }
        for channel in 0..channel_count {
            let batch = channel_batch_offset + channel * CHANNEL_BATCH_WORDS;
            state[batch + 1] = NONE;
            state[batch + 2] = NONE;
        }

        state
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TcpMinimumPacketSize {
    #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
    One,
}

impl TcpMinimumPacketSize {
    #[cfg(any(test, feature = "planner-test-hooks"))]
    fn legacy_uses_precomputed_table(self) -> bool {
        match self {
            #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
            Self::One => true,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlannerCapacityMode {
    Precomputed,
    #[cfg(any(test, feature = "planner-test-hooks"))]
    Legacy,
}

#[derive(Clone, Copy, Debug)]
struct GeneratorLocation {
    host: usize,
    generator: usize,
}

pub(crate) struct PlannerCapacityContext {
    mode: PlannerCapacityMode,
    tcp_minimum_packet_size: TcpMinimumPacketSize,
    source_queue_bounds: Vec<usize>,
    generator_round_bursts: Vec<usize>,
    minimum_packet_sizes: Vec<[u64; 2]>,
    tcp_ledger_segment_bounds: Vec<usize>,
    tcp_receiver_range_bounds: Vec<usize>,
    tcp_fallback_timer_bounds: Vec<usize>,
    flow_to_generator: Vec<Option<GeneratorLocation>>,
    host_to_lp: Vec<Option<NodeId>>,
    #[cfg(any(test, feature = "planner-test-hooks"))]
    lookahead: Option<u64>,
    /// Endpoint the plan is sized for: the image's own, or an earlier probe endpoint. Only the
    /// legacy comparison path recomputes bounds from it; the precomputed table already holds them.
    #[cfg(any(test, feature = "planner-test-hooks"))]
    planning_horizon_ns: u64,
}

impl PlannerCapacityContext {
    pub(crate) fn new(
        image: &SimulationImage,
        data_counts: &[usize],
        lookahead: Option<u64>,
        planning_horizon_ns: u64,
        tcp_minimum_packet_size: TcpMinimumPacketSize,
        mode: PlannerCapacityMode,
    ) -> Self {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if mode == PlannerCapacityMode::Legacy {
            return Self {
                mode,
                tcp_minimum_packet_size,
                source_queue_bounds: Vec::new(),
                generator_round_bursts: Vec::new(),
                minimum_packet_sizes: if tcp_minimum_packet_size.legacy_uses_precomputed_table() {
                    precompute_minimum_packet_sizes(image, tcp_minimum_packet_size)
                } else {
                    Vec::new()
                },
                tcp_ledger_segment_bounds: Vec::new(),
                tcp_receiver_range_bounds: Vec::new(),
                tcp_fallback_timer_bounds: Vec::new(),
                flow_to_generator: Vec::new(),
                host_to_lp: Vec::new(),
                lookahead,
                planning_horizon_ns,
            };
        }

        let flow_count = image.flows.len();
        let mut flows_per_source = vec![0_usize; image.nodes.len()];
        for flow in &image.flows {
            flows_per_source[flow.source.0 as usize] =
                flows_per_source[flow.source.0 as usize].saturating_add(1);
        }

        let mut initial_data_count = vec![0_usize; flow_count];
        let mut initial_data_payload = vec![None; flow_count];
        let mut initial_data_size = vec![0_u64; flow_count];
        let mut payload_to_flow = HashMap::with_capacity(image.initial_packets.len());
        let mut minimum_packet_sizes = vec![[0_u64; 2]; flow_count];
        for packet in &image.initial_packets {
            let flow = packet.flow.0 as usize;
            let class = usize::from(!packet.kind.is_data());
            // The queue-pair pacing token and a compute stage's timer token are zero-byte
            // source-local timers, never packets on a link, so they bound no serialization
            // interval.
            if !packet.kind.is_timer_token() && !is_compute_timer_token(packet) {
                update_minimum_packet_size(
                    &mut minimum_packet_sizes[flow][class],
                    packet.size_bytes,
                );
            }
            if packet.kind == PacketKind::Data {
                initial_data_count[flow] = initial_data_count[flow].saturating_add(1);
                initial_data_payload[flow].get_or_insert(packet.id);
                initial_data_size[flow] = packet.size_bytes;
                payload_to_flow.insert(packet.id, flow);
            }
        }

        let mut flow_to_generator = vec![None; flow_count];
        let mut generator_round_bursts = vec![0_usize; flow_count];
        for (host, state) in image.host_states.iter().enumerate() {
            for (generator_slot, generator) in state.generators.iter().enumerate() {
                let flow = generator.flow.0 as usize;
                flow_to_generator[flow].get_or_insert(GeneratorLocation {
                    host,
                    generator: generator_slot,
                });
                let size = match generator.kind {
                    FlowGeneratorKind::Constant(constant) => constant.packet_size_bytes,
                    FlowGeneratorKind::Tcp(tcp) => match tcp_minimum_packet_size {
                        #[cfg(any(
                            feature = "cuda",
                            all(feature = "metal", target_vendor = "apple")
                        ))]
                        TcpMinimumPacketSize::One => {
                            let _ = tcp;
                            1
                        }
                    },
                    FlowGeneratorKind::Rate(rate) => {
                        crate::device_sizing::finite_generator_minimum_packet_size(
                            rate.total_bytes,
                            generator.bytes_emitted,
                            rate.packet_size_bytes,
                        )
                    }
                    FlowGeneratorKind::Dcqcn(dcqcn) => {
                        crate::device_sizing::finite_generator_minimum_packet_size(
                            dcqcn.rate.total_bytes,
                            generator.bytes_emitted,
                            dcqcn.rate.packet_size_bytes,
                        )
                    }
                    FlowGeneratorKind::Roce(_)
                    | FlowGeneratorKind::Swift(_)
                    | FlowGeneratorKind::Hpcc(_) => crate::device_sizing::ROCE_MIN_PACKET_BYTES,
                };
                // A compute stage's generator is a timer: it sources no packet.
                if !is_compute_timer_generator(generator.kind) {
                    update_minimum_packet_size(&mut minimum_packet_sizes[flow][0], size);
                }
                if let Some(feedback) = generated_feedback_size(generator.kind) {
                    update_minimum_packet_size(&mut minimum_packet_sizes[flow][1], feedback);
                }

                if !matches!(
                    generator.next_emission.status,
                    GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                ) {
                    continue;
                }
                let packet_count = data_counts[flow];
                let burst = crate::device_sizing::generator_round_burst(
                    &generator.kind,
                    packet_count,
                    lookahead,
                );
                generator_round_bursts[flow] = generator_round_bursts[flow].saturating_add(burst);
            }
        }
        materialize_minimum_packet_sizes(&mut minimum_packet_sizes);

        let mut tcp_ledger_segment_bounds = vec![0_usize; flow_count];
        let mut tcp_receiver_range_bounds = vec![1_usize; flow_count];
        let mut tcp_fallback_timer_bounds = vec![0_usize; flow_count];
        for (flow, location) in flow_to_generator.iter().copied().enumerate() {
            let Some(location) = location else {
                continue;
            };
            let FlowGeneratorKind::Tcp(tcp) =
                image.host_states[location.host].generators[location.generator].kind
            else {
                continue;
            };
            tcp_ledger_segment_bounds[flow] = crate::device_sizing::tcp_ledger_segment_bound(
                tcp,
                data_counts[flow],
                crate::device_sizing::tcp_horizon_round_trips(
                    planning_horizon_ns,
                    crate::device_sizing::tcp_minimum_round_trip_ns(image, flow, tcp),
                ),
            );
            tcp_receiver_range_bounds[flow] =
                crate::device_sizing::tcp_receiver_range_bound(tcp, data_counts[flow]);
            tcp_fallback_timer_bounds[flow] =
                crate::device_sizing::tcp_fallback_timer_packet_bound(data_counts[flow]);
        }

        let mut matching_arrivals = vec![0_usize; flow_count];
        for event in &image.initial_events {
            let Some(&flow_index) = payload_to_flow.get(&event.payload) else {
                continue;
            };
            let flow = &image.flows[flow_index];
            let source = &image.nodes[flow.source.0 as usize];
            if source.kind != NodeKind::Host {
                continue;
            }
            let state = &image.host_states[source.state_slot as usize];
            let [generator] = state.generators.as_slice() else {
                continue;
            };
            if event.target == flow.source
                && event.kind == EventKind::PacketArrival
                && event.payload == generator.next_emission.payload
                && event.key.time_ns == generator.next_emission.departure_time_ns
            {
                matching_arrivals[flow_index] = matching_arrivals[flow_index].saturating_add(1);
            }
        }

        let source_queue_bounds = image
            .flows
            .iter()
            .enumerate()
            .map(|(flow_index, flow)| {
                let packet_count = data_counts[flow_index];
                if packet_count == 0 {
                    return 0;
                }
                let Some(first_link) = flow.route.first().copied() else {
                    return packet_count;
                };
                let link = image.links[first_link.0 as usize];
                let serialization = crate::time::serialization_time_ns(
                    minimum_packet_sizes[flow_index][0],
                    link.rate_bps,
                )
                .expect("device validation established a positive finite serialization interval");
                let horizon_bound = crate::device_sizing::horizon_queue_packet_bound(
                    packet_count,
                    lookahead,
                    serialization,
                    link.propagation_ns,
                );
                if flows_per_source[flow.source.0 as usize] != 1 {
                    return horizon_bound;
                }
                let source = &image.nodes[flow.source.0 as usize];
                if source.kind != NodeKind::Host {
                    return packet_count;
                }
                let state = &image.host_states[source.state_slot as usize];
                let [generator] = state.generators.as_slice() else {
                    return packet_count;
                };
                if generator.flow.0 as usize != flow_index
                    || generator.next_emission.status != GeneratorStatus::Scheduled
                    || generator.packets_emitted != 0
                    || generator.bytes_emitted != 0
                    || !state.queue.is_empty()
                    || state.in_service.is_some()
                    || state.tx_ready_pending
                    || initial_data_count[flow_index] != 1
                    || initial_data_payload[flow_index] != Some(generator.next_emission.payload)
                    || matching_arrivals[flow_index] != 1
                {
                    return packet_count;
                }
                if first_link != state.egress_link {
                    return packet_count;
                }
                let FlowGeneratorKind::Constant(constant) = generator.kind else {
                    return packet_count;
                };
                if initial_data_size[flow_index] != constant.packet_size_bytes {
                    return packet_count;
                }
                let serialization = crate::time::serialization_time_ns(
                    constant.packet_size_bytes,
                    link.rate_bps,
                )
                .expect("device validation established a positive finite serialization interval");
                let paced = paced_single_source_queue_bound(
                    packet_count,
                    constant.interval_ns,
                    serialization,
                );
                if paced == packet_count {
                    packet_count
                } else {
                    state.queue.len().saturating_add(paced).min(packet_count)
                }
            })
            .collect();

        let mut host_to_lp = vec![None; image.host_states.len()];
        for node in &image.nodes {
            if node.kind == NodeKind::Host {
                if let Some(owner) = host_to_lp.get_mut(node.state_slot as usize) {
                    owner.get_or_insert(node.id);
                }
            }
        }

        let context = Self {
            mode,
            tcp_minimum_packet_size,
            source_queue_bounds,
            generator_round_bursts,
            minimum_packet_sizes,
            tcp_ledger_segment_bounds,
            tcp_receiver_range_bounds,
            tcp_fallback_timer_bounds,
            flow_to_generator,
            host_to_lp,
            #[cfg(any(test, feature = "planner-test-hooks"))]
            planning_horizon_ns,
            #[cfg(any(test, feature = "planner-test-hooks"))]
            lookahead,
        };
        context.debug_assert_sampled_minimum_packet_sizes(image);
        context
    }

    pub(crate) fn source_queue_packet_bound(
        &self,
        image: &SimulationImage,
        flow: usize,
        packet_count: usize,
    ) -> usize {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            let legacy = legacy_source_queue_packet_bound(image, flow, packet_count);
            if image
                .flows
                .iter()
                .filter(|candidate| candidate.source == image.flows[flow].source)
                .count()
                == 1
            {
                return legacy;
            }
            let Some(first_link) = image.flows[flow].route.first().copied() else {
                return legacy;
            };
            let link = image.links[first_link.0 as usize];
            return self.horizon_queue_packet_bound(
                image,
                flow,
                packet_count,
                PacketKind::Data,
                link,
                self.lookahead,
            );
        }
        let _ = (image, packet_count, self.mode);
        self.source_queue_bounds[flow]
    }

    pub(crate) fn generator_round_burst(
        &self,
        image: &SimulationImage,
        flow: usize,
        packet_count: usize,
        lookahead: Option<u64>,
    ) -> usize {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return legacy_generator_round_burst(image, flow, packet_count, lookahead);
        }
        let _ = (image, packet_count, lookahead);
        self.generator_round_bursts[flow]
    }

    pub(crate) fn minimum_packet_size(
        &self,
        image: &SimulationImage,
        flow: usize,
        packet_kind: PacketKind,
    ) -> u64 {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            if self.tcp_minimum_packet_size.legacy_uses_precomputed_table() {
                return self.minimum_packet_sizes[flow][usize::from(!packet_kind.is_data())];
            }
            return legacy_minimum_packet_size(
                image,
                flow,
                packet_kind,
                self.tcp_minimum_packet_size,
            );
        }
        let _ = (image, self.tcp_minimum_packet_size);
        self.minimum_packet_sizes[flow][usize::from(!packet_kind.is_data())]
    }

    /// Whether the flow's source generator is a DCQCN reaction point.
    pub(crate) fn dcqcn_generator(&self, image: &SimulationImage, flow: usize) -> bool {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return image
                .host_states
                .iter()
                .flat_map(|state| &state.generators)
                .find(|generator| generator.flow.0 as usize == flow)
                .is_some_and(|generator| matches!(generator.kind, FlowGeneratorKind::Dcqcn(_)));
        }
        self.flow_to_generator[flow].is_some_and(|location| {
            matches!(
                image.host_states[location.host].generators[location.generator].kind,
                FlowGeneratorKind::Dcqcn(_)
            )
        })
    }

    /// Whether the flow's source generator is a RoCE or HPCC queue pair.
    pub(crate) fn roce_generator(&self, image: &SimulationImage, flow: usize) -> bool {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return image
                .host_states
                .iter()
                .flat_map(|state| &state.generators)
                .find(|generator| generator.flow.0 as usize == flow)
                .is_some_and(|generator| {
                    matches!(
                        generator.kind,
                        FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_)
                    )
                });
        }
        self.flow_to_generator[flow].is_some_and(|location| {
            matches!(
                image.host_states[location.host].generators[location.generator].kind,
                FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_)
            )
        })
    }

    /// Whether the flow's source generator is a Swift delay-based RoCE queue pair.
    pub(crate) fn swift_generator(&self, image: &SimulationImage, flow: usize) -> bool {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return image
                .host_states
                .iter()
                .flat_map(|state| &state.generators)
                .find(|generator| generator.flow.0 as usize == flow)
                .is_some_and(|generator| matches!(generator.kind, FlowGeneratorKind::Swift(_)));
        }
        self.flow_to_generator[flow].is_some_and(|location| {
            matches!(
                image.host_states[location.host].generators[location.generator].kind,
                FlowGeneratorKind::Swift(_)
            )
        })
    }

    pub(crate) fn tcp_generator(
        &self,
        image: &SimulationImage,
        flow: usize,
    ) -> Option<TcpGenerator> {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return legacy_tcp_generator(image, flow);
        }
        let location = self.flow_to_generator[flow]?;
        match image.host_states[location.host].generators[location.generator].kind {
            FlowGeneratorKind::Tcp(tcp) => Some(tcp),
            FlowGeneratorKind::Constant(_)
            | FlowGeneratorKind::Rate(_)
            | FlowGeneratorKind::Dcqcn(_)
            | FlowGeneratorKind::Roce(_)
            | FlowGeneratorKind::Swift(_)
            | FlowGeneratorKind::Hpcc(_) => None,
        }
    }

    pub(crate) fn tcp_ledger_segment_bound(
        &self,
        image: &SimulationImage,
        flow: usize,
        planned_data_capacity: usize,
    ) -> usize {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return self.tcp_generator(image, flow).map_or(0, |tcp| {
                crate::device_sizing::tcp_ledger_segment_bound(
                    tcp,
                    planned_data_capacity,
                    crate::device_sizing::tcp_horizon_round_trips(
                        self.planning_horizon_ns,
                        crate::device_sizing::tcp_minimum_round_trip_ns(image, flow, tcp),
                    ),
                )
            });
        }
        let _ = (image, planned_data_capacity);
        self.tcp_ledger_segment_bounds[flow]
    }

    pub(crate) fn tcp_receiver_range_bound(
        &self,
        image: &SimulationImage,
        flow: usize,
        planned_data_capacity: usize,
    ) -> usize {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return self.tcp_generator(image, flow).map_or(1, |tcp| {
                crate::device_sizing::tcp_receiver_range_bound(tcp, planned_data_capacity)
            });
        }
        let _ = (image, planned_data_capacity);
        self.tcp_receiver_range_bounds[flow]
    }

    pub(crate) fn tcp_fallback_timer_bound(
        &self,
        image: &SimulationImage,
        flow: usize,
        planned_data_capacity: usize,
    ) -> usize {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return usize::from(self.tcp_generator(image, flow).is_some()).saturating_mul(
                crate::device_sizing::tcp_fallback_timer_packet_bound(planned_data_capacity),
            );
        }
        let _ = (image, planned_data_capacity);
        self.tcp_fallback_timer_bounds[flow]
    }

    pub(crate) fn horizon_queue_packet_bound(
        &self,
        image: &SimulationImage,
        flow: usize,
        whole_flow_packets: usize,
        packet_kind: PacketKind,
        link: crate::LinkDescriptor,
        lookahead: Option<u64>,
    ) -> usize {
        let serialization = crate::time::serialization_time_ns(
            self.minimum_packet_size(image, flow, packet_kind),
            link.rate_bps,
        )
        .expect("device validation established a positive finite serialization interval");
        crate::device_sizing::horizon_queue_packet_bound(
            whole_flow_packets,
            lookahead,
            serialization,
            link.propagation_ns,
        )
    }

    pub(crate) fn host_lp(&self, image: &SimulationImage, host_slot: usize) -> Option<NodeId> {
        #[cfg(any(test, feature = "planner-test-hooks"))]
        if self.mode == PlannerCapacityMode::Legacy {
            return image
                .nodes
                .iter()
                .find(|node| node.kind == NodeKind::Host && node.state_slot as usize == host_slot)
                .map(|node| node.id);
        }
        let _ = image;
        self.host_to_lp[host_slot]
    }

    /// Same gating story as `device_sizing::exact_plan_report`: the only callers are
    /// `cuda::assert_cuda_planner_bit_equal_for_testing` and
    /// `metal::assert_metal_planner_bit_equal_for_testing`, both `planner-test-hooks` functions in
    /// modules that only exist under `cuda` / `metal`.
    #[cfg(all(
        feature = "planner-test-hooks",
        any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))
    ))]
    pub(crate) fn matches_legacy(
        image: &SimulationImage,
        data_counts: &[usize],
        lookahead: Option<u64>,
        planning_horizon_ns: u64,
        tcp_minimum_packet_size: TcpMinimumPacketSize,
    ) -> bool {
        let precomputed = Self::new(
            image,
            data_counts,
            lookahead,
            planning_horizon_ns,
            tcp_minimum_packet_size,
            PlannerCapacityMode::Precomputed,
        );
        let legacy = Self::new(
            image,
            data_counts,
            lookahead,
            planning_horizon_ns,
            tcp_minimum_packet_size,
            PlannerCapacityMode::Legacy,
        );
        let flow_values_equal = image.flows.iter().enumerate().all(|(flow, _)| {
            let packet_count = data_counts[flow];
            precomputed.source_queue_packet_bound(image, flow, packet_count)
                == legacy.source_queue_packet_bound(image, flow, packet_count)
                && precomputed.generator_round_burst(image, flow, packet_count, lookahead)
                    == legacy.generator_round_burst(image, flow, packet_count, lookahead)
                && [PacketKind::Data, PacketKind::Feedback]
                    .into_iter()
                    .all(|kind| {
                        precomputed.minimum_packet_size(image, flow, kind)
                            == legacy.minimum_packet_size(image, flow, kind)
                    })
                && precomputed.tcp_generator(image, flow) == legacy.tcp_generator(image, flow)
                && precomputed.tcp_ledger_segment_bound(image, flow, packet_count)
                    == legacy.tcp_ledger_segment_bound(image, flow, packet_count)
                && precomputed.tcp_receiver_range_bound(image, flow, packet_count)
                    == legacy.tcp_receiver_range_bound(image, flow, packet_count)
                && precomputed.tcp_fallback_timer_bound(image, flow, packet_count)
                    == legacy.tcp_fallback_timer_bound(image, flow, packet_count)
        });
        flow_values_equal
            && image
                .host_states
                .iter()
                .enumerate()
                .all(|(host, _)| precomputed.host_lp(image, host) == legacy.host_lp(image, host))
    }

    #[cfg(debug_assertions)]
    fn debug_assert_sampled_minimum_packet_sizes(&self, image: &SimulationImage) {
        if self.mode != PlannerCapacityMode::Precomputed {
            return;
        }
        for flow in sampled_flow_indices(image.flows.len()) {
            for packet_kind in [PacketKind::Data, PacketKind::Feedback] {
                debug_assert_eq!(
                    self.minimum_packet_sizes[flow][usize::from(!packet_kind.is_data())],
                    legacy_minimum_packet_size(
                        image,
                        flow,
                        packet_kind,
                        self.tcp_minimum_packet_size,
                    )
                );
            }
        }
    }

    #[cfg(not(debug_assertions))]
    fn debug_assert_sampled_minimum_packet_sizes(&self, _image: &SimulationImage) {}
}

pub(crate) fn pack_inbound(
    inbound: Vec<std::collections::BTreeSet<u64>>,
    count: usize,
) -> (Vec<u64>, Vec<u64>) {
    let mut meta = Vec::with_capacity(inbound.len() * INBOUND_META_WORDS);
    let mut producers = Vec::with_capacity(count);
    for row in inbound {
        meta.extend([producers.len() as u64, row.len() as u64]);
        producers.extend(row);
    }
    (meta, producers)
}

/// Size the scheduler without discovering each row's controllers before
/// packing. The inbound control lanes already give the widest controller set.
/// Validation requires a unique monitor per (egress, controller) and permits
/// only those controllers as pause holders. Thus each ingress contributes one
/// controller word on its upstream row, irrespective of where that row lives.
pub(crate) fn scheduler_words(
    image: &SimulationImage,
    max_controllers: Option<usize>,
) -> Result<usize, String> {
    use crate::DropMarkPolicy;
    use crate::device_pfc::{PFC_INGRESS_WORDS, PFC_ROW_HEADER_WORDS, parked_bitset_words};
    use crate::device_scheduler::{
        AQM_RECORD_WORDS, SCHEDULER_CLASS_WORDS, SCHEDULER_NODE_WORDS, device_class_count,
        device_scheduler_word_count,
    };

    let Some(max_controllers) = max_controllers else {
        return device_scheduler_word_count(image);
    };
    // PFC adds a row directory and a class word per flow after the scheduler.
    let mut words = image
        .nodes
        .len()
        .saturating_mul(SCHEDULER_NODE_WORDS + 1)
        .saturating_add(image.flows.len());
    let row_words = PFC_ROW_HEADER_WORDS + 8 * max_controllers.div_ceil(64).max(1);
    for node in &image.nodes {
        let slot = node.state_slot as usize;
        match node.kind {
            NodeKind::Host => {
                let host = &image.host_states[slot];
                if host.pfc_state().is_some() {
                    let pairs = host
                        .generators
                        .iter()
                        .filter(|g| {
                            matches!(
                                g.kind,
                                FlowGeneratorKind::Roce(_)
                                    | FlowGeneratorKind::Swift(_)
                                    | FlowGeneratorKind::Hpcc(_)
                            )
                        })
                        .count();
                    words = words
                        .saturating_add(row_words + 1 + 8 * parked_bitset_words(pairs))
                        .saturating_add(pairs);
                }
            }
            NodeKind::Switch => {
                let Some(queue) = image.switch_states[slot].queues.first() else {
                    continue;
                };
                if let Some(pfc) = queue.pfc_state() {
                    words = words
                        .saturating_add(row_words)
                        .saturating_add(pfc.ingresses.len().saturating_mul(PFC_INGRESS_WORDS + 1));
                }
                if matches!(queue.drop_mark, DropMarkPolicy::EcnRamp(_)) {
                    words = words.saturating_add(AQM_RECORD_WORDS);
                }
                let classes = device_class_count(&queue.scheduler)?;
                words = words.saturating_add(classes.saturating_mul(SCHEDULER_CLASS_WORDS));
            }
        }
    }
    if words == usize::MAX {
        return Err("device scheduler and PFC region size overflows usize".into());
    }
    Ok(words)
}

/// Final lengths for the two extended planes and the separate exchange plane.
pub(crate) struct ExchangeLayout {
    pub control_words: usize,
    pub remote_meta_words: usize,
    pub exchange_words: usize,
}

/// Bound the routes by their unshared lengths on the common path. Count
/// distinct routes only if sharing could decide admission. In particular,
/// a refusal always reports the exact physical plan, even with a tight cap.
pub(crate) fn plan_budget(
    image: &SimulationImage,
    dimensions: &crate::device_sizing::PlanDimensions,
    tcp_words: usize,
    exchange: Option<ExchangeLayout>,
    limit: impl Fn(usize) -> usize,
) -> Result<(usize, usize), crate::DeviceSizingError> {
    let mut words = dimensions.plane_words(image)?;
    let exchange_words = exchange.map(|layout| {
        words[0] = layout.control_words;
        words[19] = layout.remote_meta_words;
        layout.exchange_words
    });
    let budget = |words: &[usize; 28]| {
        let bytes = crate::device_sizing::upload_bytes(words, tcp_words, exchange_words)?;
        Ok((bytes, limit(host_plane_bytes(words, bytes))))
    };
    if let Ok((bytes, cap)) = budget(&words) {
        if bytes <= cap {
            return Ok((bytes, cap));
        }
    }
    words[5] = crate::device_sizing::distinct_route_words(image)?.max(1);
    budget(&words)
}

/// Managed CUDA also budgets the host copy. The device creates these ten
/// all-zero planes directly.
pub(crate) fn host_plane_bytes(words: &[usize; 28], device_bytes: usize) -> usize {
    let zero_words: usize = [12, 13, 14, 15, 16, 17, 18, 20, 24, 26]
        .into_iter()
        .map(|i| words[i].max(1))
        .sum();
    device_bytes - zero_words * std::mem::size_of::<u64>()
}

/// The receiver and ledger capacities are already kept for retries. Reuse
/// those tables when packing, without another per-flow layout allocation.
pub(crate) struct TcpStorage {
    pub ledger: crate::tcp_ledger::TcpSegmentLedger,
    pub range_words: usize,
    pub packed_words: usize,
    pub total_words: usize,
}

impl PlannerCapacityContext {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn tcp_storage(
        &self,
        image: &SimulationImage,
        data_counts: &[usize],
        caps: crate::DeviceCapacityCaps,
        floors: crate::DeviceCapacityFloors,
        retry: &mut crate::device_capacity::TcpCapacityFloors,
        metadata_words: usize,
        has_stages: bool,
        owns_source: impl Fn(usize) -> bool,
        owns_target: impl Fn(usize) -> bool,
    ) -> Result<TcpStorage, String> {
        use crate::device_capacity::bound_derived_capacity;
        use crate::tcp_ledger_ring::TCP_LEDGER_RECORD_WORDS;
        let mut range_words = 0_usize;
        for receiver in image
            .host_states
            .iter()
            .flat_map(|state| &state.tcp_receivers)
        {
            let flow = receiver.flow.0 as usize;
            let resident = receiver.out_of_order.len();
            let base = bound_derived_capacity(
                self.tcp_receiver_range_bound(image, flow, data_counts[flow])
                    .max(resident),
                caps.tcp_receiver_ranges_per_flow,
                floors.tcp_receiver_ranges_per_flow,
                resident,
            );
            let capacity = retry
                .receiver(receiver.flow, base)
                .ok_or("TCP receiver capacity class changed between retry attempts")?;
            if owns_target(flow) {
                range_words = capacity
                    .checked_mul(TCP_RANGE_WORDS)
                    .and_then(|n| range_words.checked_add(n))
                    .ok_or("TCP receive-range arena overflows usize")?;
            }
        }

        let ledger = crate::tcp_ledger::seed_image(image).map_err(|conflict| {
            format!(
                "TCP flow {:?} sequence {} changed segment size from {} to {} bytes",
                conflict.flow,
                conflict.sequence,
                conflict.original_size_bytes,
                conflict.replacement_size_bytes
            )
        })?;
        let mut packed_words = metadata_words
            .checked_add(range_words)
            .ok_or("TCP metadata overflows usize")?;
        for (flow, &data_count) in data_counts.iter().enumerate() {
            let id = crate::FlowId(flow as u64);
            let resident = ledger.get(&id).map_or(0, |entries| entries.len());
            let derived = self
                .tcp_ledger_segment_bound(image, flow, data_count)
                .max(resident);
            // Skip registration before applying caps. A TCP sender capped at zero must
            // still grow on retry, but a non-TCP flow must never receive retry slack.
            if derived == 0 {
                continue;
            }
            let base = bound_derived_capacity(
                derived,
                caps.tcp_ledger_segments_per_flow,
                floors.tcp_ledger_segments_per_flow,
                resident,
            );
            let capacity = retry
                .ledger(id, base)
                .ok_or("TCP ledger capacity class changed between retry attempts")?;
            if owns_source(flow) {
                packed_words = capacity
                    .checked_mul(TCP_LEDGER_RECORD_WORDS)
                    .and_then(|n| packed_words.checked_add(n))
                    .ok_or("TCP ledger arena overflows usize")?;
            }
        }
        let packed_words = packed_words.max(1);
        let stages = if has_stages {
            crate::device_sizing::stage_region_words(image).map_err(|e| e.to_string())?
        } else {
            0
        };
        let roce = image
            .host_states
            .iter()
            .filter_map(|host| host.roce_receivers.as_deref())
            .flatten()
            .filter(|receiver| owns_target(receiver.flow.0 as usize))
            .count();
        let mut roce_words = roce
            .checked_mul(crate::device_sizing::ROCE_RECEIVER_WORDS)
            .ok_or("TCP state plane overflows usize")?;
        for sel in image
            .host_states
            .iter()
            .filter_map(|host| host.roce_selective.as_deref())
        {
            for rx in sel.receivers.iter() {
                if owns_target(rx.flow.0 as usize) {
                    let words = crate::device_sizing::ROCE_SELECTIVE_RX_HEADER_WORDS
                        .checked_add(rx.received.len())
                        .ok_or("TCP state plane overflows usize")?;
                    roce_words = roce_words
                        .checked_add(words)
                        .ok_or("TCP state plane overflows usize")?;
                }
            }
            for tx in sel.senders.iter() {
                if owns_source(tx.flow.0 as usize) {
                    let words = crate::device_sizing::ROCE_SELECTIVE_TX_HEADER_WORDS
                        .checked_add(tx.acked.len())
                        .and_then(|n| n.checked_add(tx.pending_repairs.len()))
                        .ok_or("TCP state plane overflows usize")?;
                    roce_words = roce_words
                        .checked_add(words)
                        .ok_or("TCP state plane overflows usize")?;
                }
            }
        }
        let swift =
            crate::device_sizing::swift_region_words_filtered(image, &owns_source, &owns_target)
                .map_err(|e| e.to_string())?;
        // Partitioned runs refuse sprayed images, so the region never needs filtering.
        let spray = crate::device_spray::spray_region_words(image)
            .ok_or("TCP state plane overflows usize")?;
        let total_words = roce_words
            .checked_add(swift)
            .and_then(|n| n.checked_add(spray))
            .and_then(|n| n.checked_add(stages))
            .and_then(|n| n.checked_add(packed_words))
            .ok_or("TCP state plane overflows usize")?;
        Ok(TcpStorage {
            ledger,
            range_words,
            packed_words,
            total_words,
        })
    }
}

#[cfg(any(test, feature = "planner-test-hooks"))]
fn precompute_minimum_packet_sizes(
    image: &SimulationImage,
    tcp_minimum_packet_size: TcpMinimumPacketSize,
) -> Vec<[u64; 2]> {
    let mut minimums = vec![[0_u64; 2]; image.flows.len()];
    for packet in &image.initial_packets {
        let flow = packet.flow.0 as usize;
        let class = usize::from(!packet.kind.is_data());
        if !packet.kind.is_timer_token() && !is_compute_timer_token(packet) {
            update_minimum_packet_size(&mut minimums[flow][class], packet.size_bytes);
        }
    }
    for generator in image.host_states.iter().flat_map(|state| &state.generators) {
        let flow = generator.flow.0 as usize;
        let size = match generator.kind {
            FlowGeneratorKind::Constant(constant) => constant.packet_size_bytes,
            FlowGeneratorKind::Tcp(tcp) => match tcp_minimum_packet_size {
                #[cfg(any(feature = "cuda", all(feature = "metal", target_vendor = "apple")))]
                TcpMinimumPacketSize::One => {
                    let _ = tcp;
                    1
                }
            },
            FlowGeneratorKind::Rate(rate) => {
                crate::device_sizing::finite_generator_minimum_packet_size(
                    rate.total_bytes,
                    generator.bytes_emitted,
                    rate.packet_size_bytes,
                )
            }
            FlowGeneratorKind::Dcqcn(dcqcn) => {
                crate::device_sizing::finite_generator_minimum_packet_size(
                    dcqcn.rate.total_bytes,
                    generator.bytes_emitted,
                    dcqcn.rate.packet_size_bytes,
                )
            }
            FlowGeneratorKind::Roce(_)
            | FlowGeneratorKind::Swift(_)
            | FlowGeneratorKind::Hpcc(_) => crate::device_sizing::ROCE_MIN_PACKET_BYTES,
        };
        if !is_compute_timer_generator(generator.kind) {
            update_minimum_packet_size(&mut minimums[flow][0], size);
        }
        if let Some(feedback) = generated_feedback_size(generator.kind) {
            update_minimum_packet_size(&mut minimums[flow][1], feedback);
        }
    }
    materialize_minimum_packet_sizes(&mut minimums);
    minimums
}

/// The size of the feedback packet a generator's flow creates at runtime: the TCP ACK or the DCQCN
/// CNP. Open-loop generators create none.
fn generated_feedback_size(kind: FlowGeneratorKind) -> Option<u64> {
    match kind {
        FlowGeneratorKind::Tcp(tcp) => Some(tcp.ack_size_bytes),
        FlowGeneratorKind::Dcqcn(dcqcn) => Some(dcqcn.cnp_size_bytes),
        FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Swift(_) | FlowGeneratorKind::Hpcc(_) => {
            Some(crate::device_sizing::ROCE_MIN_PACKET_BYTES)
        }
        FlowGeneratorKind::Constant(_) | FlowGeneratorKind::Rate(_) => None,
    }
}

/// A compute stage's timer token: the only zero-byte `Data` packet the validator admits
/// (`device_sizing::initial_packet_is_routed` excludes it from the routed counts on the same test).
fn is_compute_timer_token(packet: &crate::PacketDescriptor) -> bool {
    packet.kind == PacketKind::Data && packet.size_bytes == 0
}

/// A compute stage's generator: the only zero-byte Constant generator the validator
/// admits, a timer that sources no packet.
fn is_compute_timer_generator(kind: FlowGeneratorKind) -> bool {
    matches!(kind, FlowGeneratorKind::Constant(constant) if constant.packet_size_bytes == 0)
}

#[cfg(debug_assertions)]
fn sampled_flow_indices(flow_count: usize) -> Vec<usize> {
    const SAMPLE_COUNT: usize = 16;
    if flow_count <= SAMPLE_COUNT {
        return (0..flow_count).collect();
    }
    let mut sampled = Vec::with_capacity(SAMPLE_COUNT);
    sampled.extend(0..4);
    sampled.extend(flow_count - 4..flow_count);
    let mut state = 0x4d59_5df4_d0f3_3173_u64;
    while sampled.len() < SAMPLE_COUNT {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        let flow = (state as usize) % flow_count;
        if !sampled.contains(&flow) {
            sampled.push(flow);
        }
    }
    sampled
}

#[cfg(any(debug_assertions, test, feature = "planner-test-hooks"))]
fn legacy_minimum_packet_size(
    image: &SimulationImage,
    flow: usize,
    packet_kind: PacketKind,
    tcp_minimum_packet_size: TcpMinimumPacketSize,
) -> u64 {
    image
        .initial_packets
        .iter()
        .filter(|packet| {
            packet.flow.0 as usize == flow
                && packet.kind.is_data() == packet_kind.is_data()
                && !packet.kind.is_timer_token()
                && !is_compute_timer_token(packet)
        })
        .map(|packet| packet.size_bytes)
        .chain(
            (!packet_kind.is_data())
                .then(|| {
                    image
                        .host_states
                        .iter()
                        .flat_map(|state| &state.generators)
                        .filter(move |generator| generator.flow.0 as usize == flow)
                        .filter_map(|generator| generated_feedback_size(generator.kind))
                })
                .into_iter()
                .flatten(),
        )
        .chain(
            packet_kind
                .is_data()
                .then(|| {
                    image
                        .host_states
                        .iter()
                        .flat_map(|state| &state.generators)
                        .filter(move |generator| {
                            generator.flow.0 as usize == flow
                                && !is_compute_timer_generator(generator.kind)
                        })
                        .map(move |generator| match generator.kind {
                            FlowGeneratorKind::Constant(constant) => constant.packet_size_bytes,
                            FlowGeneratorKind::Tcp(tcp) => match tcp_minimum_packet_size {
                                #[cfg(any(
                                    feature = "cuda",
                                    all(feature = "metal", target_vendor = "apple")
                                ))]
                                TcpMinimumPacketSize::One => {
                                    let _ = tcp;
                                    1
                                }
                            },
                            FlowGeneratorKind::Rate(rate) => {
                                crate::device_sizing::finite_generator_minimum_packet_size(
                                    rate.total_bytes,
                                    generator.bytes_emitted,
                                    rate.packet_size_bytes,
                                )
                            }
                            FlowGeneratorKind::Dcqcn(dcqcn) => {
                                crate::device_sizing::finite_generator_minimum_packet_size(
                                    dcqcn.rate.total_bytes,
                                    generator.bytes_emitted,
                                    dcqcn.rate.packet_size_bytes,
                                )
                            }
                            FlowGeneratorKind::Roce(_)
                            | FlowGeneratorKind::Swift(_)
                            | FlowGeneratorKind::Hpcc(_) => {
                                crate::device_sizing::ROCE_MIN_PACKET_BYTES
                            }
                        })
                })
                .into_iter()
                .flatten(),
        )
        .min()
        .unwrap_or(1)
}

#[cfg(any(test, feature = "planner-test-hooks"))]
fn legacy_tcp_generator(image: &SimulationImage, flow: usize) -> Option<TcpGenerator> {
    image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .find(|generator| generator.flow.0 as usize == flow)
        .and_then(|generator| match generator.kind {
            FlowGeneratorKind::Tcp(tcp) => Some(tcp),
            FlowGeneratorKind::Constant(_)
            | FlowGeneratorKind::Rate(_)
            | FlowGeneratorKind::Dcqcn(_)
            | FlowGeneratorKind::Roce(_)
            | FlowGeneratorKind::Swift(_)
            | FlowGeneratorKind::Hpcc(_) => None,
        })
}

#[cfg(any(test, feature = "planner-test-hooks"))]
fn legacy_generator_round_burst(
    image: &SimulationImage,
    flow: usize,
    packet_count: usize,
    lookahead: Option<u64>,
) -> usize {
    image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter(|generator| {
            generator.flow.0 as usize == flow
                && matches!(
                    generator.next_emission.status,
                    GeneratorStatus::Scheduled | GeneratorStatus::Blocked
                )
        })
        .map(|generator| {
            crate::device_sizing::generator_round_burst(&generator.kind, packet_count, lookahead)
        })
        .fold(0, usize::saturating_add)
}

#[cfg(any(test, feature = "planner-test-hooks"))]
fn legacy_source_queue_packet_bound(
    image: &SimulationImage,
    flow_index: usize,
    packet_count: usize,
) -> usize {
    if packet_count == 0 {
        return 0;
    }
    let flow = &image.flows[flow_index];
    if image
        .flows
        .iter()
        .filter(|candidate| candidate.source == flow.source)
        .count()
        != 1
    {
        return packet_count;
    }
    let source = &image.nodes[flow.source.0 as usize];
    if source.kind != NodeKind::Host {
        return packet_count;
    }
    let state = &image.host_states[source.state_slot as usize];
    let [generator] = state.generators.as_slice() else {
        return packet_count;
    };
    if generator.flow.0 as usize != flow_index
        || generator.next_emission.status != GeneratorStatus::Scheduled
        || generator.packets_emitted != 0
        || generator.bytes_emitted != 0
        || !state.queue.is_empty()
        || state.in_service.is_some()
        || state.tx_ready_pending
    {
        return packet_count;
    }
    let mut initial_data_packets = image
        .initial_packets
        .iter()
        .filter(|packet| packet.flow.0 as usize == flow_index && packet.kind == PacketKind::Data);
    let Some(initial_packet) = initial_data_packets.next() else {
        return packet_count;
    };
    if initial_data_packets.next().is_some() || initial_packet.id != generator.next_emission.payload
    {
        return packet_count;
    }
    if image
        .initial_events
        .iter()
        .filter(|event| {
            event.target == flow.source
                && event.kind == EventKind::PacketArrival
                && event.payload == generator.next_emission.payload
                && event.key.time_ns == generator.next_emission.departure_time_ns
        })
        .count()
        != 1
    {
        return packet_count;
    }
    let Some(first_link) = flow.route.first().copied() else {
        return packet_count;
    };
    if first_link != state.egress_link {
        return packet_count;
    }
    let FlowGeneratorKind::Constant(constant) = generator.kind else {
        return packet_count;
    };
    if initial_packet.size_bytes != constant.packet_size_bytes {
        return packet_count;
    }
    let link = image.links[first_link.0 as usize];
    let serialization =
        crate::time::serialization_time_ns(constant.packet_size_bytes, link.rate_bps)
            .expect("device validation established a positive finite serialization interval");
    let paced = paced_single_source_queue_bound(packet_count, constant.interval_ns, serialization);
    if paced == packet_count {
        packet_count
    } else {
        state.queue.len().saturating_add(paced).min(packet_count)
    }
}

/// Per-flow packet counts that bound the Full-observation records of the run actually
/// requested, in `flow_packet_counts`'s form (`totals` with feedback included, and `feedback`).
///
/// The planners' whole-run counts size every other arena and stay untouched; only the observation
/// logs use these. A log keeps every record of the run, so its size grows with the run's length,
/// and a run cut early needs only the packets that can exist before the cut. For the dense GPT-13B
/// workload (1,920 pairs of 26,985 packets), whole-run sizing reserved 186 GB of log capacity
/// even with a cutoff 1 ns past the first event.
///
/// The bound, per flow:
/// - **Initial packets** (routed and live, counted exactly as `flow_packet_counts` counts them)
///   are kept whole.
/// - **Paced emissions:** a constant, rate, DCQCN or queue-pair generator sends at most one packet
///   per pacing tick, its ticks (the packets, with HPCC) are at least one interval apart, and no
///   tick precedes the image's earliest pending event, since a Blocked generator is released only
///   by an event and nothing happens before the first one. Between
///   `lo = max(next tick, earliest event)` and the planning end (`planning_horizon_ns`, inclusive)
///   it therefore sends at most `(end - lo) / interval + 1` packets; one more covers a stage release that re-anchors a queue pair's grid off its old
///   points. A generator past its sending states sends none.
/// - **TCP** senders have no pacing grid: their whole-run count stands.
/// - **Feedback** is at most one packet per data packet for TCP, DCQCN and queue pairs (the
///   whole-run counts use the same rule), plus the feedback already in flight.
///
/// Each count is the minimum of this bound and the whole-run count, so an image whose run ends at
/// its stop time keeps its sizing wherever the whole-run count is already the smaller one.
///
/// Capacity here is refuse-or-run, never semantics: should a bound fall short, the device raises a
/// typed observation capacity fault, the attempt is discarded, and the retry grows the logs. A
/// count can only move a run between "runs" and "retries"; it cannot change a result.
pub(crate) fn observation_packet_counts(
    image: &SimulationImage,
    totals: &[usize],
    feedback: &[usize],
    exclusive_horizon_ns: Option<u64>,
) -> (Vec<usize>, Vec<usize>) {
    let flow_count = image.flows.len();
    let live_payloads = crate::tcp_ledger::initial_live_payloads(image);
    let mut initial_data = vec![0_usize; flow_count];
    let mut initial_feedback = vec![0_usize; flow_count];
    for packet in &image.initial_packets {
        if matches!(packet.kind, PacketKind::TcpData(_)) && !live_payloads.contains(&packet.id) {
            continue;
        }
        if !crate::device_sizing::initial_packet_is_routed(packet) {
            continue;
        }
        let counts = if packet.kind.is_data() {
            &mut initial_data
        } else {
            &mut initial_feedback
        };
        counts[packet.flow.0 as usize] = counts[packet.flow.0 as usize].saturating_add(1);
    }

    let earliest = image
        .initial_events
        .iter()
        .map(|event| event.key.time_ns)
        .min();
    let end = crate::device_sizing::planning_horizon_ns(image.stop_time_ns, exclusive_horizon_ns);
    // `None` is an unbounded emission count (TCP, or a zero interval).
    let mut emissions = vec![Some(0_usize); flow_count];
    let mut feedback_per_packet = vec![0_usize; flow_count];
    for generator in image.host_states.iter().flat_map(|state| &state.generators) {
        let flow = generator.flow.0 as usize;
        let status = generator.next_emission.status;
        let sending = matches!(
            status,
            GeneratorStatus::Scheduled | GeneratorStatus::Blocked
        );
        let next = generator.next_emission.departure_time_ns;
        // (first possible tick, interval), or `None` when the generator sends nothing more.
        let grid = match generator.kind {
            FlowGeneratorKind::Constant(constant) => {
                (status == GeneratorStatus::Scheduled).then_some((next, constant.interval_ns))
            }
            FlowGeneratorKind::Rate(rate) => sending.then_some((next, rate.pacing_interval_ns)),
            FlowGeneratorKind::Dcqcn(dcqcn) => {
                sending.then_some((next, dcqcn.rate.pacing_interval_ns))
            }
            FlowGeneratorKind::Roce(roce) => {
                if roce.pacer_armed {
                    Some((next, roce.pacer.pacing_interval_ns))
                } else if status == GeneratorStatus::Blocked {
                    Some((
                        roce.pacer.first_pacing_time_ns,
                        roce.pacer.pacing_interval_ns,
                    ))
                } else {
                    None
                }
            }
            FlowGeneratorKind::Hpcc(hpcc) => {
                if hpcc.pacer_armed {
                    Some((next, hpcc.pacer.pacing_interval_ns))
                } else if status == GeneratorStatus::Blocked {
                    Some((
                        hpcc.pacer.first_pacing_time_ns,
                        hpcc.pacer.pacing_interval_ns,
                    ))
                } else {
                    None
                }
            }
            FlowGeneratorKind::Tcp(_) | FlowGeneratorKind::Swift(_) => {
                emissions[flow] = None;
                None
            }
        };
        if matches!(
            generator.kind,
            FlowGeneratorKind::Tcp(_)
                | FlowGeneratorKind::Dcqcn(_)
                | FlowGeneratorKind::Roce(_)
                | FlowGeneratorKind::Swift(_)
                | FlowGeneratorKind::Hpcc(_)
        ) {
            feedback_per_packet[flow] = feedback_per_packet[flow].saturating_add(1);
        }
        let Some((first_tick, interval)) = grid else {
            continue;
        };
        let ticks = match earliest {
            None => Some(0),
            Some(_) if interval == 0 => None,
            Some(earliest) => {
                let lo = first_tick.max(earliest);
                Some(if lo > end {
                    0
                } else {
                    usize::try_from((end - lo) / interval)
                        .unwrap_or(usize::MAX)
                        .saturating_add(2)
                })
            }
        };
        emissions[flow] = match (emissions[flow], ticks) {
            (Some(total), Some(ticks)) => Some(total.saturating_add(ticks)),
            _ => None,
        };
    }

    let mut bounded_totals = Vec::with_capacity(flow_count);
    let mut bounded_feedback = Vec::with_capacity(flow_count);
    for flow in 0..flow_count {
        let whole_feedback = feedback[flow];
        let whole_data = totals[flow].saturating_sub(whole_feedback);
        let data = emissions[flow].map_or(whole_data, |emitted| {
            whole_data.min(initial_data[flow].saturating_add(emitted))
        });
        let feedback = whole_feedback.min(
            initial_feedback[flow].saturating_add(data.saturating_mul(feedback_per_packet[flow])),
        );
        bounded_totals.push(data.saturating_add(feedback));
        bounded_feedback.push(feedback);
    }
    (bounded_totals, bounded_feedback)
}

/// Per-LP record capacity of the three Full-observation logs (observed packets, departures,
/// arrivals), from per-flow packet counts in `flow_packet_counts`'s form. Shared by both device
/// planners, which pass [`observation_packet_counts`].
pub(crate) fn derived_observation_capacities(
    image: &SimulationImage,
    counts: &[usize],
    feedback_counts: &[usize],
) -> Vec<usize> {
    let mut capacities = vec![1_usize; image.nodes.len()];
    for event in &image.initial_events {
        let target = event.target.0 as usize;
        capacities[target] = capacities[target].saturating_add(1);
    }
    for (index, flow) in image.flows.iter().enumerate() {
        let feedback_count = feedback_counts[index];
        let data_count = counts[index].saturating_sub(feedback_count);
        capacities[flow.source.0 as usize] =
            capacities[flow.source.0 as usize].saturating_add(data_count);
        capacities[flow.target.0 as usize] =
            capacities[flow.target.0 as usize].saturating_add(feedback_count);
        if let Some(spray) = image.spray.as_deref() {
            let sf = &spray.flows[index];
            if sf.routed && data_count != 0 {
                let mut hops = Vec::new();
                crate::spray::collect_pair_forward_hops(
                    &spray.fabric,
                    sf.src_slot as usize,
                    sf.dst_slot as usize,
                    &mut hops,
                );
                for &(link_id, next_link) in &hops {
                    let producer = image.links[link_id.0 as usize].source.0 as usize;
                    capacities[producer] =
                        capacities[producer].saturating_add(data_count.saturating_mul(2));
                    let target = next_link
                        .map_or(flow.target, |next| image.links[next.0 as usize].source)
                        .0 as usize;
                    capacities[target] = capacities[target].saturating_add(data_count);
                }
            }
        } else {
            add_route_observation_capacities(
                image,
                &flow.route,
                flow.target,
                data_count,
                &mut capacities,
            );
        }
        add_route_observation_capacities(
            image,
            &flow.reverse_route,
            flow.source,
            feedback_count,
            &mut capacities,
        );
    }
    capacities
}

fn add_route_observation_capacities(
    image: &SimulationImage,
    route: &[crate::LinkId],
    terminal: crate::NodeId,
    packet_count: usize,
    capacities: &mut [usize],
) {
    for (step, link_id) in route.iter().enumerate() {
        let producer = image.links[link_id.0 as usize].source.0 as usize;
        capacities[producer] = capacities[producer].saturating_add(packet_count.saturating_mul(2));
        let target = route
            .get(step + 1)
            .map_or(terminal, |next| image.links[next.0 as usize].source)
            .0 as usize;
        capacities[target] = capacities[target].saturating_add(packet_count);
    }
}

#[cfg(test)]
mod tests {
    use super::{materialize_minimum_packet_sizes, update_minimum_packet_size};

    #[cfg(feature = "cuda")]
    use std::collections::VecDeque;

    #[cfg(feature = "cuda")]
    use super::{PlannerCapacityContext, PlannerCapacityMode, TcpMinimumPacketSize};
    #[cfg(feature = "cuda")]
    use crate::{
        FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorFeedbackState,
        GeneratorStatus, HostState, LinkDescriptor, LinkId, NodeDescriptor, NodeId, NodeKind,
        PacketKind, PayloadId, ScheduledEmission, SimulationImage, TcpCongestionControl,
        TcpGenerator,
    };

    #[test]
    fn packet_size_cache_distinguishes_exact_u64_boundary_from_absence() {
        let mut minimums = [[0, 0]];
        update_minimum_packet_size(&mut minimums[0][0], u64::MAX);
        materialize_minimum_packet_sizes(&mut minimums);
        assert_eq!(minimums, [[u64::MAX, 1]]);
    }

    #[cfg(feature = "cuda")]
    #[test]
    fn tcp_generator_uses_one_byte_minimum_for_horizon_queue_sizing() {
        const MSS_BYTES: u64 = 1_000;
        const PACKET_COUNT: usize = 100;
        const LOOKAHEAD_NS: u64 = 64;

        let link = LinkDescriptor {
            id: LinkId(0),
            source: NodeId(0),
            target: NodeId(1),
            rate_bps: 8_000_000_000,
            propagation_ns: 0,
        };
        let empty_host = || HostState {
            egress_link: link.id,
            queue: VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
            generators: vec![],
            stages: vec![],
            tcp_receivers: crate::TcpReceivers::new(),
            dcqcn_receivers: None,
            roce_receivers: None,
            roce_selective: None,
            swift_receivers: None,
            pfc: None,
            next_origin_seq: 0,
            next_payload_seq: 0,
            sourced_packets: 0,
            departed_packets: 0,
            received_packets: 0,
        };
        let mut source = empty_host();
        source.generators.push(FlowGeneratorState {
            flow: FlowId(0),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                status: GeneratorStatus::Scheduled,
                departure_time_ns: 0,
                payload: PayloadId(0),
            },
            rng_state: 1,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Tcp(TcpGenerator::new(
                99 * MSS_BYTES + 1,
                MSS_BYTES,
                40,
                TcpCongestionControl::reno(MSS_BYTES),
            )),
        });
        let image = SimulationImage {
            stop_time_ns: 1_000,
            nodes: vec![
                NodeDescriptor {
                    id: NodeId(0),
                    kind: NodeKind::Host,
                    state_slot: 0,
                },
                NodeDescriptor {
                    id: NodeId(1),
                    kind: NodeKind::Host,
                    state_slot: 1,
                },
            ],
            host_states: vec![source, empty_host()],
            switch_states: vec![],
            flows: vec![FlowDescriptor {
                id: FlowId(0),
                source: NodeId(0),
                target: NodeId(1),
                priority: 0,
                feedback_priority: 0,
                dctcp: false,
                route: vec![link.id],
                reverse_route: vec![],
            }],
            initial_packets: vec![],
            links: vec![link],
            channels: vec![],
            initial_events: vec![],
            seed: 1,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Box::default(),
            spray: None,
        };
        let context = PlannerCapacityContext::new(
            &image,
            &[PACKET_COUNT],
            Some(LOOKAHEAD_NS),
            image.stop_time_ns,
            TcpMinimumPacketSize::One,
            PlannerCapacityMode::Precomputed,
        );

        assert_eq!(context.minimum_packet_size(&image, 0, PacketKind::Data), 1);
        assert_eq!(
            context.minimum_packet_size(&image, 0, PacketKind::Feedback),
            40,
            "runtime TCP feedback uses the image's ACK size",
        );
        let one_byte_serialization = crate::time::serialization_time_ns(1, link.rate_bps).unwrap();
        let mss_serialization =
            crate::time::serialization_time_ns(MSS_BYTES, link.rate_bps).unwrap();
        let expected = crate::device_sizing::horizon_queue_packet_bound(
            PACKET_COUNT,
            Some(LOOKAHEAD_NS),
            one_byte_serialization,
            link.propagation_ns,
        );
        let unsafe_mss_bound = crate::device_sizing::horizon_queue_packet_bound(
            PACKET_COUNT,
            Some(LOOKAHEAD_NS),
            mss_serialization,
            link.propagation_ns,
        );
        assert_ne!(expected, unsafe_mss_bound);
        assert_eq!(
            context.horizon_queue_packet_bound(
                &image,
                0,
                PACKET_COUNT,
                PacketKind::Data,
                link,
                Some(LOOKAHEAD_NS),
            ),
            expected
        );
    }
}
