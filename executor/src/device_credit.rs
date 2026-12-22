//! Host codec for hop-by-hop credit flow control on Metal and CUDA.
//!
//! The credit region starts at `R = credit_region_offset(params[P_PFC_OFFSET])` in
//! `scheduler_state`. The shared offset word uses [`CREDIT_REGION_FLAG`] to distinguish credit
//! from PFC. Plain and PFC plans allocate no credit region.
//!
//! - `[R .. R + node_count]`: per-node absolute offset of the LP's credit row in
//!   `scheduler_state`, or [`NONE`] when the LP owns neither a credited egress nor a credited
//!   switch ingress.
//! - `[R + node_count .. R + node_count + flow_count]`: per-flow host RoCE queue-pair slot index
//!   for flows whose source is a credit-controlled host (`NONE` otherwise).
//! - Per-LP credit row at `row`:
//!   - Header ([`CREDIT_ROW_HEADER_WORDS`] = 5 words):
//!     `[has_egress, initial_credits, available_credits, unit_bytes, tail_count]`
//!     (`available_credits` is device-written).
//!   - Switch row tail (`tail_count = ingress_count`):
//!     `ingress_count` records of [`CREDIT_INGRESS_WORDS`] = 7 words each:
//!     `[controlled_link, target_lp, delay_ns, unit_bytes, coalesce_units, occupancy_units,
//!       pending_return_units]`
//!     (`occupancy_units` and `pending_return_units` are device-written).
//!   - Host row tail (`tail_count = roce_pair_count`):
//!     - `[row + 5 .. row + 5 + Q]`: RoCE queue-pair `FlowId`s in ascending generator-position
//!       order.
//!     - `[row + 5 + Q .. row + 5 + Q + ceil(Q / 64)]`: single link-wide parked bitset (initialized
//!       from the union of `HostPfcState::pause_parked[0..8]`; derived device state, recomputed on
//!       readback via `device_mechanism::recompute_pause_parked`).

#![cfg_attr(
    not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))),
    allow(dead_code)
)]

use crate::device_pfc::parked_bitset_words;
use crate::{FlowGeneratorKind, HostState, NodeKind, SimulationImage, SwitchQueueState};

pub(crate) const NONE: u64 = u64::MAX;

/// Bit 63 set on `params[PARAM_PFC_OFFSET]` marks a credit-region offset. Because PFC and credit
/// flow control are mutually exclusive on an image, reusing `PARAM_PFC_OFFSET` adds zero words to
/// `params`, preserving plain and PFC initial-plan byte budgets and every `P_*_OFFSET` index.
pub(crate) const CREDIT_REGION_FLAG: u64 = 1_u64 << 63;
pub(crate) const CREDIT_REGION_OFFSET_MASK: u64 = !CREDIT_REGION_FLAG;

pub(crate) const CREDIT_ROW_HEADER_WORDS: usize = 5;
pub(crate) const CR_HAS_EGRESS: usize = 0;
pub(crate) const CR_INITIAL_CREDITS: usize = 1;
pub(crate) const CR_AVAILABLE_CREDITS: usize = 2;
pub(crate) const CR_UNIT_BYTES: usize = 3;
pub(crate) const CR_TAIL_COUNT: usize = 4;

pub(crate) const CREDIT_INGRESS_WORDS: usize = 7;
pub(crate) const CI_LINK: usize = 0;
pub(crate) const CI_TARGET: usize = 1;
pub(crate) const CI_DELAY: usize = 2;
pub(crate) const CI_UNIT_BYTES: usize = 3;
pub(crate) const CI_COALESCE_UNITS: usize = 4;
pub(crate) const CI_OCCUPANCY_UNITS: usize = 5;
pub(crate) const CI_PENDING_RETURN_UNITS: usize = 6;

/// Decodes a PFC-region offset from `params[PARAM_PFC_OFFSET]`, returning `None` for `NONE` or a
/// credit-tagged offset.
#[inline(always)]
pub(crate) const fn pfc_region_offset(raw: u64) -> Option<usize> {
    if raw == NONE || (raw & CREDIT_REGION_FLAG) != 0 {
        None
    } else {
        Some(raw as usize)
    }
}

/// Decodes a credit-region offset from `params[PARAM_PFC_OFFSET]`, returning `None` for `NONE` or
/// an untagged PFC offset.
#[inline(always)]
pub(crate) const fn credit_region_offset(raw: u64) -> Option<usize> {
    if raw == NONE || (raw & CREDIT_REGION_FLAG) == 0 {
        None
    } else {
        Some((raw & CREDIT_REGION_OFFSET_MASK) as usize)
    }
}

/// Encodes a credit-region offset for `params[PARAM_PFC_OFFSET]`.
pub(crate) fn encode_credit_region_offset(offset: usize) -> Result<u64, String> {
    let raw = u64::try_from(offset)
        .map_err(|_| "device credit region offset overflows u64".to_owned())?;
    if raw >= CREDIT_REGION_FLAG - 1 {
        return Err("device credit region offset collides with tag bit".to_owned());
    }
    Ok(raw | CREDIT_REGION_FLAG)
}

enum CreditRow<'a> {
    Switch(&'a SwitchQueueState),
    Host(&'a HostState),
}

fn host_queue_pairs(state: &HostState) -> impl Iterator<Item = (usize, u64)> + '_ {
    state
        .generators
        .iter()
        .enumerate()
        .filter(|(_, generator)| {
            matches!(
                generator.kind,
                FlowGeneratorKind::Roce(_) | FlowGeneratorKind::Hpcc(_)
            )
        })
        .chain(
            state
                .generators
                .iter()
                .enumerate()
                .filter(|(_, generator)| matches!(generator.kind, FlowGeneratorKind::Swift(_))),
        )
        .map(|(position, generator)| (position, generator.flow.0))
}

fn credit_rows(image: &SimulationImage) -> impl Iterator<Item = (usize, CreditRow<'_>)> + '_ {
    image.nodes.iter().filter_map(|node| {
        let lp = node.id.0 as usize;
        match node.kind {
            NodeKind::Switch => image.switch_states[node.state_slot as usize]
                .queues
                .first()
                .filter(|queue| queue.credit_state().is_some())
                .map(|queue| (lp, CreditRow::Switch(queue))),
            NodeKind::Host => image
                .host_states
                .get(node.state_slot as usize)
                .filter(|state| state.credit_state().is_some())
                .map(|state| (lp, CreditRow::Host(state))),
        }
    })
}

/// Control-channel `(producer, target)` pairs for every credit-controlled switch ingress.
pub(crate) fn credit_control_lane_producers(
    image: &SimulationImage,
) -> impl Iterator<Item = (u64, usize)> + '_ {
    image
        .switch_states
        .iter()
        .filter_map(|state| state.queues.first()?.credit_state())
        .flat_map(|credit| &credit.ingresses)
        .filter_map(|ingress| image.channels.get(ingress.control_channel_index as usize))
        .map(|channel| (channel.source.0, channel.target.0 as usize))
}

/// Upper bound on credit-return control transitions (`emit` + `RemoteArrival` dispatch): at most
/// one credit return per routed packet hop plus one per already-queued switch packet at a
/// checkpoint. Returns zero on non-credit images.
pub(crate) fn credit_frame_transition_bound(image: &SimulationImage, counts: &[usize]) -> usize {
    if !crate::device_pfc::image_has_credit(image) {
        return 0;
    }
    let routed = image
        .flows
        .iter()
        .enumerate()
        .map(|(index, flow)| {
            let hops = flow.route.len().max(flow.reverse_route.len());
            counts[index].saturating_mul(2_usize.saturating_mul(hops))
        })
        .fold(0_usize, usize::saturating_add);
    let queued = image
        .switch_states
        .iter()
        .filter_map(|state| state.queues.first())
        .filter(|queue| queue.credit_state().is_some())
        .map(|queue| queue.queue.len().saturating_mul(2))
        .fold(0_usize, usize::saturating_add);
    routed.saturating_add(queued)
}

/// Exact number of `u64` words [`append_credit_region`] appends to `scheduler_state`. Zero when
/// the image carries no host or switch credit state.
pub(crate) fn credit_region_words(image: &SimulationImage) -> usize {
    if credit_rows(image).next().is_none() {
        return 0;
    }
    let mut words = image.nodes.len().saturating_add(image.flows.len());
    for (_, row) in credit_rows(image) {
        words = words.saturating_add(CREDIT_ROW_HEADER_WORDS);
        match row {
            CreditRow::Switch(queue) => {
                let ingresses = queue.credit_state().expect("credit row").ingresses.len();
                words = words.saturating_add(ingresses.saturating_mul(CREDIT_INGRESS_WORDS));
            }
            CreditRow::Host(state) => {
                let pairs = host_queue_pairs(state).count();
                words = words
                    .saturating_add(pairs)
                    .saturating_add(parked_bitset_words(pairs));
            }
        }
    }
    words
}

/// Appends the credit region to `words` and returns its starting offset, or `None` when the image
/// carries no credit rows.
pub(crate) fn append_credit_region(
    image: &SimulationImage,
    words: &mut Vec<u64>,
) -> Result<Option<usize>, String> {
    if credit_rows(image).next().is_none() {
        return Ok(None);
    }
    let node_count = image.nodes.len();
    let flow_count = image.flows.len();
    let region = words.len();
    words.resize(region + node_count + flow_count, NONE);

    for (lp, row) in credit_rows(image) {
        let start = words.len();
        words[region + lp] = start as u64;
        match row {
            CreditRow::Switch(queue) => {
                let credit = queue.credit_state().expect("credit row");
                let (has_egress, initial_credits, available_credits, unit_bytes) =
                    match credit.egress {
                        Some(egress) => (
                            1_u64,
                            egress.initial_credits,
                            egress.available_credits,
                            egress.unit_bytes,
                        ),
                        None => (0, 0, 0, 0),
                    };
                words.extend_from_slice(&[
                    has_egress,
                    initial_credits,
                    available_credits,
                    unit_bytes,
                    credit.ingresses.len() as u64,
                ]);
                for ingress in &credit.ingresses {
                    let channel = image
                        .channels
                        .get(ingress.control_channel_index as usize)
                        .ok_or_else(|| {
                            format!(
                                "switch LP {lp} credit ingress references unknown control channel {}",
                                ingress.control_channel_index
                            )
                        })?;
                    let base = words.len();
                    words.resize(base + CREDIT_INGRESS_WORDS, 0);
                    words[base + CI_LINK] = ingress.controlled_link.0;
                    words[base + CI_TARGET] = channel.target.0;
                    words[base + CI_DELAY] = channel.min_delay_ns;
                    words[base + CI_UNIT_BYTES] = ingress.unit_bytes;
                    words[base + CI_COALESCE_UNITS] = ingress.coalesce_units;
                    words[base + CI_OCCUPANCY_UNITS] = ingress.occupancy_units;
                    words[base + CI_PENDING_RETURN_UNITS] = ingress.pending_return_units;
                }
            }
            CreditRow::Host(state) => {
                let pfc = state.pfc.as_deref().expect("credit host owns HostPfcState");
                let egress = pfc
                    .credit_state()
                    .expect("credit host owns CreditEgressState");
                let pairs: Vec<(usize, u64)> = host_queue_pairs(state).collect();
                let bitset_words = parked_bitset_words(pairs.len());
                words.extend_from_slice(&[
                    1_u64,
                    egress.initial_credits,
                    egress.available_credits,
                    egress.unit_bytes,
                    pairs.len() as u64,
                ]);
                let list_start = words.len();
                let bitset_start = list_start + pairs.len();
                words.resize(bitset_start + bitset_words, 0);

                // Collect parked generator positions across all 8 priority buckets into one
                // link-wide bitset indexed by RoCE QP slot.
                let mut parked_slots = Vec::new();
                for (slot, (position, flow)) in pairs.iter().copied().enumerate() {
                    words[list_start + slot] = flow;
                    let flow_slot = usize::try_from(flow)
                        .ok()
                        .filter(|&flow_idx| flow_idx < flow_count)
                        .ok_or("credit queue pair references an unknown flow")?;
                    words[region + node_count + flow_slot] = slot as u64;
                    let swift_parked = matches!(
                        state.generators[position].kind,
                        FlowGeneratorKind::Swift(swift) if swift.pause_parked
                    );
                    if swift_parked || pfc.pause_parked.iter().any(|set| set.contains(&position)) {
                        parked_slots.push(slot);
                    }
                }
                for slot in parked_slots {
                    words[bitset_start + slot / 64] |= 1_u64 << (slot % 64);
                }
            }
        }
    }
    debug_assert_eq!(words.len() - region, credit_region_words(image));
    Ok(Some(region))
}

/// Restores a host's credit egress counter from the device credit region.
///
/// Immutable header words and the RoCE queue-pair list are verified rather than trusted.
/// `HostPfcState::pause_parked` is recomputed afterward by `device_mechanism::recompute_pause_parked`
/// once the host's generators are decoded.
pub(crate) fn restore_host_credit(
    words: &[u64],
    region: usize,
    lp: usize,
    state: &mut HostState,
) -> Result<(), String> {
    let row_word = words
        .get(region + lp)
        .copied()
        .ok_or_else(|| format!("credit directory missing entry for host LP {lp}"))?;
    let Some(egress) = state.credit_state().copied() else {
        return if row_word == NONE {
            Ok(())
        } else {
            Err(format!(
                "credit row published for host LP {lp} without credit state"
            ))
        };
    };
    let row = usize::try_from(row_word).map_err(|_| "credit row offset overflows usize")?;
    let tail_count = usize::try_from(
        *words
            .get(row + CR_TAIL_COUNT)
            .ok_or("credit host row header truncated")?,
    )
    .map_err(|_| "credit host QP count overflows usize")?;
    let pairs: Vec<u64> = host_queue_pairs(state).map(|(_, flow)| flow).collect();
    if words[row + CR_HAS_EGRESS] != 1
        || words[row + CR_INITIAL_CREDITS] != egress.initial_credits
        || words[row + CR_UNIT_BYTES] != egress.unit_bytes
        || tail_count != pairs.len()
        || words.get(row + CREDIT_ROW_HEADER_WORDS..row + CREDIT_ROW_HEADER_WORDS + pairs.len())
            != Some(pairs.as_slice())
    {
        return Err(format!(
            "credit row for host LP {lp} changed immutable state"
        ));
    }
    let available = words[row + CR_AVAILABLE_CREDITS];
    if available > egress.initial_credits {
        return Err(format!(
            "credit row for host LP {lp} returned available_credits {available} > initial_credits {}",
            egress.initial_credits
        ));
    }
    let dst = state
        .credit_state_mut()
        .expect("checked host credit state above");
    dst.available_credits = available;
    Ok(())
}

/// Restores one switch LP queue's credit egress counter and per-ingress occupancy/pending-return
/// counters from the device credit region.
pub(crate) fn restore_credit_queue(
    words: &[u64],
    region: usize,
    lp: usize,
    queue: &mut SwitchQueueState,
) -> Result<(), String> {
    let row_word = words
        .get(region + lp)
        .copied()
        .ok_or_else(|| format!("credit directory missing entry for switch LP {lp}"))?;
    let Some(credit) = queue.credit_state_mut() else {
        return if row_word == NONE {
            Ok(())
        } else {
            Err(format!(
                "credit row published for switch LP {lp} without credit state"
            ))
        };
    };
    let row = usize::try_from(row_word).map_err(|_| "credit row offset overflows usize")?;
    let ingress_count = usize::try_from(
        *words
            .get(row + CR_TAIL_COUNT)
            .ok_or("credit switch row header truncated")?,
    )
    .map_err(|_| "credit ingress count overflows usize")?;
    if ingress_count != credit.ingresses.len() {
        return Err(format!(
            "credit row for switch LP {lp} ingress count {ingress_count} != {}",
            credit.ingresses.len()
        ));
    }
    match credit.egress.as_mut() {
        Some(egress) => {
            if words[row + CR_HAS_EGRESS] != 1
                || words[row + CR_INITIAL_CREDITS] != egress.initial_credits
                || words[row + CR_UNIT_BYTES] != egress.unit_bytes
            {
                return Err(format!(
                    "credit row for switch LP {lp} changed immutable egress state"
                ));
            }
            let available = words[row + CR_AVAILABLE_CREDITS];
            if available > egress.initial_credits {
                return Err(format!(
                    "credit row for switch LP {lp} returned available_credits {available} > initial_credits {}",
                    egress.initial_credits
                ));
            }
            egress.available_credits = available;
        }
        None => {
            if words[row + CR_HAS_EGRESS] != 0
                || words[row + CR_INITIAL_CREDITS] != 0
                || words[row + CR_AVAILABLE_CREDITS] != 0
                || words[row + CR_UNIT_BYTES] != 0
            {
                return Err(format!(
                    "credit row for switch LP {lp} fabricated egress state"
                ));
            }
        }
    }
    let tail_start = row + CREDIT_ROW_HEADER_WORDS;
    let tail_end = tail_start
        .checked_add(ingress_count * CREDIT_INGRESS_WORDS)
        .filter(|&end| end <= words.len())
        .ok_or("credit switch ingress table truncated")?;
    let _ = tail_end;
    for (index, ingress) in credit.ingresses.iter_mut().enumerate() {
        let base = tail_start + index * CREDIT_INGRESS_WORDS;
        if words[base + CI_LINK] != ingress.controlled_link.0
            || words[base + CI_UNIT_BYTES] != ingress.unit_bytes
            || words[base + CI_COALESCE_UNITS] != ingress.coalesce_units
        {
            return Err(format!(
                "credit row for switch LP {lp} ingress {index} changed immutable metadata"
            ));
        }
        ingress.occupancy_units = words[base + CI_OCCUPANCY_UNITS];
        ingress.pending_return_units = words[base + CI_PENDING_RETURN_UNITS];
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use std::collections::{BTreeSet, VecDeque};

    use super::*;
    use crate::{
        CreditEgressState, CreditIngressState, CreditQueueState, DcqcnController,
        DcqcnControllerConfig, DropMarkPolicy, EventKind, FlowDescriptor, FlowGeneratorState,
        FlowId, GeneratorFeedbackState, GeneratorStatus, HostPfcState, LinkDescriptor, LinkId,
        NodeDescriptor, PayloadId, PfcQueueState, RemoteChannel, RoceCongestionControl,
        RoceGenerator, RocePacer, ScheduledEmission, SchedulerKind, SwitchLinkControl, SwitchState,
    };

    fn dummy_roce_generator(flow: FlowId) -> FlowGeneratorState {
        let controller = DcqcnController::pristine(DcqcnControllerConfig {
            initial_rate_bps: 100_000_000_000,
            minimum_rate_bps: 10_000_000_000,
            maximum_rate_bps: 100_000_000_000,
            additive_rate_bps: 5_000_000,
            hyper_rate_bps: 50_000_000,
            g_q63: 1_u64 << 55,
            alpha_interval_ns: 55_000,
            decrease_interval_ns: 50_000,
            increase_interval_ns: 50_000,
            fast_recovery_steps: 5,
            clamp_target_rate: false,
        });
        FlowGeneratorState {
            flow,
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: ScheduledEmission {
                departure_time_ns: 0,
                payload: PayloadId(flow.0),
                status: GeneratorStatus::Blocked,
            },
            rng_state: 1,
            feedback: GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind: FlowGeneratorKind::Roce(RoceGenerator {
                pacer: RocePacer {
                    first_pacing_time_ns: 0,
                    pacing_interval_ns: 100,
                    mtu_bytes: 9000,
                    total_bytes: 90_000,
                    credit_quanta: 0,
                },
                controller,
                next_psn: 0,
                snd_una: 0,
                pacing_timer_payload: PayloadId(flow.0),
                pacer_armed: false,
                congestion_control: RoceCongestionControl::None,
                rto_ns: 0,
                rto_deadline_ns: 0,
                window_bytes: 0,
                window_parked: false,
                variable_window: false,
            }),
        }
    }

    pub(crate) fn sample_credit_image() -> SimulationImage {
        let h0 = crate::NodeId(0);
        let sw = crate::NodeId(1);
        let h1 = crate::NodeId(2);
        let l0 = LinkId(0);
        let l1 = LinkId(1);
        let l_rev = LinkId(2);
        let mut parked: [BTreeSet<usize>; 8] = Default::default();
        parked[3].insert(0);
        let host0 = HostState {
            egress_link: l0,
            queue: VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
            generators: vec![
                dummy_roce_generator(FlowId(0)),
                dummy_roce_generator(FlowId(1)),
            ],
            stages: Vec::new(),
            tcp_receivers: crate::TcpReceivers::new(),
            dcqcn_receivers: None,
            roce_receivers: None,
            roce_selective: None,
            swift_receivers: None,
            pfc: Some(Box::new(HostPfcState {
                paused_by_controller: Default::default(),
                pause_parked: parked,
                extra: Some(Box::new(crate::HostLinkExtra::Credit(CreditEgressState {
                    initial_credits: 8,
                    available_credits: 5,
                    unit_bytes: 9000,
                }))),
            })),
            next_origin_seq: 0,
            next_payload_seq: 0,
            sourced_packets: 0,
            departed_packets: 0,
            received_packets: 0,
        };
        let host1 = HostState {
            egress_link: l_rev,
            queue: VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
            generators: Vec::new(),
            stages: Vec::new(),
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
        let sw_state = SwitchState {
            physical_switch: 0,
            queues: vec![SwitchQueueState {
                egress_link: Some(l1),
                scheduler: SchedulerKind::Fifo,
                queue_capacity_packets: 64,
                drop_mark: DropMarkPolicy::TailDrop,
                pfc: Some(SwitchLinkControl::Credit(Box::new(CreditQueueState {
                    egress: Some(CreditEgressState {
                        initial_credits: 12,
                        available_credits: 9,
                        unit_bytes: 9000,
                    }),
                    ingresses: vec![CreditIngressState {
                        controlled_link: l0,
                        control_channel_index: 2,
                        unit_bytes: 9000,
                        coalesce_units: 4,
                        occupancy_units: 2,
                        pending_return_units: 1,
                    }],
                }))),
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
            }],
            next_origin_seq: 0,
            arrived_packets: 0,
            dropped_packets: 0,
            departed_packets: 0,
        };
        SimulationImage {
            stop_time_ns: 10_000,
            nodes: vec![
                NodeDescriptor {
                    id: h0,
                    kind: NodeKind::Host,
                    state_slot: 0,
                },
                NodeDescriptor {
                    id: sw,
                    kind: NodeKind::Switch,
                    state_slot: 0,
                },
                NodeDescriptor {
                    id: h1,
                    kind: NodeKind::Host,
                    state_slot: 1,
                },
            ],
            host_states: vec![host0, host1],
            switch_states: vec![sw_state],
            flows: vec![
                FlowDescriptor {
                    id: FlowId(0),
                    source: h0,
                    target: h1,
                    priority: 3,
                    feedback_priority: 0,
                    dctcp: false,
                    route: vec![l0, l1],
                    reverse_route: vec![l_rev],
                },
                FlowDescriptor {
                    id: FlowId(1),
                    source: h0,
                    target: h1,
                    priority: 5,
                    feedback_priority: 0,
                    dctcp: false,
                    route: vec![l0, l1],
                    reverse_route: vec![l_rev],
                },
            ],
            initial_packets: Vec::new(),
            links: vec![
                LinkDescriptor {
                    id: l0,
                    source: h0,
                    target: sw,
                    rate_bps: 100_000_000_000,
                    propagation_ns: 25,
                },
                LinkDescriptor {
                    id: l1,
                    source: sw,
                    target: h1,
                    rate_bps: 100_000_000_000,
                    propagation_ns: 25,
                },
                LinkDescriptor {
                    id: l_rev,
                    source: sw,
                    target: h0,
                    rate_bps: 100_000_000_000,
                    propagation_ns: 25,
                },
            ],
            channels: vec![
                RemoteChannel {
                    source: h0,
                    target: sw,
                    link: l0,
                    event_kind: EventKind::RemoteArrival,
                    min_delay_ns: 31,
                },
                RemoteChannel {
                    source: sw,
                    target: h1,
                    link: l1,
                    event_kind: EventKind::RemoteArrival,
                    min_delay_ns: 31,
                },
                RemoteChannel {
                    source: sw,
                    target: h0,
                    link: l_rev,
                    event_kind: EventKind::RemoteArrival,
                    min_delay_ns: 31,
                },
            ],
            initial_events: Vec::new(),
            seed: 7,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Box::default(),
            spray: None,
        }
    }

    #[test]
    fn credit_and_pfc_offset_tags_stay_disjoint() {
        assert_eq!(pfc_region_offset(NONE), None);
        assert_eq!(credit_region_offset(NONE), None);
        assert_eq!(pfc_region_offset(42), Some(42));
        assert_eq!(credit_region_offset(42), None);
        let encoded = encode_credit_region_offset(42).expect("encodes");
        assert_ne!(encoded, NONE);
        assert_eq!(pfc_region_offset(encoded), None);
        assert_eq!(credit_region_offset(encoded), Some(42));
    }

    #[test]
    fn plain_and_pfc_images_pay_zero_credit_region_words() {
        let mut plain = sample_credit_image();
        plain.host_states[0].pfc = None;
        plain.switch_states[0].queues[0].pfc = None;
        assert_eq!(credit_region_words(&plain), 0);
        let mut words = vec![1, 2, 3];
        assert_eq!(append_credit_region(&plain, &mut words).unwrap(), None);
        assert_eq!(words.len(), 3);

        let mut pfc = plain;
        pfc.host_states[0].pfc = Some(Box::default());
        pfc.switch_states[0].queues[0].pfc = Some(SwitchLinkControl::Pfc(PfcQueueState::default()));
        assert_eq!(credit_region_words(&pfc), 0);
        assert_eq!(append_credit_region(&pfc, &mut words).unwrap(), None);
        assert_eq!(words.len(), 3);
    }

    #[test]
    fn credit_region_round_trips_host_and_switch_state_and_rejects_corruption() {
        let image = sample_credit_image();
        let expected_words = credit_region_words(&image);
        // 3 node dir + 2 flow slots + host0 (5 + 2 + 1) + sw0 (5 + 7) = 25 words
        assert_eq!(expected_words, 25);

        let mut words = vec![0xdead_beef; 10];
        let region = append_credit_region(&image, &mut words)
            .expect("pack succeeds")
            .expect("region exists");
        assert_eq!(region, 10);
        assert_eq!(words.len() - region, expected_words);

        // Flow slot words record host0's RoCE QP indices (0 and 1); parked bitset has bit 0 set.
        assert_eq!(words[region + 3], 0);
        assert_eq!(words[region + 3 + 1], 1);
        let host_row = words[region] as usize;
        assert_eq!(words[host_row + CREDIT_ROW_HEADER_WORDS + 2], 1_u64);
        assert_eq!(words[region + 2], NONE);

        // Simulate device mutations: host available 5 -> 3, sw available 9 -> 7, occ 2 -> 4, pending 1 -> 2.
        let sw_row = words[region + 1] as usize;
        words[host_row + CR_AVAILABLE_CREDITS] = 3;
        words[sw_row + CR_AVAILABLE_CREDITS] = 7;
        words[sw_row + CREDIT_ROW_HEADER_WORDS + CI_OCCUPANCY_UNITS] = 4;
        words[sw_row + CREDIT_ROW_HEADER_WORDS + CI_PENDING_RETURN_UNITS] = 2;

        let mut restored_host0 = image.host_states[0].clone();
        restore_host_credit(&words, region, 0, &mut restored_host0).expect("restore host0");
        assert_eq!(restored_host0.credit_state().unwrap().available_credits, 3);

        let mut restored_host1 = image.host_states[1].clone();
        restore_host_credit(&words, region, 2, &mut restored_host1).expect("restore plain host1");

        let mut restored_sw = image.switch_states[0].queues[0].clone();
        restore_credit_queue(&words, region, 1, &mut restored_sw).expect("restore switch");
        let credit = restored_sw.credit_state().unwrap();
        assert_eq!(credit.egress.unwrap().available_credits, 7);
        assert_eq!(credit.ingresses[0].occupancy_units, 4);
        assert_eq!(credit.ingresses[0].pending_return_units, 2);

        // Corruption checks: available_credits > initial_credits and immutable unit_bytes mutation.
        let mut bad = words.clone();
        bad[host_row + CR_AVAILABLE_CREDITS] = 9;
        assert!(restore_host_credit(&bad, region, 0, &mut restored_host0).is_err());

        let mut bad_sw = words.clone();
        bad_sw[sw_row + CREDIT_ROW_HEADER_WORDS + CI_UNIT_BYTES] = 1500;
        assert!(restore_credit_queue(&bad_sw, region, 1, &mut restored_sw).is_err());

        // Control lane producer matches (sw -> h0).
        let lanes: Vec<_> = credit_control_lane_producers(&image).collect();
        assert_eq!(lanes, vec![(1, 0)]);
        assert_eq!(credit_frame_transition_bound(&image, &[3, 2]), 20);
    }
}
