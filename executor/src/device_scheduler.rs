//! Shared host codec for the bounded device scheduler plane.

#![cfg_attr(
    not(any(feature = "cuda", all(feature = "metal", target_vendor = "apple"))),
    allow(dead_code)
)]

use crate::device_ports::PortRows;
use crate::{DropMarkPolicy, NodeKind, SchedulerKind, SimulationImage, SwitchQueueState};

pub(crate) const WFQ_DEVICE_REFUSAL: &str =
    "WFQ requires exact unbounded arithmetic. Run it on the serial or the multicore engine.";

pub(crate) const QUEUE_META_WORDS: usize = 5;

pub(crate) const SCHEDULER_NODE_WORDS: usize = 8;
pub(crate) const SCHEDULER_KIND: usize = 0;
pub(crate) const SCHEDULER_CLASS_COUNT: usize = 1;
pub(crate) const SCHEDULER_CLASS_OFFSET: usize = 2;
pub(crate) const SCHEDULER_CURRENT_CLASS: usize = 3;
/// The ECN ramp of a switch LP (`crate::ecn_ramp`): kind 0 is TailDrop, 1 marks on arrival,
/// 2 on departure. Capacity and `kmin` sit in the node block. The `AQM_RECORD_WORDS`-word record
/// (`kmax`, `pmax` numerator, the span `pmax_den * (kmax - kmin)`, the draw's queue key) is
/// appended to the plane, only for ECN nodes, at the offset in `SCHEDULER_AQM_RECORD`.
pub(crate) const SCHEDULER_AQM_KIND: usize = 4;
const AQM_ECN: u64 = 1;
const AQM_ECN_DEPARTURE: u64 = 2;

fn aqm_kind(policy: DropMarkPolicy) -> u64 {
    match policy {
        DropMarkPolicy::TailDrop => 0,
        DropMarkPolicy::EcnRamp(_) => AQM_ECN,
        DropMarkPolicy::EcnRampAtDeparture(_) => AQM_ECN_DEPARTURE,
    }
}
pub(crate) const SCHEDULER_AQM_RECORD: usize = 5;
pub(crate) const SCHEDULER_AQM_CAPACITY: usize = 6;
pub(crate) const SCHEDULER_AQM_KMIN: usize = 7;

pub(crate) const AQM_RECORD_WORDS: usize = 4;
pub(crate) const AQM_RECORD_KMAX: usize = 0;
pub(crate) const AQM_RECORD_PMAX_NUMERATOR: usize = 1;
pub(crate) const AQM_RECORD_SPAN: usize = 2;
pub(crate) const AQM_RECORD_QUEUE_KEY: usize = 3;

pub(crate) const SCHEDULER_CLASS_WORDS: usize = 2;
pub(crate) const SCHEDULER_CLASS_VALUE: usize = 0;
pub(crate) const SCHEDULER_CLASS_ACTIVE: usize = 1;

pub(crate) const NONE: u64 = u64::MAX;

pub(crate) fn device_class_count(scheduler: &SchedulerKind) -> Result<usize, String> {
    match scheduler {
        SchedulerKind::Fifo => Ok(0),
        SchedulerKind::StaticPriority { priorities } => Ok(priorities.len()),
        SchedulerKind::DeficitRoundRobin(state) => Ok(state.quanta_bytes.len()),
        SchedulerKind::WeightedRoundRobin(state) => Ok(state.weights.len()),
        SchedulerKind::WeightedFairQueue(_) => Err(WFQ_DEVICE_REFUSAL.into()),
    }
}

pub(crate) fn device_scheduler_word_count(image: &SimulationImage) -> Result<usize, String> {
    let ports = PortRows::new(image);
    let mut words = ports
        .count()
        .checked_mul(SCHEDULER_NODE_WORDS)
        .ok_or_else(|| "device scheduler metadata size overflows usize".to_owned())?;
    for (node, _, port) in ports.each(image) {
        if node.kind != NodeKind::Switch {
            continue;
        }
        let Some(queue) = image.switch_states[node.state_slot as usize]
            .queues
            .get(port)
        else {
            continue;
        };
        if queue.drop_mark != DropMarkPolicy::TailDrop {
            words = words
                .checked_add(AQM_RECORD_WORDS)
                .ok_or_else(|| "device ECN record arena size overflows usize".to_owned())?;
        }
        let class_count = device_class_count(&queue.scheduler)?;
        words = words
            .checked_add(
                class_count
                    .checked_mul(SCHEDULER_CLASS_WORDS)
                    .ok_or_else(|| {
                        "device scheduler class-state size overflows usize".to_owned()
                    })?,
            )
            .ok_or_else(|| "device scheduler class arena size overflows usize".to_owned())?;
    }
    words = words
        .checked_add(crate::device_pfc::pfc_region_words(image, &ports))
        .ok_or_else(|| "device PFC region size overflows usize".to_owned())?;
    words = words
        .checked_add(crate::device_credit::credit_region_words(image))
        .ok_or_else(|| "device credit region size overflows usize".to_owned())?;
    Ok(words.max(1))
}

pub(crate) fn prepare_device_schedulers(image: &SimulationImage) -> Result<Vec<u64>, String> {
    let ports = PortRows::new(image);
    let fixed_words = ports
        .count()
        .checked_mul(SCHEDULER_NODE_WORDS)
        .ok_or_else(|| "device scheduler metadata size overflows usize".to_owned())?;
    let mut words = vec![0_u64; fixed_words];
    for (node, row, port) in ports.each(image) {
        let node_base = row * SCHEDULER_NODE_WORDS;
        words[node_base + SCHEDULER_CLASS_OFFSET] = NONE;
        if node.kind != NodeKind::Switch {
            continue;
        }

        let Some(queue) = image.switch_states[node.state_slot as usize]
            .queues
            .get(port)
        else {
            continue;
        };
        match queue.drop_mark {
            DropMarkPolicy::TailDrop => {}
            DropMarkPolicy::EcnRamp(policy) | DropMarkPolicy::EcnRampAtDeparture(policy) => {
                words[node_base + SCHEDULER_AQM_KIND] = aqm_kind(queue.drop_mark);
                words[node_base + SCHEDULER_AQM_RECORD] = words.len() as u64;
                words[node_base + SCHEDULER_AQM_CAPACITY] = policy.capacity_bytes;
                words[node_base + SCHEDULER_AQM_KMIN] = policy.kmin_bytes;
                words.extend(ecn_record(&policy, (image.seed, node.id.0, port as u64))?);
            }
        }
        words[node_base + SCHEDULER_KIND] = u64::from(queue.scheduler.code());
        match &queue.scheduler {
            SchedulerKind::Fifo => {}
            SchedulerKind::StaticPriority { priorities } => {
                words[node_base + SCHEDULER_CLASS_COUNT] = priorities.len() as u64;
                words[node_base + SCHEDULER_CLASS_OFFSET] = words.len() as u64;
                for &priority in priorities {
                    words.extend([priority, 0]);
                }
            }
            SchedulerKind::WeightedFairQueue(_) => return Err(WFQ_DEVICE_REFUSAL.into()),
            SchedulerKind::DeficitRoundRobin(state) => {
                words[node_base + SCHEDULER_CLASS_COUNT] = state.quanta_bytes.len() as u64;
                words[node_base + SCHEDULER_CLASS_OFFSET] = words.len() as u64;
                words[node_base + SCHEDULER_CURRENT_CLASS] = state.current_class;
                for (&quantum, &deficit) in state.quanta_bytes.iter().zip(&state.deficits_bytes) {
                    words.extend([quantum, deficit]);
                }
            }
            SchedulerKind::WeightedRoundRobin(state) => {
                words[node_base + SCHEDULER_CLASS_COUNT] = state.weights.len() as u64;
                words[node_base + SCHEDULER_CLASS_OFFSET] = words.len() as u64;
                words[node_base + SCHEDULER_CURRENT_CLASS] = state.current_class;
                for (&weight, &sent) in state.weights.iter().zip(&state.packets_sent_in_round) {
                    words.extend([weight, sent]);
                }
            }
        }
    }
    Ok(words)
}

/// The ECN ramp's appended record (`SCHEDULER_AQM_RECORD`) for a queue, named by the seed, the
/// switch LP and the queue's position there.
fn ecn_record(
    policy: &crate::EcnRampPolicy,
    (seed, node, slot): (u64, u64, u64),
) -> Result<[u64; AQM_RECORD_WORDS], String> {
    let mut record = [0; AQM_RECORD_WORDS];
    record[AQM_RECORD_KMAX] = policy.kmax_bytes;
    record[AQM_RECORD_PMAX_NUMERATOR] = policy.pmax_numerator;
    record[AQM_RECORD_SPAN] = crate::ecn_ramp::ecn_ramp_span(policy)
        .ok_or_else(|| "device ECN ramp span exceeds u64".to_owned())?;
    record[AQM_RECORD_QUEUE_KEY] = crate::ecn_ramp::ecn_queue_key(seed, node, slot);
    Ok(record)
}

/// Restores the queue in `row`. `key` names it for the ECN ramp as in [`ecn_record`].
pub(crate) fn restore_device_scheduler(
    row: usize,
    key: (u64, u64, u64),
    words: &[u64],
    queue: &mut SwitchQueueState,
) -> Result<(), String> {
    let node_base = row
        .checked_mul(SCHEDULER_NODE_WORDS)
        .ok_or_else(|| "device scheduler node offset overflows usize".to_owned())?;
    let encoded_kind = *words
        .get(node_base + SCHEDULER_KIND)
        .ok_or_else(|| "device scheduler node metadata is truncated".to_owned())?;
    if encoded_kind != u64::from(queue.scheduler.code()) {
        return Err(format!(
            "device scheduler kind {encoded_kind} disagrees with checkpoint kind {}",
            queue.scheduler.code()
        ));
    }
    match queue.drop_mark {
        DropMarkPolicy::TailDrop => {
            if words[node_base + SCHEDULER_AQM_KIND] != 0 {
                return Err("device queue admission policy changed from TailDrop".to_owned());
            }
        }
        DropMarkPolicy::EcnRamp(policy) | DropMarkPolicy::EcnRampAtDeparture(policy) => {
            let record = usize::try_from(words[node_base + SCHEDULER_AQM_RECORD])
                .map_err(|_| "device ECN record offset overflows usize".to_owned())?;
            let expected = ecn_record(&policy, key)?;
            if words[node_base + SCHEDULER_AQM_KIND] != aqm_kind(queue.drop_mark)
                || words[node_base + SCHEDULER_AQM_CAPACITY] != policy.capacity_bytes
                || words[node_base + SCHEDULER_AQM_KMIN] != policy.kmin_bytes
                || words.get(record..record + AQM_RECORD_WORDS) != Some(&expected[..])
            {
                return Err("device ECN ramp configuration changed during execution".to_owned());
            }
        }
    }
    match &mut queue.scheduler {
        SchedulerKind::Fifo | SchedulerKind::StaticPriority { .. } => {}
        SchedulerKind::WeightedFairQueue(_) => return Err(WFQ_DEVICE_REFUSAL.into()),
        SchedulerKind::DeficitRoundRobin(state) => {
            let class_count = usize::try_from(words[node_base + SCHEDULER_CLASS_COUNT])
                .map_err(|_| "device DRR class count overflows usize".to_owned())?;
            if class_count != state.quanta_bytes.len() {
                return Err("device DRR class count changed during execution".to_owned());
            }
            let class_offset = usize::try_from(words[node_base + SCHEDULER_CLASS_OFFSET])
                .map_err(|_| "device DRR class offset overflows usize".to_owned())?;
            state.current_class = words[node_base + SCHEDULER_CURRENT_CLASS];
            for class in 0..class_count {
                let class_base = class_offset
                    .checked_add(class * SCHEDULER_CLASS_WORDS)
                    .ok_or_else(|| "device DRR class-state offset overflows usize".to_owned())?;
                if words[class_base + SCHEDULER_CLASS_VALUE] != state.quanta_bytes[class] {
                    return Err(format!("device DRR quantum for class {class} changed"));
                }
                state.deficits_bytes[class] = words[class_base + SCHEDULER_CLASS_ACTIVE];
            }
        }
        SchedulerKind::WeightedRoundRobin(state) => {
            let class_count = usize::try_from(words[node_base + SCHEDULER_CLASS_COUNT])
                .map_err(|_| "device WRR class count overflows usize".to_owned())?;
            if class_count != state.weights.len() {
                return Err("device WRR class count changed during execution".to_owned());
            }
            let class_offset = usize::try_from(words[node_base + SCHEDULER_CLASS_OFFSET])
                .map_err(|_| "device WRR class offset overflows usize".to_owned())?;
            state.current_class = words[node_base + SCHEDULER_CURRENT_CLASS];
            for class in 0..class_count {
                let class_base = class_offset
                    .checked_add(class * SCHEDULER_CLASS_WORDS)
                    .ok_or_else(|| "device WRR class-state offset overflows usize".to_owned())?;
                if words[class_base + SCHEDULER_CLASS_VALUE] != state.weights[class] {
                    return Err(format!("device WRR weight for class {class} changed"));
                }
                state.packets_sent_in_round[class] = words[class_base + SCHEDULER_CLASS_ACTIVE];
            }
        }
    }
    Ok(())
}
