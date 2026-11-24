//! The partitioned run: the driver, its configuration and its output.

use std::collections::BTreeMap;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};

use crate::SimulationImage;
use crate::cpu::partitioned::{
    CpuPartitionOutcome, CpuPartitionTask, RunnerEnd, RunnerError, run_cpu_partition,
    validate_partition_config,
};
use crate::cpu::{CpuConfig, CpuRunTotals, run_cpu_with_observations};
use crate::partition::map::{PartitionHint, PartitionMap, PartitionPolicy};
use crate::partition::protocol::{CapacityFault, PeerLinks};
use crate::partition::slice::{RunResultSlice, concatenate, fingerprint_slices};
use crate::scalar::{ExecutionError, ObservationMode, RunResult};

/// What runs one partition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PartitionKind {
    /// A CPU worker pool restricted to the partition's LPs: the static (unclassified) CPU pool.
    Cpu { config: CpuConfig },
}

/// A partitioned run's configuration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PartitionedConfig {
    /// One kind per partition; their count is the partition count `k`.
    pub kinds: Vec<PartitionKind>,
    pub policy: PartitionPolicy,
    pub hint: Option<PartitionHint>,
    /// Keep one `PartitionedRound` per round (tests and probes); otherwise totals only.
    pub round_records: bool,
    /// Test-only: the records one cross-partition channel may carry in one round's frame, like a
    /// device shadow ring's capacity. Exceeding it is a capacity fault that restarts every
    /// partition from the window start with that channel's floor raised (ruling R4(a)).
    #[doc(hidden)]
    pub cross_channel_capacity: Option<u64>,
}

impl PartitionedConfig {
    /// `partitions` CPU partitions, each a pool configured by `cpu`.
    pub fn cpu(partitions: usize, policy: PartitionPolicy, cpu: CpuConfig) -> Self {
        Self {
            kinds: vec![PartitionKind::Cpu { config: cpu }; partitions],
            policy,
            hint: None,
            round_records: false,
            cross_channel_capacity: None,
        }
    }
}

/// A partitioned run's complete state: whole at `k = 1` (today's CPU path), sliced otherwise.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PartitionedResult {
    Whole(Box<RunResult>),
    /// One slice per partition, ascending by partition.
    Sliced(Vec<RunResultSlice>),
}

/// One frame a round sent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrameRecord {
    pub source: usize,
    pub target: usize,
    pub segments: u64,
    pub records: u64,
    pub fnv1a64: u64,
}

/// One round of a partitioned run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PartitionedRound {
    pub round: u64,
    pub frontier_ns: u64,
    pub exclusive_horizon_ns: u128,
    /// Events every partition processed this round.
    pub events: u64,
    /// The round's frames, ascending by (source, target).
    pub frames: Vec<FrameRecord>,
    /// Test hooks only: the least pending time over every partition's LPs after the preceding
    /// round's frames were imported, before this round's drain. The root-cache audit (design
    /// §2.5 step 2) requires it to equal `frontier_ns`.
    pub post_import_minimum_ns: Option<u64>,
}

/// Totals of a partitioned run.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PartitionedTotals {
    pub rounds: u64,
    pub events: u128,
    /// Records carried by every frame of the run (M8's numerator).
    pub cross_records: u128,
    /// Capacity faults that restarted the run (ruling R4(a)).
    pub capacity_restarts: u64,
    /// The image events each partition seeded into its LPs; they sum to the image's events.
    pub seeded_events: Vec<u64>,
}

/// A partitioned run's output.
#[derive(Clone, Debug)]
pub struct PartitionedRun {
    pub map: PartitionMap,
    pub result: PartitionedResult,
    pub totals: PartitionedTotals,
    /// One record per round when `round_records` was set; otherwise empty.
    pub rounds: Vec<PartitionedRound>,
    /// At `k = 1`: the CPU run's own totals.
    pub cpu_totals: Option<CpuRunTotals>,
}

impl PartitionedResult {
    /// The whole run's `RunResult`: the canonical concatenation of the slices.
    pub fn into_run_result(self, image: &SimulationImage) -> Result<RunResult, ExecutionError> {
        match self {
            Self::Whole(result) => Ok(*result),
            Self::Sliced(slices) => {
                concatenate(image.host_states.len(), image.switch_states.len(), slices)
            }
        }
    }

    /// FNV-1a-64 and byte count of the result's pretty `Debug` text, streamed from the slices.
    pub fn fingerprint(&self, image: &SimulationImage) -> Result<(u64, u64), ExecutionError> {
        match self {
            Self::Whole(result) => {
                let mut text = String::new();
                fmt::Write::write_fmt(&mut text, format_args!("{result:#?}"))
                    .map_err(|_| ExecutionError::InvalidPartition("rendering failed"))?;
                Ok(fnv(&text))
            }
            Self::Sliced(slices) => {
                fingerprint_slices(image.host_states.len(), image.switch_states.len(), slices)
            }
        }
    }
}

fn fnv(text: &str) -> (u64, u64) {
    let hash = text.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3)
    });
    (hash, text.len() as u64)
}

/// Runs `image` to `exclusive_horizon_ns` on the partitions `config` names.
///
/// The map is computed once from the image, the partition count, the policy and the hint. At
/// `k = 1` this is today's CPU run, unchanged (`run_cpu_with_observations`). At `k > 1` one
/// runner per partition drives its pool; a capacity fault in any partition restarts every
/// partition from the window start with the faulting channels' floors raised (ruling R4(a)).
pub fn run_partitioned(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: &PartitionedConfig,
    observation_mode: ObservationMode,
) -> Result<PartitionedRun, ExecutionError> {
    let partitions = config.kinds.len();
    if partitions == 1 {
        // Zero cost when unused: the one partition owns every LP, so no policy runs.
        let map = PartitionMap::single(image.nodes.len());
        let PartitionKind::Cpu { config: cpu } = config.kinds[0];
        let run = run_cpu_with_observations(image, exclusive_horizon_ns, cpu, observation_mode)?;
        return Ok(PartitionedRun {
            map,
            result: PartitionedResult::Whole(Box::new(run.result)),
            totals: PartitionedTotals {
                rounds: run.totals.rounds,
                events: run.totals.events,
                cross_records: 0,
                capacity_restarts: 0,
                seeded_events: vec![image.initial_events.len() as u64],
            },
            rounds: Vec::new(),
            cpu_totals: Some(run.totals),
        });
    }
    let map = PartitionMap::compute(image, partitions, config.policy, config.hint.as_ref())?;
    for kind in &config.kinds {
        let PartitionKind::Cpu { config: cpu } = kind;
        validate_partition_config(*cpu)?;
    }
    let minimum_lookahead_ns = image
        .channels
        .iter()
        .map(|channel| channel.min_delay_ns)
        .min();
    if minimum_lookahead_ns == Some(0) {
        return Err(ExecutionError::NonPositiveLookahead);
    }
    let run_end = exclusive_horizon_ns
        .map(u128::from)
        .unwrap_or(1_u128 << 64)
        .min(u128::from(image.stop_time_ns) + 1);

    let mut floors = BTreeMap::new();
    let mut capacity_restarts = 0_u64;
    loop {
        let outcomes = attempt(
            image,
            &map,
            config,
            observation_mode,
            run_end,
            minimum_lookahead_ns,
            &floors,
        )?;
        match outcomes {
            Attempt::Capacity(faults) => {
                for fault in faults {
                    let floor = floors.entry(fault.channel).or_insert(0);
                    *floor = (*floor).max(fault.records);
                }
                capacity_restarts += 1;
            }
            Attempt::Done(outcomes) => {
                return finish(
                    image,
                    map,
                    outcomes,
                    capacity_restarts,
                    config.round_records,
                );
            }
        }
    }
}

enum Attempt {
    Done(Vec<CpuPartitionOutcome>),
    Capacity(Vec<CapacityFault>),
}

/// One attempt: every runner from the window start.
fn attempt(
    image: &SimulationImage,
    map: &PartitionMap,
    config: &PartitionedConfig,
    observation_mode: ObservationMode,
    run_end: u128,
    minimum_lookahead_ns: Option<u64>,
    floors: &BTreeMap<usize, u64>,
) -> Result<Attempt, ExecutionError> {
    let links = PeerLinks::mesh(map.partitions());
    let ends = crossbeam::scope(|scope| {
        let handles = links
            .into_iter()
            .zip(&config.kinds)
            .map(|(mut links, kind)| {
                let PartitionKind::Cpu { config: cpu } = *kind;
                let task = CpuPartitionTask {
                    image,
                    map,
                    config: cpu,
                    observation_mode,
                    run_end,
                    minimum_lookahead_ns,
                    round_records: config.round_records,
                    cross_channel_capacity: config.cross_channel_capacity,
                    capacity_floors: floors,
                };
                scope.spawn(move |_| {
                    let partition = links.partition();
                    let end =
                        catch_unwind(AssertUnwindSafe(|| run_cpu_partition(&task, &mut links)));
                    match end {
                        Ok(end) => end,
                        Err(_) => {
                            links.broadcast_failure(u64::MAX);
                            Err(RunnerError {
                                exchange: u64::MAX,
                                error: ExecutionError::WorkerPanicked { worker: partition },
                                peer: false,
                            })
                        }
                    }
                })
            })
            .collect::<Vec<_>>();
        handles
            .into_iter()
            .map(|handle| handle.join())
            .collect::<Vec<_>>()
    })
    .map_err(|_| ExecutionError::WorkerChannelDisconnected)?;

    let mut done = Vec::new();
    let mut capacity = None;
    let mut failures = Vec::new();
    for (partition, end) in ends.into_iter().enumerate() {
        match end.map_err(|_| ExecutionError::WorkerChannelDisconnected)? {
            Ok(RunnerEnd::Done(outcome)) => done.push(*outcome),
            Ok(RunnerEnd::Capacity(faults)) => capacity = Some(faults),
            Err(error) => failures.push((partition, error)),
        }
    }
    if let Some(error) = select_failure(&failures) {
        return Err(error);
    }
    if let Some(faults) = capacity {
        return Ok(Attempt::Capacity(faults));
    }
    if done.len() != map.partitions() {
        return Err(ExecutionError::WorkerChannelDisconnected);
    }
    Ok(Attempt::Done(done))
}

/// The error a failed attempt reports: the earliest partition failure, ties to the lowest
/// partition. A runner that stopped because a peer failed reports nothing of its own, and a lost
/// channel (a peer that had already stopped) only when no partition reports a cause.
fn select_failure(failures: &[(usize, RunnerError)]) -> Option<ExecutionError> {
    failures
        .iter()
        .filter(|(_, failure)| !failure.peer)
        .min_by_key(|(partition, failure)| {
            (
                failure.error == ExecutionError::WorkerChannelDisconnected,
                failure.exchange,
                *partition,
            )
        })
        .map(|(_, failure)| failure.error)
}

/// The run's output from every partition's outcome.
fn finish(
    image: &SimulationImage,
    map: PartitionMap,
    outcomes: Vec<CpuPartitionOutcome>,
    capacity_restarts: u64,
    round_records: bool,
) -> Result<PartitionedRun, ExecutionError> {
    let disagree = ExecutionError::InvalidPartition("partitions disagree on the rounds");
    let rounds = outcomes[0].rounds;
    if outcomes.iter().any(|outcome| outcome.rounds != rounds) {
        return Err(disagree);
    }
    let seeded_events = outcomes
        .iter()
        .map(|outcome| outcome.seeded_events)
        .collect::<Vec<_>>();
    if seeded_events.iter().sum::<u64>() != image.initial_events.len() as u64 {
        return Err(ExecutionError::InvalidPartition(
            "every image event is seeded exactly once",
        ));
    }
    let mut records = Vec::new();
    if round_records {
        for round in 0..rounds as usize {
            let first = &outcomes[0].records[round];
            let mut merged = PartitionedRound {
                round: round as u64,
                frontier_ns: first.frontier_ns,
                exclusive_horizon_ns: first.exclusive_horizon_ns,
                events: 0,
                frames: Vec::new(),
                post_import_minimum_ns: None,
            };
            for outcome in &outcomes {
                let record = &outcome.records[round];
                if (record.frontier_ns, record.exclusive_horizon_ns)
                    != (merged.frontier_ns, merged.exclusive_horizon_ns)
                {
                    return Err(disagree);
                }
                merged.events += record.events;
                merged.frames.extend(record.frames.iter().copied());
                merged.post_import_minimum_ns =
                    match (merged.post_import_minimum_ns, record.post_import_minimum_ns) {
                        (Some(left), Some(right)) => Some(left.min(right)),
                        (left, right) => left.or(right),
                    };
            }
            records.push(merged);
        }
    }
    let totals = PartitionedTotals {
        rounds,
        events: outcomes.iter().map(|outcome| outcome.events).sum(),
        cross_records: outcomes.iter().map(|outcome| outcome.cross_records).sum(),
        capacity_restarts,
        seeded_events,
    };
    Ok(PartitionedRun {
        map,
        result: PartitionedResult::Sliced(
            outcomes.into_iter().map(|outcome| outcome.slice).collect(),
        ),
        totals,
        rounds: records,
        cpu_totals: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn failure(exchange: u64, error: ExecutionError, peer: bool) -> RunnerError {
        RunnerError {
            exchange,
            error,
            peer,
        }
    }

    /// A partition that fails tells its peers and stops; a peer that then cannot reach it sees a
    /// lost channel at the same exchange. The run reports the failure, not the lost channel,
    /// whichever partition index each has.
    #[test]
    fn a_lost_channel_never_hides_the_failure_that_caused_it() {
        let failed = ExecutionError::WorkerFailed {
            worker: 0,
            round: 3,
        };
        let lost = ExecutionError::WorkerChannelDisconnected;
        let failures = [
            (0, failure(4, lost, false)),
            (1, failure(4, lost, true)),
            (2, failure(4, failed, false)),
        ];
        assert_eq!(select_failure(&failures), Some(failed));
        let earlier = ExecutionError::UnknownNode(crate::NodeId(7));
        let failures = [
            (0, failure(5, failed, false)),
            (1, failure(4, earlier, false)),
        ];
        assert_eq!(
            select_failure(&failures),
            Some(earlier),
            "the earliest exchange wins"
        );
        let failures = [(0, failure(4, lost, false)), (1, failure(4, lost, true))];
        assert_eq!(select_failure(&failures), Some(lost), "only a lost channel");
    }
}
