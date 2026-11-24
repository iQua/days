//! The partitioned run: the driver, its configuration and its output.

use crate::SimulationImage;
use crate::cpu::{CpuConfig, CpuRunTotals};
use crate::partition::map::{PartitionHint, PartitionMap, PartitionPolicy};
use crate::partition::slice::RunResultSlice;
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
    Whole(RunResult),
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
        let _ = image;
        Err(ExecutionError::InvalidPartition(
            "partitioned results are not implemented",
        ))
    }

    /// FNV-1a-64 and byte count of the result's pretty `Debug` text, streamed from the slices.
    pub fn fingerprint(&self, image: &SimulationImage) -> Result<(u64, u64), ExecutionError> {
        let _ = image;
        Err(ExecutionError::InvalidPartition(
            "partitioned fingerprints are not implemented",
        ))
    }
}

/// Runs `image` to `exclusive_horizon_ns` on the partitions `config` names.
pub fn run_partitioned(
    image: &SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: &PartitionedConfig,
    observation_mode: ObservationMode,
) -> Result<PartitionedRun, ExecutionError> {
    let _ = (
        image,
        exclusive_horizon_ns,
        config,
        observation_mode,
        PartitionMap::compute,
    );
    Err(ExecutionError::InvalidPartition(
        "partitioned runs are not implemented",
    ))
}
