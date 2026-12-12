//! Partitioned execution (P18 stage 2, `days-gpu/evidence/P17/partition/design.md` §2): whole LPs
//! assigned to partitions that run the same safe-horizon rounds and exchange the round's
//! cross-partition events as frames of channel records between rounds.

pub(crate) mod codec;
pub(crate) mod frame;
mod map;
pub(crate) mod protocol;
pub(crate) mod run;
pub(crate) mod slice;

pub use codec::CHANNEL_RECORD_WORDS;
pub use frame::{
    FRAME_HEADER_WORDS, FRAME_VERSION, Frame, FrameHeader, NO_TIME, SEGMENT_HEADER_WORDS,
};
pub use map::{PartitionHint, PartitionMap, PartitionPolicy};
pub use run::{
    FrameRecord, PartitionClock, PartitionError, PartitionKind, PartitionedConfig,
    PartitionedResult, PartitionedRound, PartitionedRun, PartitionedTotals,
};
pub use slice::{RunResultSlice, concatenate, fingerprint_slices, write_slices_debug};

#[cfg(not(feature = "viz"))]
pub use run::run_partitioned;

/// Run the configured partitions to the exclusive horizon. As in an ordinary
/// build, each CPU site drives its own worker pool and each device drives its
/// colocated sites. A frame-capacity restart replays all partitions together.
#[cfg(feature = "viz")]
pub fn run_partitioned(
    image: &crate::SimulationImage,
    exclusive_horizon_ns: Option<u64>,
    config: &PartitionedConfig,
    observation_mode: crate::ObservationMode,
) -> Result<PartitionedRun, PartitionError> {
    run::run_partitioned(image, exclusive_horizon_ns, config, observation_mode, None)
}
