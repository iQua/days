//! Partitioned execution (P18 stage 2, `days-gpu/evidence/P17/partition/design.md` §2): whole LPs
//! assigned to partitions that run the same safe-horizon rounds and exchange the round's
//! cross-partition events as frames of channel records between rounds.

pub(crate) mod codec;
mod frame;
mod map;

pub use codec::CHANNEL_RECORD_WORDS;
pub use frame::{
    FRAME_HEADER_WORDS, FRAME_VERSION, Frame, FrameHeader, NO_TIME, SEGMENT_HEADER_WORDS,
};
pub use map::{PartitionHint, PartitionMap, PartitionPolicy};
