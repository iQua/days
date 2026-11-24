//! Frames: the per-round, per-destination batches of cross-partition channel records (P17
//! partition design §2.3.2).
//!
//! A frame is a flat run of `u64` words, the same on every transport and for every partition
//! kind:
//!
//! ```text
//! header (8 words): [FRAME_VERSION, round, source partition, target partition,
//!                    segment count, record count, min time (NO_TIME when empty), 0]
//! segment:          [channel, b], then b channel records of CHANNEL_RECORD_WORDS each
//! ```
//!
//! Segments ascend by channel id (`SimulationImage::channels` index, the device's channel stream
//! id); a segment holds at least one record; a segment's records are its channel's emissions of
//! the round in emission order, which is strictly increasing key order because a channel has one
//! producer LP and keys are monotone per producer. `min time` is the least record time, which
//! feeds the next horizon. The frame's bytes are its words in little-endian order; its FNV-1a-64
//! over those bytes is the frame identity the stage-2 gates compare across kinds and transports.

use crate::partition::codec::CHANNEL_RECORD_WORDS;
use crate::scalar::ExecutionError;

/// The frame format's version word.
pub const FRAME_VERSION: u64 = 1;
/// Words of a frame header.
pub const FRAME_HEADER_WORDS: usize = 8;
/// Words of a segment header: `[channel, b]`.
pub const SEGMENT_HEADER_WORDS: usize = 2;
/// The header's `min time` of a frame without records: the device's `NONE`.
pub const NO_TIME: u64 = u64::MAX;

/// A frame's header, decoded.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FrameHeader {
    pub round: u64,
    pub source: usize,
    pub target: usize,
    pub segments: u64,
    pub records: u64,
    /// The least record time; `None` for a frame without records.
    pub min_time_ns: Option<u64>,
}

/// One validated frame.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Frame {
    words: Vec<u64>,
}

impl Frame {
    /// Validates `words` as a frame.
    pub fn parse(words: Vec<u64>) -> Result<Self, ExecutionError> {
        let _ = words;
        Err(ExecutionError::InvalidFrame("frame parsing is not implemented"))
    }

    pub fn words(&self) -> &[u64] {
        &self.words
    }

    pub fn into_words(self) -> Vec<u64> {
        self.words
    }

    pub fn header(&self) -> FrameHeader {
        FrameHeader {
            round: 0,
            source: 0,
            target: 0,
            segments: 0,
            records: 0,
            min_time_ns: None,
        }
    }

    /// FNV-1a-64 over the frame's little-endian bytes.
    pub fn fnv1a64(&self) -> u64 {
        0
    }

    /// The segments, ascending by channel: `(channel, records)` with the records' words flat.
    pub fn segments(&self) -> impl Iterator<Item = (usize, &[u64])> {
        std::iter::empty()
    }
}

/// Builds one frame from records pushed in (channel, emission) order.
pub(crate) struct FrameBuilder {
    words: Vec<u64>,
}

impl FrameBuilder {
    /// Starts the frame `source -> target` of `round` in `buffer` (cleared; its capacity is kept).
    pub(crate) fn new(round: u64, source: usize, target: usize, buffer: Vec<u64>) -> Self {
        let _ = (round, source, target);
        Self { words: buffer }
    }

    /// Appends `record` to `channel`'s segment. Channels must not descend, and a channel's keys
    /// must strictly increase.
    pub(crate) fn push(
        &mut self,
        channel: usize,
        record: &[u64; CHANNEL_RECORD_WORDS],
    ) -> Result<(), ExecutionError> {
        let _ = (channel, record);
        Err(ExecutionError::InvalidFrame("frame building is not implemented"))
    }

    pub(crate) fn finish(self) -> Frame {
        Frame { words: self.words }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::partition::codec::encode_channel_record;
    use crate::partition::codec::tests::{arrival, every_packet_kind};

    fn record(seq: u64) -> [u64; CHANNEL_RECORD_WORDS] {
        let packets = every_packet_kind();
        let packet = packets[seq as usize % packets.len()];
        encode_channel_record(arrival(packet, 9, seq), packet).expect("encodes")
    }

    /// The golden frame: round 7, partition 1 to partition 2, channel 3 with two records and
    /// channel 12 with one. The device lane (stage 2b) builds this frame from the same records
    /// and must produce these words and this FNV.
    fn golden() -> Frame {
        let mut builder = FrameBuilder::new(7, 1, 2, Vec::new());
        builder.push(3, &record(0)).expect("push");
        builder.push(3, &record(1)).expect("push");
        builder.push(12, &record(2)).expect("push");
        builder.finish()
    }

    #[test]
    fn the_golden_frame_has_its_pinned_words_and_fnv() {
        let frame = golden();
        let words = frame.words();
        assert_eq!(
            words[..FRAME_HEADER_WORDS],
            [FRAME_VERSION, 7, 1, 2, 2, 3, 10_000, 0]
        );
        assert_eq!(words.len(), FRAME_HEADER_WORDS + 2 * SEGMENT_HEADER_WORDS + 3 * 11);
        assert_eq!(words[8..10], [3, 2]);
        assert_eq!(words[10..21], record(0));
        assert_eq!(words[21..32], record(1));
        assert_eq!(words[32..34], [12, 1]);
        assert_eq!(words[34..45], record(2));
        assert_eq!(frame.fnv1a64(), GOLDEN_FNV);
        assert_eq!(
            frame.header(),
            FrameHeader {
                round: 7,
                source: 1,
                target: 2,
                segments: 2,
                records: 3,
                min_time_ns: Some(10_000),
            }
        );
        let segments = frame.segments().collect::<Vec<_>>();
        assert_eq!(segments.len(), 2);
        assert_eq!(segments[0].0, 3);
        assert_eq!(segments[0].1.len(), 22);
        assert_eq!(segments[1], (12, &record(2)[..]));
    }

    /// FNV-1a-64 of the golden frame's 45 words as 360 little-endian bytes.
    const GOLDEN_FNV: u64 = 0x0;

    #[test]
    fn an_empty_frame_is_its_header_with_no_time() {
        let frame = FrameBuilder::new(4, 0, 1, Vec::new()).finish();
        assert_eq!(frame.words(), [FRAME_VERSION, 4, 0, 1, 0, 0, NO_TIME, 0]);
        assert_eq!(frame.header().min_time_ns, None);
        assert_eq!(Frame::parse(frame.words().to_vec()).expect("parses"), frame);
    }

    #[test]
    fn a_built_frame_parses_to_itself() {
        let frame = golden();
        assert_eq!(Frame::parse(frame.words().to_vec()).expect("parses"), frame);
    }

    #[test]
    fn the_builder_refuses_descending_channels_and_keys() {
        let mut builder = FrameBuilder::new(0, 0, 1, Vec::new());
        builder.push(5, &record(3)).expect("push");
        assert!(builder.push(5, &record(2)).is_err(), "a key may not descend");
        assert!(builder.push(5, &record(3)).is_err(), "a key may not repeat");
        assert!(builder.push(4, &record(4)).is_err(), "a channel may not descend");
    }

    #[test]
    fn malformed_frames_are_rejected() {
        let words = golden().into_words();
        let reject = |mutate: &dyn Fn(&mut Vec<u64>)| {
            let mut bad = words.clone();
            mutate(&mut bad);
            assert!(
                matches!(Frame::parse(bad), Err(ExecutionError::InvalidFrame(_))),
                "a malformed frame parsed"
            );
        };
        reject(&|bad| bad[0] = 2);
        reject(&|bad| bad[4] = 3);
        reject(&|bad| bad[5] = 2);
        reject(&|bad| bad[6] = 10_001);
        reject(&|bad| bad[7] = 1);
        reject(&|bad| bad[32] = 3);
        reject(&|bad| bad[33] = 0);
        reject(&|bad| bad[9] = 3);
        reject(&|bad| {
            bad.pop();
        });
        reject(&|bad| bad.push(0));
        reject(&|bad| bad.truncate(4));
        reject(&|bad| {
            // The second record's key repeats the first's.
            let first = bad[10..14].to_vec();
            bad[21..25].copy_from_slice(&first);
        });
    }
}
