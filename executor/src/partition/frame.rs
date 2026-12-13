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

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn invalid(message: &'static str) -> ExecutionError {
    ExecutionError::InvalidFrame(message)
}

/// The key words `[time, phase, origin, seq]` of a record, as an ordered tuple.
fn key_words(record: &[u64]) -> (u64, u64, u64, u64) {
    (record[0], record[1], record[2], record[3])
}

impl Frame {
    /// Validates `words` as a frame: the version, the counts, ascending non-empty segments,
    /// strictly increasing keys within each segment, the least time, and well-formed records.
    pub fn parse(words: Vec<u64>) -> Result<Self, ExecutionError> {
        if words.len() < FRAME_HEADER_WORDS {
            return Err(invalid("a frame is shorter than its header"));
        }
        if words[0] != FRAME_VERSION || words[7] != 0 {
            return Err(invalid("a frame's version or reserved word is wrong"));
        }
        let mut cursor = FRAME_HEADER_WORDS;
        let (mut segments, mut records, mut min_time) = (0_u64, 0_u64, NO_TIME);
        let mut previous_channel = None;
        while cursor < words.len() {
            let header = words
                .get(cursor..cursor + SEGMENT_HEADER_WORDS)
                .ok_or(invalid("a segment header is truncated"))?;
            let (channel, count) = (header[0], header[1]);
            if previous_channel.is_some_and(|previous| channel <= previous) {
                return Err(invalid("segments do not ascend by channel"));
            }
            if count == 0 {
                return Err(invalid("a segment holds no record"));
            }
            let length = usize::try_from(count)
                .ok()
                .and_then(|count| count.checked_mul(CHANNEL_RECORD_WORDS))
                .ok_or(invalid("a segment's record count overflows"))?;
            let start = cursor + SEGMENT_HEADER_WORDS;
            let body = start
                .checked_add(length)
                .and_then(|end| words.get(start..end))
                .ok_or(invalid("a segment is truncated"))?;
            let mut previous_key = None;
            for record in body.as_chunks::<CHANNEL_RECORD_WORDS>().0 {
                crate::partition::codec::decode_channel_record(record, crate::NodeId(0))?;
                let key = key_words(record);
                if previous_key.is_some_and(|previous| key <= previous) {
                    return Err(invalid("a segment's keys do not strictly increase"));
                }
                previous_key = Some(key);
            }
            min_time = min_time.min(body[0]);
            segments += 1;
            records += count;
            previous_channel = Some(channel);
            cursor = start + length;
        }
        if words[4] != segments || words[5] != records || words[6] != min_time {
            return Err(invalid("a frame header disagrees with its segments"));
        }
        Ok(Self { words })
    }

    pub fn words(&self) -> &[u64] {
        &self.words
    }

    pub fn into_words(self) -> Vec<u64> {
        self.words
    }

    pub fn header(&self) -> FrameHeader {
        let words = &self.words;
        FrameHeader {
            round: words[1],
            source: words[2] as usize,
            target: words[3] as usize,
            segments: words[4],
            records: words[5],
            // NO_TIME is also a legal arrival time. The record count disambiguates it.
            min_time_ns: (words[5] != 0).then_some(words[6]),
        }
    }

    /// FNV-1a-64 over the frame's little-endian bytes.
    pub fn fnv1a64(&self) -> u64 {
        self.words
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .fold(FNV_OFFSET, |hash, byte| {
                (hash ^ u64::from(byte)).wrapping_mul(FNV_PRIME)
            })
    }

    /// The segments, ascending by channel: `(channel, records)` with the records' words flat.
    pub fn segments(&self) -> impl Iterator<Item = (usize, &[u64])> {
        let mut cursor = FRAME_HEADER_WORDS;
        std::iter::from_fn(move || {
            let header = self.words.get(cursor..cursor + SEGMENT_HEADER_WORDS)?;
            let (channel, count) = (header[0] as usize, header[1] as usize);
            let start = cursor + SEGMENT_HEADER_WORDS;
            cursor = start + count * CHANNEL_RECORD_WORDS;
            Some((channel, &self.words[start..cursor]))
        })
    }
}

/// Builds one frame from records pushed in (channel, emission) order.
pub(crate) struct FrameBuilder {
    words: Vec<u64>,
    /// The open segment: its channel and the index of its count word.
    open: Option<(usize, usize)>,
}

impl FrameBuilder {
    /// Starts the frame `source -> target` of `round` in `buffer` (cleared; its capacity is kept).
    pub(crate) fn new(round: u64, source: usize, target: usize, mut buffer: Vec<u64>) -> Self {
        buffer.clear();
        buffer.extend_from_slice(&[
            FRAME_VERSION,
            round,
            source as u64,
            target as u64,
            0,
            0,
            NO_TIME,
            0,
        ]);
        Self {
            words: buffer,
            open: None,
        }
    }

    /// Appends `record` to `channel`'s segment. Channels must not descend, and a channel's keys
    /// must strictly increase.
    pub(crate) fn push(
        &mut self,
        channel: usize,
        record: &[u64; CHANNEL_RECORD_WORDS],
    ) -> Result<(), ExecutionError> {
        match self.open {
            Some((open, _)) if channel < open => {
                return Err(invalid("frame channels must not descend"));
            }
            Some((open, count_index)) if channel == open => {
                let last = &self.words[self.words.len() - CHANNEL_RECORD_WORDS..];
                if key_words(record) <= key_words(last) {
                    return Err(invalid("a channel's keys must strictly increase"));
                }
                self.words[count_index] += 1;
            }
            _ => {
                self.words.extend_from_slice(&[channel as u64, 1]);
                self.open = Some((channel, self.words.len() - 1));
                self.words[4] += 1;
            }
        }
        self.words.extend_from_slice(record);
        self.words[5] += 1;
        self.words[6] = self.words[6].min(record[0]);
        Ok(())
    }

    pub(crate) fn finish(self) -> Frame {
        Frame { words: self.words }
    }
}

#[cfg(test)]
pub(crate) mod tests {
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
        assert_eq!(
            words.len(),
            FRAME_HEADER_WORDS + 2 * SEGMENT_HEADER_WORDS + 3 * 11
        );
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

    /// FNV-1a-64 of the golden frame's 45 words as 360 little-endian bytes (recomputed
    /// independently of this code from the listed words).
    const GOLDEN_FNV: u64 = 0x15fb_2f16_1e89_adb7;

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
        assert!(
            builder.push(5, &record(2)).is_err(),
            "a key may not descend"
        );
        assert!(builder.push(5, &record(3)).is_err(), "a key may not repeat");
        assert!(
            builder.push(4, &record(4)).is_err(),
            "a channel may not descend"
        );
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

    const HEADROOM_NS: u64 = 4_096;
    // Request lane, compute, reply timer and return lane.
    pub(crate) const REQUEST_REPLY_NS: u64 = 25 + 1_000 + 4 + 25;

    /// The active chain needs time beyond the stop under the admission bound.
    /// Check the original endpoint before shifting the entire run together.
    pub(crate) fn late_request_reply(
        backend: crate::Backend,
        lead_ns: u64,
    ) -> crate::SimulationImage {
        let build = |stop| {
            let mut image = crate::stage_sizing::tests::local_request_reply_image();
            image.stop_time_ns = stop;
            image.initial_events[0].key.time_ns = stop - lead_ns;
            image.host_states[0].generators[0]
                .next_emission
                .departure_time_ns = stop - lead_ns;
            image
        };
        let error = crate::validate(&build(u64::MAX), backend).unwrap_err();
        assert!(
            error.to_string().contains("service and timer horizon"),
            "{error}"
        );
        let image = build(u64::MAX - HEADROOM_NS);
        crate::validate(&image, backend).unwrap();
        image
    }

    /// A terminal reply has no outstanding service. Translate its checkpoint
    /// to MAX while preserving the lane delay and the completed stage times.
    pub(crate) fn terminal_reply_at_max() -> crate::SimulationImage {
        let mut image = late_request_reply(crate::Backend::Scalar, REQUEST_REPLY_NS);
        let prefix = crate::run_scalar(&image, Some(image.stop_time_ns)).unwrap();
        image.host_states = prefix.host_states;
        image.switch_states = prefix.switch_states;
        image.initial_packets = prefix.resident_packets;
        image.initial_events = prefix.pending_events;
        assert_eq!(image.initial_events.len(), 1);
        assert_eq!(image.initial_events[0].key.time_ns, image.stop_time_ns);
        image.stop_time_ns = u64::MAX;
        image.initial_events[0].key.time_ns = u64::MAX;
        for host in &mut image.host_states {
            for generator in &mut host.generators {
                assert_eq!(
                    generator.next_emission.status,
                    crate::GeneratorStatus::Finished
                );
                generator.next_emission.departure_time_ns += HEADROOM_NS;
            }
        }
        image
    }

    #[test]
    fn final_import_keeps_the_last_arrival_until_its_inclusive_drain() {
        use crate::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
        use crate::{CpuConfig, ObservationMode, run_scalar_rounds};

        let image = late_request_reply(crate::Backend::Scalar, REQUEST_REPLY_NS);
        let end = image.stop_time_ns;
        for cut in [Some(end), None] {
            let scalar = run_scalar_rounds(&image, cut).unwrap();
            let mut config = PartitionedConfig::cpu(2, PartitionPolicy::Lpt, CpuConfig::default());
            config.round_records = true;
            let execute = |config: &PartitionedConfig| {
                run_partitioned(&image, cut, config, ObservationMode::Summary).unwrap()
            };
            let direct = execute(&config);
            assert_eq!(direct.rounds.len(), scalar.rounds.len());
            assert_eq!(direct.rounds.len() as u64, direct.totals.rounds);
            for (round, expected) in direct.rounds.iter().zip(&scalar.rounds) {
                assert_eq!(round.frontier_ns, expected.frontier_ns);
                assert_eq!(round.exclusive_horizon_ns, expected.exclusive_horizon_ns);
                assert_eq!(round.events, expected.events_processed);
                assert_eq!(round.frames.len(), 2);
                // CPU pools expose this audit only under planner test hooks.
                if let Some(minimum) = round.post_import_minimum_ns {
                    assert_eq!(minimum, expected.frontier_ns);
                }
            }
            assert_eq!(direct.rounds[2].frames[1].records, 1);
            let pending = &scalar.result.pending_events;
            if cut.is_some() {
                assert_eq!(pending.len(), 1);
                assert_eq!(pending[0].key.time_ns, end);
            } else {
                assert!(pending.is_empty());
                assert_eq!(
                    direct.rounds.last().unwrap().exclusive_horizon_ns,
                    u128::from(end) + 1
                );
            }
            assert_eq!(
                direct.result.into_run_result(&image).unwrap(),
                scalar.result
            );
            config.cross_channel_capacity = Some(0);
            let retried = execute(&config);
            assert_eq!(retried.totals.capacity_restarts, 2);
            assert_eq!(retried.rounds, direct.rounds);
            assert_eq!(
                retried.result.into_run_result(&image).unwrap(),
                scalar.result
            );
        }
    }

    #[test]
    fn p21_a4_part_nonempty_frame_preserves_the_last_frontier() {
        use crate::partition::{PartitionPolicy, PartitionedConfig, run_partitioned};
        use crate::{Backend, CpuConfig, ObservationMode, run_scalar, validate};

        let mut config = PartitionedConfig::cpu(2, PartitionPolicy::Lpt, CpuConfig::default());
        config.round_records = true;
        for image in [
            late_request_reply(Backend::Cuda, REQUEST_REPLY_NS),
            terminal_reply_at_max(),
        ] {
            validate(&image, Backend::Cuda).unwrap();
            let cpu = run_partitioned(&image, None, &config, ObservationMode::Summary).unwrap();
            let scalar = run_scalar(&image, None).unwrap();
            assert!(scalar.pending_events.is_empty());
            assert_eq!(cpu.result.into_run_result(&image).unwrap(), scalar);
            let last = cpu.rounds.last().unwrap();
            assert_eq!(last.frontier_ns, image.stop_time_ns);

            // The full chain exports this frame. The terminal replay
            // already has its reply in the destination's pending events.
            let prefix = run_scalar(&image, Some(image.stop_time_ns)).unwrap();
            let [event] = prefix.pending_events[..] else {
                panic!("expected one reply");
            };
            let record = encode_channel_record(event, prefix.resident_packets[0]).unwrap();
            let mut builder = FrameBuilder::new(2, 1, 0, Vec::new());
            builder.push(1, &record).unwrap();
            let frame = Frame::parse(builder.finish().into_words()).unwrap();
            if image.stop_time_ns == u64::MAX {
                assert_eq!(last.exclusive_horizon_ns, 1_u128 << 64);
                assert_eq!(frame.header().min_time_ns, Some(u64::MAX));
            } else {
                assert_eq!(frame.fnv1a64(), cpu.rounds[2].frames[1].fnv1a64);
                assert_eq!(frame.header().min_time_ns, Some(image.stop_time_ns));
            }
        }
    }

    fn single_record_words(seq: u64) -> Vec<u64> {
        let mut arrival = record(seq);
        arrival[1] = u64::from(crate::event_phase(crate::EventKind::RemoteArrival));
        let mut builder = FrameBuilder::new(0, 0, 1, Vec::new());
        builder.push(0, &arrival).unwrap();
        Frame::parse(builder.finish().into_words())
            .unwrap()
            .into_words()
    }

    #[test]
    fn p21_a4_part_channel_frame_rejects_a_timer_phase() {
        let mut words = single_record_words(0);
        words[FRAME_HEADER_WORDS + SEGMENT_HEADER_WORDS + 1] =
            u64::from(crate::event_phase(crate::EventKind::PacingTimer));
        assert!(
            matches!(Frame::parse(words), Err(ExecutionError::InvalidFrame(_))),
            "a channel carries only RemoteArrival events, which have phase zero"
        );
    }

    #[test]
    fn p21_a4_part_channel_frame_rejects_a_nonboolean_tcp_flag() {
        let mut words = single_record_words(2); // TcpData
        *words.last_mut().unwrap() = 2;
        assert!(
            matches!(Frame::parse(words), Err(ExecutionError::InvalidFrame(_))),
            "a corrupt TCP retransmission word must not silently decode as true"
        );
    }
}
