//! The cases of `proofs/Proof/Rendezvous/Examples.lean`, section by section, then real collectives
//! and random ones. The stages of [`lower`] are compared with NCCL's rule as counters at the two
//! ends of a connection, which `reference` restates from `Spec.lean`.

use std::collections::HashMap;

use super::*;

mod reference;
mod timing;

use reference::{Action, Receiver, ReceiverEvent, Sender, SenderEvent};
use timing::Delays;

/// `Config` of the examples: slots, chunk bytes, CTS bytes, priority and consumption time.
fn config(slots: u32, chunk_bytes: u64, cts_priority: Option<u8>, consume_ns: u64) -> Config {
    Config {
        slots,
        chunk_bytes,
        cts_bytes: 64,
        cts_priority,
        consume_ns,
    }
}

/// Four buffers of 1,000 bytes, emptied at once.
fn four() -> Config {
    config(4, 1000, None, 0)
}

/// Two buffers, emptied at once.
fn two() -> Config {
    config(2, 1000, None, 0)
}

/// Two buffers, each emptied in 50 ns.
fn slow() -> Config {
    config(2, 1000, None, 50)
}

fn default() -> Config {
    settings(None, None, None, None, None).unwrap()
}

/// Messages from rank 0 to rank 1 that wait for nothing.
fn connection(sizes: &[u64]) -> Vec<Message> {
    sizes
        .iter()
        .map(|&bytes| Message {
            channel: 0,
            source: 0,
            target: 1,
            bytes,
            routed: true,
            entry: false,
            local: Vec::new(),
            inbound: Vec::new(),
        })
        .collect()
}

fn lowered(config: &Config, messages: &[Message]) -> (Plan, Vec<Stage>) {
    let (plan, stages) = lower(config, messages, &mut HashMap::new()).unwrap();
    assert_eq!(stage_count(config, messages), Ok(stages.len() as u32));
    (plan, stages)
}

/// The message and the bytes of each chunk of a connection.
fn chunks(config: &Config, sizes: &[u64]) -> Vec<(u32, u64)> {
    let (_, stages) = lowered(config, &connection(sizes));
    stages
        .iter()
        .filter(|stage| is(stage, Task::Data))
        .map(|stage| (stage.message, stage.bytes))
        .collect()
}

fn is(stage: &Stage, task: Task) -> bool {
    matches!(stage.identity, Identity::Chunk(position) if position.task == task)
}

/// The chunks `first..end` of connection 0.
fn run(task: Task, first: u32, end: u32) -> Wait {
    Wait::Chunks {
        task,
        connection: 0,
        first,
        end,
    }
}

/// The entry, the local waits and the inbound waits of one chunk's stage.
fn waits(
    config: &Config,
    messages: &[Message],
    task: Task,
    chunk: u32,
) -> (bool, Vec<Wait>, Vec<Wait>) {
    let position = Position {
        task,
        chunk,
        connection: 0,
    };
    let (_, stages) = lowered(config, messages);
    let stage = stages
        .into_iter()
        .find(|stage| stage.identity == Identity::Chunk(position))
        .unwrap();
    (stage.entry, stage.local, stage.inbound)
}

// 1. Chunks

#[test]
fn chunks_two_full_and_the_rest() {
    let sizes = chunks(&default(), &[2_500_000]);
    assert_eq!(sizes, [(0, 1_048_576), (0, 1_048_576), (0, 402_848)]);
}

#[test]
fn chunks_at_an_exact_multiple() {
    assert_eq!(chunks(&four(), &[3000]), [(0, 1000); 3]);
    assert_eq!(
        chunks(&four(), &[3001]),
        [(0, 1000), (0, 1000), (0, 1000), (0, 1)]
    );
    assert_eq!(chunks(&four(), &[1]), [(0, 1)]);
}

#[test]
fn chunks_of_two_messages_on_one_connection() {
    assert_eq!(
        chunks(&four(), &[2500, 800]),
        [(0, 1000), (0, 1000), (0, 500), (1, 800)]
    );
}

// 2. Receiver

fn receiver(opened: bool, posted: u32, arrived: &[u32], consumed: u32, copying: bool) -> Receiver {
    Receiver {
        opened,
        posted,
        arrived: arrived.to_vec(),
        consumed,
        copying,
    }
}

fn receives(
    config: &Config,
    count: u32,
    before: &Receiver,
    event: ReceiverEvent,
    after: &Receiver,
    actions: &[Action],
) {
    let mut state = before.clone();
    assert_eq!(state.step(config, count, event), actions);
    assert_eq!(state, *after);
}

#[test]
fn receiver_enters_with_six_chunks_and_four_slots() {
    use Action::Cts;
    receives(
        &four(),
        6,
        &Receiver::default(),
        ReceiverEvent::Enter,
        &receiver(true, 4, &[], 0, false),
        &[Cts(0), Cts(1), Cts(2), Cts(3)],
    );
}

#[test]
fn receiver_enters_with_two_chunks() {
    receives(
        &four(),
        2,
        &Receiver::default(),
        ReceiverEvent::Enter,
        &receiver(true, 2, &[], 0, false),
        &[Action::Cts(0), Action::Cts(1)],
    );
}

#[test]
fn receiver_reuses_the_slot_of_chunk_0() {
    receives(
        &four(),
        6,
        &receiver(true, 4, &[], 0, false),
        ReceiverEvent::Delivered(0),
        &receiver(true, 5, &[], 1, false),
        &[Action::Cts(4)],
    );
}

#[test]
fn receiver_reuses_no_slot_before_chunk_0_is_there() {
    receives(
        &four(),
        6,
        &receiver(true, 4, &[], 0, false),
        ReceiverEvent::Delivered(1),
        &receiver(true, 4, &[1], 0, false),
        &[],
    );
    receives(
        &four(),
        6,
        &receiver(true, 4, &[1], 0, false),
        ReceiverEvent::Delivered(0),
        &receiver(true, 6, &[], 2, false),
        &[Action::Cts(4), Action::Cts(5)],
    );
}

#[test]
fn receiver_sends_no_cts_after_the_last_chunk() {
    receives(
        &four(),
        6,
        &receiver(true, 6, &[], 2, false),
        ReceiverEvent::Delivered(2),
        &receiver(true, 6, &[], 3, false),
        &[],
    );
}

#[test]
fn receiver_that_is_slow_empties_one_slot_at_a_time() {
    receives(
        &slow(),
        4,
        &receiver(true, 2, &[], 0, false),
        ReceiverEvent::Delivered(0),
        &receiver(true, 2, &[0], 0, true),
        &[Action::Copy(0, 50)],
    );
    receives(
        &slow(),
        4,
        &receiver(true, 2, &[0], 0, true),
        ReceiverEvent::Delivered(1),
        &receiver(true, 2, &[1, 0], 0, true),
        &[],
    );
    receives(
        &slow(),
        4,
        &receiver(true, 2, &[1, 0], 0, true),
        ReceiverEvent::Copied,
        &receiver(true, 3, &[1], 1, true),
        &[Action::Copy(1, 50), Action::Cts(2)],
    );
}

// 3. Sender

fn sender(ready: u32, granted: &[u32], started: u32, acked: &[u32], done: u32) -> Sender {
    Sender {
        ready,
        granted: granted.to_vec(),
        started,
        acked: acked.to_vec(),
        done,
    }
}

fn sends(
    config: &Config,
    count: u32,
    before: &Sender,
    event: SenderEvent,
    after: &Sender,
    actions: &[Action],
) {
    let mut state = before.clone();
    assert_eq!(state.step(config, count, event), actions);
    assert_eq!(state, *after);
}

#[test]
fn sender_without_a_cts_sends_nothing() {
    sends(
        &four(),
        6,
        &Sender::default(),
        SenderEvent::Data(3),
        &sender(3, &[], 0, &[], 0),
        &[],
    );
}

#[test]
fn sender_starts_only_the_chunk_of_the_cts() {
    sends(
        &four(),
        6,
        &sender(3, &[], 0, &[], 0),
        SenderEvent::Cts(0),
        &sender(3, &[], 1, &[], 0),
        &[Action::Send(0)],
    );
}

#[test]
fn sender_starts_in_order_when_a_cts_was_lost() {
    sends(
        &four(),
        6,
        &sender(3, &[], 0, &[], 0),
        SenderEvent::Cts(1),
        &sender(3, &[1], 0, &[], 0),
        &[],
    );
    sends(
        &four(),
        6,
        &sender(3, &[1], 0, &[], 0),
        SenderEvent::Cts(0),
        &sender(3, &[], 2, &[], 0),
        &[Action::Send(0), Action::Send(1)],
    );
}

#[test]
fn sender_with_every_cts_starts_with_the_data() {
    sends(
        &four(),
        6,
        &sender(0, &[1, 0], 0, &[], 0),
        SenderEvent::Data(3),
        &sender(3, &[], 2, &[], 0),
        &[Action::Send(0), Action::Send(1)],
    );
}

#[test]
fn sender_without_a_slot_waits_for_the_acknowledgement() {
    sends(
        &two(),
        4,
        &sender(4, &[], 2, &[], 0),
        SenderEvent::Cts(2),
        &sender(4, &[2], 2, &[], 0),
        &[],
    );
    sends(
        &two(),
        4,
        &sender(4, &[2], 2, &[], 0),
        SenderEvent::Acked(0),
        &sender(4, &[], 3, &[], 1),
        &[Action::Send(2)],
    );
}

#[test]
fn sender_frees_slots_in_order() {
    sends(
        &two(),
        4,
        &sender(4, &[2], 2, &[], 0),
        SenderEvent::Acked(1),
        &sender(4, &[2], 2, &[1], 0),
        &[],
    );
}

#[test]
fn sender_starts_the_same_chunk_in_either_order_of_a_tie() {
    let (cts, acked) = (SenderEvent::Cts(2), SenderEvent::Acked(0));
    let end = |events: [SenderEvent; 2]| {
        let mut state = sender(4, &[], 2, &[], 0);
        for event in events {
            state.step(&two(), 4, event);
        }
        state
    };
    assert_eq!(end([cts, acked]), end([acked, cts]));
}

// 4. Predecessor lists

/// Two messages of 3,000 bytes: the first waits for the entry, the second for nothing here.
fn pair() -> Vec<Message> {
    let mut messages = connection(&[3000, 3000]);
    messages[0].entry = true;
    messages
}

#[test]
fn needs_with_four_slots() {
    use Task::{Cts, Data};
    let messages = pair();
    assert_eq!(
        waits(&four(), &messages, Data, 5),
        (true, vec![run(Data, 0, 2)], vec![run(Cts, 2, 6)])
    );
    assert_eq!(
        waits(&four(), &messages, Cts, 5),
        (false, vec![], vec![run(Data, 0, 2)])
    );
    assert_eq!(waits(&four(), &messages, Cts, 3), (true, vec![], vec![]));
    assert_eq!(
        waits(&four(), &messages, Data, 0),
        (true, vec![], vec![run(Cts, 0, 1)])
    );
}

#[test]
fn needs_of_a_later_stage() {
    let (plan, _) = lowered(&four(), &pair());
    assert_eq!(delivery(&four(), &plan, 1), run(Task::Data, 2, 6));
    assert_eq!(completion(&four(), &plan, 0), run(Task::Data, 0, 3));
}

#[test]
fn needs_of_a_slow_receiver() {
    use Task::{Copy, Cts, Data};
    let messages = connection(&[4000]);
    assert_eq!(
        waits(&slow(), &messages, Cts, 2),
        (false, vec![run(Copy, 0, 1)], vec![])
    );
    assert_eq!(
        waits(&slow(), &messages, Copy, 1),
        (false, vec![run(Copy, 0, 1)], vec![run(Data, 1, 2)])
    );
    let (plan, _) = lowered(&slow(), &messages);
    assert_eq!(delivery(&slow(), &plan, 0), run(Copy, 3, 4));
}

// 5. Whole connections in time

/// A row of the example: the instants at which the CTS leaves, the chunk starts and the chunk is
/// delivered. Message `m` has its data at `ready(m)`: it waits for a message inside the server that
/// takes this time.
fn timeline(
    config: &Config,
    sizes: &[u64],
    (cts, data, ack): (u64, u64, u64),
    enter: u64,
    ready: impl Fn(u32) -> u64,
) -> Vec<(u64, u64, u64)> {
    let mut messages = connection(sizes);
    for (index, message) in messages.iter_mut().enumerate() {
        message.local.push((sizes.len() + index) as u32);
    }
    messages.extend(sizes.iter().map(|_| Message {
        channel: 0,
        source: 0,
        target: 0,
        bytes: 1,
        routed: false,
        entry: false,
        local: Vec::new(),
        inbound: Vec::new(),
    }));
    let delays = Delays {
        chunk: Box::new(|_, _| (cts, data, ack)),
        message: Box::new(|message| (ready(message - sizes.len() as u32), 0)),
    };
    let enters = |rank| if rank == 1 { enter } else { 0 };
    let times = timing::lists(config, &messages, &delays, enters);
    assert_eq!(
        times,
        reference::counters(config, &messages, &delays, enters)
    );
    let row = |&(_, row): &((u32, u32), timing::Row)| (row.posted, row.started, row.started + data);
    times.rows.iter().map(row).collect()
}

#[test]
fn timeline_of_two_chunks_for_each_round_trip() {
    assert_eq!(
        timeline(&two(), &[4000], (10, 100, 10), 0, |_| 0),
        [(0, 10, 110), (0, 10, 110), (110, 120, 220), (110, 120, 220)]
    );
}

#[test]
fn timeline_of_a_receiver_that_enters_late() {
    assert_eq!(
        timeline(&two(), &[2000], (10, 100, 10), 500, |_| 0),
        [(500, 510, 610), (500, 510, 610)]
    );
}

#[test]
fn timeline_of_late_data() {
    assert_eq!(
        timeline(&two(), &[2000], (10, 100, 10), 0, |_| 300),
        [(0, 300, 400), (0, 300, 400)]
    );
}

#[test]
fn timeline_of_a_slow_receiver() {
    assert_eq!(
        timeline(&slow(), &[4000], (10, 100, 10), 0, |_| 0),
        [(0, 10, 110), (0, 10, 110), (160, 170, 270), (210, 220, 320)]
    );
}

#[test]
fn timeline_of_one_slot_and_a_slow_acknowledgement() {
    assert_eq!(
        timeline(&config(1, 1000, None, 0), &[2000], (10, 100, 60), 0, |_| 0),
        [(0, 10, 110), (110, 170, 270)]
    );
}

#[test]
fn timeline_of_two_messages_on_one_connection() {
    assert_eq!(
        timeline(&two(), &[1000, 1000], (10, 100, 10), 0, |m| 400
            * u64::from(m)),
        [(0, 10, 110), (0, 400, 500)]
    );
}

// 6. A ring all-reduce over the network

#[test]
fn ring_of_three_ranks() {
    let messages = timing::collective("RingAllReduce", 3, 9000, "", |_, _| true);
    let (plan, stages) = lowered(&four(), &messages);
    let ends = |line: &Connection| (line.source, line.target);
    assert_eq!(
        plan.connections.iter().map(ends).collect::<Vec<_>>(),
        [(0, 1), (1, 2), (2, 0)]
    );
    let sizes = messages
        .iter()
        .filter(|message| message.source == 0)
        .map(|message| message.bytes)
        .collect::<Vec<_>>();
    assert_eq!(sizes, [3000; 4]);
    assert_eq!(stages.len(), 72);
}

// 7. Refusals

#[test]
fn refusals() {
    let local = timing::collective("RingAllReduce", 3, 9000, "", |_, _| false);
    let refused = lower(&four(), &local, &mut HashMap::new());
    assert_eq!(refused.unwrap_err(), Refusal::Local);

    let keys =
        |slots, chunk, cts, class| settings(Some(slots), Some(chunk), Some(cts), class, None);
    assert_eq!(keys(0, 1000, 64, None), Err(Refusal::Slots));
    assert_eq!(keys(33, 1000, 64, None), Err(Refusal::Slots));
    assert_eq!(keys(4, 0, 64, None), Err(Refusal::ChunkBytes));
    assert_eq!(keys(4, 1000, 0, None), Err(Refusal::CtsBytes));
    assert_eq!(keys(4, 1000, 64, Some(8)), Err(Refusal::Priority));
    assert_eq!(
        keys(32, 1000, 64, Some(7)),
        Ok(config(32, 1000, Some(7), 0))
    );
}

#[test]
fn a_collective_of_too_many_chunks_is_refused_before_it_is_cut() {
    let refusal = |config: &Config, sizes: &[u64]| {
        lower(config, &connection(sizes), &mut HashMap::new()).unwrap_err()
    };
    let one_byte = config(4, 1, None, 0);
    assert_eq!(refusal(&one_byte, &[u64::MAX]), Refusal::Count);
    assert_eq!(refusal(&one_byte, &[1 << 31]), Refusal::Count);
    assert_eq!(
        stage_count(&one_byte, &connection(&[(1 << 31) - 1])),
        Ok(u32::MAX - 1)
    );
    // A CTS of 2^63 bytes: the second chunk would wait for 2^64 bytes.
    let large = Config {
        cts_bytes: 1 << 63,
        ..four()
    };
    assert_eq!(refusal(&large, &[2000]), Refusal::Bytes);
}

// 8. Priority and ties

#[test]
fn priority_of_the_cts() {
    assert_eq!(cts_priority(&four(), 3), 3);
    assert_eq!(cts_priority(&config(4, 1000, Some(6), 0), 3), 6);
}

/// The flow numbers in a ring of three ranks, of which 0 and 1 share a server: the numbers of the
/// messages inside the server come first and keep their order, then all CTS messages of the
/// collective, its chunks and its delays, each by chunk and then by connection.
#[test]
fn flow_numbers() {
    let crosses = |source: u32, target: u32| source.max(target) == 2;
    let (messages, places) = timing::placed("RingAllReduce", 3, 9000, "", crosses);
    assert!(places.is_sorted());
    let config = config(2, 2000, None, 5);
    let (_, stages) = lowered(&config, &messages);
    let mut numbers = stages
        .iter()
        .map(|stage| {
            let place = match stage.identity {
                Identity::Message => StagePlace::Message(places[stage.message as usize]),
                Identity::Chunk(position) => StagePlace::Chunk(position),
            };
            (place, (stage.source, stage.target))
        })
        .collect::<Vec<_>>();
    numbers.sort_unstable();
    // Two phases of two steps from rank 0 to rank 1, and of 3000 bytes on each of two connections.
    let (inside, chunks) = numbers.split_at(4);
    let local = places
        .iter()
        .zip(&messages)
        .filter(|(_, message)| !message.routed)
        .map(|(&place, _)| (StagePlace::Message(place), (0, 1)))
        .collect::<Vec<_>>();
    assert_eq!(inside, local);
    // The first message of rank 1 comes before that of rank 2.
    let ends = [(1, 2), (2, 0)];
    let mut expected = Vec::new();
    for task in [Task::Cts, Task::Data, Task::Copy] {
        for chunk in 0..8 {
            for connection in 0..2 {
                let (source, target) = ends[connection as usize];
                let position = Position {
                    task,
                    chunk,
                    connection,
                };
                let ends = match task {
                    Task::Cts => (target, source),
                    Task::Data => (source, target),
                    Task::Copy => (target, target),
                };
                expected.push((StagePlace::Chunk(position), ends));
            }
        }
    }
    assert_eq!(chunks, expected);
}

/// The new place is as large as the old one, so the keys of stages keep their size.
#[test]
fn a_place_has_the_size_of_a_position() {
    assert_eq!(
        size_of::<StagePlace>(),
        size_of::<CollectiveStagePosition>()
    );
}

#[test]
fn order_of_simultaneous_stages() {
    let place = |task, chunk, connection| Position {
        task,
        chunk,
        connection,
    };
    let order = [
        place(Task::Cts, 0, 0),
        place(Task::Cts, 0, 1),
        place(Task::Cts, 1, 0),
        place(Task::Cts, 1, 1),
        place(Task::Data, 0, 0),
    ];
    assert!(order.is_sorted_by(|a, b| a < b));
}

// The stages against the counters, for real and for random collectives

/// Numbers that depend on the seed and the arguments alone.
fn draw(seed: u64, words: [u32; 3], below: u64) -> u64 {
    let mut state = seed;
    for word in words {
        state = (state ^ u64::from(word)).wrapping_add(0x9e37_79b9_7f4a_7c15);
        state = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        state = (state ^ (state >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        state ^= state >> 31;
    }
    state % below
}

fn agree(config: &Config, messages: &[Message], seed: u64) {
    let below = [1, 20, 400][(seed % 3) as usize];
    let delays = Delays {
        chunk: Box::new(move |connection, chunk| {
            let of = |kind| draw(seed, [connection, chunk, kind], below);
            (of(0), of(1), of(2))
        }),
        message: Box::new(move |message| {
            let of = |kind| draw(seed, [u32::MAX, message, kind], below);
            (of(0), of(1))
        }),
    };
    let enter = |rank| draw(seed, [u32::MAX, u32::MAX, rank], 2 * below);
    let by_lists = timing::lists(config, messages, &delays, enter);
    let by_counters = reference::counters(config, messages, &delays, enter);
    assert_eq!(
        by_lists, by_counters,
        "seed {seed}, {config:?}, {messages:?}"
    );
}

fn some_config(seed: u64) -> Config {
    let of = |kind, below| draw(seed, [kind, 0, 0], below);
    config(
        1 + of(0, 5) as u32,
        [1000, 700, 256][of(1, 3) as usize],
        None,
        [0, 0, 7, 50][of(2, 4) as usize],
    )
}

#[test]
fn real_collectives_keep_the_times_of_the_counters() {
    let two_channels =
        "chunk = \"UniformFloor\"\nchannels = [[100, 101, 102, 103], [103, 102, 101, 100]]";
    let two_paths = "root_rank = 2\nchannels = [[100, 101, 102, 103], [103, 101, 102, 100]]";
    for (algorithm, ranks, bytes, keys) in [
        ("RingAllReduce", 2, 5001, ""),
        ("RingAllReduce", 4, 9003, ""),
        ("RingAllReduce", 4, 16_000, two_channels),
        ("AllGather", 5, 12_000, ""),
        ("ReduceScatter", 3, 4000, ""),
        ("AllToAll", 4, 9000, ""),
        ("SendRecv", 2, 6500, ""),
        ("Broadcast", 4, 7001, "root_rank = 1"),
        ("Broadcast", 4, 7001, two_paths),
        ("TreeAllReduce", 7, 6001, "tree_channels = 2"),
        ("RecursiveAllReduce", 8, 9000, ""),
        ("HierarchicalAllReduce", 8, 9000, "dimensions = [2, 4]"),
    ] {
        for servers in [1, 2] {
            let crosses = |a: u32, b: u32| a / servers != b / servers;
            let messages = timing::collective(algorithm, ranks, bytes, keys, crosses);
            assert!(!messages.is_empty());
            // A premise of `lower_keeps`: a message waits for the acknowledgement only of earlier
            // messages of its own connection.
            let line = |message: &Message| (message.channel, message.source, message.target);
            for (index, message) in messages.iter().enumerate() {
                assert!(message.local.iter().all(|&other| {
                    line(&messages[other as usize]) != line(message) || (other as usize) < index
                }));
            }
            if messages.iter().all(|message| !message.routed) {
                continue;
            }
            for seed in 0..60 {
                agree(&some_config(seed), &messages, seed);
            }
        }
    }
}

/// Messages between four ranks on two channels. Each waits for some messages before it.
fn some_messages(seed: u64) -> Vec<Message> {
    let count = 2 + draw(seed, [0, 0, 1], 12) as u32;
    let mut messages = Vec::<Message>::new();
    for index in 0..count {
        let of = |kind, below| draw(seed, [index, kind, 2], below);
        let source = of(0, 4) as u32;
        let target = (source + 1 + of(1, 3) as u32) % 4;
        let before = |sends: bool| {
            (0..index)
                .filter(|&m| {
                    let message = &messages[m as usize];
                    let rank = if sends {
                        message.source
                    } else {
                        message.target
                    };
                    rank == source && of(16 + m, 3) == 0
                })
                .collect::<Vec<_>>()
        };
        let (local, inbound) = (before(true), before(false));
        messages.push(Message {
            channel: of(2, 2) as u32,
            source,
            target,
            bytes: 1 + of(3, 5000),
            routed: index == 0 || of(4, 4) != 0,
            entry: of(5, 2) == 0,
            local,
            inbound,
        });
    }
    messages
}

#[test]
fn random_collectives_keep_the_times_of_the_counters() {
    for seed in 0..4000 {
        agree(&some_config(seed), &some_messages(seed), seed);
    }
}

// The table as it is written

#[test]
fn table_with_and_without_keys() {
    let parsed = |text: &str| toml::from_str::<SourceRendezvous>(text).map(|table| table.config());
    let expected = Config {
        slots: 4,
        chunk_bytes: 1_048_576,
        cts_bytes: 64,
        cts_priority: None,
        consume_ns: 0,
    };
    assert_eq!(parsed("").unwrap().unwrap(), expected);
    let all = "slots = 8\nchunk_bytes = 524288\ncts_bytes = 128\ncts_priority = 6\nconsume_ns = 9";
    let expected = Config {
        slots: 8,
        chunk_bytes: 524_288,
        cts_bytes: 128,
        cts_priority: Some(6),
        consume_ns: 9,
    };
    assert_eq!(parsed(all).unwrap().unwrap(), expected);
    let error = CompileError::from(parsed("slots = 33").unwrap().unwrap_err()).to_string();
    assert!(
        error.contains("rendezvous slots must be in 1..=32"),
        "{error}"
    );
    assert!(parsed("slot = 4").is_err());
    assert!(parsed("slots = -1").is_err());
}

/// The collective of `proofs/Proof/Rendezvous/Witness.lean`: ranks 0 and 1 send in turn, and
/// ranks 1 and 2 share a server.
#[test]
#[ignore = "run by proofs/check.sh with the Lean proof package"]
fn witness() {
    let message = |ends: (u32, u32), bytes, local: &[u32], inbound: &[u32]| Message {
        channel: 0,
        source: ends.0,
        target: ends.1,
        bytes,
        routed: ends.0 + ends.1 == 1,
        entry: local.is_empty() && inbound.is_empty(),
        local: local.to_vec(),
        inbound: inbound.to_vec(),
    };
    let messages = [
        message((0, 1), 5, &[], &[]),
        message((1, 0), 3, &[], &[0]),
        message((0, 1), 2, &[0], &[1]),
        message((1, 2), 9, &[], &[0]),
    ];
    let config = config(2, 2, None, 7);
    let (_, stages) = lowered(&config, &messages);
    let chunk = |task, chunk, connection| {
        Identity::Chunk(Position {
            task,
            chunk,
            connection,
        })
    };
    let mut expected = vec![(Identity::Message, 3, 9)];
    for (connection, sizes) in [
        (0, &[(0, 2), (0, 2), (0, 1), (2, 2)][..]),
        (1, &[(1, 2), (1, 1)]),
    ] {
        for task in [Task::Cts, Task::Data, Task::Copy] {
            for (index, &(message, bytes)) in (0..).zip(sizes) {
                let bytes = match task {
                    Task::Cts => 64,
                    Task::Data => bytes,
                    Task::Copy => 0,
                };
                expected.push((chunk(task, index, connection), message, bytes));
            }
        }
    }
    let found = stages
        .iter()
        .map(|stage| (stage.identity, stage.message, stage.bytes))
        .collect::<Vec<_>>();
    assert_eq!(found, expected);
    // The wait for chunks 0 and 1 has gone into the one for chunks 1 and 2.
    let last = &stages[8];
    assert_eq!(last.identity, chunk(Task::Data, 3, 0));
    let of = |task, connection, first, end| Wait::Chunks {
        task,
        connection,
        first,
        end,
    };
    assert_eq!(
        last.local,
        [of(Task::Data, 0, 1, 3), of(Task::Copy, 1, 1, 2)]
    );
    assert_eq!(last.inbound, [of(Task::Cts, 0, 2, 4)]);
    assert!(last.entry);
    println!("PASS {} stages of 4 messages", stages.len());
}
