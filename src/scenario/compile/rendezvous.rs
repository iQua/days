//! The receiver's clear-to-send (CTS) of collective messages, `[collective.rendezvous]`.
//!
//! The messages from one rank to another on one channel are a connection. They are cut into
//! chunks, numbered from 0 over the connection. A chunk leaves only when its CTS, a small message
//! from the receiver, has arrived. Each end has `slots` buffers, so the CTS of chunk `i` waits
//! until chunk `i - slots` is consumed at the receiver, and chunk `i` until chunk `i - slots` is
//! acknowledged at the sender.
//!
//! [`lower`] takes the messages of any algorithm, each with the messages that it waits for, and
//! returns the stages that replace them: a message inside a server stays one stage, and every
//! other message becomes a CTS, a chunk and, if `consume_ns` is not zero, a delay for each of its
//! chunks. The engines need nothing else: every rule is a predecessor of a stage. The rules and
//! their sources are in `proofs/Proof/Rendezvous/Spec.lean`.

use std::collections::HashMap;

use serde::Deserialize;

use super::{CollectiveStagePosition, CompileError};

/// The table as written. Without it a collective has no CTS.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct SourceRendezvous {
    pub slots: Option<u64>,
    pub chunk_bytes: Option<u64>,
    pub cts_bytes: Option<u64>,
    pub cts_priority: Option<u64>,
    pub consume_ns: Option<u64>,
}

/// The table with its defaults, those of NCCL's ring all-reduce.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Config {
    /// Buffers of a connection at each of its two ends.
    pub(super) slots: u32,
    /// Bytes of a buffer, hence of a full chunk.
    pub(super) chunk_bytes: u64,
    /// Bytes of a CTS message.
    pub(super) cts_bytes: u64,
    /// Class of a CTS message; `None` is the class of the data.
    pub(super) cts_priority: Option<u8>,
    /// Time in which the receiver empties one buffer.
    pub(super) consume_ns: u64,
}

/// NCCL has at most this many steps of a connection in flight (`NCCL_NET_MAX_REQUESTS`).
const MAX_SLOTS: u64 = 32;

/// The highest class.
const MAX_PRIORITY: u64 = 7;

/// Why the table or the collective that it belongs to is refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub(super) enum Refusal {
    Slots,
    ChunkBytes,
    CtsBytes,
    Priority,
    Nvls,
    Ranks,
    Join,
    /// No message uses the network, so no message has a CTS.
    Local,
    /// The stages do not fit in 32 bits.
    Count,
    /// The bytes that a stage waits for do not fit in 64 bits.
    Bytes,
}

impl From<Refusal> for CompileError {
    fn from(refusal: Refusal) -> Self {
        Self::Invalid(match refusal {
            Refusal::Slots => format!("rendezvous slots must be in 1..={MAX_SLOTS}"),
            Refusal::ChunkBytes => "rendezvous chunk_bytes must be positive".to_owned(),
            Refusal::CtsBytes => "rendezvous cts_bytes must be positive".to_owned(),
            Refusal::Priority => format!("rendezvous cts_priority must be in 0..={MAX_PRIORITY}"),
            Refusal::Nvls => "NvlsAllReduce cannot use rendezvous".to_owned(),
            Refusal::Ranks => "rendezvous needs at least two ranks".to_owned(),
            Refusal::Join => return super::join_overflow(super::entries::Overflow),
            Refusal::Local => {
                "rendezvous requires a collective with a message over the network".to_owned()
            }
            Refusal::Count => {
                "rendezvous needs more than u32::MAX stages; raise chunk_bytes".to_owned()
            }
            Refusal::Bytes => "the inbound bytes of a rendezvous stage exceed u64".to_owned(),
        })
    }
}

impl SourceRendezvous {
    fn config(&self) -> Result<Config, Refusal> {
        settings(
            self.slots,
            self.chunk_bytes,
            self.cts_bytes,
            self.cts_priority,
            self.consume_ns,
        )
    }
}

/// Check even an empty set before its members are expanded.
pub(super) fn options(
    table: Option<&SourceRendezvous>,
    algorithm: days_executor::CollectiveAlgorithm,
    ranks: u64,
) -> Result<Option<Config>, Refusal> {
    let Some(table) = table else { return Ok(None) };
    let config = table.config()?;
    if matches!(algorithm, days_executor::CollectiveAlgorithm::NvlsAllReduce) {
        return Err(Refusal::Nvls);
    }
    if ranks <= 1 {
        return Err(Refusal::Ranks);
    }
    Ok(Some(config))
}

/// The ranges and the defaults of the keys.
pub(super) fn settings(
    slots: Option<u64>,
    chunk_bytes: Option<u64>,
    cts_bytes: Option<u64>,
    cts_priority: Option<u64>,
    consume_ns: Option<u64>,
) -> Result<Config, Refusal> {
    let slots = slots.unwrap_or(4);
    if slots == 0 || slots > MAX_SLOTS {
        return Err(Refusal::Slots);
    }
    let chunk_bytes = chunk_bytes.unwrap_or(1_048_576);
    if chunk_bytes == 0 {
        return Err(Refusal::ChunkBytes);
    }
    let cts_bytes = cts_bytes.unwrap_or(64);
    if cts_bytes == 0 {
        return Err(Refusal::CtsBytes);
    }
    let cts_priority = match cts_priority {
        None => None,
        Some(class) => {
            if class > MAX_PRIORITY {
                return Err(Refusal::Priority);
            }
            Some(class as u8)
        }
    };
    Ok(Config {
        slots: slots as u32,
        chunk_bytes,
        cts_bytes,
        cts_priority,
        consume_ns: consume_ns.unwrap_or(0),
    })
}

/// The class of a CTS message whose data has the class `data`.
pub(super) fn cts_priority(config: &Config, data: u8) -> u8 {
    config.cts_priority.unwrap_or(data)
}

/// One message of a collective, as its algorithm sends it. Ranks and messages are positions in the
/// collective, and the messages of one connection come in the order in which their sender sends
/// them.
#[derive(Clone, Debug)]
pub(super) struct Message {
    pub(super) channel: u32,
    pub(super) source: u32,
    pub(super) target: u32,
    pub(super) bytes: u64,
    /// Whether it uses the network. A message inside a server has no CTS.
    pub(super) routed: bool,
    /// Whether it waits for the groups that the collective follows, at the host of `source`.
    pub(super) entry: bool,
    /// The messages that `source` sent and that must be acknowledged.
    pub(super) local: Vec<u32>,
    /// The messages to `source` that must be delivered.
    pub(super) inbound: Vec<u32>,
}

/// What a stage does for a chunk, in the order in which stages start that are ready at one host at
/// one instant: the CTS messages first, then data. Within a task the chunk number decides, then
/// the connection.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Task {
    /// The CTS, from the receiver to the sender.
    Cts,
    /// The chunk, from the sender to the receiver.
    Data,
    /// A delay at the receiver, which empties the buffer.
    Copy,
}

/// The stage of one chunk. The derived order is that of simultaneous stages.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Position {
    pub(super) task: Task,
    pub(super) chunk: u32,
    pub(super) connection: u32,
}

/// Which stage it is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Identity {
    /// The message itself, inside a server.
    Message,
    Chunk(Position),
}

/// The place of a stage in the keys of its collective, which decide the flow numbers: first the
/// messages inside a server, in the order that they have without the table, then the CTS messages,
/// the chunks and the delays. Stages that become ready together start in the order of their
/// numbers, so this is also the order of [`Position`].
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum StagePlace {
    Message(CollectiveStagePosition),
    Chunk(Position),
}

impl StagePlace {
    /// The ECMP manifest and the generator seed use the same four words.
    pub(super) fn seed_fields(self) -> (u8, u32, u32, u32) {
        match self {
            Self::Message(p) => p.seed_fields(),
            Self::Chunk(p) => p.seed_fields(),
        }
    }
}

impl CollectiveStagePosition {
    fn seed_fields(self) -> (u8, u32, u32, u32) {
        (self.phase as u8, self.channel, self.rank, self.step)
    }
}

impl Position {
    fn seed_fields(self) -> (u8, u32, u32, u32) {
        (6 + self.task as u8, 0, self.connection, self.chunk)
    }
}

/// Stages that must be complete.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Wait {
    /// A message inside a server.
    Message(u32),
    /// The task of the chunks `first..end` of a connection.
    Chunks {
        task: Task,
        connection: u32,
        first: u32,
        end: u32,
    },
}

/// One stage that takes the place of a message or of a part of it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Stage {
    pub(super) identity: Identity,
    /// The message that it belongs to.
    pub(super) message: u32,
    /// The rank at whose host it starts.
    pub(super) source: u32,
    /// The rank that receives its bytes; `source` for a delay.
    pub(super) target: u32,
    /// Its bytes on the network, 0 for a delay.
    pub(super) bytes: u64,
    /// Whether it waits for the groups that the collective follows, at the host of `source`.
    pub(super) entry: bool,
    /// Stages of the host of `source`, to be finished: chunks and messages are finished when they
    /// are acknowledged, delays when they are over.
    pub(super) local: Vec<Wait>,
    /// Stages that send to the host of `source`, to be delivered.
    pub(super) inbound: Vec<Wait>,
    /// The bytes of `inbound`.
    pub(super) inbound_bytes: u64,
}

/// A chunk of a connection.
#[derive(Clone, Copy, Debug)]
pub(super) struct Chunk {
    message: u32,
    bytes: u64,
}

/// One channel from one rank to another.
#[derive(Clone, Debug)]
pub(super) struct Connection {
    source: u32,
    target: u32,
    chunks: Vec<Chunk>,
}

/// The chunks of a message are those of `connection` before `end` that no message before it has.
#[derive(Clone, Copy, Debug)]
pub(super) struct Place {
    connection: u32,
    end: u32,
}

/// The connections of a collective, in the order of their first messages, and the place of each
/// message in them. A message inside a server has none.
#[derive(Clone, Debug)]
pub(super) struct Plan {
    connections: Vec<Connection>,
    places: Vec<Option<Place>>,
}

/// The connections found so far: channel, source and target to the number of the connection.
pub(super) trait Numbers {
    fn get(&self, key: (u32, u32, u32)) -> Option<u32>;
    fn put(&mut self, key: (u32, u32, u32), connection: u32);
}

impl Numbers for HashMap<(u32, u32, u32), u32> {
    fn get(&self, key: (u32, u32, u32)) -> Option<u32> {
        HashMap::get(self, &key).copied()
    }

    fn put(&mut self, key: (u32, u32, u32), connection: u32) {
        self.insert(key, connection);
    }
}

/// `bytes / chunk_bytes`, rounded up. The extraction models `%`, not `is_multiple_of`.
#[allow(clippy::manual_is_multiple_of)]
fn chunk_count(chunk_bytes: u64, bytes: u64) -> u64 {
    let full = bytes / chunk_bytes;
    if bytes % chunk_bytes == 0 {
        full
    } else {
        full + 1
    }
}

/// The number of stages that take the place of `messages`.
pub(super) fn stage_count(config: &Config, messages: &[Message]) -> Result<u32, Refusal> {
    let tasks = if config.consume_ns == 0 { 2 } else { 3 };
    let mut total = 0_u64;
    let mut routed = false;
    let mut index = 0;
    while index < messages.len() {
        let message = &messages[index];
        if message.routed {
            routed = true;
            let chunks = chunk_count(config.chunk_bytes, message.bytes);
            if chunks > u32::MAX as u64 {
                return Err(Refusal::Count);
            }
            total += tasks * chunks;
        } else {
            total += 1;
        }
        if total > u32::MAX as u64 {
            return Err(Refusal::Count);
        }
        index += 1;
    }
    if !routed {
        return Err(Refusal::Local);
    }
    Ok(total as u32)
}

/// Appends the chunks of message `message`. All but the last are full.
fn cut(chunks: &mut Vec<Chunk>, chunk_bytes: u64, message: u32, bytes: u64) {
    let mut rest = bytes;
    while rest > chunk_bytes {
        chunks.push(Chunk {
            message,
            bytes: chunk_bytes,
        });
        rest -= chunk_bytes;
    }
    if rest > 0 {
        chunks.push(Chunk {
            message,
            bytes: rest,
        });
    }
}

/// The number of the connection of `message`, which is new if no message before it has it.
fn connect(
    connections: &mut Vec<Connection>,
    numbers: &mut impl Numbers,
    message: &Message,
) -> u32 {
    let key = (message.channel, message.source, message.target);
    match numbers.get(key) {
        Some(connection) => connection,
        None => {
            let connection = connections.len() as u32;
            numbers.put(key, connection);
            connections.push(Connection {
                source: message.source,
                target: message.target,
                chunks: Vec::new(),
            });
            connection
        }
    }
}

/// Cuts `messages` into the chunks of their connections. `numbers` is empty.
fn plan(config: &Config, messages: &[Message], numbers: &mut impl Numbers) -> Plan {
    let mut connections = Vec::new();
    let mut places = Vec::with_capacity(messages.len());
    let mut index = 0;
    while index < messages.len() {
        let message = &messages[index];
        if message.routed {
            let connection = connect(&mut connections, numbers, message);
            let chunks = &mut connections[connection as usize].chunks;
            cut(chunks, config.chunk_bytes, index as u32, message.bytes);
            let end = chunks.len() as u32;
            places.push(Some(Place { connection, end }));
        } else {
            places.push(None);
        }
        index += 1;
    }
    Plan {
        connections,
        places,
    }
}

/// The last `slots` chunks before `end`. They stand for all chunks before `end`, because no task of
/// a chunk is complete before that of the chunk `slots` before it.
fn through(task: Task, connection: u32, slots: u32, end: u32) -> Wait {
    Wait::Chunks {
        task,
        connection,
        first: end.saturating_sub(slots),
        end,
    }
}

/// The chunks before `end` have left their buffers at the receiver.
fn consumed(config: &Config, connection: u32, end: u32) -> Wait {
    if config.consume_ns == 0 {
        through(Task::Data, connection, config.slots, end)
    } else {
        through(Task::Copy, connection, 1, end)
    }
}

/// What a stage waits for instead of the delivery of message `message` to its host. The delay of
/// [`Task::Copy`] is a stage of that host, every other wait is for a stage that sends to it.
pub(super) fn delivery(config: &Config, plan: &Plan, message: u32) -> Wait {
    match plan.places[message as usize] {
        None => Wait::Message(message),
        Some(place) => consumed(config, place.connection, place.end),
    }
}

/// What a stage waits for instead of the acknowledgement of message `message` to its host.
pub(super) fn completion(config: &Config, plan: &Plan, message: u32) -> Wait {
    match plan.places[message as usize] {
        None => Wait::Message(message),
        Some(place) => through(Task::Data, place.connection, config.slots, place.end),
    }
}

/// Whether two waits are for the same message, or for the same task of one connection.
fn same(a: Wait, b: Wait) -> bool {
    match (a, b) {
        (Wait::Message(a), Wait::Message(b)) => a == b,
        (
            Wait::Chunks {
                task, connection, ..
            },
            Wait::Chunks {
                task: other,
                connection: other_connection,
                ..
            },
        ) => task as u8 == other as u8 && connection == other_connection,
        _ => false,
    }
}

/// The end of the chunks of a wait.
fn end(wait: Wait) -> u32 {
    match wait {
        Wait::Message(_) => 0,
        Wait::Chunks { end, .. } => end,
    }
}

/// Whether a wait is for no chunk at all.
fn empty(wait: Wait) -> bool {
    match wait {
        Wait::Message(_) => false,
        Wait::Chunks { end, .. } => end == 0,
    }
}

/// Adds `wait` to `waits`, which holds at most one wait for each message and for each task of a
/// connection: of two, the one with the later end stands for both.
pub(super) fn add(waits: &mut Vec<Wait>, wait: Wait) {
    if empty(wait) {
        return;
    }
    let mut index = 0;
    while index < waits.len() {
        if same(waits[index], wait) {
            if end(waits[index]) < end(wait) {
                waits[index] = wait;
            }
            return;
        }
        index += 1;
    }
    waits.push(wait);
}

/// The waits of one stage: the collective's entry, and local and inbound stages.
struct Waits {
    entry: bool,
    local: Vec<Wait>,
    inbound: Vec<Wait>,
}

impl Waits {
    const fn none() -> Self {
        Self {
            entry: false,
            local: Vec::new(),
            inbound: Vec::new(),
        }
    }
}

/// Adds the wait for a delivery to the list to which it belongs.
fn deliver(waits: &mut Waits, wait: Wait) {
    if let Wait::Chunks {
        task: Task::Copy, ..
    } = wait
    {
        add(&mut waits.local, wait);
    } else {
        add(&mut waits.inbound, wait);
    }
}

/// Adds what `message` waits for by the rules of its algorithm.
fn gate(config: &Config, plan: &Plan, message: &Message, waits: &mut Waits) {
    if message.entry {
        waits.entry = true;
    }
    let mut index = 0;
    while index < message.local.len() {
        let wait = completion(config, plan, message.local[index]);
        add(&mut waits.local, wait);
        index += 1;
    }
    let mut index = 0;
    while index < message.inbound.len() {
        deliver(waits, delivery(config, plan, message.inbound[index]));
        index += 1;
    }
}

/// The number of chunks that must have left their buffers before chunk `chunk` can take one.
fn freed(config: &Config, chunk: u32) -> u32 {
    if chunk < config.slots {
        0
    } else {
        chunk - config.slots + 1
    }
}

/// The CTS of chunk `chunk` waits until the receiver has entered the collective and has a free
/// buffer.
fn cts_waits(config: &Config, connection: u32, chunk: u32) -> Waits {
    let mut waits = Waits::none();
    waits.entry = chunk < config.slots;
    deliver(
        &mut waits,
        consumed(config, connection, freed(config, chunk)),
    );
    waits
}

/// Adds what the messages of the chunks `first..=last` wait for.
fn gates(
    config: &Config,
    plan: &Plan,
    messages: &[Message],
    chunks: &[Chunk],
    (first, last): (u32, u32),
    waits: &mut Waits,
) {
    let mut index = first;
    while index <= last {
        let message = chunks[index as usize].message;
        if index == first || message != chunks[(index - 1) as usize].message {
            gate(config, plan, &messages[message as usize], waits);
        }
        index += 1;
    }
}

/// Chunk `chunk` waits for its CTS, for a buffer of the sender, for its data and for the start of
/// the chunks before it. The last `slots` chunks stand for all of these, so it waits for their CTS
/// messages and for what their messages wait for.
fn data_waits(
    config: &Config,
    plan: &Plan,
    messages: &[Message],
    connection: u32,
    chunk: u32,
) -> Waits {
    let mut waits = Waits::none();
    let first = freed(config, chunk);
    let acked = through(Task::Data, connection, config.slots, first);
    add(&mut waits.local, acked);
    let granted = through(Task::Cts, connection, config.slots, chunk + 1);
    add(&mut waits.inbound, granted);
    let chunks = &plan.connections[connection as usize].chunks;
    gates(config, plan, messages, chunks, (first, chunk), &mut waits);
    waits
}

/// The buffer of chunk `chunk` is emptied when the chunk is there and the one before it is empty.
fn copy_waits(connection: u32, chunk: u32) -> Waits {
    let mut waits = Waits::none();
    add(&mut waits.local, through(Task::Copy, connection, 1, chunk));
    add(
        &mut waits.inbound,
        through(Task::Data, connection, 1, chunk + 1),
    );
    waits
}

/// `total` and the bytes of the chunks `first..end`.
fn chunk_bytes(chunks: &[Chunk], first: u32, end: u32, total: u64) -> Result<u64, Refusal> {
    let mut total = total;
    let mut index = first;
    while index < end {
        total = match total.checked_add(chunks[index as usize].bytes) {
            Some(total) => total,
            None => return Err(Refusal::Bytes),
        };
        index += 1;
    }
    Ok(total)
}

/// `total` and the bytes that `wait` delivers.
fn wait_bytes(
    config: &Config,
    plan: &Plan,
    messages: &[Message],
    wait: Wait,
    total: u64,
) -> Result<u64, Refusal> {
    let more = match wait {
        Wait::Message(message) => Some(messages[message as usize].bytes),
        Wait::Chunks {
            task,
            connection,
            first,
            end,
        } => match task {
            Task::Cts => config.cts_bytes.checked_mul((end - first) as u64),
            Task::Data => {
                let chunks = &plan.connections[connection as usize].chunks;
                return chunk_bytes(chunks, first, end, total);
            }
            Task::Copy => Some(0),
        },
    };
    match more {
        None => Err(Refusal::Bytes),
        Some(more) => match total.checked_add(more) {
            Some(total) => Ok(total),
            None => Err(Refusal::Bytes),
        },
    }
}

/// The bytes that `waits` deliver.
pub(super) fn inbound_bytes(
    config: &Config,
    plan: &Plan,
    messages: &[Message],
    waits: &[Wait],
) -> Result<u64, Refusal> {
    let mut total = 0;
    let mut index = 0;
    while index < waits.len() {
        total = wait_bytes(config, plan, messages, waits[index], total)?;
        index += 1;
    }
    Ok(total)
}

/// The collective as [`lower`] and its helpers read it.
#[derive(Clone, Copy)]
struct Lowering<'a> {
    config: &'a Config,
    messages: &'a [Message],
    plan: &'a Plan,
}

/// Appends the stage of `identity` with its waits.
fn push(
    stages: &mut Vec<Stage>,
    lowering: Lowering<'_>,
    (identity, message): (Identity, u32),
    (source, target, bytes): (u32, u32, u64),
    waits: Waits,
) -> Result<(), Refusal> {
    let Waits {
        entry,
        local,
        inbound,
    } = waits;
    let inbound_bytes = inbound_bytes(lowering.config, lowering.plan, lowering.messages, &inbound)?;
    stages.push(Stage {
        identity,
        message,
        source,
        target,
        bytes,
        entry,
        local,
        inbound,
        inbound_bytes,
    });
    Ok(())
}

/// Appends the messages inside a server.
fn inside(stages: &mut Vec<Stage>, lowering: Lowering<'_>) -> Result<(), Refusal> {
    let mut index = 0;
    while index < lowering.messages.len() {
        let message = &lowering.messages[index];
        if !message.routed {
            let mut waits = Waits::none();
            gate(lowering.config, lowering.plan, message, &mut waits);
            push(
                stages,
                lowering,
                (Identity::Message, index as u32),
                (message.source, message.target, message.bytes),
                waits,
            )?;
        }
        index += 1;
    }
    Ok(())
}

/// What the stage of `task` for chunk `chunk` of `connection` waits for.
fn chunk_waits(lowering: Lowering<'_>, task: Task, connection: u32, chunk: u32) -> Waits {
    let Lowering {
        config,
        messages,
        plan,
    } = lowering;
    match task {
        Task::Cts => cts_waits(config, connection, chunk),
        Task::Data => data_waits(config, plan, messages, connection, chunk),
        Task::Copy => copy_waits(connection, chunk),
    }
}

/// The source, the target and the bytes of the stage of `task` for a chunk of `bytes`.
fn chunk_ends(config: &Config, line: &Connection, task: Task, bytes: u64) -> (u32, u32, u64) {
    match task {
        Task::Cts => (line.target, line.source, config.cts_bytes),
        Task::Data => (line.source, line.target, bytes),
        Task::Copy => (line.target, line.target, 0),
    }
}

/// Appends the stage of `task` for chunk `chunk` of `connection`.
fn chunk_stage(
    stages: &mut Vec<Stage>,
    lowering: Lowering<'_>,
    task: Task,
    connection: u32,
    chunk: u32,
) -> Result<(), Refusal> {
    let line = &lowering.plan.connections[connection as usize];
    let Chunk { message, bytes } = line.chunks[chunk as usize];
    let ends = chunk_ends(lowering.config, line, task, bytes);
    let waits = chunk_waits(lowering, task, connection, chunk);
    let identity = Identity::Chunk(Position {
        task,
        chunk,
        connection,
    });
    push(stages, lowering, (identity, message), ends, waits)
}

/// Appends the stage of `task` for every chunk of `connection`.
fn task_stages(
    stages: &mut Vec<Stage>,
    lowering: Lowering<'_>,
    task: Task,
    connection: u32,
) -> Result<(), Refusal> {
    let count = lowering.plan.connections[connection as usize].chunks.len() as u32;
    let mut chunk = 0;
    while chunk < count {
        chunk_stage(stages, lowering, task, connection, chunk)?;
        chunk += 1;
    }
    Ok(())
}

/// Appends the stages of every connection.
fn routed(stages: &mut Vec<Stage>, lowering: Lowering<'_>) -> Result<(), Refusal> {
    let mut connection = 0;
    while (connection as usize) < lowering.plan.connections.len() {
        connection_stages(stages, lowering, connection)?;
        connection += 1;
    }
    Ok(())
}

/// Appends the stages of `connection`: its CTS messages, its chunks and, with a consumption time,
/// its delays.
fn connection_stages(
    stages: &mut Vec<Stage>,
    lowering: Lowering<'_>,
    connection: u32,
) -> Result<(), Refusal> {
    task_stages(stages, lowering, Task::Cts, connection)?;
    task_stages(stages, lowering, Task::Data, connection)?;
    if lowering.config.consume_ns != 0 {
        task_stages(stages, lowering, Task::Copy, connection)?;
    }
    Ok(())
}

/// The stages that take the place of the `messages` of one collective, and the plan by which a
/// later stage names what it waits for ([`delivery`], [`completion`]). `numbers` is empty.
///
/// The messages come in the order of their flow numbers without the table, which numbers the
/// connections. The result has the messages inside a server first, then the connections;
/// [`StagePlace`] is the order of the new flow numbers.
pub(super) fn lower(
    config: &Config,
    messages: &[Message],
    numbers: &mut impl Numbers,
) -> Result<(Plan, Vec<Stage>), Refusal> {
    let count = stage_count(config, messages)?;
    let plan = plan(config, messages, numbers);
    let lowering = Lowering {
        config,
        messages,
        plan: &plan,
    };
    let mut stages = Vec::with_capacity(count as usize);
    inside(&mut stages, lowering)?;
    routed(&mut stages, lowering)?;
    Ok((plan, stages))
}

#[cfg(test)]
mod tests;
