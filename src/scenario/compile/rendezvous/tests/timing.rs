//! Collectives in time: the stages of [`lower`] with fixed or random delays, and the messages of
//! the algorithms as they are lowered today.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use super::super::super::{
    CollectiveKey, CollectiveStagePosition, FlowKey, PredecessorKeys, SeededAllToAll,
    SourceCollective, StageKey, TopologyProfile, recursive, stages, trees, validate_collective,
};
use super::super::{
    Config, Identity, Message, Position, Stage, Task, Wait, completion, delivery, lower,
};

/// How long everything on the network takes. For a chunk: its CTS, its data, and from its delivery
/// to its acknowledgement. For a message inside a server: the message and its acknowledgement.
pub(super) struct Delays<'a> {
    pub(super) chunk: Box<dyn Fn(u32, u32) -> (u64, u64, u64) + 'a>,
    pub(super) message: Box<dyn Fn(u32) -> (u64, u64) + 'a>,
}

/// The instants at which the stages of one chunk start.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Row {
    pub(super) posted: u64,
    pub(super) started: u64,
    pub(super) copy: u64,
}

/// The rows by connection and chunk, and for each message the instants at which it is delivered
/// and acknowledged for the stages that wait for it.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Times {
    pub(super) rows: Vec<((u32, u32), Row)>,
    pub(super) delivered: Vec<u64>,
    pub(super) acked: Vec<u64>,
}

/// The stages that a wait names.
fn named(wait: Wait) -> Vec<(Option<Position>, u32)> {
    match wait {
        Wait::Message(message) => vec![(None, message)],
        Wait::Chunks {
            task,
            connection,
            first,
            end,
        } => (first..end)
            .map(|chunk| {
                let position = Position {
                    task,
                    chunk,
                    connection,
                };
                (Some(position), 0)
            })
            .collect(),
    }
}

fn name(stage: &Stage) -> (Option<Position>, u32) {
    match stage.identity {
        Identity::Message => (None, stage.message),
        Identity::Chunk(position) => (Some(position), 0),
    }
}

/// Starts each stage when all its predecessors are complete, as Days does, and checks what the
/// validator of an image requires of predecessors.
pub(super) fn lists(
    config: &Config,
    messages: &[Message],
    delays: &Delays<'_>,
    enter: impl Fn(u32) -> u64,
) -> Times {
    let (plan, stages) = lower(config, messages, &mut HashMap::new()).unwrap();
    let place = stages
        .iter()
        .enumerate()
        .map(|(index, stage)| (name(stage), index))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(place.len(), stages.len(), "every stage has its own name");
    let find = |waits: &[Wait]| {
        let indices = waits
            .iter()
            .flat_map(|&wait| named(wait))
            .map(|name| place[&name])
            .collect::<Vec<_>>();
        let distinct = indices.iter().collect::<BTreeSet<_>>();
        assert_eq!(distinct.len(), indices.len(), "a predecessor is named once");
        indices
    };
    let waits = stages
        .iter()
        .map(|stage| {
            let (local, inbound) = (find(&stage.local), find(&stage.inbound));
            assert!(local.iter().all(|&p| stages[p].source == stage.source));
            assert!(inbound.iter().all(|&p| stages[p].target == stage.source));
            let bytes = inbound.iter().map(|&p| stages[p].bytes).sum::<u64>();
            assert_eq!(stage.inbound_bytes, bytes);
            (local, inbound)
        })
        .collect::<Vec<_>>();

    // Start, delivery and end of every stage.
    let mut times = vec![None::<(u64, u64, u64)>; stages.len()];
    let mut open = (0..stages.len()).collect::<Vec<_>>();
    while !open.is_empty() {
        let before = open.len();
        open.retain(|&index| {
            let stage = &stages[index];
            let mut start = if stage.entry { enter(stage.source) } else { 0 };
            for (list, end) in [(&waits[index].0, true), (&waits[index].1, false)] {
                for &p in list {
                    let Some((_, delivered, finished)) = times[p] else {
                        return true;
                    };
                    start = start.max(if end { finished } else { delivered });
                }
            }
            let (delivery, end) = match stage.identity {
                Identity::Message => {
                    let (deliver, ack) = (delays.message)(stage.message);
                    (deliver, deliver + ack)
                }
                Identity::Chunk(position) => {
                    let (cts, data, ack) = (delays.chunk)(position.connection, position.chunk);
                    match position.task {
                        Task::Cts => (cts, cts),
                        Task::Data => (data, data + ack),
                        Task::Copy => (config.consume_ns, config.consume_ns),
                    }
                }
            };
            times[index] = Some((start, start + delivery, start + end));
            false
        });
        assert!(open.len() < before, "the stages wait for each other");
    }

    let mut rows = BTreeMap::<(u32, u32), Row>::new();
    for (stage, time) in stages.iter().zip(&times) {
        if let Identity::Chunk(position) = stage.identity {
            let row = rows
                .entry((position.connection, position.chunk))
                .or_default();
            let start = time.unwrap().0;
            match position.task {
                Task::Cts => row.posted = start,
                Task::Data => row.started = start,
                Task::Copy => row.copy = start,
            }
        }
    }
    let latest = |wait: Wait, acked: bool| {
        let ends = find(&[wait]).into_iter().map(|p| {
            let (_, delivered, finished) = times[p].unwrap();
            if acked { finished } else { delivered }
        });
        ends.max().unwrap()
    };
    let all = 0..messages.len() as u32;
    Times {
        rows: rows.into_iter().collect(),
        delivered: all
            .clone()
            .map(|message| latest(delivery(config, &plan, message), false))
            .collect(),
        acked: all
            .map(|message| latest(completion(config, &plan, message), true))
            .collect(),
    }
}

/// Root stages wait for the entry of their rank, which a test takes from `Message::entry`.
struct Roots;

/// The mark of the entry among the predecessors of a stage.
const ENTRY: StageKey = StageKey::Compute {
    compute: u64::MAX,
    rank: 0,
};

impl stages::Entries<()> for Roots {
    fn entry(&self, _: u32) -> Result<stages::Waits, ()> {
        Ok((PredecessorKeys::One(ENTRY), PredecessorKeys::None, 0))
    }

    fn overflow(&self) {}
}

struct NoMatrix;

impl stages::Matrices for NoMatrix {
    fn bytes(&self, _: &SeededAllToAll, _: u64) -> Option<Vec<u64>> {
        None
    }
}

/// The key of a collective among hosts `100, 101, …`, one server each.
fn key(algorithm: &str, ranks: u32, bytes: u64, keys: &str) -> CollectiveKey {
    let hosts = (100..100 + u64::from(ranks)).collect::<Vec<_>>();
    let ring = matches!(algorithm, "RingAllReduce" | "AllGather" | "ReduceScatter");
    let sinks = if ring && !keys.contains("channels") {
        let mut sinks = hosts.clone();
        sinks.rotate_left(1);
        format!("sinks = {sinks:?}")
    } else {
        String::new()
    };
    let text = format!(
        r#"collective_type = "{algorithm}"
flow_type = "TCP"
flow_count = {ranks}
sources = {hosts:?}
{sinks}
{keys}
[traffic]
initial_delay = 0.0
size = {bytes}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 500, high = 500 }}
[traffic.tcp]
cc_algorithm = "TCPReno"
"#
    );
    let source = toml::from_str::<SourceCollective>(&text).unwrap();
    let mut key = validate_collective(source, &text, &mut Vec::new(), false).unwrap();
    if algorithm == "TreeAllReduce" {
        trees::place(&mut key, TopologyProfile::Custom).unwrap();
    }
    if algorithm.starts_with("Recursive") {
        recursive::place(&mut key);
    }
    key
}

/// The messages of a real collective, read from the stages that it is lowered to today, in the
/// order of their flow numbers. `crosses` tells whether a message between two ranks uses the
/// network.
pub(super) fn collective(
    algorithm: &str,
    ranks: u32,
    bytes: u64,
    keys: &str,
    crosses: impl Fn(u32, u32) -> bool,
) -> Vec<Message> {
    placed(algorithm, ranks, bytes, keys, crosses).0
}

/// [`collective`] and the places of its messages today.
pub(super) fn placed(
    algorithm: &str,
    ranks: u32,
    bytes: u64,
    keys: &str,
    crosses: impl Fn(u32, u32) -> bool,
) -> (Vec<Message>, Vec<CollectiveStagePosition>) {
    let key = key(algorithm, ranks, bytes, keys);
    let layout = stages::CollectiveLayout::of(&key, &NoMatrix).unwrap();
    let stamp = stages::Stamp {
        collective: 0,
        duplicate_ordinal: 0,
        collective_id: 0,
        group_size: ranks,
    };
    let mut flows = stages::expand(Vec::new(), (&key, &layout, stamp), &Roots).unwrap();
    // As `canonical_flows` numbers them.
    flows.sort_unstable_by(|left, right| left.key.cmp(&right.key));
    let index = flows
        .iter()
        .enumerate()
        .map(|(index, flow)| (flow.key.clone(), index as u32))
        .collect::<BTreeMap<FlowKey, u32>>();
    let rank_of = |host: u64| (host - 100) as u32;
    let messages = |keys: &PredecessorKeys| {
        let keys = match keys {
            PredecessorKeys::None => &[][..],
            PredecessorKeys::One(key) => std::slice::from_ref(key),
            PredecessorKeys::Many(keys) => keys,
        };
        let entry = keys.contains(&ENTRY);
        let found = keys
            .iter()
            .filter(|&&key| key != ENTRY)
            .map(|key| index[&key.flow_key()])
            .collect::<Vec<_>>();
        (entry, found)
    };
    let positions = flows
        .iter()
        .map(|flow| flow.collective.as_ref().unwrap().position)
        .collect();
    let messages = flows
        .iter()
        .map(|flow| {
            let stage = flow.collective.as_ref().unwrap();
            let (source, target) = (rank_of(flow.source), rank_of(flow.target));
            let (entry, local) = messages(&stage.local);
            let (_, inbound) = messages(&stage.inbound);
            Message {
                channel: stage.position.channel,
                source,
                target,
                bytes: stage.chunk_bytes,
                routed: crosses(source, target),
                entry,
                local,
                inbound,
            }
        })
        .collect();
    (messages, positions)
}
