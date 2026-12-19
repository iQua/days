//! NVLink lowering of collective messages between two GPUs of one server.
//!
//! On the rail fabric such a message is a delay ([`ServerLocality::nvlink_message_delay_ns`]),
//! not a routed flow. An all-to-all rank releases its same-server sends together, so they share
//! its NVLink port: under the port model each is charged the count of them, and under the load
//! model the busier of its sender's outgoing and its receiver's incoming same-server bytes in that
//! exchange. A ring hop and a send/recv run alone on the port. Each ordered host pair gets one
//! lane whose latency is the smallest delay of its messages minus 1 ns; the sender's timer runs
//! the rest of each delay (its lead) before the notify takes the lane. A ring whose ranks all
//! share one server folds into one delay per rank instead.

use crate::topos::build::TopologyProfile;
use crate::topos::rail::{NvlinkDelayModel, ServerLocality};

/// One collective message, as NVLink lowering reads it.
#[derive(Clone, Copy, Debug)]
pub(super) struct Message {
    pub(super) source: u64,
    pub(super) target: u64,
    /// Whether the message belongs to an all-to-all.
    pub(super) all_to_all: bool,
    pub(super) collective: u64,
    /// The sending rank's position in its collective.
    pub(super) rank: u32,
    pub(super) bytes: u64,
    /// The MTU of the collective's traffic.
    pub(super) mtu: u64,
}

/// The canonical flows, as NVLink lowering reads and marks them.
pub(super) trait Messages {
    fn count(&self) -> usize;
    /// The collective message of flow `index`, or `None` for any other flow.
    fn message(&self, index: usize) -> Option<Message>;
    /// Lowers flow `index` to a stage notify of `delay_ns`.
    fn notify(&mut self, index: usize, delay_ns: u64);
}

/// Values by key; an absent key reads `None`.
pub(super) trait Table<K, V> {
    fn get(&self, key: K) -> Option<V>;
    fn put(&mut self, key: K, value: V);
}

/// Each host's outgoing and incoming same-server bytes per all-to-all, by (collective, host).
pub(super) struct Loads<L> {
    pub(super) outgoing: L,
    pub(super) incoming: L,
}

/// Why lowering refuses the same-server messages of a workload, with the flow's index.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Refusal {
    /// The sender's outgoing load sum leaves `u128`.
    Outgoing(usize),
    /// The receiver's incoming load sum leaves `u128`.
    Incoming(usize),
    /// The message has no NVLink delay.
    Delay(usize),
}

/// Gives every same-server collective message its NVLink delay ([`Messages::notify`]) and sets
/// each ordered host pair's lane in `lanes`. `peers` counts each all-to-all rank's same-server
/// sends (port model); `loads` sums each host's outgoing and incoming same-server all-to-all
/// bytes (load model). All start empty. Off the rail fabric it touches nothing.
pub(super) fn plan<F, P, L, N>(
    profile: TopologyProfile,
    flows: &mut F,
    peers: &mut P,
    loads: &mut Loads<L>,
    lanes: &mut N,
) -> Result<(), Refusal>
where
    F: Messages + ?Sized,
    P: Table<(u64, u32), u64>,
    L: Table<(u64, u64), u128>,
    N: Table<(u64, u64), u64>,
{
    let TopologyProfile::Rail(rail) = profile else {
        return Ok(());
    };
    let locality = ServerLocality::new(rail);
    let load = matches!(rail.nvlink_delay_model, NvlinkDelayModel::Load);
    aggregate(&locality, load, flows, peers, loads)?;
    lower(&locality, load, flows, peers, loads, lanes)
}

/// Counts each all-to-all rank's same-server sends (port model) or sums each host's outgoing and
/// incoming same-server all-to-all bytes (load model), in flow order.
fn aggregate<F, P, L>(
    locality: &ServerLocality,
    load: bool,
    flows: &F,
    peers: &mut P,
    loads: &mut Loads<L>,
) -> Result<(), Refusal>
where
    F: Messages + ?Sized,
    P: Table<(u64, u32), u64>,
    L: Table<(u64, u64), u128>,
{
    let count = flows.count();
    let mut index = 0;
    while index < count {
        if let Some(message) = flows.message(index) {
            if message.all_to_all && locality.same_server(message.source, message.target) {
                if load {
                    add_load(loads, index, message)?;
                } else {
                    let key = (message.collective, message.rank);
                    let sends = peers.get(key).unwrap_or(0);
                    peers.put(key, sends + 1);
                }
            }
        }
        index += 1;
    }
    Ok(())
}

/// Gives each same-server message its delay, in flow order, and lowers its pair's lane to the
/// delay minus 1 ns.
fn lower<F, P, L, N>(
    locality: &ServerLocality,
    load: bool,
    flows: &mut F,
    peers: &P,
    loads: &Loads<L>,
    lanes: &mut N,
) -> Result<(), Refusal>
where
    F: Messages + ?Sized,
    P: Table<(u64, u32), u64>,
    L: Table<(u64, u64), u128>,
    N: Table<(u64, u64), u64>,
{
    let count = flows.count();
    let mut index = 0;
    while index < count {
        if let Some(message) = flows.message(index) {
            if locality.same_server(message.source, message.target) {
                let Some(delay) = delay_of(locality, load, peers, loads, message) else {
                    return Err(Refusal::Delay(index));
                };
                flows.notify(index, delay);
                let pair = (message.source, message.target);
                let lane = match lanes.get(pair) {
                    Some(lane) => lane.min(delay - 1),
                    None => delay - 1,
                };
                lanes.put(pair, lane);
            }
        }
        index += 1;
    }
    Ok(())
}

/// Adds an all-to-all message's bytes to its sender's outgoing and its receiver's incoming sum.
fn add_load<L: Table<(u64, u64), u128>>(
    loads: &mut Loads<L>,
    index: usize,
    message: Message,
) -> Result<(), Refusal> {
    let bytes = u128::from(message.bytes);
    let source = (message.collective, message.source);
    let Some(outgoing) = loads.outgoing.get(source).unwrap_or(0).checked_add(bytes) else {
        return Err(Refusal::Outgoing(index));
    };
    loads.outgoing.put(source, outgoing);
    let target = (message.collective, message.target);
    let Some(incoming) = loads.incoming.get(target).unwrap_or(0).checked_add(bytes) else {
        return Err(Refusal::Incoming(index));
    };
    loads.incoming.put(target, incoming);
    Ok(())
}

/// The NVLink delay of same-server `message`.
fn delay_of<P, L>(
    locality: &ServerLocality,
    load: bool,
    peers: &P,
    loads: &Loads<L>,
    message: Message,
) -> Option<u64>
where
    P: Table<(u64, u32), u64>,
    L: Table<(u64, u64), u128>,
{
    if !message.all_to_all {
        return locality.nvlink_message_delay_ns(message.bytes, 1, message.mtu);
    }
    if load {
        let outgoing = loads
            .outgoing
            .get((message.collective, message.source))
            .unwrap_or(0);
        let incoming = loads
            .incoming
            .get((message.collective, message.target))
            .unwrap_or(0);
        locality.nvlink_load_message_delay_ns(message.bytes, outgoing, incoming, message.mtu)
    } else {
        let sends = peers.get((message.collective, message.rank)).unwrap_or(1);
        locality.nvlink_message_delay_ns(message.bytes, sends, message.mtu)
    }
}

/// When a stage notify's sender timer starts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Start {
    /// Waiting for its predecessors.
    Blocked,
    /// A root timer due after the stop time.
    Stopped(u64),
    /// A root timer due at this time.
    Scheduled(u64),
}

/// The lead and timer start of a notify of `delay_ns` on a lane of `lane_ns`, whose collective
/// starts at `offset_ns`; only a `root` (no predecessors) starts at once. `None` when the timer
/// would leave `u64`.
pub(super) fn timer(
    delay_ns: u64,
    lane_ns: u64,
    offset_ns: u64,
    root: bool,
    stop_ns: u64,
) -> Option<(u64, Start)> {
    let lead = delay_ns - lane_ns;
    match offset_ns.checked_add(lead) {
        Some(_) if !root => Some((lead, Start::Blocked)),
        Some(due) if due > stop_ns => Some((lead, Start::Stopped(due))),
        Some(due) => Some((lead, Start::Scheduled(due))),
        None => None,
    }
}

/// A collective, as the single-server fold reads it.
pub(super) struct Ring<'a> {
    /// AllGather, ReduceScatter or RingAllReduce.
    pub(super) ring: bool,
    pub(super) all_reduce: bool,
    /// The ranks' hosts, in rank order.
    pub(super) hosts: &'a [u64],
    /// The declared channel count, 0 when none is declared.
    pub(super) channels: usize,
    pub(super) bytes: u64,
    pub(super) mtu: u64,
    /// The collective's initial delay.
    pub(super) offset: u64,
    /// Whether it waits for other groups.
    pub(super) gated: bool,
}

/// The collectives, in canonical order.
pub(super) trait Rings {
    fn count(&self) -> usize;
    fn ring(&self, index: usize) -> Ring<'_>;
}

/// Why a single-server ring has no delay, with its index.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum FoldRefusal {
    /// No message delay: an empty message, or a delay beyond `u64`.
    Delay {
        index: usize,
        channels: u64,
        message: u64,
    },
    /// The initial delay plus the ring's delay leaves `u64`.
    Completion(usize),
}

/// Whether `ring` is a ring collective of at least two ranks, all on the first rank's server.
pub(super) fn single_server(locality: &ServerLocality, ring: &Ring<'_>) -> bool {
    ring.ring && ring.hosts.len() > 1 && together(locality, ring.hosts)
}

/// Whether every host after the first shares the first's server.
fn together(locality: &ServerLocality, hosts: &[u64]) -> bool {
    let first = hosts[0];
    let mut rank = 1;
    while rank < hosts.len() {
        if !locality.same_server(first, hosts[rank]) {
            return false;
        }
        rank += 1;
    }
    true
}

/// Each collective's delay if it is a single-server ring, which folds into one delay per rank,
/// or `None` if it stays a collective.
pub(super) fn fold<R: Rings + ?Sized>(
    locality: &ServerLocality,
    rings: &R,
) -> Result<Vec<Option<u64>>, FoldRefusal> {
    let count = rings.count();
    let mut delays = Vec::with_capacity(count);
    let mut index = 0;
    while index < count {
        let ring = rings.ring(index);
        delays.push(fold_one(locality, index, &ring)?);
        index += 1;
    }
    Ok(delays)
}

/// The declared channel count, or one channel per rank.
const fn ring_channels(declared: usize, ranks: u64) -> u64 {
    if declared == 0 {
        ranks
    } else {
        declared as u64
    }
}

/// AllGather and ReduceScatter take `n - 1` steps; AllReduce takes twice as many.
const fn ring_steps(all_reduce: bool, ranks: u64) -> u64 {
    if all_reduce {
        2 * (ranks - 1)
    } else {
        ranks - 1
    }
}

/// All `c` channels share the rank's NVLink port at each step, and each channel sends
/// `floor(floor(S / n) / c)` bytes per step. A root ring counts from its initial delay, a gated
/// one from its release.
fn fold_one(
    locality: &ServerLocality,
    index: usize,
    ring: &Ring<'_>,
) -> Result<Option<u64>, FoldRefusal> {
    if !single_server(locality, ring) {
        return Ok(None);
    }
    let n = ring.hosts.len() as u64;
    let channels = ring_channels(ring.channels, n);
    let steps = ring_steps(ring.all_reduce, n);
    let message = ring.bytes / n / channels;
    let Some(delay) =
        locality.single_server_collective_delay_ns(steps, message, channels, ring.mtu)
    else {
        return Err(FoldRefusal::Delay {
            index,
            channels,
            message,
        });
    };
    if ring.gated {
        return Ok(Some(delay));
    }
    match ring.offset.checked_add(delay) {
        Some(delay) => Ok(Some(delay)),
        None => Err(FoldRefusal::Completion(index)),
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::topos::rail::RailProfile;

    struct Flows {
        messages: Vec<Option<Message>>,
        delays: Vec<(usize, u64)>,
    }

    impl Messages for Flows {
        fn count(&self) -> usize {
            self.messages.len()
        }

        fn message(&self, index: usize) -> Option<Message> {
            self.messages[index]
        }

        fn notify(&mut self, index: usize, delay_ns: u64) {
            self.delays.push((index, delay_ns));
        }
    }

    fn rail(model: NvlinkDelayModel) -> TopologyProfile {
        TopologyProfile::Rail(RailProfile {
            gpus: 4,
            gpus_per_server: 4,
            nics_per_asw: 1,
            asws: 4,
            psws: 1,
            nic_rate_bps: 400_000_000_000,
            uplink_rate_bps: 400_000_000_000,
            nvlink_rate_bps: 2_400_000_000_000,
            link_delay_ns: 500,
            nvlink_delay_ns: 25,
            nvlink_delay_model: model,
        })
    }

    fn send(source: u64, target: u64, all_to_all: bool, bytes: u64) -> Option<Message> {
        Some(Message {
            source,
            target,
            all_to_all,
            collective: 0,
            rank: source as u32,
            bytes,
            mtu: 9_000,
        })
    }

    type Sums = Loads<BTreeMap<(u64, u64), u128>>;

    fn sums(outgoing: &[((u64, u64), u128)], incoming: &[((u64, u64), u128)]) -> Sums {
        Loads {
            outgoing: outgoing.iter().copied().collect(),
            incoming: incoming.iter().copied().collect(),
        }
    }

    fn plan_with(
        model: NvlinkDelayModel,
        messages: Vec<Option<Message>>,
        loads: &mut Sums,
    ) -> Result<Flows, Refusal> {
        let mut flows = Flows {
            messages,
            delays: Vec::new(),
        };
        let mut lanes = BTreeMap::new();
        plan(
            rail(model),
            &mut flows,
            &mut BTreeMap::new(),
            loads,
            &mut lanes,
        )?;
        Ok(flows)
    }

    #[test]
    fn load_refusals_come_first_in_flow_order_sender_before_receiver() {
        // Flow 0 has no delay (zero bytes), but the load sums are checked over every flow first.
        let messages = vec![send(0, 1, false, 0), send(2, 3, true, 1)];
        let mut full = sums(&[((0, 2), u128::MAX)], &[((0, 3), u128::MAX)]);
        assert_eq!(
            plan_with(NvlinkDelayModel::Load, messages.clone(), &mut full).err(),
            Some(Refusal::Outgoing(1))
        );
        let mut incoming = sums(&[], &[((0, 3), u128::MAX)]);
        assert_eq!(
            plan_with(NvlinkDelayModel::Load, messages.clone(), &mut incoming).err(),
            Some(Refusal::Incoming(1))
        );
        assert_eq!(
            plan_with(NvlinkDelayModel::Load, messages, &mut sums(&[], &[])).err(),
            Some(Refusal::Delay(0))
        );
    }

    #[test]
    fn port_model_counts_a_ranks_same_server_sends() {
        // Rank 0 releases two same-server all-to-all sends; its ring hop runs alone.
        let messages = vec![
            send(0, 1, true, 4_000),
            send(0, 2, true, 4_000),
            send(0, 3, false, 4_000),
        ];
        let flows = plan_with(NvlinkDelayModel::Port, messages, &mut sums(&[], &[])).unwrap();
        let locality = match rail(NvlinkDelayModel::Port) {
            TopologyProfile::Rail(rail) => ServerLocality::new(rail),
            _ => unreachable!(),
        };
        let shared = locality.nvlink_message_delay_ns(4_000, 2, 9_000).unwrap();
        let alone = locality.nvlink_message_delay_ns(4_000, 1, 9_000).unwrap();
        assert_eq!(flows.delays, [(0, shared), (1, shared), (2, alone)]);
    }
}
