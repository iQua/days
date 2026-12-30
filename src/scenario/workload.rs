//! Typed workload representation produced by the AICB adapter.
//!
//! A [`Workload`] is a scenario's stage groups without their TOML text: rank groups, transport
//! templates, and operations that follow one another. [`compile_config_with_workload`] lowers it
//! with the topology, switch and link configuration of a TOML scenario, through exactly the path a
//! TOML `[[collective]]` or `[[compute]]` takes, so a workload and its TOML rendering lower to the
//! same image.
//!
//! [`compile_config_with_workload`]: super::compile_config_with_workload

use super::collective_shapes::SeededAllToAll;
pub use super::compile::SourceRendezvous as Rendezvous;

/// One scenario's operations.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Workload {
    /// Rank groups: each the hosts of its ranks, in rank order.
    pub groups: Vec<Vec<u64>>,
    /// Transport templates: each the TOML body of a `[collective.traffic]` table (its `arr_dist`
    /// and `pkt_size_dist`, and its `[tcp]`, or `[dcqcn]` and `[roce]`, subtables). An
    /// operation's own byte size replaces `size`.
    pub transports: Vec<Transport>,
    /// Operations in this workload. The `after` lists refer to indices in this vector.
    pub operations: Vec<Operation>,
}

/// A transport template.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Transport {
    /// `TCP` or `RoCE`.
    pub flow_type: String,
    /// The class (IEEE 802.1Q priority, 0..=7).
    pub priority: u8,
    /// The traffic table's TOML body.
    pub traffic: String,
}

/// One operation over one rank group.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Operation {
    /// Index into [`Workload::groups`].
    pub group: usize,
    /// The operations this one follows (indices into [`Workload::operations`]), host-matched: its
    /// rank at host `h` waits, at `h`, for each listed operation that runs on `h`, through that
    /// operation's rank there (equal host lists are the special case). Each listed operation runs
    /// on a host where this one starts (all its hosts; a Send/Recv's sender alone), every such host
    /// runs a listed operation, and a collective follows at least one compute operation.
    pub after: Vec<usize>,
    /// SimAI issue queue at each rank. Zero denotes the compute stream. Other values
    /// identify data queues. Sizing counts only the widest operation on each stream,
    /// so `after` must order successive operations on that stream at each shared rank.
    pub stream: u32,
    pub kind: OperationKind,
}

/// What an operation does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OperationKind {
    /// One delay stage per rank. The adapter can fuse consecutive compute delays,
    /// `process_time` and local collective delays into one stage.
    Compute {
        duration_ns: u64,
    },
    Collective(Collective),
}

/// A collective operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Collective {
    pub algorithm: Algorithm,
    /// The whole payload in bytes (SimAI's `comm_size`).
    pub bytes: u64,
    /// Index into [`Workload::transports`].
    pub transport: usize,
    /// Ring channels as host orders (`simai_ring_channels`); `None` for one ring in rank order,
    /// an all-to-all and a send/recv.
    pub channels: Option<Vec<Vec<u64>>>,
    /// `true` for `UniformFloor` chunks (SimAI's), `false` for `EqualRemainderLast` (one ring).
    pub uniform_floor: bool,
    /// An all-to-all's seeded per-pair sizes; uniform without.
    pub seeded: Option<SeededAllToAll>,
    /// Realized issue order, rendered as `issue_ordinal` in TOML. This is the leading
    /// collective sort key, so it also orders SimAI's per-pair ECMP source ports.
    /// Unnumbered collectives sort first. The remaining key fields break ties.
    pub issue_ordinal: Option<u64>,
    /// Optional receiver grants on this operation's network messages.
    pub rendezvous: Option<Box<Rendezvous>>,
}

/// A collective algorithm.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Algorithm {
    AllGather,
    ReduceScatter,
    AllReduce,
    AllToAll,
    /// Rank 0 of a two-rank group sends to rank 1.
    SendRecv,
}

impl Algorithm {
    pub(crate) const fn collective_type(self) -> &'static str {
        match self {
            Self::AllGather => "AllGather",
            Self::ReduceScatter => "ReduceScatter",
            Self::AllReduce => "RingAllReduce",
            Self::AllToAll => "AllToAll",
            Self::SendRecv => "SendRecv",
        }
    }
}
