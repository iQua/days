mod adaptive;
mod admission;
mod all_to_all;
mod bbr;
mod broadcast;
mod credit;
mod declare;
mod descriptors;
mod entries;
mod falcon;
mod flow_sets;
mod groups;
mod hierarchy;
mod identities;
mod mark_point;
mod notify;
mod nscc;
mod nvls;
mod plan;
mod plb;
mod recursive;
mod rendezvous;
mod rendezvous_join;
mod roce_keys;
mod routes;
#[cfg(feature = "serving")]
pub(crate) mod serving;
mod spray;
mod stages;
mod trees;
mod trim;
mod witnesses;

pub use rendezvous::SourceRendezvous;
use roce_keys::canonical_roce_keys;
use stages::{CollectiveLayout, collective_stage_count};
pub use witnesses::LoweringWitnesses;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::num::NonZeroU64;
use std::path::Path;

use days_executor::{
    Backend, CREDIT_RETURN_FRAME_BYTES, CollectiveAlgorithm, CollectiveChannelPolicy,
    CollectiveChunkPolicy, CollectivePhase, CollectiveStage, CollectiveStageIdentity, ComputeStage,
    ConstantGenerator, CreditEgressState, CreditIngressState, CreditIntQueueState, DcqcnController,
    DcqcnControllerConfig, DropMarkPolicy, EcnRampPolicy, Event, EventKey, EventKind, FalconHandle,
    FlowDescriptor, FlowGeneratorKind, FlowGeneratorState, FlowId, GeneratorFeedbackState,
    GeneratorStatus, GeneratorTermination, HostHpccState, HostLinkExtra, HostPfcState,
    HostSelectiveRoceState, HostState, HpccConfig, HpccGenerator, HpccSenderHistory,
    LinkDescriptor, LinkId, MAX_REORDER_PACKETS, MIN_SELECTIVE_ACK_SIZE_BYTES, NodeDescriptor,
    NodeId, NodeKind, PacketDescriptor, PacketKind, PayloadId, PfcIngressState, PfcIntQueueState,
    PfcQueueState, RemoteChannel, RoceCongestionControl, RoceGenerator, RocePacer,
    RoceReceiverState, RoceSelectiveReceiverState, RoceSelectiveSenderState,
    SWIFT_MAX_CWND_PACKETS, SWIFT_MAX_RX_LEVEL, SWIFT_MAX_RX_PACKETS, SWIFT_MAX_TIME_NS,
    SWIFT_NIC_INCREASE, SWIFT_Q16, ScheduledEmission, SchedulerKind, SimulationImage,
    StageDependencies, StagePredecessors, StageRole, SwiftGenerator, SwiftHostReceivers,
    SwiftReceiverState, SwiftRxReservation, SwitchIntState, SwitchLinkControl, SwitchQueueState,
    SwitchState, TcpCongestionControl, TcpDataHeader, TcpGenerator, TcpReceiverState, TcpReceivers,
    ValidatedImage, event_phase, hpcc,
};
use petgraph::graph::NodeIndex;
use petgraph::visit::EdgeRef;
use rand::SeedableRng;
use rand::rngs::SmallRng;
use serde::Deserialize;
use thiserror::Error;

use super::collective_shapes::{RoutingSkew, SeededAllToAll};
use super::display::{self, CompiledScenario, NodeDisplay, SourceNode};
use super::ids::{IdError, LinkKey, LpKey, PhysicalNodeKey, StableIds, dense_ids};
use crate::topos::build::{
    HostAttachments, PairingPolicy, TopologyError, TopologyProfile,
    build_graph_with_profile_from_str,
};
use crate::topos::rail::ServerLocality;
use crate::topos::route::{RouteTableError, RouteWorkers, compute_shortest_path_route_table_with};
use days_executor::Inadmissible;

/// Failure while lowering supported Days source configuration.
#[derive(Debug, Error)]
pub enum CompileError {
    #[error("failed to read scenario configuration `{path}`: {source}")]
    Read {
        path: String,
        #[source]
        source: std::io::Error,
    },
    #[error("failed to parse scenario configuration: {0}")]
    Parse(#[from] toml::de::Error),
    #[error(transparent)]
    Topology(#[from] TopologyError),
    #[error("{0}")]
    Unsupported(String),
    #[error("invalid scenario: {0}")]
    Invalid(String),
    #[error("scenario contains more than u64::MAX semantic identities")]
    Id,
}

impl From<IdError> for CompileError {
    fn from(_: IdError) -> Self {
        Self::Id
    }
}

/// Declares the scenario root ([`SourceConfig`]) together with [`LEGACY_ENGINE_ROOT_KEYS`], so
/// the legacy-engine keys the root accepts are written once.
macro_rules! scenario_root {
    ($($legacy:ident),* $(,)?) => {
        /// Both engines can read one scenario file. Days accepts and ignores the exact root keys
        /// that only `LegacyConfig` reads (`legacy/src/config.rs`) and rejects other unknown keys.
        /// The legacy test `the_days_ago_root_names_exactly_the_legacy_only_keys` checks this list.
        pub const LEGACY_ENGINE_ROOT_KEYS: &[&str] = &[$(stringify!($legacy)),*];

        /// The scenario root. Unknown keys are refused (`deny_unknown_fields`); `topology`,
        /// `edges` and `hosts` are read by the topology builder, and the legacy-engine keys are
        /// accepted and ignored.
        #[derive(Debug, Deserialize)]
        #[serde(deny_unknown_fields)]
        struct SourceConfig {
            /// Resolve workload adapters only when their table is present.
            workload: Option<serde::de::IgnoredAny>,
            seed: Option<u64>,
            #[serde(default)]
            nodes: Vec<SourceNode>,
            duration: Option<ExactDecimal>,
            switch: SourceSwitch,
            link: Option<SourceLink>,
            time_quantum_ns: Option<u64>,
            routing: Option<SourceRouting>,
            flow: Option<Vec<SourceFlow>>,
            flow_set: Option<Vec<SourceFlowSet>>,
            collective: Option<Vec<SourceCollective>>,
            collective_set: Option<Vec<SourceCollectiveSet>>,
            compute: Option<Vec<SourceCompute>>,
            /// Read by the topology builder (`topos::build`).
            #[allow(dead_code)]
            topology: Option<serde::de::IgnoredAny>,
            #[allow(dead_code)]
            edges: Option<serde::de::IgnoredAny>,
            #[allow(dead_code)]
            hosts: Option<serde::de::IgnoredAny>,
            $(
                #[allow(dead_code)]
                $legacy: Option<serde::de::IgnoredAny>,
            )*
        }
    };
}

scenario_root!(
    ui_interval,
    threading,
    num_threads,
    hot_workers,
    concurrency_level,
    log_path,
    csv_logging,
    report_interval,
    mailbox_capacity,
    legacy_e5_metrics,
    model_host_attachment,
    app_source,
);

/// The keys the scenario root accepts: those Days reads, `topology`, `edges` and `hosts`
/// (read by the topology builder), and [`LEGACY_ENGINE_ROOT_KEYS`].
pub fn scenario_root_keys() -> &'static [&'static str] {
    crate::utils::serde_fields::struct_fields::<SourceConfig>()
}

/// A parse error, naming the table of an unknown key: the header line the key sits under, or
/// the root table.
fn parse_error(content: &str, error: toml::de::Error) -> CompileError {
    // A flow may also contain keys that the queue-pair controller does not accept.
    // Report the transport error first, regardless of the order of the TOML keys.
    if content.contains("DCQCN")
        && toml::from_str::<toml::Value>(content).is_ok_and(|config| {
            ["flow", "flow_set", "collective", "collective_set"]
                .into_iter()
                .filter_map(|section| config.get(section)?.as_array())
                .flatten()
                .any(|row| row.get("flow_type").and_then(toml::Value::as_str) == Some("DCQCN"))
        })
    {
        return dcqcn_flow_error();
    }
    match crate::utils::serde_fields::unknown_key_table(content, &error) {
        Some(table) => CompileError::Invalid(format!("{error}(in {table})")),
        None => CompileError::Parse(error),
    }
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceSwitch {
    trim: Option<trim::SourceTrim>,
    ecn_mark: Option<String>,
    port_rate: Option<ExactDecimal>,
    capacity: u64,
    discipline: Option<String>,
    drop: Option<String>,
    /// ECN ramp (`kmin_bytes`, `kmax_bytes`, `pmax`) for every switch queue. Requires
    /// `ecn_capacity_bytes` and excludes `ecn_by_rate`.
    ecn: Option<SourceEcn>,
    /// One ECN ramp per egress link rate, as in SimAI. Requires `ecn_capacity_bytes` and excludes
    /// `ecn`.
    ecn_by_rate: Option<Vec<SourceEcnRow>>,
    /// The byte capacity an ECN queue tail-drops at (SimAI's `BUFFER_SIZE`); `capacity` stays the
    /// TailDrop packet capacity, which on an ECN queue only the device planners read, as a
    /// per-queue packet hint.
    ecn_capacity_bytes: Option<u64>,
    weights: Option<Vec<u64>>,
    priorities: Option<Vec<u64>>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceEcn {
    kmin_bytes: u64,
    kmax_bytes: u64,
    pmax: ExactDecimal,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceEcnRow {
    rate_bps: u64,
    kmin_bytes: u64,
    kmax_bytes: u64,
    pmax: ExactDecimal,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceRouting {
    policy: String,
    spray: Option<String>,
    entropy_count: Option<u64>,
    hold_ns: Option<u64>,
    saturated_pct: Option<u64>,
}

/// How a flow chooses among equal-cost fabric paths. The default `ShortestPath` uses a single path
/// even when several have the same cost.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
enum RoutingPolicy {
    #[default]
    ShortestPath,
    FatTreeEcmp,
    /// On a rail fabric, the source leaf chooses a spine using SimAI's per-flow Murmur3 hash.
    SimAiEcmp,
    /// Per-packet spraying across canonical equal-cost fabric paths (R26).
    Spray(days_executor::SprayConfig),
    /// Each switch chooses the next link of each packet by the bytes at its ports (R27).
    Adaptive,
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceLink {
    mode: Option<String>,
    pfc: Option<SourcePfc>,
    credit: Option<SourceCredit>,
    propagation_ns: Option<u64>,
    propagation_tiers: Option<SourcePropagationTiers>,
    edge_attributes: Option<Vec<EdgeAttributes>>,
}

// Serde's derived struct reader also accepts positional sequences. Use its field
// checks only after the row has entered through the table visitor.
#[derive(Debug, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct EdgeAttributes {
    propagation_ns: NonZeroU64,
    rate_bps: Option<NonZeroU64>,
}

impl<'de> Deserialize<'de> for EdgeAttributes {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct EdgeTable;

        impl<'de> serde::de::Visitor<'de> for EdgeTable {
            type Value = EdgeAttributes;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a table of custom edge attributes")
            }

            fn visit_map<M: serde::de::MapAccess<'de>>(
                self,
                map: M,
            ) -> Result<Self::Value, M::Error> {
                EdgeAttributes::deserialize(serde::de::value::MapAccessDeserializer::new(map))
            }
        }

        deserializer.deserialize_map(EdgeTable)
    }
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourcePropagationTiers {
    host_to_edge_ns: u64,
    edge_to_aggregation_ns: u64,
    aggregation_to_core_ns: u64,
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourcePfc {
    /// Monitor host-to-switch links so switches can pause host NICs. Off by default.
    host_links: Option<bool>,
    xoff: Option<Vec<u64>>,
    xon: Option<Vec<u64>>,
    buffer_capacity: Option<Vec<u64>>,
    pause_quanta: Option<Vec<u16>>,
    refresh_interval: Option<ExactDecimal>,
    drain_interval: Option<ExactDecimal>,
    /// On a rail fabric, set XOFF and XON separately for each switch tier in place of `xoff` and
    /// `xon`. SimAI derives the thresholds from the switch's port count.
    by_tier: Option<Vec<SourcePfcTier>>,
    /// Set headroom by the controlled link's rate in place of `buffer_capacity`. Each enabled
    /// priority gets capacity equal to XOFF plus headroom.
    headroom_by_rate: Option<Vec<SourceHeadroomRow>>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourcePfcTier {
    tier: String,
    xoff: Vec<u64>,
    xon: Vec<u64>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceHeadroomRow {
    rate_bps: u64,
    bytes: u64,
}

#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceCredit {
    initial_credits: u64,
    unit_bytes: u64,
    coalesce_units: Option<u64>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceFlow {
    flow_id: Option<u64>,
    starts_before: Option<Vec<u64>>,
    starts_after: Option<Vec<u64>>,
    flow_type: String,
    priority: Option<u8>,
    graph: Vec<(u64, u64)>,
    routing: Option<toml::Value>,
    path: Option<Vec<u64>>,
    traffic: SourceTraffic,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceFlowSet {
    first_flow_id: Option<u64>,
    starts_before: Option<Vec<u64>>,
    starts_after: Option<Vec<u64>>,
    flow_type: String,
    flow_count: u64,
    priority: Option<u8>,
    routing: Option<toml::Value>,
    pairing: Option<String>,
    traffic: SourceTraffic,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceCollective {
    rendezvous: Option<Box<rendezvous::SourceRendezvous>>,
    /// Stage-group name that `after` fields may reference.
    name: Option<String>,
    /// Stage groups whose rank-r stages gate this collective's rank-r root stages: one name, or a
    /// list (at least one compute group, and possibly the previous collective of the stream).
    #[serde(default)]
    after: Option<AfterGroups>,
    /// Issue stream at each rank (SimAI queue, default 0). Sizing counts the widest operation on
    /// each stream once. A collective on another stream needs a `name`.
    stream: Option<u32>,
    /// Number of stripes in complementary pairs. Only TreeAllReduce takes this field.
    tree_channels: Option<std::num::NonZeroU32>,
    /// Zero-based source rank. Stored plus one to keep omission in the same word.
    #[serde(default, deserialize_with = "broadcast::rank")]
    root_rank: Option<std::num::NonZeroU32>,
    /// Source ranks in head-slot order, full chunk width and modeled reduction latency.
    nvls_heads: Option<Box<[u32]>>,
    nvls_chunk_bytes: Option<std::num::NonZeroU64>,
    reduce_ns: Option<std::num::NonZeroU64>,
    /// Selected rails per server and server count for HierarchicalAllReduce.
    dimensions: Option<[u32; 2]>,
    /// Ring channels: each a ring order of the `sources` hosts (instead of `sinks`).
    channels: Option<Vec<Vec<u64>>>,
    /// Position in workload issue order. It precedes the key content when sorting flows and
    /// assigning SimAI ECMP port ordinals.
    issue_ordinal: Option<u64>,
    /// `EqualRemainderLast` (the default for rings) or `UniformFloor`.
    chunk: Option<String>,
    /// An all-to-all's seeded per-pair sizes (`[collective.alltoall]`); uniform without it.
    alltoall: Option<Box<SourceAllToAll>>,
    collective_type: String,
    #[serde(
        default,
        rename = "first_flow_id",
        deserialize_with = "explicit_flow_id"
    )]
    has_flow_id: bool,
    flow_type: Option<String>,
    flow_count: u64,
    graph: Option<Box<[(u64, u64)]>>,
    paths: Option<Box<[Vec<u64>]>>,
    sources: Option<Vec<u64>>,
    sinks: Option<Vec<u64>>,
    priority: Option<u8>,
    routing: Option<serde::de::IgnoredAny>,
    traffic: SourceTraffic,
}

/// The seeded routing matrix of an imbalanced all-to-all (`collective_shapes::SeededAllToAll`).
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceAllToAll {
    seed: u64,
    #[serde(default)]
    matrix: u64,
    #[serde(default)]
    group: u64,
    #[serde(default)]
    transpose: bool,
    experts: u64,
    topk: u64,
    tokens: u64,
    bytes_per_copy: u64,
    /// `Zipf1` (the default) or `Uniform`.
    skew: Option<String>,
}

/// A delay-only compute stage group: one timer-only stage per listed host.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceCompute {
    name: String,
    hosts: Vec<u64>,
    duration_ns: u64,
    /// Stage groups (compute groups or collectives) that each host's stage waits for: one name,
    /// or a list of names whose stages it joins.
    #[serde(default)]
    after: Option<AfterGroups>,
    /// The issue stream the group runs on, 0 by default (see `SourceCollective::stream`).
    stream: Option<u32>,
}

/// One stage-group name, or several. One name is held without a list, so a group with a single
/// predecessor allocates nothing for it.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(untagged)]
enum AfterGroups {
    One(String),
    Many(Box<[String]>),
}

/// The names `after` lists, in order.
fn after_names(after: Option<&AfterGroups>) -> &[String] {
    match after {
        None => &[],
        Some(AfterGroups::One(name)) => std::slice::from_ref(name),
        Some(AfterGroups::Many(names)) => names,
    }
}

/// Collective IDs are derived from stage keys. Keep the u64 type check at
/// parsing time and report an unsupported explicit ID when lowering a member.
fn explicit_flow_id<'de, D: serde::Deserializer<'de>>(d: D) -> Result<bool, D::Error> {
    u64::deserialize(d).map(|_| true)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceCollectiveSet {
    rendezvous: Option<Box<rendezvous::SourceRendezvous>>,
    /// Source ranks in head-slot order, full chunk width and modeled reduction latency.
    nvls_heads: Option<Box<[u32]>>,
    nvls_chunk_bytes: Option<std::num::NonZeroU64>,
    reduce_ns: Option<std::num::NonZeroU64>,
    #[serde(default, deserialize_with = "broadcast::rank")]
    root_rank: Option<std::num::NonZeroU32>,
    dimensions: Option<[u32; 2]>,
    #[serde(deserialize_with = "set_algorithm")]
    collective_type: CollectiveAlgorithm,
    collective_count: u64,
    #[serde(
        default,
        rename = "first_flow_id",
        deserialize_with = "explicit_flow_id"
    )]
    has_flow_id: bool,
    flow_type: Option<Box<str>>,
    flow_count: u64,
    sources: Option<Vec<Vec<u64>>>,
    sinks: Option<Vec<Vec<u64>>>,
    priority: Option<u8>,
    routing: Option<serde::de::IgnoredAny>,
    traffic: SourceTraffic,
}

/// `[flow.traffic.hpcc]` configures INT-based HPCC (Li et al., ACM SIGCOMM 2019).
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceHpcc {
    base_rtt_ns: u64,
    target_ppm: Option<u32>,
    ai_bytes: Option<u64>,
    max_stage: Option<u32>,
    min_rate_bps: Option<u64>,
    max_rate_bps: Option<u64>,
    int_bytes_per_hop: Option<u64>,
}

/// Mutually exclusive congestion-control tables on `[flow.traffic]`.
#[derive(Clone, Debug)]
enum SourceCcTable {
    None,
    Dcqcn(SourceDcqcn),
    Hpcc(SourceHpcc),
    Nscc(nscc::SourceNscc),
    Both,
}

#[derive(Clone, Debug)]
struct SourceTraffic {
    initial_delay: Option<ExactDecimal>,
    duration: Option<ExactDecimal>,
    size: Option<u64>,
    arr_dist: SourceDistributionInfo,
    pkt_size_dist: SourceDistributionInfo,
    tcp: Option<SourceTcp>,
    cc: SourceCcTable,
    roce: Option<Box<SourceRoce>>,
    swift: Option<Box<SourceSwift>>,
    falcon: Option<Box<falcon::SourceFalcon>>,
}

/// `[flow.traffic.swift]` configures Swift delay-based congestion control on a RoCE queue pair.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceSwift {
    base_target_ns: Option<ExactDecimal>,
    hop_ns: Option<ExactDecimal>,
    flow_scale_ns: Option<ExactDecimal>,
    min_cwnd_packets: Option<ExactDecimal>,
    max_cwnd_packets: Option<u64>,
    initial_cwnd_packets: Option<ExactDecimal>,
    ai: Option<ExactDecimal>,
    beta: Option<ExactDecimal>,
    max_cut: Option<ExactDecimal>,
    ema_alpha: Option<ExactDecimal>,
    #[serde(default = "swift_rx_packets")]
    rx_packets: u64,
    rx_bytes: Option<u64>,
    rx_service_gbps: Option<ExactDecimal>,
    rx_target: Option<u8>,
    plb: Option<Box<plb::SourcePlb>>,
}

fn swift_rx_packets() -> u64 {
    64
}

impl<'de> Deserialize<'de> for SourceTraffic {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Raw {
            initial_delay: Option<ExactDecimal>,
            duration: Option<ExactDecimal>,
            size: Option<u64>,
            arr_dist: SourceDistributionInfo,
            pkt_size_dist: SourceDistributionInfo,
            tcp: Option<SourceTcp>,
            dcqcn: Option<SourceDcqcn>,
            hpcc: Option<SourceHpcc>,
            nscc: Option<nscc::SourceNscc>,
            roce: Option<Box<SourceRoce>>,
            swift: Option<Box<SourceSwift>>,
            falcon: Option<Box<falcon::SourceFalcon>>,
        }
        let raw = Raw::deserialize(deserializer)?;
        let cc = match (raw.dcqcn, raw.hpcc, raw.nscc) {
            (None, None, None) => SourceCcTable::None,
            (Some(d), None, None) => SourceCcTable::Dcqcn(d),
            (None, Some(h), None) => SourceCcTable::Hpcc(h),
            (Some(_), Some(_), None) => SourceCcTable::Both,
            (None, None, Some(n)) => SourceCcTable::Nscc(n),
            (_, _, Some(_)) => {
                return Err(serde::de::Error::custom(
                    "the nscc table cannot be combined with dcqcn or hpcc",
                ));
            }
        };
        Ok(Self {
            initial_delay: raw.initial_delay,
            duration: raw.duration,
            size: raw.size,
            arr_dist: raw.arr_dist,
            pkt_size_dist: raw.pkt_size_dist,
            tcp: raw.tcp,
            cc,
            roce: raw.roce,
            swift: raw.swift,
            falcon: raw.falcon,
        })
    }
}

/// `[flow.traffic.roce]` configures Go-Back-N or selective recovery and congestion control for a
/// queue pair. By default `[flow.traffic.dcqcn]` supplies its controller and pacer. Without
/// congestion control the pair paces at the host's line rate and omits the DCQCN table. With
/// `"swift"`, `[flow.traffic.swift]` supplies Swift delay-based congestion control. With
/// `"hpcc"`, `[flow.traffic.hpcc]` configures INT-based HPCC over Go-Back-N recovery. With
/// `"falcon"`, `[flow.traffic.falcon]` configures Falcon, which has its own recovery and windows.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceRoce {
    /// Accept `"dcqcn"` (default), `"none"`, `"swift"`, `"hpcc"`, `"nscc"` and `"falcon"`. The enum
    /// fits in the table's padding and needs no string allocation.
    congestion_control: Option<SourceCongestionControl>,
    /// Recovery mode: `"go_back_n"` (default, unchanged) or `"selective"` (R25).
    recovery: Option<SourceRoceRecovery>,
    /// Required: a fixed retransmission timeout, or `0` for none (Go-Back-N NACK-only recovery;
    /// selective recovery requires a positive timeout).
    retransmit_timeout_ns: Option<u64>,
    /// Selective recovery reorder window in packets (`1..=32640`, UE 1.0.2 Table 3-50).
    reorder_packets: Option<u64>,
    /// Selective recovery retry limit before terminal exhaustion (`1..=u32::MAX`).
    retry_limit: Option<u64>,
    ack_every_packets: Option<u64>,
    nack_interval_ns: Option<u64>,
    feedback_priority: Option<u8>,
    duplicate_ack: Option<bool>,
    ack_size_bytes: Option<u64>,
    /// Window size in bytes (SimAI `m_win`). Zero disables the window by default.
    window_bytes: Option<u64>,
    /// Scale the window with the controller's rate (SimAI `m_var_win`).
    variable_window: Option<bool>,
}

/// `[flow.traffic.roce] recovery`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
enum SourceRoceRecovery {
    GoBackN,
    Selective,
}

/// `[flow.traffic.roce] congestion_control`.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq)]
#[serde(rename_all = "lowercase")]
enum SourceCongestionControl {
    Dcqcn,
    None,
    Swift,
    Hpcc,
    Nscc,
    Falcon,
}

#[derive(Clone, Debug)]
struct ExactDecimal {
    span: std::ops::Range<usize>,
}

impl<'de> Deserialize<'de> for ExactDecimal {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let value = toml::Spanned::<serde::de::IgnoredAny>::deserialize(deserializer)?;
        Ok(Self { span: value.span() })
    }
}

#[derive(Clone, Debug)]
struct SourceDistributionInfo {
    span: std::ops::Range<usize>,
}

impl<'de> Deserialize<'de> for SourceDistributionInfo {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let value = toml::Spanned::<serde::de::IgnoredAny>::deserialize(deserializer)?;
        Ok(Self { span: value.span() })
    }
}

/// `[flow.traffic.dcqcn]` configures the Mellanox DCQCN reaction point and pacer. All keys except
/// `max_rate_gbps` default to the SimAI and HPCC settings. The compiler diagnoses `mi_factor`,
/// `rtt_ns` and `increase_byte_threshold` by name. Serde rejects other unknown keys.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceDcqcn {
    max_rate_gbps: ExactDecimal,
    rate_gbps: Option<ExactDecimal>,
    min_rate_gbps: Option<ExactDecimal>,
    g: Option<ExactDecimal>,
    ai_rate_gbps: Option<ExactDecimal>,
    hai_rate_gbps: Option<ExactDecimal>,
    alpha_resume_interval_ns: Option<ExactDecimal>,
    rate_decrease_interval_ns: Option<ExactDecimal>,
    rp_timer_ns: Option<ExactDecimal>,
    fast_recovery_times: Option<u32>,
    clamp_target_rate: Option<bool>,
    pacing_interval_ns: Option<ExactDecimal>,
    mi_factor: Option<serde::de::IgnoredAny>,
    rtt_ns: Option<serde::de::IgnoredAny>,
    increase_byte_threshold: Option<serde::de::IgnoredAny>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceTcp {
    cc_algorithm: String,
    sack: Option<bool>,
    ecn: Option<bool>,
    cubic: Option<Box<SourceCubic>>,
    initial_rtt_ns: Option<u64>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SourceCubic {
    beta: Option<ExactDecimal>,
    c: Option<ExactDecimal>,
    fast_convergence: Option<bool>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Termination {
    Bytes(u64),
    DurationNs(u64),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum TrafficKind {
    Constant,
    Tcp(TcpAlgorithm, KeyFlag),
    /// The ordinal of the flow's [`RoceTrafficKey`] among the scenario's sorted distinct RoCE
    /// keys ([`SupportedModel::roce_keys`]). The mapping is order-isomorphic, so flows order
    /// exactly as they would with the key inline, while every `TrafficKind` keeps its size:
    /// inline, the key would grow `TrafficKey`, and with it every flow's `FlowInput`.
    Roce(u64),
}

/// Boolean component of a canonical traffic key. Compare the same 0/1 words
/// that enter the ECMP seed. This keeps the ordering free of the unchecked
/// intrinsic in the standard library's boolean comparator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct KeyFlag(bool);

impl Ord for KeyFlag {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.0 as u8).cmp(&(other.0 as u8))
    }
}

impl PartialOrd for KeyFlag {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// The full semantic key of one RoCE queue pair: its congestion control and pacer, and its
/// Go-back-N or selective reliability.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct RoceTrafficKey {
    control: RoceControlKey,
    retransmit_timeout_ns: u64,
    ack_every_packets: u64,
    nack_interval_ns: u64,
    duplicate_ack: KeyFlag,
    ack_size_bytes: u64,
    window_bytes: u64,
    variable_window: KeyFlag,
    recovery: RoceRecoveryKey,
}

/// Queue-pair recovery mode. `GoBackN` stays first to preserve ordering and seed identity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum RoceRecoveryKey {
    GoBackN,
    Selective {
        reorder_packets: u16,
        retry_limit: u32,
    },
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct HpccTrafficKey {
    base_rtt_ns: u64,
    ai_bytes: u64,
    min_rate_bps: u64,
    max_rate_bps: u64,
    int_bytes_per_hop: u64,
    target_ppm: u32,
    max_stage: u32,
    feedback_priority: u8,
}

/// A queue pair's congestion control. Keeping `Dcqcn` first preserves the ordering of DCQCN keys
/// under the derived comparison.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum RoceControlKey {
    /// The DCQCN controller and the feedback class of the queue pair.
    Dcqcn(DcqcnTrafficKey),
    /// No congestion control: the pacer runs at the source host's line rate, one MTU per
    /// `ceil(MTU * 8e9 / rate)` ns, resolved at lowering ([`roce_pacer`]).
    LineRate {
        feedback_priority: u8,
    },
    /// Swift delay-based congestion control.
    Swift(SwiftTrafficKey),
    /// INT-based HPCC (Li et al., ACM SIGCOMM 2019).
    Hpcc(HpccTrafficKey),
    Nscc(nscc::NsccTrafficKey),
    /// Falcon 1.2. The key is out of line, so it does not make the others larger.
    Falcon(FalconKey),
}

impl RoceControlKey {
    fn plb(&self) -> Option<&days_executor::plb::PlbConfig> {
        match self {
            Self::Swift(swift) => swift.plb.as_ref().map(|PlbKey(config)| &**config),
            Self::Falcon(FalconKey(key)) => key.swift.plb.as_ref().map(|PlbKey(config)| &**config),
            _ => None,
        }
    }

    /// The class of the pair's ACKs and NACKs.
    const fn feedback_priority(&self) -> u8 {
        match self {
            Self::Dcqcn(dcqcn) => dcqcn.feedback_priority,
            Self::LineRate { feedback_priority } => *feedback_priority,
            Self::Swift(swift) => swift.feedback_priority,
            Self::Hpcc(hpcc) => hpcc.feedback_priority,
            Self::Nscc(key) => key.feedback_priority,
            Self::Falcon(FalconKey(key)) => key.swift.feedback_priority,
        }
    }

    const fn hpcc_int_bytes_per_hop(&self) -> Option<u64> {
        match self {
            Self::Hpcc(hpcc) => Some(hpcc.int_bytes_per_hop),
            _ => None,
        }
    }
}

/// Keep the settings out of line and compare the three words directly.
/// Aeneas cannot translate the standard library's ordering of boxes.
#[derive(Clone, Debug, Eq, PartialEq)]
struct PlbKey(Box<days_executor::plb::PlbConfig>);

impl Ord for PlbKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (*self.0).cmp(&other.0)
    }
}

impl PartialOrd for PlbKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Compared like [`PlbKey`].
#[derive(Clone, Debug, Eq, PartialEq)]
struct FalconKey(Box<falcon::FalconTrafficKey>);

impl Ord for FalconKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (*self.0).cmp(&other.0)
    }
}

impl PartialOrd for FalconKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct SwiftTrafficKey {
    base_target_ns: u64,
    hop_ns: u64,
    flow_scale_ns: u64,
    min_cwnd_q16: u64,
    max_cwnd_packets: u32,
    initial_cwnd_q16: u64,
    rx_packets: u64,
    rx_bytes: u64,
    rx_service_bps: u64,
    ai_q16: u32,
    beta_q16: u32,
    max_cut_q16: u32,
    ema_q16: u32,
    rx_target: u8,
    feedback_priority: u8,
    plb: Option<PlbKey>,
}

impl SwiftTrafficKey {
    const fn seed_words(&self) -> [u64; 15] {
        [
            self.base_target_ns,
            self.hop_ns,
            self.flow_scale_ns,
            self.min_cwnd_q16,
            self.max_cwnd_packets as u64,
            self.initial_cwnd_q16,
            self.rx_packets,
            self.rx_bytes,
            self.rx_service_bps,
            self.ai_q16 as u64,
            self.beta_q16 as u64,
            self.max_cut_q16 as u64,
            self.ema_q16 as u64,
            self.rx_target as u64,
            self.feedback_priority as u64,
        ]
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct DcqcnTrafficKey {
    initial_rate_bps: u64,
    minimum_rate_bps: u64,
    maximum_rate_bps: u64,
    additive_rate_bps: u64,
    hyper_rate_bps: u64,
    g_q63: u64,
    alpha_interval_ns: u64,
    decrease_interval_ns: u64,
    increase_interval_ns: u64,
    fast_recovery_steps: u32,
    clamp_target_rate: KeyFlag,
    /// Time of a full packet at the queue pair's maximum rate.
    pacing_interval_ns: u64,
    feedback_priority: u8,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum TcpAlgorithm {
    Reno,
    Cubic,
    Dctcp,
    /// `TrafficKey::interval_ns` is `initial_rtt_ns`, or 0 without the key.
    Bbr,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SourceFlowKind {
    PacketDistribution,
    Tcp,
    Roce,
}

impl TrafficKey {
    /// The PFC class of the flow's replies.
    fn feedback_priority(&self, priority: u8, roce_keys: &[RoceTrafficKey]) -> u8 {
        match self.kind {
            TrafficKind::Roce(ordinal) => roce_key(roce_keys, ordinal).control.feedback_priority(),
            TrafficKind::Constant | TrafficKind::Tcp(..) => priority,
        }
    }

    /// The same reply determines reverse channel lookahead and PFC headroom.
    fn feedback_frame(&self, roce_keys: &[RoceTrafficKey]) -> Option<(u64, &'static str)> {
        match self.kind {
            TrafficKind::Constant => None,
            TrafficKind::Tcp(..) => Some((40, "ACK")),
            TrafficKind::Roce(ordinal) => {
                Some((roce_key(roce_keys, ordinal).ack_size_bytes, "ACK or NACK"))
            }
        }
    }
}

/// The RoCE key a lowered `TrafficKind::Roce` ordinal names.
fn roce_key(roce_keys: &[RoceTrafficKey], ordinal: u64) -> &RoceTrafficKey {
    entry(roce_keys, ordinal)
}

/// The entry a lowered ordinal names. Every lowered ordinal indexes its table.
fn entry<T>(table: &[T], ordinal: u64) -> &T {
    assert!(
        ordinal < table.len() as u64,
        "a lowered ordinal indexes its table"
    );
    &table[ordinal as usize]
}

/// The names and durations of the compute keys, as the flow seed reads them.
trait ComputeNames {
    /// The UTF-8 bytes of compute `compute`'s name.
    fn name(&self, compute: u64) -> &[u8];
    fn duration_ns(&self, compute: u64) -> u64;
}

impl ComputeNames for [ComputeKey] {
    fn name(&self, compute: u64) -> &[u8] {
        entry(self, compute).name.as_bytes()
    }

    fn duration_ns(&self, compute: u64) -> u64 {
        entry(self, compute).duration_ns
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct TrafficKey {
    initial_delay_ns: u64,
    interval_ns: u64,
    packet_size_bytes: u64,
    termination: Termination,
    kind: TrafficKind,
}

/// Termination identity used when another backend must select the same semantic ECMP route.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum FatTreeEcmpTermination {
    /// Stop after sending the given byte count.
    Bytes(u64),
    /// Stop after the given exact duration in nanoseconds.
    DurationNs(u64),
}

/// Transport identity used when another backend must select the same semantic ECMP route.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum FatTreeEcmpTransport {
    /// Constant packet generation.
    Constant,
    /// TCP Reno.
    TcpReno,
    /// TCP CUBIC.
    TcpCubic,
    /// Data Center TCP.
    TcpDctcp,
}

/// Traffic identity shared by the exact compiler and legacy fat-tree ECMP selection.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct FatTreeEcmpTrafficKey {
    /// Exact source start offset.
    pub initial_delay_ns: u64,
    /// Exact constant packet interval, or zero for window-driven TCP.
    pub interval_ns: u64,
    /// Packet payload size in bytes.
    pub packet_size_bytes: u64,
    /// Flow termination condition.
    pub termination: FatTreeEcmpTermination,
    /// Traffic transport/controller identity.
    pub transport: FatTreeEcmpTransport,
}

impl From<FatTreeEcmpTrafficKey> for TrafficKey {
    fn from(value: FatTreeEcmpTrafficKey) -> Self {
        Self {
            initial_delay_ns: value.initial_delay_ns,
            interval_ns: value.interval_ns,
            packet_size_bytes: value.packet_size_bytes,
            termination: match value.termination {
                FatTreeEcmpTermination::Bytes(bytes) => Termination::Bytes(bytes),
                FatTreeEcmpTermination::DurationNs(duration_ns) => {
                    Termination::DurationNs(duration_ns)
                }
            },
            kind: match value.transport {
                FatTreeEcmpTransport::Constant => TrafficKind::Constant,
                FatTreeEcmpTransport::TcpReno => {
                    TrafficKind::Tcp(TcpAlgorithm::Reno, KeyFlag(false))
                }
                FatTreeEcmpTransport::TcpCubic => {
                    TrafficKind::Tcp(TcpAlgorithm::Cubic, KeyFlag(false))
                }
                FatTreeEcmpTransport::TcpDctcp => {
                    TrafficKind::Tcp(TcpAlgorithm::Dctcp, KeyFlag(false))
                }
            },
        }
    }
}

/// The compute table of a key that is not a compute stage.
const NO_COMPUTES: &[ComputeKey] = &[];

/// Selects the compiler-identical fat-tree ECMP hash for an explicit flow.
pub fn fat_tree_ecmp_explicit_flow_hash(
    seed: u64,
    source: u64,
    target: u64,
    priority: u8,
    traffic: FatTreeEcmpTrafficKey,
    duplicate_ordinal: u64,
) -> u64 {
    let key = FlowKey::Explicit {
        semantic: ExplicitFlowKey {
            source,
            target,
            priority,
            traffic: traffic.into(),
        },
        duplicate_ordinal,
    };
    generator_seed(seed ^ 0x4543_4d50_5f48_4153, &key, &[], NO_COMPUTES, &[])
}

/// Selects the compiler-identical fat-tree ECMP hash for one flow-set member.
#[allow(clippy::too_many_arguments)]
pub fn fat_tree_ecmp_flow_set_member_hash(
    seed: u64,
    flow_count: u64,
    priority: u8,
    traffic: FatTreeEcmpTrafficKey,
    pairing: PairingPolicy,
    duplicate_ordinal: u64,
    member_ordinal: u64,
    source: u64,
    target: u64,
) -> u64 {
    let key = FlowKey::SetMember {
        semantic: FlowSetKey {
            flow_count,
            priority,
            traffic: traffic.into(),
            pairing,
        },
        duplicate_ordinal,
        member_ordinal,
        source,
        target,
    };
    generator_seed(seed ^ 0x4543_4d50_5f48_4153, &key, &[], NO_COMPUTES, &[])
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct ExplicitFlowKey {
    source: u64,
    target: u64,
    priority: u8,
    traffic: TrafficKey,
}

/// Semantic identity of a flow set. Compare `pairing` last so random pairs retain their canonical
/// order and flow IDs when no structural policy is specified.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct FlowSetKey {
    flow_count: u64,
    priority: u8,
    traffic: TrafficKey,
    pairing: PairingPolicy,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct CollectiveKey {
    /// Sort by workload issue order first so SimAI assigns per-pair ECMP ports in that order.
    /// Zero sorts unnumbered collectives first. Otherwise this is the workload ordinal plus
    /// one, which preserves order and fits in the key's padding.
    issue_order: u32,
    algorithm: CollectiveAlgorithm,
    flow_count: u64,
    sources: Vec<u64>,
    sinks: Vec<u64>,
    priority: u8,
    traffic: TrafficKey,
    /// Stage-group identity; `None` for every unnamed collective, which keeps their order.
    name: Option<String>,
    after: Option<AfterGroups>,
    /// Only explicit rings, seeded sizes, trees, recursive exchanges, broadcasts, NVLS and hierarchies allocate a shape.
    /// A ring in `sinks` order, uniform all-to-all or send/recv uses `None`.
    shape: Option<Box<CollectiveShapeKey>>,
    chunk: CollectiveChunkPolicy,
    rendezvous: Option<Box<rendezvous::Config>>,
}

/// Only these schedules carry additional per-group data. A plain ring, a uniform
/// all-to-all and a send/recv use no allocation. The peer tables are shared by
/// every stage through the collective ordinal.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum CollectiveShapeKey {
    Rings(Vec<Vec<u32>>),
    Seeded(SeededAllToAll),
    Hierarchy(hierarchy::Grid),
    Recursive {
        depth: u32,
        slots: Vec<u32>,
    },
    Trees {
        channels: u32,
        branches: Vec<days_executor::trees::Branch>,
    },
    Broadcast {
        root: u32,
        lanes: Vec<broadcast::Channel>,
    },
    // Keep the larger NVLS plan out of other algorithms' shape allocations.
    Nvls(Box<nvls::Plan>),
}

impl CollectiveKey {
    fn channels(&self) -> &[Vec<u32>] {
        match &self.shape {
            Some(shape) => match &**shape {
                CollectiveShapeKey::Rings(rings) => rings,
                _ => &[],
            },
            None => &[],
        }
    }

    fn seeded(&self) -> Option<&SeededAllToAll> {
        match &self.shape {
            Some(shape) => match &**shape {
                CollectiveShapeKey::Seeded(seeded) => Some(seeded),
                _ => None,
            },
            None => None,
        }
    }
}

/// One delay-only compute stage group.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct ComputeKey {
    name: String,
    hosts: Vec<u64>,
    duration_ns: u64,
    /// The stage groups each host's stage waits for, in the order the scenario names them.
    after: Option<AfterGroups>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct CollectiveStagePosition {
    phase: CollectivePhase,
    /// The ring channel; 0 for one ring, an all-to-all and a send/recv.
    channel: u32,
    rank: u32,
    step: u32,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum FlowKey {
    Explicit {
        semantic: ExplicitFlowKey,
        duplicate_ordinal: u64,
    },
    SetMember {
        semantic: FlowSetKey,
        duplicate_ordinal: u64,
        member_ordinal: u64,
        source: u64,
        target: u64,
    },
    /// `collective` is the ordinal of the stage's normalized [`CollectiveKey`] among the scenario's
    /// sorted distinct collective keys, which [`CanonicalFlows::collectives`] holds. The mapping is
    /// order-isomorphic, so these keys order exactly as keys embedding the full collective key
    /// would, while comparing, cloning and storing in constant space instead of O(ranks).
    CollectiveStage {
        collective: u64,
        duplicate_ordinal: u64,
        stage: rendezvous::StagePlace,
    },
    /// `compute` is the ordinal of the stage's [`ComputeKey`] among the scenario's sorted compute
    /// keys, which [`CanonicalFlows::computes`] holds; names are unique, so the mapping is
    /// order-isomorphic, as for collectives.
    ComputeStage { compute: u64, rank: u32 },
}

#[derive(Clone, Debug)]
struct CollectiveStageInput {
    collective_id: u64,
    algorithm: CollectiveAlgorithm,
    group_size: u32,
    declared_total_bytes: u64,
    position: CollectiveStagePosition,
    chunk_policy: CollectiveChunkPolicy,
    channel_policy: CollectiveChannelPolicy,
    chunk_offset_bytes: u64,
    chunk_bytes: u64,
    local: PredecessorKeys,
    inbound: PredecessorKeys,
    inbound_predecessor_bytes: u64,
    /// On a rail fabric, `NotifyLowering::plan` sets the NVLink delay for a message between ranks
    /// on one server. Only collective stages need space for this field.
    notify_delay_ns: Option<u64>,
}

impl FlowInput {
    /// Message delay if this flow lowers to a stage notification.
    fn notify_delay_ns(&self) -> Option<u64> {
        match &self.collective {
            Some(stage) => stage.notify_delay_ns,
            None => None,
        }
    }

    /// Compute stages and stage notifies send nothing over the fabric and have no route; every
    /// other flow is routed.
    fn routed(&self) -> bool {
        self.compute.is_none() && self.notify_delay_ns().is_none()
    }
}

impl routes::Flows for [FlowInput] {
    fn count(&self) -> usize {
        self.len()
    }

    fn routed(&self, index: usize) -> bool {
        self[index].routed()
    }

    fn source(&self, index: usize) -> u64 {
        self[index].source
    }

    fn target(&self, index: usize) -> u64 {
        self[index].target
    }
}

/// The canonical flows' attachment switches and ECMP hashes, as the fat-tree router reads them.
struct EcmpHashes<'a> {
    flows: &'a [FlowInput],
    attachments: &'a BTreeMap<u64, u64>,
    /// The scenario seed with the ECMP tag mixed in.
    seed: u64,
    collectives: &'a [CollectiveKey],
    computes: &'a [ComputeKey],
    roce_keys: &'a [RoceTrafficKey],
}

impl routes::Hashes for EcmpHashes<'_> {
    fn switch(&self, host: u64) -> usize {
        self.attachments[&host] as usize
    }

    fn hash(&self, index: usize) -> u64 {
        generator_seed(
            self.seed,
            &self.flows[index].key,
            self.collectives,
            self.computes,
            self.roce_keys,
        )
    }
}

/// The refusal of a routed flow that no static route serves.
fn unreachable_flow(flow: &FlowInput) -> CompileError {
    CompileError::Unsupported(format!(
        "unsupported unreachable flow {} -> {}; no static topology route exists",
        flow.source, flow.target
    ))
}

impl routes::Ordinals for BTreeMap<(u64, u64), u64> {
    fn get(&self, source: u64, target: u64) -> u64 {
        BTreeMap::get(self, &(source, target)).copied().unwrap_or(0)
    }

    fn put(&mut self, source: u64, target: u64, ordinal: u64) {
        self.insert((source, target), ordinal);
    }
}

impl routes::Routed<LinkId> for [FlowDescriptor] {
    fn set(&mut self, index: usize, forward: Vec<LinkId>, feedback: Vec<LinkId>) {
        descriptors::set_route(self, index, forward, feedback);
    }
}

impl descriptors::Nodes for StableIds {
    fn host(&self, host: u64) -> NodeId {
        self.node(LpKey::Host(host))
    }
}

impl routes::Links for StableIds {
    type Id = LinkId;

    fn link(&self, key: LinkKey) -> LinkId {
        StableIds::link(self, key)
    }
}

impl routes::Switch for NodeIndex {
    fn index(&self) -> u64 {
        u64::try_from(NodeIndex::index(*self))
            .expect("topology switch identities were checked before route construction")
    }
}

/// A predecessor can only be a collective or compute stage. Its 32-byte key maps uniquely to a
/// [`FlowKey`] without storing the semantic keys of explicit flows or flow sets.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum StageKey {
    Collective {
        collective: u64,
        duplicate_ordinal: u64,
        stage: rendezvous::StagePlace,
    },
    Compute {
        compute: u64,
        rank: u32,
    },
}

impl StageKey {
    fn flow_key(self) -> FlowKey {
        match self {
            Self::Collective {
                collective,
                duplicate_ordinal,
                stage,
            } => FlowKey::CollectiveStage {
                collective,
                duplicate_ordinal,
                stage,
            },
            Self::Compute { compute, rank } => FlowKey::ComputeStage { compute, rank },
        }
    }
}

/// The predecessors of one kind of a stage, by stage key: inline when there is at most one, so a
/// stage that is not a join allocates nothing for them.
#[derive(Clone, Debug, Default)]
enum PredecessorKeys {
    #[default]
    None,
    One(StageKey),
    Many(Vec<StageKey>),
}

impl PredecessorKeys {
    fn slice(&self) -> &[StageKey] {
        match self {
            Self::None => &[],
            Self::One(k) => std::slice::from_ref(k),
            Self::Many(keys) => keys,
        }
    }

    fn is_none(&self) -> bool {
        matches!(self, Self::None)
    }
}

#[derive(Clone, Debug)]
struct ComputeStageInput {
    compute_id: u64,
    group_size: u32,
    rank: u32,
    duration_ns: u64,
    local: PredecessorKeys,
    inbound: PredecessorKeys,
    inbound_predecessor_bytes: u64,
}

/// One flow before the canonical sort assigns dense IDs. Most flows have no stages. Boxing both
/// optional stage records limits the cost to two pointers per flow and keeps the sort from moving
/// predecessor lists. See `tests::flow_input_carries_its_stage_sidecars_out_of_line`.
#[derive(Clone, Debug)]
struct FlowInput {
    key: FlowKey,
    source: u64,
    target: u64,
    priority: u8,
    traffic: TrafficKey,
    collective: Option<Box<CollectiveStageInput>>,
    compute: Option<Box<ComputeStageInput>>,
}

/// Flow `i` in the canonical table has ID `FlowId(i)`. [`CanonicalFlowIds::new`] verifies strictly
/// increasing keys after [`canonical_flows`] sorts them. Binary search then finds a predecessor's
/// ID without a separate map.
struct CanonicalFlowIds<'a> {
    flows: &'a [FlowInput],
}

impl<'a> CanonicalFlowIds<'a> {
    fn new(flows: &'a [FlowInput]) -> Result<Self, CompileError> {
        if let Some(index) = identities::unordered(flows) {
            return Err(CompileError::Invalid(format!(
                "lowered flows are not in strictly increasing canonical key order at {:?}",
                flows[index].key
            )));
        }
        u64::try_from(flows.len()).map_err(|_| CompileError::Id)?;
        Ok(Self { flows })
    }

    /// The image form of a stage's predecessors of one kind ([`identities::resolve`]).
    fn resolve(
        &self,
        keys: &PredecessorKeys,
        joins: &mut Vec<FlowId>,
    ) -> Result<StagePredecessors, CompileError> {
        identities::resolve(self, keys, joins).map_err(unstored)
    }
}

/// The refusal of a join the image cannot index.
fn unstored(refusal: identities::Unstored) -> CompileError {
    CompileError::Invalid(match refusal {
        identities::Unstored::Table => "stage join table exceeds u32".to_owned(),
        identities::Unstored::Join => "stage join exceeds u32".to_owned(),
    })
}

impl identities::Order for [FlowInput] {
    fn count(&self) -> usize {
        self.len()
    }

    fn below(&self, a: usize, b: usize) -> bool {
        self[a].key < self[b].key
    }
}

impl identities::Ids for CanonicalFlowIds<'_> {
    fn id(&self, key: StageKey) -> FlowId {
        let key = key.flow_key();
        let index = self
            .flows
            .binary_search_by(|flow| flow.key.cmp(&key))
            .expect("every stage predecessor is a lowered flow");
        FlowId(index as u64)
    }

    fn ascending(&self, mut ids: Vec<FlowId>) -> Vec<FlowId> {
        ids.sort_unstable();
        ids.dedup();
        ids
    }

    fn append(&self, joins: &mut Vec<FlowId>, run: Vec<FlowId>) {
        joins.extend(run);
    }
}

/// Reserve the exact generator count for each host. Allocate its stage table only when the first
/// stage arrives, backfill earlier entries with `None`, then append one entry per generator. This
/// gives `HostState::stages` either an empty table or one aligned with the generators. Both tables
/// move into the image without copying.
#[derive(Default)]
struct HostTables {
    generators: Vec<FlowGeneratorState>,
    stages: Vec<Option<CollectiveStage>>,
}

impl HostTables {
    fn with_capacity(generators: usize) -> Self {
        Self {
            generators: Vec::with_capacity(generators),
            stages: Vec::new(),
        }
    }

    fn push(&mut self, (generator, stage): (FlowGeneratorState, Option<CollectiveStage>)) {
        if stage.is_some() || !self.stages.is_empty() {
            if self.stages.capacity() == 0 {
                // Every later generator of the host appends a stage row too.
                self.stages.reserve_exact(self.generators.capacity());
            }
            self.stages.resize(self.generators.len(), None);
            self.stages.push(stage);
        }
        self.generators.push(generator);
    }
}

/// Count generators and each kind of receiver per host in one pass so lowering can reserve exact
/// table sizes.
#[derive(Default)]
struct HostTableCounts {
    generators: usize,
    tcp_receivers: usize,
    roce_receivers: usize,
    roce_selective_senders: usize,
    roce_selective_receivers: usize,
    swift_receivers: usize,
}

/// Lowers one Days configuration file into one heterogeneous semantic image.
///
/// This is a separate construction path from Nexosim. It never instantiates legacy actors and
/// therefore never observes or mutates their process-global ID counters.
pub fn compile_config(path: impl AsRef<Path>) -> Result<SimulationImage, CompileError> {
    compile_config_with_route_workers(path, RouteWorkers::available())
}

/// [`compile_config`] with an explicit host-thread budget for per-flow route computation.
///
/// Routes are pure functions of the canonical topology graph and the flow endpoints and scatter
/// into index-addressed slots, so every budget lowers the same image bytes. Equality gates use
/// `RouteWorkers::serial()` as the single-threaded reference.
pub fn compile_config_with_route_workers(
    path: impl AsRef<Path>,
    route_workers: RouteWorkers,
) -> Result<SimulationImage, CompileError> {
    compile_config_with_manifest(path, route_workers).map(|(image, _)| image)
}

/// Lower the TOML topology, switches, links and any declared stage groups together with the
/// operations from a typed workload (`super::workload`).
pub fn compile_config_with_workload(
    path: impl AsRef<Path>,
    workload: &super::workload::Workload,
    route_workers: RouteWorkers,
) -> Result<SimulationImage, CompileError> {
    compile_text(
        &read_scenario(path.as_ref())?,
        route_workers,
        Some(workload),
        Backend::Scalar,
    )
    .map(|scenario| scenario.image.into_image())
}

/// [`compile_config_with_route_workers`] with a run manifest for `[workload.aicb]` and `None` for
/// other scenarios. The manifest stays on the host, outside the image.
pub fn compile_config_with_manifest(
    path: impl AsRef<Path>,
    route_workers: RouteWorkers,
) -> Result<(SimulationImage, Option<crate::workload::aicb::AicbManifest>), CompileError> {
    compile_config_validated(path, route_workers, Backend::Scalar)
        .map(|(image, manifest)| (image.into_image(), manifest))
}

/// [`compile_config_with_manifest`] with validation for the selected backend. Every image passes
/// Scalar validation. Device images also pass the device checks, so the entry point can consume
/// the [`ValidatedImage`] without repeating them.
pub fn compile_config_validated(
    path: impl AsRef<Path>,
    route_workers: RouteWorkers,
    backend: Backend,
) -> Result<(ValidatedImage, Option<crate::workload::aicb::AicbManifest>), CompileError> {
    compile_config_with_display(path, route_workers, backend)
        .map(|scenario| (scenario.image, scenario.manifest))
}

/// Like [`compile_config_validated`], retaining node names and positions from the same lowering.
pub fn compile_config_with_display(
    path: impl AsRef<Path>,
    route_workers: RouteWorkers,
    backend: Backend,
) -> Result<CompiledScenario, CompileError> {
    compile_config_with_source(path, route_workers, backend).map(|(scenario, _)| scenario)
}

/// Retain the exact input text for callers that need to fingerprint the scenario.
pub fn compile_config_with_source(
    path: impl AsRef<Path>,
    route_workers: RouteWorkers,
    backend: Backend,
) -> Result<(CompiledScenario, String), CompileError> {
    compile_scenario::<false>(path.as_ref(), route_workers, backend, &mut None)
}

/// Lower with independent routing and workload inputs for LeanGuard. All witnesses
/// are produced before route selection, including messages absent from progress logs.
pub fn compile_config_with_witnesses(
    path: impl AsRef<Path>,
) -> Result<(SimulationImage, LoweringWitnesses), CompileError> {
    let mut inputs = None;
    let (scenario, _) = compile_scenario::<true>(
        path.as_ref(),
        RouteWorkers::serial(),
        Backend::Scalar,
        &mut inputs,
    )?;
    Ok((
        scenario.image.into_image(),
        inputs.expect("capture requested"),
    ))
}

/// Lowers an ECMP scenario together with its INPUT-only [`super::ecmp_manifest::EcmpInputManifest`]
/// for LeanGuard (`days_mechanisms_check ecmp`).
///
/// The manifest is collected before routing runs and carries only scenario inputs and physical
/// fabric LP ownership (never Rust-computed hashes, routes, or valid-next-hop lists). Ordinary
/// lowering compiles out both the route and stage writers.
pub fn compile_config_with_ecmp_manifest(
    path: impl AsRef<Path>,
) -> Result<(SimulationImage, super::ecmp_manifest::EcmpInputManifest), CompileError> {
    let mut inputs = None;
    let scenario = compile_text_impl::<true, false>(
        &read_scenario(path.as_ref())?,
        RouteWorkers::serial(),
        None,
        Backend::Scalar,
        &mut inputs,
    )?;
    let inputs = inputs.expect("route capture requested");
    Ok((scenario.image.into_image(), inputs.routing))
}

fn read_scenario(path: &Path) -> Result<String, CompileError> {
    let content = fs::read_to_string(path).map_err(|source| CompileError::Read {
        path: path.display().to_string(),
        source,
    })?;
    path.to_str()
        .ok_or_else(|| CompileError::Invalid("configuration path is not valid UTF-8".to_owned()))?;
    Ok(content)
}

fn compile_scenario<const CAPTURE: bool>(
    path: &Path,
    route_workers: RouteWorkers,
    backend: Backend,
    inputs: &mut Option<LoweringWitnesses>,
) -> Result<(CompiledScenario, String), CompileError> {
    let content = read_scenario(path)?;
    let scenario =
        match compile_text_impl::<CAPTURE, CAPTURE>(&content, route_workers, None, backend, inputs)
        {
            // Adapter scenarios derive their `[switch]` table before they reach ordinary lowering.
            Err(error @ CompileError::Parse(_)) => {
                compile_adapter::<CAPTURE>(path, &content, route_workers, backend, error, inputs)
            }
            other => other,
        }?;
    Ok((scenario, content))
}

#[cold]
fn compile_adapter<const CAPTURE: bool>(
    path: &Path,
    content: &str,
    route_workers: RouteWorkers,
    backend: Backend,
    parse_error: CompileError,
    inputs: &mut Option<LoweringWitnesses>,
) -> Result<CompiledScenario, CompileError> {
    use crate::workload::{self, Adapter};

    let (text, workload, manifest) = match workload::adapter(content) {
        Some(Adapter::Aicb) => {
            let prepared = workload::aicb::prepare(path, content)
                .map_err(|error| CompileError::Invalid(format!("AICB scenario: {error}")))?;
            (prepared.text, prepared.workload, Some(prepared.manifest))
        }
        Some(Adapter::Chakra) => {
            let prepared = workload::chakra::prepare(path, content)
                .map_err(|error| CompileError::Invalid(format!("Chakra scenario: {error}")))?;
            (prepared.text, prepared.workload, None)
        }
        Some(Adapter::Conflicting) => return Err(conflicting_adapters()),
        Some(Adapter::Template) | None => return Err(parse_error),
    };
    let mut scenario = compile_text_impl::<CAPTURE, CAPTURE>(
        &text,
        route_workers,
        Some(&workload),
        backend,
        inputs,
    )?;
    scenario.manifest = manifest;
    Ok(scenario)
}

fn conflicting_adapters() -> CompileError {
    CompileError::Unsupported(
        "a scenario must choose one of `[workload.aicb]`, `[workload.chakra]`, and `[workload.template]`".to_owned(),
    )
}

fn compile_text(
    content: &str,
    route_workers: RouteWorkers,
    workload: Option<&super::workload::Workload>,
    backend: Backend,
) -> Result<CompiledScenario, CompileError> {
    let mut unused = None;
    compile_text_impl::<false, false>(content, route_workers, workload, backend, &mut unused)
}

fn parse_model(
    content: &str,
    workload: Option<&super::workload::Workload>,
) -> Result<SupportedModel, CompileError> {
    crate::validate_config_text(content).map_err(CompileError::Unsupported)?;

    let source: SourceConfig =
        toml::from_str(content).map_err(|error| parse_error(content, error))?;
    let native;
    let workload = if source.workload.is_some() {
        use crate::workload::Adapter;

        if workload.is_some() {
            return Err(CompileError::Invalid(
                "the scenario already declares a workload".into(),
            ));
        }
        match crate::workload::adapter(content) {
            Some(Adapter::Conflicting) => return Err(conflicting_adapters()),
            Some(adapter @ (Adapter::Chakra | Adapter::Aicb)) => {
                let name = if matches!(adapter, Adapter::Chakra) {
                    "chakra"
                } else {
                    "aicb"
                };
                return Err(CompileError::Unsupported(format!(
                    "a `[workload.{name}]` scenario takes its `[switch]`, `[link]` and `[routing]` tables from SimAI.conf; remove them"
                )));
            }
            Some(Adapter::Template) | None => {
                native =
                    crate::workload::template::prepare(content).map_err(CompileError::Invalid)?;
                Some(&native)
            }
        }
    } else {
        workload
    };
    SupportedModel::from_source(source, content, workload)
}

fn compile_text_impl<const ROUTES: bool, const STAGES: bool>(
    content: &str,
    route_workers: RouteWorkers,
    workload: Option<&super::workload::Workload>,
    backend: Backend,
    inputs: &mut Option<LoweringWitnesses>,
) -> Result<CompiledScenario, CompileError> {
    let model = parse_model(content, workload)?;
    let (graph, hosts, profile) = build_graph_with_profile_from_str(content)?;

    let (image, nodes) =
        lower_impl::<ROUTES, STAGES>(model, &graph, hosts, profile, route_workers, inputs)?;
    days_executor::phase_marks::mark("lowered", 0);
    let image = ValidatedImage::new(image, backend).map_err(|error| {
        CompileError::Invalid(format!("compiled image failed validation: {error}"))
    })?;
    days_executor::phase_marks::mark("compile_validated", 0);
    Ok(CompiledScenario {
        image,
        nodes,
        manifest: None,
    })
}

struct SupportedModel {
    trim: Option<trim::SourceTrim>,
    seed: u64,
    stop_time_ns: u64,
    nodes: Vec<SourceNode>,
    edge_attributes: Option<Vec<EdgeAttributes>>,
    /// `switch.port_rate`, the default link rate except on the rail fabric, whose
    /// per-class rates come from its topology table (`None` there; required elsewhere).
    rate_bps: Option<u64>,
    queue_capacity_packets: u64,
    scheduler: SchedulerKind,
    drop_mark: DropMarkPolicy,
    mark_at_departure: bool,
    /// Select an ECN ramp by the egress LP's link rate, overriding `drop_mark`.
    ecn_by_rate: Option<BTreeMap<u64, EcnRampPolicy>>,
    pfc: Option<PfcLowering>,
    credit: Option<CreditLowering>,
    routing: RoutingPolicy,
    propagation: PropagationModel,
    explicit_flows: Vec<ExplicitFlowKey>,
    flow_sets: Vec<FlowSetKey>,
    collectives: Vec<CollectiveKey>,
    computes: Vec<ComputeKey>,
    /// The issue stream of each named stage group on a stream other than 0.
    streams: BTreeMap<String, u32>,
    /// The scenario's distinct RoCE keys, sorted; `TrafficKind::Roce` holds an index into it.
    roce_keys: Vec<RoceTrafficKey>,
}

/// How lowering sets `LinkDescriptor::propagation_ns`. `Uniform` uses one delay. `FatTreeTiers`
/// selects a delay for the host attachment, edge-to-aggregation or aggregation-to-core link.
#[derive(Clone, Copy, Debug)]
enum PropagationModel {
    /// No delay key: zero on every topology but the rail fabric, whose topology table names its
    /// per-class delays.
    Undeclared,
    Uniform(u64),
    FatTreeTiers(SourcePropagationTiers),
}

/// Per-priority byte thresholds of one PFC table: XOFF and XON.
type PfcThresholds = ([u64; 8], [u64; 8]);

/// XOFF, XON and buffer capacity of one ingress monitor.
type PfcMonitorThresholds = ([u64; 8], [u64; 8], [u64; 8]);

#[derive(Clone, Copy, Debug)]
struct CreditLowering {
    initial_credits: u64,
    unit_bytes: u64,
    coalesce_units: u64,
}

#[derive(Clone)]
struct PfcLowering {
    xoff: [u64; 8],
    xon: [u64; 8],
    buffer_capacity: [u64; 8],
    /// Monitor host-to-switch links as well as switch-to-switch links.
    host_links: bool,
    /// Separate XOFF and XON thresholds for ASW and PSW switches replace `xoff` and `xon`.
    tiers: Option<[PfcThresholds; 2]>,
    /// Headroom by controlled link rate replaces `buffer_capacity`.
    headroom_by_rate: Option<BTreeMap<u64, u64>>,
}

impl PfcLowering {
    /// The thresholds of one monitor: its downstream switch's tier (on the rail fabric) and its
    /// controlled link's rate pick XOFF, XON and the buffer capacity.
    fn thresholds(
        &self,
        profile: TopologyProfile,
        downstream_switch: u64,
        controlled_rate_bps: u64,
    ) -> Result<PfcMonitorThresholds, CompileError> {
        let (xoff, xon) = match (&self.tiers, profile) {
            (None, _) => (self.xoff, self.xon),
            (Some(tiers), TopologyProfile::Rail(rail)) => {
                let tier = u32::try_from(downstream_switch)
                    .map(|switch| usize::from(!rail.is_asw(switch)))
                    .map_err(|_| CompileError::Invalid("switch identity exceeds u32".to_owned()))?;
                tiers[tier]
            }
            (Some(_), _) => unreachable!("tiered PFC requires a rail profile"),
        };
        let buffer_capacity = match &self.headroom_by_rate {
            None => self.buffer_capacity,
            Some(rows) => {
                let headroom = *rows.get(&controlled_rate_bps).ok_or_else(|| {
                    CompileError::Invalid(format!(
                        "`link.pfc.headroom_by_rate` has no row for a {controlled_rate_bps} b/s \
                         controlled link"
                    ))
                })?;
                let mut capacity = [0; 8];
                for priority in 0..8 {
                    if xoff[priority] != 0 {
                        capacity[priority] =
                            xoff[priority].checked_add(headroom).ok_or_else(|| {
                                CompileError::Invalid("PFC buffer capacity exceeds u64".to_owned())
                            })?;
                    }
                }
                capacity
            }
        };
        Ok((xoff, xon, buffer_capacity))
    }
}

impl SupportedModel {
    fn from_source(
        source: SourceConfig,
        scenario_text: &str,
        workload: Option<&super::workload::Workload>,
    ) -> Result<Self, CompileError> {
        let seed = source
            .seed
            .ok_or_else(|| CompileError::Invalid("`seed` is missing".to_owned()))?;
        let stop_time_ns = optional_scaled_decimal(
            scenario_text,
            source.duration.as_ref(),
            "1500",
            1_000_000_000,
            "simulation duration",
        )?;
        let rate_bps = source
            .switch
            .port_rate
            .as_ref()
            .map(|rate| parse_rate(scenario_text, Some(rate)))
            .transpose()?;

        let discipline = source
            .switch
            .discipline
            .as_deref()
            .ok_or_else(|| CompileError::Unsupported(
                "unsupported scheduler: `switch.discipline` is missing; Days executor supports FIFO, SP, WFQ, DRR, and WRR"
                    .to_owned(),
            ))?;
        let scheduler = match discipline {
            "FIFO" => SchedulerKind::Fifo,
            "SP" => {
                let priorities = source
                    .switch
                    .priorities
                    .clone()
                    .filter(|priorities| !priorities.is_empty());
                if priorities.is_none() && source.switch.weights.is_some() {
                    return Err(CompileError::Invalid(
                        "SP scheduling does not read `switch.weights`: give the priority of \
                         each class in `switch.priorities`"
                            .to_owned(),
                    ));
                }
                SchedulerKind::static_priority(priorities.unwrap_or_else(|| vec![1]))
            }
            "WFQ" => {
                let weights = source.switch.weights.clone().ok_or_else(|| {
                    CompileError::Invalid(
                        "`switch.weights` must be provided for WFQ scheduling".to_owned(),
                    )
                })?;
                if weights.is_empty() {
                    return Err(CompileError::Invalid(
                        "`switch.weights` must contain at least one class for WFQ scheduling"
                            .to_owned(),
                    ));
                }
                if let Some(class) = weights.iter().position(|weight| *weight == 0) {
                    return Err(CompileError::Invalid(format!(
                        "`switch.weights[{class}]` must be positive for WFQ scheduling"
                    )));
                }
                SchedulerKind::weighted_fair_queue(weights)
            }
            "DRR" => {
                let weights = validated_weights(source.switch.weights.clone(), "DRR")?;
                days_executor::DrrSchedulerState::from_weights(weights)
                    .map(days_executor::SchedulerKind::DeficitRoundRobin)
                    .ok_or_else(|| {
                        CompileError::Invalid("DRR quantum normalization exceeds u64".to_owned())
                    })?
            }
            "WRR" => SchedulerKind::weighted_round_robin(validated_weights(
                source.switch.weights.clone(),
                "WRR",
            )?),
            unsupported => {
                return Err(CompileError::Unsupported(format!(
                    "unsupported scheduler `{unsupported}`; Days executor supports FIFO, SP, WFQ, DRR, and WRR"
                )));
            }
        };

        let drop = source.switch.drop.as_deref().ok_or_else(|| {
            CompileError::Unsupported(
                "unsupported drop policy: `switch.drop` is missing; Days's only drop rule is TailDrop"
                    .to_owned(),
            )
        })?;
        if drop != "TailDrop" {
            return Err(CompileError::Unsupported(format!(
                "unsupported drop policy `{drop}`. Days's only drop rule is TailDrop. \
                 For ECN marking, set `switch.ecn_capacity_bytes` and either `switch.ecn` \
                 or `switch.ecn_by_rate`"
            )));
        }
        let (drop_mark, ecn_by_rate) = match (
            &source.switch.ecn,
            &source.switch.ecn_by_rate,
            source.switch.ecn_capacity_bytes,
        ) {
            (None, None, None) => (DropMarkPolicy::TailDrop, None),
            (None, None, Some(_)) => {
                return Err(CompileError::Invalid(
                    "`switch.ecn_capacity_bytes` needs `switch.ecn` or `switch.ecn_by_rate`"
                        .to_owned(),
                ));
            }
            (Some(_), Some(_), _) => {
                return Err(CompileError::Invalid(
                    "`switch.ecn` and `switch.ecn_by_rate` are exclusive".to_owned(),
                ));
            }
            (_, _, None) => {
                return Err(CompileError::Invalid(
                    "ECN marking needs `switch.ecn_capacity_bytes`, the byte capacity an ECN \
                     queue tail-drops at"
                        .to_owned(),
                ));
            }
            (Some(ecn), None, Some(capacity_bytes)) => (
                DropMarkPolicy::EcnRamp(ecn_ramp_policy(
                    scenario_text,
                    capacity_bytes,
                    ecn.kmin_bytes,
                    ecn.kmax_bytes,
                    &ecn.pmax,
                    "switch.ecn",
                )?),
                None,
            ),
            (None, Some(rows), Some(capacity_bytes)) => (
                // Each egress LP takes its link rate's row at lowering.
                DropMarkPolicy::TailDrop,
                Some(ecn_rows(scenario_text, rows, capacity_bytes)?),
            ),
        };
        let link = source.link.unwrap_or_default();
        if link.pfc.is_some() && link.mode.as_deref() != Some("Pfc") {
            return Err(CompileError::Invalid(
                "`link.pfc` requires link mode Pfc".to_owned(),
            ));
        }
        if link.credit.is_some() && link.mode.as_deref() != Some("Credit") {
            return Err(CompileError::Invalid(
                "`link.credit` requires link mode Credit".to_owned(),
            ));
        }
        let mut pfc = None;
        let mut credit = None;
        if let Some(mode) = link.mode.as_deref() {
            if mode == "Pfc" {
                let config = link.pfc.as_ref().ok_or_else(|| {
                    CompileError::Invalid("`link.pfc` is required when link mode is Pfc".to_owned())
                })?;
                let refresh_nonzero = config
                    .refresh_interval
                    .as_ref()
                    .map(|interval| {
                        exact_decimal_is_zero(scenario_text, interval, "PFC refresh interval")
                            .map(|zero| !zero)
                    })
                    .transpose()?
                    .unwrap_or(false);
                let drain_nonzero = config
                    .drain_interval
                    .as_ref()
                    .map(|interval| {
                        exact_decimal_is_zero(scenario_text, interval, "PFC drain interval")
                            .map(|zero| !zero)
                    })
                    .transpose()?
                    .unwrap_or(false);
                if refresh_nonzero || drain_nonzero {
                    return Err(CompileError::Unsupported(
                        "PFC refresh/drain timers are unsupported. Use edge-triggered XOFF/XON"
                            .to_owned(),
                    ));
                }
                let mut tiers = config.by_tier.as_deref().map(pfc_tiers).transpose()?;
                let headroom_by_rate = config
                    .headroom_by_rate
                    .as_deref()
                    .map(pfc_headroom_rows)
                    .transpose()?;
                if tiers.is_some() && (config.xoff.is_some() || config.xon.is_some()) {
                    return Err(CompileError::Invalid(
                        "`link.pfc.by_tier` replaces `link.pfc.xoff` and `link.pfc.xon`".to_owned(),
                    ));
                }
                if headroom_by_rate.is_some() && config.buffer_capacity.is_some() {
                    return Err(CompileError::Invalid(
                        "`link.pfc.headroom_by_rate` replaces `link.pfc.buffer_capacity`"
                            .to_owned(),
                    ));
                }
                // With tiers, the ASW tier stands for the enabled priorities (both tiers enable
                // the same ones); with headroom rows, XOFF stands for the per-monitor capacity.
                let (mut xoff, mut xon) = match &tiers {
                    Some(tiers) => tiers[0],
                    None => (
                        exact_pfc_array(config.xoff.as_deref(), "xoff")?,
                        exact_pfc_array(config.xon.as_deref(), "xon")?,
                    ),
                };
                let mut buffer_capacity = if headroom_by_rate.is_some() {
                    xoff
                } else {
                    exact_pfc_array(config.buffer_capacity.as_deref(), "buffer_capacity")?
                };
                if let Some(quanta) = config.pause_quanta.as_deref() {
                    let quanta: [u16; 8] = quanta.try_into().map_err(|_| {
                        CompileError::Invalid(
                            "`link.pfc.pause_quanta` must contain exactly eight entries".to_owned(),
                        )
                    })?;
                    for priority in 0..8 {
                        if quanta[priority] == 0 {
                            xoff[priority] = 0;
                            xon[priority] = 0;
                            buffer_capacity[priority] = 0;
                            for (tier_xoff, tier_xon) in tiers.iter_mut().flatten() {
                                tier_xoff[priority] = 0;
                                tier_xon[priority] = 0;
                            }
                        }
                    }
                }
                for priority in 0..8 {
                    if xoff[priority] == 0 {
                        xon[priority] = 0;
                        buffer_capacity[priority] = 0;
                    }
                }
                pfc = Some(PfcLowering {
                    xoff,
                    xon,
                    buffer_capacity,
                    host_links: config.host_links.unwrap_or(false),
                    tiers,
                    headroom_by_rate,
                });
            } else if mode == "Credit" {
                let config = link.credit.ok_or_else(|| {
                    CompileError::Invalid(
                        "`link.credit` is required when link mode is Credit".to_owned(),
                    )
                })?;
                credit = Some(credit::settings(
                    config.initial_credits, config.unit_bytes, config.coalesce_units,
                ).map_err(|error| CompileError::Invalid(match error {
                    credit::Setting::Grant => "`link.credit.initial_credits` must be positive".to_owned(),
                    credit::Setting::Unit => "`link.credit.unit_bytes` must be positive".to_owned(),
                    credit::Setting::Threshold => "`link.credit.coalesce_units` must be positive".to_owned(),
                    credit::Setting::Oversized(m) => format!(
                        "`link.credit.coalesce_units` ({m}) cannot exceed `link.credit.initial_credits` ({})",
                        config.initial_credits
                    ),
                }))?);
            } else if mode != "None" {
                return Err(CompileError::Unsupported(format!(
                    "unsupported link mode `{mode}`; Days executor supports None, Pfc, and Credit"
                )));
            }
        }

        if source.time_quantum_ns.is_some_and(|quantum| quantum != 0) {
            return Err(CompileError::Unsupported(
                "unsupported `time_quantum_ns`; remove it or set it to zero for the exact-time Days executor"
                    .to_owned(),
            ));
        }
        // RoCE keys are recorded in parse order and then replaced by their rank among the sorted
        // distinct keys, so lowered flow identity depends only on the scenario's content.
        let mut roce_keys = Vec::new();
        let trimming = source.switch.trim.is_some();
        let mut explicit_flows = source
            .flow
            .unwrap_or_default()
            .into_iter()
            .map(|flow| validate_explicit_flow(flow, scenario_text, &mut roce_keys, trimming))
            .collect::<Result<Vec<_>, _>>()?;
        let mut flow_sets = source
            .flow_set
            .unwrap_or_default()
            .into_iter()
            .map(|flow_set| validate_flow_set(flow_set, scenario_text, &mut roce_keys, trimming))
            .collect::<Result<Vec<_>, _>>()?;
        // The streams are read first, so the groups still collect in place (no new table).
        let mut streams = BTreeMap::new();
        for collective in source.collective.iter().flatten() {
            if let Some(stream) = collective.stream.filter(|&stream| stream != 0) {
                let name = collective.name.clone().ok_or_else(|| {
                    CompileError::Invalid(
                        "a collective on a stream other than 0 needs a `name`".to_owned(),
                    )
                })?;
                streams.insert(name, stream);
            }
        }
        for compute in source.compute.iter().flatten() {
            if let Some(stream) = compute.stream.filter(|&stream| stream != 0) {
                streams.insert(compute.name.clone(), stream);
            }
        }
        let mut collectives = source
            .collective
            .unwrap_or_default()
            .into_iter()
            .map(|collective| {
                validate_collective(collective, scenario_text, &mut roce_keys, trimming)
            })
            .collect::<Result<Vec<_>, _>>()?;
        for collective_set in source.collective_set.unwrap_or_default() {
            expand_collective_set(
                collective_set,
                scenario_text,
                &mut roce_keys,
                &mut collectives,
                trimming,
            )?;
        }
        let mut computes = source
            .compute
            .unwrap_or_default()
            .into_iter()
            .map(validate_compute)
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(workload) = workload {
            let (more_collectives, more_computes) =
                workload_keys(workload, &mut roce_keys, &mut streams, trimming)?;
            collectives.extend(more_collectives);
            computes.extend(more_computes);
        }
        // After the collectives, whose keys sort them in `canonical_flows`.
        let roce_keys = canonical_roce_keys(
            roce_keys,
            &mut explicit_flows,
            &mut flow_sets,
            &mut collectives,
        );

        let mark_at_departure = mark_point::parse_ecn_mark(
            source.switch.ecn_mark.as_deref(),
            ecn_by_rate.is_some() || matches!(drop_mark, DropMarkPolicy::EcnRamp(_)),
            credit.is_some(),
        )? == days_executor::mark_point::MarkPoint::Departure;
        if mark_at_departure
            && !roce_keys
                .iter()
                .any(|key| matches!(key.recovery, RoceRecoveryKey::Selective { .. }))
        {
            return Err(CompileError::Invalid(
                "`switch.ecn_mark = \"departure\"` needs a RoCE flow with `recovery = \"selective\"`".into(),
            ));
        }
        if source.switch.trim.is_some() {
            if pfc.is_some() || credit.is_some() {
                return Err(CompileError::Invalid(
                    "switch.trim does not support link.pfc or link credits".into(),
                ));
            }
            if roce_keys.iter().any(|key| {
                matches!(
                    key.control,
                    RoceControlKey::Swift(_) | RoceControlKey::Hpcc(_)
                )
            }) {
                return Err(CompileError::Invalid(
                    "switch.trim does not support Swift or HPCC".into(),
                ));
            }
        }
        let has_plb = roce_keys.iter().any(|key| key.control.plb().is_some());
        if roce_keys
            .iter()
            .any(|key| matches!(key.control, RoceControlKey::Falcon(_)))
        {
            falcon::refuse_run(falcon::FalconRun {
                hpcc: roce_keys
                    .iter()
                    .any(|key| matches!(key.control, RoceControlKey::Hpcc(_))),
                spraying: source
                    .routing
                    .as_ref()
                    .is_some_and(|routing| matches!(routing.policy.as_str(), "Spray" | "Adaptive")),
                credits: credit.is_some(),
            })?;
        }
        if has_plb && credit.is_some() {
            return Err(CompileError::Unsupported(
                "PLB does not support link credits".into(),
            ));
        }
        let routing = match source.routing.as_ref() {
            None => RoutingPolicy::ShortestPath,
            Some(routing) => match routing.policy.as_str() {
                "ShortestPath" => {
                    spray::reject_spray_options(routing)?;
                    RoutingPolicy::ShortestPath
                }
                "FatTreeEcmp" => {
                    spray::reject_spray_options(routing)?;
                    RoutingPolicy::FatTreeEcmp
                }
                "SimAiEcmp" => {
                    spray::reject_spray_options(routing)?;
                    RoutingPolicy::SimAiEcmp
                }
                "Spray" => RoutingPolicy::Spray(spray::parse_spray_config(routing)?),
                "Adaptive" if has_plb => {
                    return Err(CompileError::Unsupported(
                        "PLB does not support Adaptive routing".into(),
                    ));
                }
                "Adaptive" => {
                    adaptive::parse(routing)?;
                    adaptive::check_uses(adaptive::Uses {
                        credits: credit.is_some(),
                        ..Default::default()
                    })?;
                    RoutingPolicy::Adaptive
                }
                unsupported => {
                    return Err(CompileError::Unsupported(format!(
                        "unsupported `routing.policy` `{unsupported}`; Days supports \
                         ShortestPath, FatTreeEcmp, SimAiEcmp, Spray and Adaptive"
                    )));
                }
            },
        };

        let propagation = match (link.propagation_ns, link.propagation_tiers) {
            (Some(_), Some(_)) => {
                return Err(CompileError::Invalid(
                    "`link.propagation_ns` and `link.propagation_tiers` are mutually exclusive; \
                     a link carries exactly one delay"
                        .to_owned(),
                ));
            }
            (_, Some(tiers)) => PropagationModel::FatTreeTiers(tiers),
            (Some(propagation_ns), None) => PropagationModel::Uniform(propagation_ns),
            (None, None) => PropagationModel::Undeclared,
        };

        Ok(Self {
            seed,
            stop_time_ns,
            nodes: source.nodes,
            edge_attributes: link.edge_attributes,
            rate_bps,
            trim: source.switch.trim,
            queue_capacity_packets: source.switch.capacity,
            scheduler,
            drop_mark,
            mark_at_departure,
            ecn_by_rate,
            pfc,
            credit,
            routing,
            propagation,
            explicit_flows,
            flow_sets,
            collectives,
            computes,
            streams,
            roce_keys,
        })
    }
}

/// `link.pfc.by_tier`: exactly the `asw` and `psw` tiers, each with eight XOFF and XON entries,
/// enabling the same priorities, as `[(asw xoff, asw xon), (psw xoff, psw xon)]`.
fn pfc_tiers(rows: &[SourcePfcTier]) -> Result<[PfcThresholds; 2], CompileError> {
    let invalid = || {
        CompileError::Invalid(
            "`link.pfc.by_tier` must list the `asw` and `psw` tiers once each, with eight XOFF and \
             XON entries enabling the same priorities"
                .to_owned(),
        )
    };
    let tier = |name: &str| -> Result<PfcThresholds, CompileError> {
        let mut found = rows.iter().filter(|row| row.tier == name);
        let row = found.next().ok_or_else(invalid)?;
        if found.next().is_some() {
            return Err(invalid());
        }
        let xoff: [u64; 8] = row.xoff.as_slice().try_into().map_err(|_| invalid())?;
        let mut xon: [u64; 8] = row.xon.as_slice().try_into().map_err(|_| invalid())?;
        for priority in 0..8 {
            if xoff[priority] == 0 {
                xon[priority] = 0;
            }
        }
        Ok((xoff, xon))
    };
    if rows.len() != 2 {
        return Err(invalid());
    }
    let tiers = [tier("asw")?, tier("psw")?];
    if (0..8).any(|priority| (tiers[0].0[priority] == 0) != (tiers[1].0[priority] == 0)) {
        return Err(invalid());
    }
    Ok(tiers)
}

/// `link.pfc.headroom_by_rate`: one positive headroom per distinct link rate.
fn pfc_headroom_rows(rows: &[SourceHeadroomRow]) -> Result<BTreeMap<u64, u64>, CompileError> {
    let mut headroom = BTreeMap::new();
    for row in rows {
        if row.rate_bps == 0 || row.bytes == 0 || headroom.insert(row.rate_bps, row.bytes).is_some()
        {
            return Err(CompileError::Invalid(
                "`link.pfc.headroom_by_rate` needs one positive headroom per distinct positive rate"
                    .to_owned(),
            ));
        }
    }
    Ok(headroom)
}

/// `switch.ecn_by_rate`: one ECN ramp per distinct egress link rate, sharing the byte capacity.
fn ecn_rows(
    scenario_text: &str,
    rows: &[SourceEcnRow],
    capacity_bytes: u64,
) -> Result<BTreeMap<u64, EcnRampPolicy>, CompileError> {
    let mut policies = BTreeMap::new();
    for row in rows {
        let policy = ecn_ramp_policy(
            scenario_text,
            capacity_bytes,
            row.kmin_bytes,
            row.kmax_bytes,
            &row.pmax,
            "switch.ecn_by_rate",
        )?;
        if row.rate_bps == 0 || policies.insert(row.rate_bps, policy).is_some() {
            return Err(CompileError::Invalid(
                "`switch.ecn_by_rate` needs one row per distinct positive rate".to_owned(),
            ));
        }
    }
    Ok(policies)
}

/// One ECN ramp from its scenario keys: `pmax` is an exact decimal in `(0, 1]`, reduced to lowest
/// terms, and the policy must pass the executor's own check (`ecn_ramp_policy_check`).
fn ecn_ramp_policy(
    scenario_text: &str,
    capacity_bytes: u64,
    kmin_bytes: u64,
    kmax_bytes: u64,
    pmax: &ExactDecimal,
    label: &str,
) -> Result<EcnRampPolicy, CompileError> {
    let literal = exact_decimal_literal(scenario_text, pmax, label)?;
    let (pmax_numerator, pmax_denominator) = decimal_probability(literal)
        .map_err(|reason| CompileError::Invalid(format!("`{label}` {reason}")))?;
    let policy = EcnRampPolicy {
        capacity_bytes,
        kmin_bytes,
        kmax_bytes,
        pmax_numerator,
        pmax_denominator,
    };
    days_executor::ecn_ramp::ecn_ramp_policy_check(&policy)
        .map_err(|reason| CompileError::Invalid(format!("`{label}` {reason}")))?;
    Ok(policy)
}

/// A decimal literal in `(0, 1]` as an exact fraction in lowest terms (`0.2` is `1/5`), shared by
/// the scenario's `pmax` and SimAI.conf's `PMAX_MAP`.
pub(crate) fn decimal_probability(literal: &str) -> Result<(u64, u64), String> {
    let invalid = || format!("pmax must be a decimal in (0, 1], got `{}`", literal.trim());
    let parsed = parsed_decimal(literal, "pmax").map_err(|_| invalid())?;
    if parsed.negative || parsed.digits.chars().all(|digit| digit == '0') {
        return Err(invalid());
    }
    let digits = parsed.digits.parse::<u128>().map_err(|_| invalid())?;
    let (numerator, denominator) = if parsed.power >= 0 {
        let power = u32::try_from(parsed.power).map_err(|_| invalid())?;
        let scale = 10_u128.checked_pow(power).ok_or_else(invalid)?;
        (digits.checked_mul(scale).ok_or_else(invalid)?, 1)
    } else {
        let power = u32::try_from(parsed.power.unsigned_abs()).map_err(|_| invalid())?;
        (digits, 10_u128.checked_pow(power).ok_or_else(invalid)?)
    };
    if numerator > denominator {
        return Err(invalid());
    }
    let divisor = gcd_u128(numerator, denominator);
    let reduced = (numerator / divisor, denominator / divisor);
    Ok((
        u64::try_from(reduced.0).map_err(|_| invalid())?,
        u64::try_from(reduced.1).map_err(|_| invalid())?,
    ))
}

const fn gcd_u128(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

fn exact_pfc_array(values: Option<&[u64]>, field: &str) -> Result<[u64; 8], CompileError> {
    let values = values.ok_or_else(|| {
        CompileError::Invalid(format!(
            "`link.pfc.{field}` must contain exactly eight entries"
        ))
    })?;
    values.try_into().map_err(|_| {
        CompileError::Invalid(format!(
            "`link.pfc.{field}` must contain exactly eight entries"
        ))
    })
}

fn validated_weights(
    weights: Option<Vec<u64>>,
    discipline: &str,
) -> Result<Vec<u64>, CompileError> {
    let weights = weights.ok_or_else(|| {
        CompileError::Invalid(format!(
            "`switch.weights` must be provided for {discipline} scheduling"
        ))
    })?;
    if weights.is_empty() {
        return Err(CompileError::Invalid(format!(
            "`switch.weights` must contain at least one class for {discipline} scheduling"
        )));
    }
    if let Some(class) = weights.iter().position(|weight| *weight == 0) {
        return Err(CompileError::Invalid(format!(
            "`switch.weights[{class}]` must be positive for {discipline} scheduling"
        )));
    }
    Ok(weights)
}

fn parse_rate(scenario_text: &str, value: Option<&ExactDecimal>) -> Result<u64, CompileError> {
    let Some(value) = value else {
        return Err(CompileError::Unsupported(
            "unsupported link rate: `switch.port_rate` is missing; Days executor v1 requires a positive constant rate"
                .to_owned(),
        ));
    };

    let literal = exact_decimal_literal(scenario_text, value, "link rate")?;
    let rate = scaled_decimal_literal(literal, 1, "link rate")?;
    if rate == 0 {
        return Err(CompileError::Unsupported(
            "unsupported link rate: `switch.port_rate` is zero; Days executor v1 requires a positive constant rate"
                .to_owned(),
        ));
    }
    Ok(rate)
}

fn dcqcn_flow_error() -> CompileError {
    CompileError::Unsupported(
        r#"Use flow_type = "RoCE" with congestion_control = "dcqcn" instead of flow_type = "DCQCN"."#.to_owned(),
    )
}

fn validate_flow_type(flow_type: &str) -> Result<SourceFlowKind, CompileError> {
    match flow_type {
        "PacketDistribution" => Ok(SourceFlowKind::PacketDistribution),
        "TCP" => Ok(SourceFlowKind::Tcp),
        "DCQCN" => Err(dcqcn_flow_error()),
        "RoCE" => Ok(SourceFlowKind::Roce),
        _ => Err(CompileError::Unsupported(format!(
            "unsupported flow type `{flow_type}`; Days executor supports PacketDistribution, exact TCP Reno/CUBIC/DCTCP/BBR, and RoCE queue-pair traffic"
        ))),
    }
}

fn reject_flow_options(
    id: Option<u64>,
    starts_before: Option<&[u64]>,
    starts_after: Option<&[u64]>,
    priority: Option<u8>,
    routing: Option<&toml::Value>,
    path: Option<&[u64]>,
) -> Result<(), CompileError> {
    if id.is_some() {
        return Err(CompileError::Unsupported(
            "unsupported explicit flow IDs; scenario-local flow identity is derived from semantic flow keys"
                .to_owned(),
        ));
    }
    if starts_before.is_some_and(|dependencies| !dependencies.is_empty())
        || starts_after.is_some_and(|dependencies| !dependencies.is_empty())
    {
        return Err(CompileError::Unsupported(
            "unsupported inter-flow start dependencies: a flow starts by its own `initial_delay`, and collectives can wait with `after`"
                .to_owned(),
        ));
    }
    if priority.is_some_and(|priority| priority > 7) {
        return Err(CompileError::Invalid(
            "packet priority must be in IEEE 802.1Q range 0..=7".to_owned(),
        ));
    }
    if routing.is_some() || path.is_some() {
        return Err(CompileError::Unsupported(
            "unsupported source routing or explicit path selection: the paths of all flows come from `[routing]`"
                .to_owned(),
        ));
    }
    Ok(())
}

fn validate_explicit_flow(
    flow: SourceFlow,
    scenario_text: &str,
    roce_keys: &mut Vec<RoceTrafficKey>,
    trimming: bool,
) -> Result<ExplicitFlowKey, CompileError> {
    let flow_kind = validate_flow_type(&flow.flow_type)?;
    reject_flow_options(
        flow.flow_id,
        flow.starts_before.as_deref(),
        flow.starts_after.as_deref(),
        flow.priority,
        flow.routing.as_ref(),
        flow.path.as_deref(),
    )?;
    if flow.graph.len() != 1 {
        return Err(CompileError::Invalid(format!(
            "flow graph must contain exactly one source/target edge, got {}",
            flow.graph.len()
        )));
    }
    let (source, target) = flow.graph[0];
    if source == target {
        return Err(CompileError::Invalid(format!(
            "flow source and target must differ, got {source}"
        )));
    }
    let priority = flow.priority.unwrap_or(0);
    let traffic = validate_traffic(
        flow.traffic,
        flow_kind,
        priority,
        scenario_text,
        roce_keys,
        "flow.traffic",
        trimming,
    )?;
    Ok(ExplicitFlowKey {
        source,
        target,
        priority,
        traffic,
    })
}

fn validate_flow_set(
    flow_set: SourceFlowSet,
    scenario_text: &str,
    roce_keys: &mut Vec<RoceTrafficKey>,
    trimming: bool,
) -> Result<FlowSetKey, CompileError> {
    let flow_kind = validate_flow_type(&flow_set.flow_type)?;
    reject_flow_options(
        flow_set.first_flow_id,
        flow_set.starts_before.as_deref(),
        flow_set.starts_after.as_deref(),
        flow_set.priority,
        flow_set.routing.as_ref(),
        None,
    )?;
    let priority = flow_set.priority.unwrap_or(0);
    let traffic = validate_traffic(
        flow_set.traffic,
        flow_kind,
        priority,
        scenario_text,
        roce_keys,
        "flow_set.traffic",
        trimming,
    )?;
    Ok(FlowSetKey {
        flow_count: flow_set.flow_count,
        priority,
        traffic,
        pairing: validate_pairing(flow_set.pairing.as_deref())?,
    })
}

fn validate_pairing(pairing: Option<&str>) -> Result<PairingPolicy, CompileError> {
    match pairing {
        None | Some("Random") => Ok(PairingPolicy::Random),
        Some("SwitchOffsetHalf") => Ok(PairingPolicy::SwitchOffsetHalf),
        Some("SameSwitchNext") => Ok(PairingPolicy::SameSwitchNext),
        Some(unsupported) => Err(CompileError::Unsupported(format!(
            "unsupported flow-set pairing `{unsupported}`; Days supports Random, \
             SwitchOffsetHalf, and SameSwitchNext"
        ))),
    }
}

/// Parse the shared name once. Storing the tag leaves the set's rank vectors
/// in their original allocation, including partially filled vectors.
fn set_algorithm<'de, D: serde::Deserializer<'de>>(d: D) -> Result<CollectiveAlgorithm, D::Error> {
    collective_algorithm(&String::deserialize(d)?).map_err(serde::de::Error::custom)
}

fn collective_algorithm(name: &str) -> Result<CollectiveAlgorithm, CompileError> {
    match name {
        "RingAllReduce" => Ok(CollectiveAlgorithm::RingAllReduce),
        "TreeAllReduce" => Ok(CollectiveAlgorithm::TreeAllReduce),
        "RecursiveAllReduce" => Ok(CollectiveAlgorithm::RecursiveAllReduce),
        "RecursiveReduceScatter" => Ok(CollectiveAlgorithm::RecursiveReduceScatter),
        "RecursiveAllGather" => Ok(CollectiveAlgorithm::RecursiveAllGather),
        "HierarchicalAllReduce" => Ok(CollectiveAlgorithm::HierarchicalAllReduce),
        "AllGather" => Ok(CollectiveAlgorithm::AllGather),
        "ReduceScatter" => Ok(CollectiveAlgorithm::ReduceScatter),
        "AllToAll" => Ok(CollectiveAlgorithm::AllToAll),
        "SendRecv" => Ok(CollectiveAlgorithm::SendRecv),
        "Broadcast" => Ok(CollectiveAlgorithm::Broadcast),
        "NvlsAllReduce" => Ok(CollectiveAlgorithm::NvlsAllReduce),
        unsupported => Err(CompileError::Unsupported(format!(
            "unsupported collective algorithm `{unsupported}`; Days supports RingAllReduce, TreeAllReduce, HierarchicalAllReduce, RecursiveAllReduce, RecursiveReduceScatter, RecursiveAllGather, AllGather, ReduceScatter, AllToAll, Broadcast, NvlsAllReduce and SendRecv"
        ))),
    }
}

/// Collectives run over a reliable transport, TCP or RoCE queue pairs: a stage completes when its
/// last byte is acknowledged, which fixed-rate streams cannot report.
fn validate_collective_transport(flow_type: Option<&str>) -> Result<SourceFlowKind, CompileError> {
    match flow_type {
        Some("TCP") => Ok(SourceFlowKind::Tcp),
        Some("RoCE") => Ok(SourceFlowKind::Roce),
        Some("DCQCN") => Err(dcqcn_flow_error()),
        Some(unsupported) => Err(CompileError::Unsupported(format!(
            "unsupported collective flow type `{unsupported}`; collectives require a reliable transport, flow_type = \"TCP\" or \"RoCE\""
        ))),
        None => Err(CompileError::Unsupported(
            "collective flow_type is missing; collectives require a reliable transport, flow_type = \"TCP\" or \"RoCE\""
                .to_owned(),
        )),
    }
}

#[allow(clippy::too_many_arguments)]
fn collective_key(
    algorithm: CollectiveAlgorithm,
    flow_type: Option<&str>,
    flow_count: u64,
    sources: Option<Vec<u64>>,
    sinks: Option<Vec<u64>>,
    priority: Option<u8>,
    has_flow_id: bool,
    routing: Option<&serde::de::IgnoredAny>,
    paths: Option<&[Vec<u64>]>,
    graph: Option<&[(u64, u64)]>,
    traffic: SourceTraffic,
    has_channels: bool,
    scenario_text: &str,
    roce_keys: &mut Vec<RoceTrafficKey>,
    source_table: &str,
    trimming: bool,
) -> Result<CollectiveKey, CompileError> {
    let flow_kind = validate_collective_transport(flow_type)?;
    if has_flow_id {
        return Err(CompileError::Unsupported(
            "unsupported explicit collective flow IDs; scenario-local flow identity is derived from the collective stage key"
                .to_owned(),
        ));
    }
    if routing.is_some() || paths.is_some_and(|paths| !paths.is_empty()) {
        return Err(CompileError::Unsupported(
            "unsupported collective source routing or explicit paths: the paths of all flows come from `[routing]`"
                .to_owned(),
        ));
    }
    if graph.is_some_and(|graph| !graph.is_empty()) {
        return Err(CompileError::Unsupported(
            "unsupported collective graph. Specify rank order in `sources` and use `sinks` only for rings without explicit channels"
                .to_owned(),
        ));
    }
    if priority.is_some_and(|priority| priority > 7) {
        return Err(CompileError::Invalid(
            "collective priority must be in IEEE 802.1Q range 0..=7".to_owned(),
        ));
    }
    admission::endpoints(
        algorithm,
        flow_count,
        sources.as_deref(),
        sinks.as_deref(),
        has_channels,
    )
    .map_err(|refusal| {
        admission_error(
            refusal,
            (algorithm, flow_count),
            (sources.as_deref(), sinks.as_deref()),
        )
    })?;
    // A RoCE collective records its key with the flows', so its stage queue pairs lower with
    // their `[collective.traffic.roce]` configuration and hash its content into their seeds.
    let traffic = validate_traffic(
        traffic,
        flow_kind,
        priority.unwrap_or(0),
        scenario_text,
        roce_keys,
        source_table,
        trimming,
    )?;
    if let TrafficKind::Roce(ordinal) = traffic.kind {
        if matches!(
            roce_key(roce_keys, ordinal).control,
            RoceControlKey::Swift(_)
        ) {
            return Err(CompileError::Unsupported(
                "Swift collective stages are not supported; use Swift on explicit flows or flow sets"
                    .to_owned(),
            ));
        }
    }
    let total_bytes = match traffic.termination {
        Termination::Bytes(total) => total,
        Termination::DurationNs(_) => 0,
    };
    admission::key(
        (algorithm, flow_count),
        (sources.unwrap_or_default(), sinks.unwrap_or_default()),
        priority.unwrap_or(0),
        traffic,
    )
    .map_err(|refusal| match refusal {
        admission::Rejection::Duration => CompileError::Unsupported(
            "unsupported duration-terminated collective traffic. Set `size` to an exact byte count"
                .to_owned(),
        ),
        _ => CompileError::Invalid(format!(
            "RingAllReduce byte size {total_bytes} must be at least flow_count {flow_count}"
        )),
    })
}

/// The message of an endpoint refusal ([`admission::endpoints`]).
fn admission_error(
    refusal: admission::Rejection,
    (algorithm, flow_count): (CollectiveAlgorithm, u64),
    (sources, sinks): (Option<&[u64]>, Option<&[u64]>),
) -> CompileError {
    use admission::Rejection;
    CompileError::Invalid(match refusal {
        Rejection::Count => match algorithm {
            CollectiveAlgorithm::RingAllReduce => {
                "RingAllReduce flow_count must be at least 2".to_owned()
            }
            CollectiveAlgorithm::TreeAllReduce => {
                "TreeAllReduce flow_count must be at least 2".to_owned()
            }
            CollectiveAlgorithm::SendRecv => {
                "SendRecv flow_count must be 2: sources = [sender, receiver]".to_owned()
            }
            other => format!("{other:?} flow_count must be at least 1"),
        },
        Rejection::EmptyList => "collective endpoint lists must be nonempty".into(),
        Rejection::Sinks => format!("{algorithm:?} takes `sources` only: no `sinks`"),
        Rejection::SendRecvSources => "SendRecv requires sources = [sender, receiver]".to_owned(),
        Rejection::SourcesCount => {
            format!("collective sources must contain flow_count={flow_count} entries")
        }
        Rejection::ChannelEndpoints => {
            format!("ring channels take flow_count={flow_count} `sources` and no `sinks`")
        }
        Rejection::BothOrNeither => {
            "collective sources and sinks must either both be provided or both be omitted"
                .to_owned()
        }
        Rejection::EachCount => format!(
            "collective sources and sinks must each contain flow_count={flow_count} entries"
        ),
        Rejection::RingNext(rank) => {
            let (sources, sinks) = (sources.unwrap_or_default(), sinks.unwrap_or_default());
            format!(
                "collective ring-next mismatch at rank {rank}: sink {} must equal next source {}",
                sinks[rank],
                sources[(rank + 1) % sources.len()]
            )
        }
        other => unreachable!("endpoint admission refuses only endpoints, not {other:?}"),
    })
}

/// The library calls of collective admission over the configured hosts.
struct AdmissionTools<'a> {
    hosts: &'a BTreeSet<u64>,
}

impl admission::Tools for AdmissionTools<'_> {
    fn sorted(&self, hosts: &[u64]) -> Vec<u64> {
        let mut sorted = hosts.to_vec();
        sorted.sort_unstable();
        sorted
    }

    fn seeded(
        &self,
        seeded: &SeededAllToAll,
        n: u64,
        total: u64,
    ) -> Result<(), admission::SeededRejection> {
        seeded.admission(n, total).map_err(|refusal| match refusal {
            Inadmissible::Experts => admission::SeededRejection::Experts,
            Inadmissible::Choices => admission::SeededRejection::Choices,
            Inadmissible::Size => admission::SeededRejection::Size,
        })
    }

    fn host_count(&self) -> u64 {
        self.hosts.len() as u64
    }

    fn hosts(&self) -> Vec<u64> {
        self.hosts.iter().copied().collect()
    }

    fn is_host(&self, host: u64) -> bool {
        self.hosts.contains(&host)
    }

    fn distinct(&self, hosts: &[u64]) -> bool {
        hosts.iter().collect::<BTreeSet<_>>().len() == hosts.len()
    }
}

/// No hosts: shaping reads only `sorted` and `seeded`.
static NO_HOSTS: BTreeSet<u64> = BTreeSet::new();

/// Attach ring channels, chunk policy and seeded all-to-all sizes, and require at least one byte
/// per message ([`admission::shape`]). The AICB adapter applies SimAI's size clamps and skips
/// empty rings.
fn shape_collective(
    key: &mut CollectiveKey,
    channels: Option<Vec<Vec<u64>>>,
    chunk: Option<&str>,
    seeded: Option<SeededAllToAll>,
) -> Result<(), CompileError> {
    let algorithm = key.algorithm;
    let n = key.flow_count;
    let total_bytes = stages::total_bytes(key);
    let declared = chunk.map(|chunk| match chunk {
        "EqualRemainderLast" => admission::DeclaredChunk::EqualRemainderLast,
        "UniformFloor" => admission::DeclaredChunk::UniformFloor,
        _ => admission::DeclaredChunk::Other,
    });
    let experts = seeded.map(|seeded| (seeded.experts, seeded.topk));
    let tools = AdmissionTools { hosts: &NO_HOSTS };
    admission::shape(key, channels, declared, seeded, &tools).map_err(|refusal| {
        use admission::Rejection;
        let message = match refusal {
            Rejection::TooFewBytes => {
                let transport = if matches!(key.traffic.kind, TrafficKind::Roce(_)) {
                    "RoCE"
                } else {
                    "TCP"
                };
                format!("{transport} collective byte size {total_bytes} must be at least flow_count {n}")
            }
            Rejection::Chunk => {
                return CompileError::Unsupported(format!(
                    "unsupported {algorithm:?} chunk policy `{}`; rings take EqualRemainderLast or UniformFloor, an all-to-all UniformFloor",
                    chunk.unwrap_or_default()
                ));
            }
            Rejection::NotRing => format!("{algorithm:?} has no ring channels"),
            Rejection::ChannelSources => {
                "ring channels take `sources` (the ranks in order) and no `sinks`".to_owned()
            }
            Rejection::NoRing => "`channels` lists no ring".to_owned(),
            Rejection::ChannelMembers => {
                "every ring channel must order exactly the collective's sources".to_owned()
            }
            Rejection::SeveralChannels => {
                "a collective of several ring channels requires chunk = \"UniformFloor\"".to_owned()
            }
            Rejection::SeededAlgorithm => {
                "`[collective.alltoall]` sizes apply to an AllToAll only".to_owned()
            }
            Rejection::Seeded(refusal) => {
                let (experts, topk) = experts.unwrap_or_default();
                match refusal {
                    admission::SeededRejection::Experts => format!(
                        "all-to-all experts {experts} must be a positive multiple of the {n} ranks"
                    ),
                    admission::SeededRejection::Choices => {
                        format!("all-to-all topk {topk} exceeds the {experts} distinct experts")
                    }
                    admission::SeededRejection::Size => format!(
                        "a seeded all-to-all's size {total_bytes} must equal tokens x topk x bytes_per_copy"
                    ),
                }
            }
            Rejection::EmptyMessage => format!(
                "{algorithm:?} of {total_bytes} bytes over {n} ranks and {} channels sends empty messages; every message must carry a byte",
                admission::channel_count(key)
            ),
            other => unreachable!("shaping refuses only shapes, not {other:?}"),
        };
        CompileError::Invalid(message)
    })
}

fn validate_compute(source: SourceCompute) -> Result<ComputeKey, CompileError> {
    if source.duration_ns == 0 {
        return Err(CompileError::Invalid(format!(
            "compute `{}` duration_ns must be positive",
            source.name
        )));
    }
    if source.hosts.is_empty() {
        return Err(CompileError::Invalid(format!(
            "compute `{}` must list at least one host",
            source.name
        )));
    }
    if source.hosts.iter().collect::<BTreeSet<_>>().len() != source.hosts.len() {
        return Err(CompileError::Invalid(format!(
            "compute `{}` hosts must be unique",
            source.name
        )));
    }
    u32::try_from(source.hosts.len()).map_err(|_| {
        CompileError::Invalid(format!("compute `{}` group size exceeds u32", source.name))
    })?;
    Ok(ComputeKey {
        name: source.name,
        hosts: source.hosts,
        duration_ns: source.duration_ns,
        after: source.after,
    })
}

fn validate_collective(
    source: SourceCollective,
    scenario_text: &str,
    roce_keys: &mut Vec<RoceTrafficKey>,
    trimming: bool,
) -> Result<CollectiveKey, CompileError> {
    let (name, after) = (source.name, source.after);
    let (channels, chunk, alltoall) = (source.channels, source.chunk, source.alltoall);
    let issue_ordinal = source.issue_ordinal;
    let algorithm = collective_algorithm(&source.collective_type)?;
    let rendezvous =
        rendezvous::options(source.rendezvous.as_deref(), algorithm, source.flow_count)?;
    let mut key = collective_key(
        algorithm,
        source.flow_type.as_deref(),
        source.flow_count,
        source.sources,
        source.sinks,
        source.priority,
        source.has_flow_id,
        source.routing.as_ref(),
        source.paths.as_deref(),
        source.graph.as_deref(),
        source.traffic,
        channels.is_some(),
        scenario_text,
        roce_keys,
        "collective.traffic",
        trimming,
    )?;
    key.name = name;
    key.after = after;
    key.rendezvous = rendezvous.map(Box::new);
    key.issue_order = issue_ordinal_key(issue_ordinal)?;
    let seeded = alltoall
        .map(|table| seeded_all_to_all(*table))
        .transpose()?;
    if source.root_rank.is_some() && key.algorithm != CollectiveAlgorithm::Broadcast {
        return Err(CompileError::Invalid("root_rank requires Broadcast".into()));
    }
    nvls::options(
        key.algorithm,
        source.nvls_heads.as_deref(),
        source.nvls_chunk_bytes,
        source.reduce_ns,
    )?;
    if matches!(
        key.algorithm,
        CollectiveAlgorithm::Broadcast | CollectiveAlgorithm::NvlsAllReduce
    ) {
        if chunk.is_some()
            || seeded.is_some()
            || source.tree_channels.is_some()
            || source.dimensions.is_some()
        {
            return Err(CompileError::Invalid(format!(
                "{:?} takes no chunk, alltoall, dimensions or tree_channels",
                key.algorithm
            )));
        }
        // The witness stores only the list of names. Use those same names
        // for tie-breaking and duplicate ordinals, independent of TOML syntax.
        key.after = match key.after {
            Some(AfterGroups::Many(names)) if names.len() <= 1 => {
                names.into_vec().pop().map(AfterGroups::One)
            }
            other => other,
        };
        if key.algorithm == CollectiveAlgorithm::Broadcast {
            broadcast::shape(&mut key, source.root_rank, channels)?;
        } else {
            if channels.is_some() {
                return Err(CompileError::Invalid(
                    "NvlsAllReduce takes nvls_heads instead of channels".into(),
                ));
            }
            nvls::shape(
                &mut key,
                source.nvls_heads.unwrap().into_vec(),
                source.nvls_chunk_bytes.unwrap(),
                source.reduce_ns.unwrap(),
            )?;
        }
    } else if key.algorithm == CollectiveAlgorithm::HierarchicalAllReduce {
        if channels.is_some()
            || chunk.is_some()
            || seeded.is_some()
            || source.tree_channels.is_some()
        {
            return Err(CompileError::Invalid(
                "HierarchicalAllReduce takes dimensions and no channels, tree_channels, chunk or alltoall".into(),
            ));
        }
        hierarchy::shape(&mut key, source.dimensions)?;
    } else if source.dimensions.is_some() {
        return Err(CompileError::Invalid(
            "dimensions requires HierarchicalAllReduce".into(),
        ));
    } else if key.algorithm == CollectiveAlgorithm::TreeAllReduce {
        if channels.is_some() || chunk.is_some() || seeded.is_some() {
            return Err(CompileError::Invalid(
                "TreeAllReduce takes tree_channels and no channels, chunk or alltoall".into(),
            ));
        }
        trees::shape(
            &mut key,
            source.tree_channels.map_or(2, std::num::NonZeroU32::get),
        )?;
    } else {
        if source.tree_channels.is_some() {
            return Err(CompileError::Invalid(
                "tree_channels requires TreeAllReduce".into(),
            ));
        }
        if days_executor::recursive::selected(key.algorithm) {
            if channels.is_some() || chunk.is_some() || seeded.is_some() {
                return Err(CompileError::Invalid(format!(
                    "{:?} takes no channels, chunk or alltoall",
                    key.algorithm
                )));
            }
            recursive::shape(&mut key)?;
        } else {
            shape_collective(&mut key, channels, chunk.as_deref(), seeded)?;
        }
    }
    Ok(key)
}

/// Encode an optional, zero-based issue ordinal in one sortable word.
fn issue_ordinal_key(ordinal: Option<u64>) -> Result<u32, CompileError> {
    let Some(ordinal) = ordinal else {
        return Ok(0);
    };
    ordinal
        .checked_add(1)
        .and_then(|value| u32::try_from(value).ok())
        .ok_or_else(|| {
            CompileError::Invalid(format!(
                "collective issue_ordinal {ordinal} is above {}",
                u32::MAX - 1
            ))
        })
}

/// A `[collective.alltoall]` table's seeded matrix.
fn seeded_all_to_all(source: SourceAllToAll) -> Result<SeededAllToAll, CompileError> {
    let skew = match source.skew.as_deref() {
        None | Some("Zipf1") => RoutingSkew::Zipf1,
        Some("Uniform") => RoutingSkew::Uniform,
        Some(other) => {
            return Err(CompileError::Unsupported(format!(
                "unsupported all-to-all routing skew `{other}`; Days draws Zipf1 or Uniform"
            )));
        }
    };
    Ok(SeededAllToAll {
        seed: source.seed,
        matrix: source.matrix,
        group: source.group,
        transpose: source.transpose,
        experts: source.experts,
        topk: source.topk,
        tokens: source.tokens,
        bytes_per_copy: source.bytes_per_copy,
        skew,
    })
}

/// The collectives and compute groups of a typed workload, validated as their TOML rendering
/// would be: operation `i` is the stage group `@i`.
fn workload_keys(
    workload: &super::workload::Workload,
    roce_keys: &mut Vec<RoceTrafficKey>,
    streams: &mut BTreeMap<String, u32>,
    trimming: bool,
) -> Result<(Vec<CollectiveKey>, Vec<ComputeKey>), CompileError> {
    let transports = workload
        .transports
        .iter()
        .map(|transport| {
            validate_collective_transport(Some(&transport.flow_type))?;
            toml::from_str::<SourceTraffic>(&transport.traffic)
                .map(|traffic| (transport, traffic))
                .map_err(CompileError::from)
        })
        .collect::<Result<Vec<_>, _>>()?;
    declare::workload(
        workload,
        &mut Operations {
            trimming,
            transports: &transports,
            roce_keys,
            streams,
        },
    )
    .map_err(|refusal| match refusal {
        declare::Undeclared::Group(index) => {
            CompileError::Invalid(format!("workload operation {index} names an unknown group"))
        }
        declare::Undeclared::After(index, after) => CompileError::Invalid(format!(
            "workload operation {index} follows unknown operation {after}"
        )),
        declare::Undeclared::Declaration(error) => error,
    })
}

/// A typed workload's declarations, validated as their TOML rendering would be
/// ([`declare::Declare`]).
struct Operations<'a, 'b> {
    trimming: bool,
    transports: &'b [(&'b super::workload::Transport, SourceTraffic)],
    roce_keys: &'a mut Vec<RoceTrafficKey>,
    streams: &'a mut BTreeMap<String, u32>,
}

impl declare::Declare<CompileError> for Operations<'_, '_> {
    fn name(&self, index: usize) -> String {
        format!("@{index}")
    }

    fn boxed(&self, names: Vec<String>) -> Box<[String]> {
        names.into_boxed_slice()
    }

    fn stream(&mut self, name: String, stream: u32) {
        self.streams.insert(name, stream);
    }

    fn compute(
        &mut self,
        name: String,
        hosts: Vec<u64>,
        duration_ns: u64,
        after: Option<AfterGroups>,
    ) -> Result<ComputeKey, CompileError> {
        validate_compute(SourceCompute {
            name,
            hosts,
            duration_ns,
            after,
            stream: None,
        })
    }

    fn collective(
        &mut self,
        (name, hosts, sinks): (String, Vec<u64>, Option<Vec<u64>>),
        after: Option<AfterGroups>,
        chunk: Option<bool>,
        collective: &super::workload::Collective,
    ) -> Result<CollectiveKey, CompileError> {
        let (transport, template) = self.transports.get(collective.transport).ok_or_else(|| {
            // `name` is `@` and the operation's index.
            CompileError::Invalid(format!(
                "workload operation {} names an unknown transport",
                &name[1..]
            ))
        })?;
        let mut traffic = template.clone();
        traffic.size = Some(collective.bytes);
        let mut key = collective_key(
            collective_algorithm(collective.algorithm.collective_type())?,
            Some(transport.flow_type.as_str()),
            hosts.len() as u64,
            Some(hosts),
            sinks,
            Some(transport.priority),
            false,
            None,
            None,
            None,
            traffic,
            collective.channels.is_some(),
            &transport.traffic,
            self.roce_keys,
            "workload.traffic",
            self.trimming,
        )?;
        key.name = Some(name);
        key.after = after;
        key.issue_order = issue_ordinal_key(collective.issue_ordinal)?;
        key.rendezvous = rendezvous::options(
            collective.rendezvous.as_deref(),
            key.algorithm,
            key.flow_count,
        )?
        .map(Box::new);
        let chunk = chunk.map(|uniform_floor| {
            if uniform_floor {
                "UniformFloor"
            } else {
                "EqualRemainderLast"
            }
        });
        shape_collective(
            &mut key,
            collective.channels.clone(),
            chunk,
            collective.seeded,
        )?;
        Ok(key)
    }
}

fn expand_collective_set(
    source: SourceCollectiveSet,
    scenario_text: &str,
    roce_keys: &mut Vec<RoceTrafficKey>,
    collectives: &mut Vec<CollectiveKey>,
    trimming: bool,
) -> Result<(), CompileError> {
    let algorithm = source.collective_type;
    let rendezvous =
        rendezvous::options(source.rendezvous.as_deref(), algorithm, source.flow_count)?;
    nvls::options(
        algorithm,
        source.nvls_heads.as_deref(),
        source.nvls_chunk_bytes,
        source.reduce_ns,
    )?;
    if source.root_rank.is_some() != (algorithm == CollectiveAlgorithm::Broadcast) {
        return Err(CompileError::Invalid(
            "root_rank is required for Broadcast and only for Broadcast".into(),
        ));
    }
    if source.dimensions.is_some() != (algorithm == CollectiveAlgorithm::HierarchicalAllReduce) {
        return Err(CompileError::Invalid(
            "dimensions is required for HierarchicalAllReduce and only for HierarchicalAllReduce"
                .into(),
        ));
    }
    let flow_kind = validate_collective_transport(source.flow_type.as_deref())?;
    let count = usize::try_from(source.collective_count).map_err(|_| {
        CompileError::Invalid("collective_count exceeds the platform index domain".to_owned())
    })?;
    let mut source = source;
    if !declare::rows_fit(count, &source.sources, &source.sinks) {
        return Err(CompileError::Invalid(format!(
            "collective_set sources and sinks must each contain collective_count={} entries",
            source.collective_count
        )));
    }
    if count == 0 {
        // With no member, the broadcast shape check cannot validate the root.
        if source
            .root_rank
            .is_some_and(|r| u64::from(r.get()) > source.flow_count)
        {
            return Err(CompileError::Invalid(
                "Broadcast root_rank must be less than flow_count".into(),
            ));
        }
        if let Some(heads) = &source.nvls_heads {
            if !days_executor::nvls::fits(
                source.flow_count,
                source.traffic.size.unwrap_or(0),
                heads.len() as u64,
                source.nvls_chunk_bytes.unwrap().get(),
                source.reduce_ns.unwrap().get(),
            ) || heads.iter().any(|&h| u64::from(h) >= source.flow_count)
                || heads.iter().collect::<BTreeSet<_>>().len() != heads.len()
            {
                return Err(CompileError::Invalid(
                    "invalid NVLS head or geometry in empty collective_set".into(),
                ));
            }
        }
        // No member will check the traffic. Do not intern a key for absent work.
        validate_traffic(
            source.traffic,
            flow_kind,
            source.priority.unwrap_or(0),
            scenario_text,
            &mut Vec::new(),
            "collective_set.traffic",
            trimming,
        )?;
        return Ok(());
    }
    // Reserve the actual output before expansion. Omitted endpoint rows cost no storage.
    collectives.try_reserve(count).map_err(|error| {
        CompileError::Invalid(format!("collective_set expansion is too large: {error}"))
    })?;
    let mut sources = source.sources.take().into_iter().flatten();
    let mut sinks = source.sinks.take().into_iter().flatten();
    let mut members = SetMembers {
        trimming,
        rendezvous,
        source: &source,
        scenario_text,
        roce_keys,
    };
    declare::members(count, (&mut sources, &mut sinks), &mut members, collectives)
}

/// A collective set's members, validated as the same `[[collective]]` table would be
/// ([`declare::Members`]).
struct SetMembers<'a, 'b> {
    trimming: bool,
    rendezvous: Option<rendezvous::Config>,
    source: &'b SourceCollectiveSet,
    scenario_text: &'b str,
    roce_keys: &'a mut Vec<RoceTrafficKey>,
}

impl declare::Members<CompileError> for SetMembers<'_, '_> {
    fn member(
        &mut self,
        sources: Option<Vec<u64>>,
        sinks: Option<Vec<u64>>,
    ) -> Result<CollectiveKey, CompileError> {
        let source = self.source;
        let mut key = collective_key(
            source.collective_type,
            source.flow_type.as_deref(),
            source.flow_count,
            sources,
            sinks,
            source.priority,
            source.has_flow_id,
            source.routing.as_ref(),
            None,
            None,
            source.traffic.clone(),
            false,
            self.scenario_text,
            self.roce_keys,
            "collective_set.traffic",
            self.trimming,
        )?;
        key.rendezvous = self.rendezvous.map(Box::new);
        // Each member is shaped as the same `[[collective]]` block without `channels`, `chunk`
        // or `[collective.alltoall]` is (an all-to-all's UniformFloor chunk, a ring's
        // EqualRemainderLast), which a set cannot declare.
        if key.algorithm == CollectiveAlgorithm::TreeAllReduce {
            trees::shape(&mut key, 2)?;
        } else if key.algorithm == CollectiveAlgorithm::HierarchicalAllReduce {
            hierarchy::shape(&mut key, source.dimensions)?;
        } else if key.algorithm == CollectiveAlgorithm::Broadcast {
            broadcast::shape(&mut key, source.root_rank, None)?;
        } else if key.algorithm == CollectiveAlgorithm::NvlsAllReduce {
            nvls::shape(
                &mut key,
                source.nvls_heads.as_deref().unwrap().to_vec(),
                source.nvls_chunk_bytes.unwrap(),
                source.reduce_ns.unwrap(),
            )?;
        } else if days_executor::recursive::selected(key.algorithm) {
            recursive::shape(&mut key)?;
        } else {
            shape_collective(&mut key, None, None, None)?;
        }
        Ok(key)
    }
}

impl declare::Rows for std::iter::Flatten<std::option::IntoIter<Vec<Vec<u64>>>> {
    fn next(&mut self) -> Option<Vec<u64>> {
        Iterator::next(self)
    }
}

/// Parse the queue pair's controller and the pacing interval used in its flow key.
fn dcqcn_traffic_key(
    dcqcn: &SourceDcqcn,
    feedback_priority: u8,
    packet_size_bytes: u64,
    scenario_text: &str,
) -> Result<DcqcnTrafficKey, CompileError> {
    for (present, key, reason) in [
        (
            dcqcn.mi_factor.is_some(),
            "mi_factor",
            "the Mellanox-form cut is alpha / 2",
        ),
        (
            dcqcn.rtt_ns.is_some(),
            "rtt_ns",
            "the rate-increase timer is `rp_timer_ns`",
        ),
        (
            dcqcn.increase_byte_threshold.is_some(),
            "increase_byte_threshold",
            "the Mellanox form has no byte counter",
        ),
    ] {
        if present {
            return Err(CompileError::Unsupported(format!(
                "unsupported paper-form DCQCN key `{key}` ({reason}). See https://days.sh/docs/transport/dcqcn"
            )));
        }
    }
    let gbps = |value: Option<&ExactDecimal>, default: &str, label: &str| {
        optional_scaled_decimal(scenario_text, value, default, 1_000_000_000, label)
    };
    let nanoseconds = |value: Option<&ExactDecimal>, default: &str, label: &str| {
        optional_scaled_decimal(scenario_text, value, default, 1, label)
    };
    let maximum_rate_bps = scaled_decimal(
        scenario_text,
        &dcqcn.max_rate_gbps,
        1_000_000_000,
        "DCQCN maximum rate",
    )?;
    let g_literal = match dcqcn.g.as_ref() {
        Some(value) => exact_decimal_literal(scenario_text, value, "DCQCN g")?,
        None => "0.00390625",
    };
    let mut key = DcqcnTrafficKey {
        initial_rate_bps: match dcqcn.rate_gbps.as_ref() {
            Some(value) => scaled_decimal(scenario_text, value, 1_000_000_000, "DCQCN rate")?,
            None => maximum_rate_bps,
        },
        minimum_rate_bps: gbps(dcqcn.min_rate_gbps.as_ref(), "0.1", "DCQCN minimum rate")?,
        maximum_rate_bps,
        additive_rate_bps: gbps(dcqcn.ai_rate_gbps.as_ref(), "0.05", "DCQCN additive rate")?,
        hyper_rate_bps: gbps(dcqcn.hai_rate_gbps.as_ref(), "0.1", "DCQCN hyper rate")?,
        g_q63: q63_decimal_literal(g_literal, "DCQCN g")?,
        alpha_interval_ns: nanoseconds(
            dcqcn.alpha_resume_interval_ns.as_ref(),
            "1000",
            "DCQCN alpha resume interval ns",
        )?,
        decrease_interval_ns: nanoseconds(
            dcqcn.rate_decrease_interval_ns.as_ref(),
            "4000",
            "DCQCN rate decrease interval ns",
        )?,
        increase_interval_ns: nanoseconds(
            dcqcn.rp_timer_ns.as_ref(),
            "900000",
            "DCQCN rp timer ns",
        )?,
        fast_recovery_steps: dcqcn.fast_recovery_times.unwrap_or(1),
        clamp_target_rate: KeyFlag(dcqcn.clamp_target_rate.unwrap_or(false)),
        pacing_interval_ns: 0,
        feedback_priority,
    };
    dcqcn_controller_config(key)
        .validate()
        .map_err(|error| CompileError::Invalid(error.to_string()))?;
    key.pacing_interval_ns = hpcc::pacing_interval_ns(packet_size_bytes, maximum_rate_bps)
        .ok_or_else(|| {
            CompileError::Invalid(
                "RoCE packet time at the DCQCN maximum rate exceeds u64".to_owned(),
            )
        })?;
    Ok(key)
}

impl DcqcnTrafficKey {
    /// All 14 ECMP seed words, including the fixed zero at position 12.
    const fn seed_words(self) -> [u64; 14] {
        [
            self.initial_rate_bps,
            self.minimum_rate_bps,
            self.maximum_rate_bps,
            self.additive_rate_bps,
            self.hyper_rate_bps,
            self.g_q63,
            self.alpha_interval_ns,
            self.decrease_interval_ns,
            self.increase_interval_ns,
            self.fast_recovery_steps as u64,
            self.clamp_target_rate.0 as u64,
            0,
            self.pacing_interval_ns,
            self.feedback_priority as u64,
        ]
    }
}

/// The controller configuration a lowered DCQCN key names.
const fn dcqcn_controller_config(key: DcqcnTrafficKey) -> DcqcnControllerConfig {
    DcqcnControllerConfig {
        initial_rate_bps: key.initial_rate_bps,
        minimum_rate_bps: key.minimum_rate_bps,
        maximum_rate_bps: key.maximum_rate_bps,
        additive_rate_bps: key.additive_rate_bps,
        hyper_rate_bps: key.hyper_rate_bps,
        g_q63: key.g_q63,
        alpha_interval_ns: key.alpha_interval_ns,
        decrease_interval_ns: key.decrease_interval_ns,
        increase_interval_ns: key.increase_interval_ns,
        fast_recovery_steps: key.fast_recovery_steps,
        clamp_target_rate: key.clamp_target_rate.0,
    }
}

/// Convert an exact decimal in `[0, 1]` to Q63 using integer arithmetic and ties-to-even rounding.
/// One maps to `2^63`. Multiples of `2^-63` are exact and the maximum error is `2^-64`. Accept at
/// most 19 significant digits and 38 fractional places.
fn q63_decimal_literal(literal: &str, label: &str) -> Result<u64, CompileError> {
    let literal = literal.trim();
    let parsed = parsed_decimal(literal, label)?;
    let out_of_range = || CompileError::Invalid(format!("{label} must be in 0..=1, got {literal}"));
    if parsed.negative && parsed.digits != "0" {
        return Err(out_of_range());
    }
    if parsed.digits == "0" {
        return Ok(0);
    }
    if parsed.digits.len() > 19 || parsed.power < -38 {
        return Err(CompileError::Unsupported(format!(
            "unsupported {label} `{literal}`; at most 19 significant digits and 38 decimal places"
        )));
    }
    let digits = parsed.digits.parse::<u128>().map_err(|_| out_of_range())?;
    let (numerator, denominator) = if parsed.power >= 0 {
        let scale = 10_u128
            .checked_pow(u32::try_from(parsed.power).map_err(|_| out_of_range())?)
            .ok_or_else(out_of_range)?;
        (digits.checked_mul(scale).ok_or_else(out_of_range)?, 1_u128)
    } else {
        (digits, 10_u128.pow(parsed.power.unsigned_abs() as u32))
    };
    if numerator > denominator {
        return Err(out_of_range());
    }
    // numerator <= denominator <= 10^38 < 2^127: binary long division stays within u128.
    long_q63(numerator, denominator).ok_or_else(out_of_range)
}

/// `round_half_even(numerator * 2^63 / denominator)` for `numerator <= denominator`, by binary long
/// division (exact for any `denominator < 2^127`).
fn long_q63(numerator: u128, denominator: u128) -> Option<u64> {
    let mut quotient: u128 = numerator / denominator;
    let mut rest = numerator % denominator;
    for _ in 0..63 {
        rest <<= 1;
        quotient <<= 1;
        if rest >= denominator {
            rest -= denominator;
            quotient |= 1;
        }
    }
    // Round half to even on the remainder.
    let twice = rest << 1;
    if twice > denominator || twice == denominator && quotient & 1 == 1 {
        quotient += 1;
    }
    u64::try_from(quotient).ok().filter(|&q| q <= 1 << 63)
}

/// Convert an exact decimal in `[0, max_q16 / 2^16]` to Q16.16 using integer arithmetic and
/// ties-to-even rounding. Multiples of `2^-16` are exact.
fn q16_decimal_literal(literal: &str, max_q16: u64, label: &str) -> Result<u64, CompileError> {
    let literal = literal.trim();
    let parsed = parsed_decimal(literal, label)?;
    let out_of_range =
        || CompileError::Invalid(format!("{label} is out of range for Q16.16, got {literal}"));
    if parsed.negative {
        return Err(out_of_range());
    }
    if parsed.digits == "0" {
        return Ok(0);
    }
    if parsed.digits.len() > 19 || parsed.power < -38 {
        return Err(CompileError::Invalid(format!(
            "{label} `{literal}` exceeds the exact decimal precision supported for Q16.16"
        )));
    }
    let digits = parsed.digits.parse::<u128>().map_err(|_| out_of_range())?;
    let (numerator, denominator) = if parsed.power >= 0 {
        let scale = 10_u128
            .checked_pow(u32::try_from(parsed.power).map_err(|_| out_of_range())?)
            .ok_or_else(out_of_range)?;
        (digits.checked_mul(scale).ok_or_else(out_of_range)?, 1_u128)
    } else {
        (digits, 10_u128.pow(parsed.power.unsigned_abs() as u32))
    };
    let mut quotient: u128 = numerator / denominator;
    let mut rest = numerator % denominator;
    for _ in 0..16 {
        rest <<= 1;
        quotient <<= 1;
        if rest >= denominator {
            rest -= denominator;
            quotient |= 1;
        }
    }
    let twice = rest << 1;
    if twice > denominator || twice == denominator && quotient & 1 == 1 {
        quotient += 1;
    }
    let value = u64::try_from(quotient).map_err(|_| out_of_range())?;
    if value > max_q16 {
        return Err(out_of_range());
    }
    Ok(value)
}

fn swift_traffic_key(
    swift: &SourceSwift,
    mtu_bytes: u64,
    total_bytes: u64,
    feedback_priority: u8,
    scenario_text: &str,
    parent: &str,
) -> Result<SwiftTrafficKey, CompileError> {
    let ns = |value: Option<&ExactDecimal>, default: &str, label: &str| {
        optional_scaled_decimal(scenario_text, value, default, 1, label)
    };
    let q16 = |value: Option<&ExactDecimal>, default: &str, max_q16: u64, label: &str| {
        let literal = match value {
            Some(v) => exact_decimal_literal(scenario_text, v, label)?,
            None => default,
        };
        q16_decimal_literal(literal, max_q16, label)
    };

    let base_target_ns = ns(
        swift.base_target_ns.as_ref(),
        "25000",
        "Swift base_target_ns",
    )?;
    let hop_ns = ns(swift.hop_ns.as_ref(), "1000", "Swift hop_ns")?;
    let flow_scale_ns = ns(swift.flow_scale_ns.as_ref(), "0", "Swift flow_scale_ns")?;
    let max_cwnd_packets = swift.max_cwnd_packets.unwrap_or(1000);
    if max_cwnd_packets == 0 || max_cwnd_packets > SWIFT_MAX_CWND_PACKETS {
        return Err(CompileError::Invalid(format!(
            "Swift `max_cwnd_packets` must be in 1..={SWIFT_MAX_CWND_PACKETS}, got {max_cwnd_packets}"
        )));
    }
    if max_cwnd_packets.checked_mul(mtu_bytes).is_none() {
        return Err(CompileError::Invalid(
            "Swift `max_cwnd_packets * mtu_bytes` exceeds u64".to_owned(),
        ));
    }
    let max_cwnd_q16 = max_cwnd_packets * SWIFT_Q16;
    let min_cwnd_q16 = q16(
        swift.min_cwnd_packets.as_ref(),
        "0.001",
        max_cwnd_q16,
        "Swift min_cwnd_packets",
    )?;
    if min_cwnd_q16 == 0 || min_cwnd_q16 > max_cwnd_q16 {
        return Err(CompileError::Invalid(
            "Swift `min_cwnd_packets` must be strictly positive and at most `max_cwnd_packets`"
                .to_owned(),
        ));
    }
    if flow_scale_ns > 0 {
        if min_cwnd_q16 >= max_cwnd_q16 {
            return Err(CompileError::Invalid(
                "Swift `flow_scale_ns > 0` requires `min_cwnd_packets < max_cwnd_packets`"
                    .to_owned(),
            ));
        }
        if days_executor::swift::sqrt_scale(min_cwnd_q16)
            >= days_executor::swift::sqrt_scale(max_cwnd_q16)
        {
            return Err(CompileError::Invalid(
                "Swift `flow_scale_ns > 0` has degenerate integer square-root scaling endpoints"
                    .to_owned(),
            ));
        }
    }
    let initial_cwnd_q16 = q16(
        swift.initial_cwnd_packets.as_ref(),
        "1",
        max_cwnd_q16,
        "Swift initial_cwnd_packets",
    )?;
    if initial_cwnd_q16 < min_cwnd_q16 || initial_cwnd_q16 > max_cwnd_q16 {
        return Err(CompileError::Invalid(
            "Swift `initial_cwnd_packets` must be within `[min_cwnd_packets, max_cwnd_packets]`"
                .to_owned(),
        ));
    }
    let ai_max = max_cwnd_q16.min(u64::from(u32::MAX));
    let ai_q16 = q16(swift.ai.as_ref(), "1", ai_max, "Swift ai")? as u32;
    if ai_q16 == 0 {
        return Err(CompileError::Invalid(
            "Swift `ai` must be strictly positive".to_owned(),
        ));
    }
    let beta_q16 = q16(swift.beta.as_ref(), "0.8", SWIFT_Q16, "Swift beta")? as u32;
    let max_cut_q16 = q16(
        swift.max_cut.as_ref(),
        "0.5",
        SWIFT_Q16 - 1,
        "Swift max_cut",
    )? as u32;
    let ema_q16 = q16(
        swift.ema_alpha.as_ref(),
        "0.25",
        SWIFT_Q16,
        "Swift ema_alpha",
    )? as u32;
    if ema_q16 == 0 {
        return Err(CompileError::Invalid(
            "Swift `ema_alpha` must be in `(0, 1]`".to_owned(),
        ));
    }
    let rx_packets = swift.rx_packets;
    if rx_packets == 0 || rx_packets > SWIFT_MAX_RX_PACKETS {
        return Err(CompileError::Invalid(format!(
            "Swift `rx_packets` must be in 1..={SWIFT_MAX_RX_PACKETS}, got {rx_packets}"
        )));
    }
    let rx_bytes = match swift.rx_bytes {
        Some(bytes) => bytes,
        None => rx_packets.checked_mul(mtu_bytes).ok_or_else(|| {
            CompileError::Invalid("Swift default `rx_packets * mtu_bytes` exceeds u64".to_owned())
        })?,
    };
    // A receiver that cannot hold one packet refuses it for ever.
    let max_pkt = mtu_bytes.min(total_bytes);
    if rx_bytes < max_pkt {
        return Err(CompileError::Invalid(format!(
            "Swift `rx_bytes` must hold a packet of {max_pkt} bytes, got {rx_bytes}"
        )));
    }
    let rx_service_bps = optional_scaled_decimal(
        scenario_text,
        swift.rx_service_gbps.as_ref(),
        "100",
        1_000_000_000,
        "Swift rx_service_gbps",
    )?;
    if rx_service_bps == 0 {
        return Err(CompileError::Invalid(
            "Swift `rx_service_gbps` must be positive".to_owned(),
        ));
    }
    if days_executor::swift::rx_service_ns(max_pkt, rx_service_bps).is_none() {
        return Err(CompileError::Invalid(
            "Swift receiver service time exceeds u64".to_owned(),
        ));
    }
    let rx_target = swift.rx_target.unwrap_or(16);
    if rx_target == 0 || rx_target > SWIFT_MAX_RX_LEVEL {
        return Err(CompileError::Invalid(format!(
            "Swift `rx_target` must be in 1..={SWIFT_MAX_RX_LEVEL}, got {rx_target}"
        )));
    }
    Ok(SwiftTrafficKey {
        plb: swift
            .plb
            .as_deref()
            .map(|options| plb::parse_plb_config(options, parent, scenario_text))
            .transpose()?
            .map(|config| PlbKey(Box::new(config))),
        base_target_ns,
        hop_ns,
        flow_scale_ns,
        min_cwnd_q16,
        max_cwnd_packets: max_cwnd_packets as u32,
        initial_cwnd_q16,
        rx_packets,
        rx_bytes,
        rx_service_bps,
        ai_q16,
        beta_q16,
        max_cut_q16,
        ema_q16,
        rx_target,
        feedback_priority,
    })
}

/// Validates one flow's traffic options. `priority` is the flow's IEEE 802.1Q class, the default
/// of its receiver feedback class.
fn validate_traffic(
    traffic: SourceTraffic,
    flow_kind: SourceFlowKind,
    priority: u8,
    scenario_text: &str,
    roce_keys: &mut Vec<RoceTrafficKey>,
    parent: &str,
    trimming: bool,
) -> Result<TrafficKey, CompileError> {
    if matches!(traffic.cc, SourceCcTable::Nscc(_))
        && (!matches!(flow_kind, SourceFlowKind::Roce)
            || traffic.roce.as_ref().and_then(|r| r.congestion_control)
                != Some(SourceCongestionControl::Nscc))
    {
        return Err(nscc::table_without_controller(parent));
    }
    if !matches!(flow_kind, SourceFlowKind::Tcp)
        && traffic.tcp.as_ref().is_some_and(|tcp| tcp.sack.is_some())
    {
        return Err(CompileError::Unsupported(
            "sack requires TCP traffic".into(),
        ));
    }
    if traffic.falcon.is_some()
        && (!matches!(flow_kind, SourceFlowKind::Roce)
            || traffic.roce.as_ref().and_then(|r| r.congestion_control)
                != Some(SourceCongestionControl::Falcon))
    {
        return Err(falcon::table_without_controller(parent));
    }
    if traffic.swift.as_deref().is_some_and(|s| s.plb.is_some())
        && (!matches!(flow_kind, SourceFlowKind::Roce)
            || !matches!(
                traffic.roce.as_deref().and_then(|r| r.congestion_control),
                Some(SourceCongestionControl::Swift)
            ))
    {
        return Err(CompileError::Unsupported(
            "PLB requires Swift on a RoCE flow".into(),
        ));
    }
    if traffic.size.is_some() == traffic.duration.is_some() {
        return Err(CompileError::Invalid(
            "traffic must specify exactly one of `size` or `duration`".to_owned(),
        ));
    }
    if !matches!(flow_kind, SourceFlowKind::PacketDistribution) {
        // Reliable transports ignore the interval, but still require its schema.
        check_distribution_keys(&traffic.arr_dist, "arr_dist", scenario_text)?;
    }
    let packet_size_bytes = constant_packet_size_bytes(&traffic.pkt_size_dist, scenario_text)?;
    if traffic.roce.is_some() && !matches!(flow_kind, SourceFlowKind::Roce) {
        return Err(CompileError::Unsupported(
            "unsupported RoCE options on non-RoCE traffic; use `flow_type = \"RoCE\"`".to_owned(),
        ));
    }
    if traffic.swift.is_some() && !matches!(flow_kind, SourceFlowKind::Roce) {
        return Err(CompileError::Unsupported(
            "unsupported Swift options on non-RoCE traffic; use `flow_type = \"RoCE\"` with `congestion_control = \"swift\"`"
                .to_owned(),
        ));
    }
    let (kind, interval_ns, termination) = match flow_kind {
        SourceFlowKind::PacketDistribution => {
            if !matches!(traffic.cc, SourceCcTable::None) {
                return Err(CompileError::Unsupported(
                    "unsupported DCQCN or HPCC options on PacketDistribution traffic; use `flow_type = \"RoCE\"`"
                        .to_owned(),
                ));
            }
            if traffic.tcp.is_some() {
                return Err(CompileError::Unsupported(
                    "unsupported TCP options on PacketDistribution traffic; use `flow_type = \"TCP\"`"
                        .to_owned(),
                ));
            }
            let interval_ns = constant_distribution_scaled(
                &traffic.arr_dist,
                "arr_dist",
                scenario_text,
                1_000_000_000,
                "packet arrival distribution",
            )?;
            if interval_ns == 0 {
                return Err(CompileError::Unsupported(
                    "unsupported zero packet arrival interval; deterministic precomputation would not advance time"
                        .to_owned(),
                ));
            }
            let termination = match (traffic.size, traffic.duration) {
                (Some(size), None) => Termination::Bytes(size),
                (None, Some(duration)) => Termination::DurationNs(scaled_decimal(
                    scenario_text,
                    &duration,
                    1_000_000_000,
                    "flow duration",
                )?),
                _ => unreachable!("traffic has exactly one termination field"),
            };
            (TrafficKind::Constant, interval_ns, termination)
        }
        SourceFlowKind::Tcp => {
            if !matches!(traffic.cc, SourceCcTable::None) {
                return Err(CompileError::Unsupported(
                    "unsupported DCQCN or HPCC options on TCP traffic; use `flow_type = \"RoCE\"`"
                        .to_owned(),
                ));
            }
            let tcp = traffic.tcp.ok_or_else(|| {
                CompileError::Invalid(
                    "TCP traffic must provide `[flow.traffic.tcp]` or `[flow_set.traffic.tcp]`"
                        .to_owned(),
                )
            })?;
            let size = traffic.size.unwrap_or(0);
            let settings = bbr::TcpSettings {
                parent,
                controller: &tcp.cc_algorithm,
                sack: tcp.sack.unwrap_or(false),
                ecn: tcp.ecn,
                cubic: tcp.cubic.is_some(),
                initial_rtt_ns: tcp.initial_rtt_ns,
            };
            let uses_bbr = bbr::uses_bbr(settings, packet_size_bytes, size)?;
            let algorithm = match tcp.cc_algorithm.as_str() {
                _ if uses_bbr => TcpAlgorithm::Bbr,
                "TCPReno" | "RENO" | "Reno" | "reno" => {
                    if tcp.cubic.is_some() {
                        return Err(CompileError::Unsupported(
                            "unsupported CUBIC parameters on a Reno flow".to_owned(),
                        ));
                    }
                    TcpAlgorithm::Reno
                }
                "TCPCubic" | "CUBIC" | "Cubic" | "cubic" => {
                    validate_cubic_profile(tcp.cubic.as_deref(), scenario_text)?;
                    TcpAlgorithm::Cubic
                }
                "DCTCP" | "Dctcp" | "dctcp" => {
                    if tcp.cubic.is_some() {
                        return Err(CompileError::Unsupported(
                            "unsupported CUBIC parameters on a DCTCP flow".to_owned(),
                        ));
                    }
                    TcpAlgorithm::Dctcp
                }
                unsupported => {
                    // `legacy/tests/scenario_lowering.rs` pins this text and the ECN refusal's.
                    return Err(CompileError::Unsupported(format!(
                        "unsupported TCP congestion control `{unsupported}`; Days supports Reno, CUBIC, DCTCP and BBR"
                    )));
                }
            };
            // There is no SYN exchange. The selected profile configures both endpoints.
            match (algorithm, tcp.ecn) {
                (TcpAlgorithm::Dctcp, Some(false)) => {
                    return Err(CompileError::Unsupported("DCTCP requires ECN".to_owned()));
                }
                (TcpAlgorithm::Reno | TcpAlgorithm::Cubic, Some(true)) => {
                    return Err(CompileError::Unsupported(
                        "unsupported `ecn = true`: Reno and CUBIC have no ECN in Days; DCTCP has it"
                            .to_owned(),
                    ));
                }
                _ => {}
            }
            let size = traffic.size.ok_or_else(|| {
                CompileError::Unsupported(
                    "unsupported duration-terminated TCP traffic; the executor requires an exact byte `size`"
                        .to_owned(),
                )
            })?;
            if size == 0 {
                return Err(CompileError::Invalid(
                    "TCP traffic `size` must be positive".to_owned(),
                ));
            }
            // Closed-loop TCP owns all post-start send timing. The legacy `arr_dist` field is
            // accepted for source-file compatibility but has no executor semantic effect.
            (
                TrafficKind::Tcp(algorithm, KeyFlag(tcp.sack.unwrap_or(false))),
                tcp.initial_rtt_ns.unwrap_or(0),
                Termination::Bytes(size),
            )
        }
        SourceFlowKind::Roce => {
            if traffic.tcp.is_some() {
                return Err(CompileError::Unsupported(
                    "unsupported TCP options on RoCE traffic".to_owned(),
                ));
            }
            let roce = traffic.roce.ok_or_else(|| {
                CompileError::Invalid(
                    "RoCE traffic must provide `[flow.traffic.roce]` or `[flow_set.traffic.roce]` with `retransmit_timeout_ns`"
                        .to_owned(),
                )
            })?;
            let cc = roce
                .congestion_control
                .unwrap_or(SourceCongestionControl::Dcqcn);
            let size = traffic.size.ok_or_else(|| {
                CompileError::Unsupported(
                    "unsupported duration-terminated RoCE traffic; the executor requires an exact byte `size`"
                        .to_owned(),
                )
            })?;
            if size == 0 {
                return Err(CompileError::Invalid(
                    "RoCE traffic `size` must be positive".to_owned(),
                ));
            }
            // An ACK echoes the size of the packet it answers in a 32-bit field.
            if packet_size_bytes > u64::from(u32::MAX) {
                return Err(CompileError::Unsupported(
                    "unsupported RoCE packet size above 4294967295 bytes".to_owned(),
                ));
            }
            let feedback_priority = roce.feedback_priority.unwrap_or(priority);
            if feedback_priority > 7 {
                return Err(CompileError::Invalid(
                    "RoCE `feedback_priority` must be in IEEE 802.1Q range 0..=7".to_owned(),
                ));
            }
            let control = match cc {
                SourceCongestionControl::Falcon => {
                    let other = match &traffic.cc {
                        SourceCcTable::Nscc(_) => Some("nscc"),
                        SourceCcTable::Hpcc(_) => Some("hpcc"),
                        SourceCcTable::Dcqcn(_) | SourceCcTable::Both => Some("dcqcn"),
                        SourceCcTable::None if traffic.swift.is_some() => Some("swift"),
                        SourceCcTable::None => None,
                    };
                    let key = falcon::falcon_traffic_key(
                        falcon::table(traffic.falcon.as_deref(), other, parent)?,
                        &roce,
                        packet_size_bytes,
                        size,
                        feedback_priority,
                        scenario_text,
                        parent,
                    )?;
                    RoceControlKey::Falcon(FalconKey(Box::new(key)))
                }
                SourceCongestionControl::Nscc => {
                    let (table, other) = match &traffic.cc {
                        SourceCcTable::Nscc(table) => (Some(table), None),
                        SourceCcTable::None => (None, None),
                        SourceCcTable::Hpcc(_) => (None, Some("hpcc")),
                        SourceCcTable::Dcqcn(_) | SourceCcTable::Both => (None, Some("dcqcn")),
                    };
                    nscc::check_neighbours(
                        parent,
                        nscc::NsccNeighbours {
                            selective: roce.recovery == Some(SourceRoceRecovery::Selective),
                            window_bytes: roce.window_bytes,
                            variable_window: roce.variable_window,
                            other_table: if traffic.swift.is_some() {
                                Some("swift")
                            } else {
                                other
                            },
                        },
                    )?;
                    RoceControlKey::Nscc(nscc::parse_nscc_key(
                        table,
                        parent,
                        trimming,
                        feedback_priority,
                    )?)
                }
                SourceCongestionControl::None => {
                    if !matches!(traffic.cc, SourceCcTable::None) {
                        return Err(CompileError::Unsupported(
                            "unsupported `[flow.traffic.dcqcn]` or `[flow.traffic.hpcc]` with `congestion_control = \"none\"` in `[flow.traffic.roce]`: a queue pair without congestion control paces at its host's line rate; remove the controller table"
                                .to_owned(),
                        ));
                    }
                    if traffic.swift.is_some() {
                        return Err(CompileError::Unsupported(
                            "unsupported `[flow.traffic.swift]` with `congestion_control = \"none\"` in `[flow.traffic.roce]`"
                                .to_owned(),
                        ));
                    }
                    if roce.variable_window == Some(true) {
                        return Err(CompileError::Unsupported(
                            "unsupported `variable_window = true` with `congestion_control = \"none\"` in `[flow.traffic.roce]`: a variable window scales with the DCQCN rate, which a queue pair without congestion control does not have; use a fixed `window_bytes`"
                                .to_owned(),
                        ));
                    }
                    RoceControlKey::LineRate { feedback_priority }
                }
                SourceCongestionControl::Dcqcn => {
                    if traffic.swift.is_some() {
                        return Err(CompileError::Unsupported(
                            "unsupported `[flow.traffic.swift]` with `congestion_control = \"dcqcn\"` in `[flow.traffic.roce]`"
                                .to_owned(),
                        ));
                    }
                    let dcqcn = match traffic.cc {
                        SourceCcTable::Dcqcn(dcqcn) => dcqcn,
                        SourceCcTable::Hpcc(_) | SourceCcTable::Both => {
                            return Err(CompileError::Invalid(
                                "`[flow.traffic.hpcc]` requires `congestion_control = \"hpcc\"` in `[flow.traffic.roce]` and cannot be combined with `[flow.traffic.dcqcn]`"
                                    .to_owned(),
                            ));
                        }
                        SourceCcTable::Nscc(_) => {
                            return Err(nscc::table_without_controller(parent));
                        }
                        SourceCcTable::None => {
                            return Err(CompileError::Invalid(
                                "RoCE traffic must provide `[flow.traffic.dcqcn]` or `[flow_set.traffic.dcqcn]` for its controller, or set `congestion_control = \"none\"`, `\"swift\"`, `\"hpcc\"`, `\"nscc\"` or `\"falcon\"` in `[flow.traffic.roce]`"
                                    .to_owned(),
                            ));
                        }
                    };
                    if dcqcn.pacing_interval_ns.is_some() {
                        return Err(CompileError::Unsupported(
                            "unsupported `pacing_interval_ns` on RoCE traffic. The rate paces the flow: a packet leaves at the earliest one packet time after the last one"
                                .to_owned(),
                        ));
                    }
                    RoceControlKey::Dcqcn(dcqcn_traffic_key(
                        &dcqcn,
                        feedback_priority,
                        packet_size_bytes,
                        scenario_text,
                    )?)
                }
                SourceCongestionControl::Swift => {
                    if !matches!(traffic.cc, SourceCcTable::None) {
                        return Err(CompileError::Unsupported(
                            "unsupported `[flow.traffic.dcqcn]` or `[flow.traffic.hpcc]` with `congestion_control = \"swift\"` in `[flow.traffic.roce]`"
                                .to_owned(),
                        ));
                    }
                    if roce.window_bytes.is_some_and(|w| w != 0) {
                        return Err(CompileError::Unsupported(
                            "unsupported `window_bytes` with `congestion_control = \"swift\"`: Swift manages its own fabric and NIC congestion windows"
                                .to_owned(),
                        ));
                    }
                    if roce.variable_window == Some(true) {
                        return Err(CompileError::Unsupported(
                            "unsupported `variable_window = true` with `congestion_control = \"swift\"`: Swift manages its own fabric and NIC congestion windows"
                                .to_owned(),
                        ));
                    }
                    let swift = traffic.swift.as_deref().ok_or_else(|| {
                        CompileError::Invalid(
                            "Swift RoCE traffic must provide `[flow.traffic.swift]` or `[flow_set.traffic.swift]`"
                                .to_owned(),
                        )
                    })?;
                    let key = swift_traffic_key(
                        swift,
                        packet_size_bytes,
                        size,
                        feedback_priority,
                        scenario_text,
                        parent,
                    )?;
                    RoceControlKey::Swift(key)
                }
                SourceCongestionControl::Hpcc => {
                    if roce.window_bytes.is_some() || roce.variable_window.is_some() {
                        return Err(CompileError::Invalid(
                            "HPCC manages its own dynamic window; do not set `window_bytes` or `variable_window` in `[flow.traffic.roce]`"
                                .to_owned(),
                        ));
                    }
                    if traffic.swift.is_some() {
                        return Err(CompileError::Unsupported(
                            "unsupported `[flow.traffic.swift]` with `congestion_control = \"hpcc\"` in `[flow.traffic.roce]`"
                                .to_owned(),
                        ));
                    }
                    let src = match traffic.cc {
                        SourceCcTable::Hpcc(src) => src,
                        SourceCcTable::Both | SourceCcTable::Dcqcn(_) => {
                            return Err(CompileError::Invalid(
                                "`congestion_control = \"hpcc\"` cannot be combined with `[flow.traffic.dcqcn]`"
                                    .to_owned(),
                            ));
                        }
                        SourceCcTable::Nscc(_) => {
                            return Err(nscc::table_without_controller(parent));
                        }
                        SourceCcTable::None => {
                            return Err(CompileError::Invalid(
                                "`congestion_control = \"hpcc\"` requires `[flow.traffic.hpcc]` with `base_rtt_ns`"
                                    .to_owned(),
                            ));
                        }
                    };
                    let target_ppm = src.target_ppm.unwrap_or(950_000);
                    let ai_bytes = src.ai_bytes.unwrap_or(80);
                    let max_stage = src.max_stage.unwrap_or(5);
                    let int_bytes_per_hop = src.int_bytes_per_hop.unwrap_or(0);
                    if src.base_rtt_ns == 0 {
                        return Err(CompileError::Invalid(
                            "HPCC `base_rtt_ns` must be positive".to_owned(),
                        ));
                    }
                    if target_ppm == 0 || u64::from(target_ppm) > hpcc::PPM_SCALE {
                        return Err(CompileError::Invalid(
                            "HPCC `target_ppm` must be in 1..=1_000_000".to_owned(),
                        ));
                    }
                    if ai_bytes == 0 {
                        return Err(CompileError::Invalid(
                            "HPCC `ai_bytes` must be positive".to_owned(),
                        ));
                    }
                    if max_stage == 0 {
                        return Err(CompileError::Invalid(
                            "HPCC `max_stage` must be positive".to_owned(),
                        ));
                    }
                    if src.min_rate_bps == Some(0) || src.max_rate_bps == Some(0) {
                        return Err(CompileError::Invalid(
                            "HPCC `min_rate_bps` and `max_rate_bps` must be positive".to_owned(),
                        ));
                    }
                    if let (Some(min_r), Some(max_r)) = (src.min_rate_bps, src.max_rate_bps) {
                        if min_r > max_r {
                            return Err(CompileError::Invalid(
                                "HPCC `min_rate_bps` cannot exceed `max_rate_bps`".to_owned(),
                            ));
                        }
                    }
                    RoceControlKey::Hpcc(HpccTrafficKey {
                        base_rtt_ns: src.base_rtt_ns,
                        ai_bytes,
                        min_rate_bps: src.min_rate_bps.unwrap_or(0),
                        max_rate_bps: src.max_rate_bps.unwrap_or(0),
                        int_bytes_per_hop,
                        target_ppm,
                        max_stage,
                        feedback_priority,
                    })
                }
            };
            let retransmit_timeout_ns = roce.retransmit_timeout_ns.ok_or_else(|| {
                CompileError::Invalid(
                    "RoCE traffic must set `retransmit_timeout_ns`: a fixed timeout, or 0 for none (with no timeout a lost last packet stalls the queue pair for the rest of the run)"
                        .to_owned(),
                )
            })?;
            let ack_every_packets = roce.ack_every_packets.unwrap_or(1);
            if matches!(cc, SourceCongestionControl::Swift) && ack_every_packets != 1 {
                return Err(CompileError::Invalid(
                    "Swift requires `ack_every_packets = 1` because its window can shrink to one packet."
                        .to_owned(),
                ));
            }
            if ack_every_packets == 0 {
                return Err(CompileError::Invalid(
                    "RoCE `ack_every_packets` must be positive".to_owned(),
                ));
            }
            let ack_size_bytes = match cc {
                // The smallest reply. The key is refused with Falcon.
                SourceCongestionControl::Falcon => falcon::MIN_REPLY_BYTES,
                _ => roce.ack_size_bytes.unwrap_or(64),
            };
            if ack_size_bytes == 0 {
                return Err(CompileError::Invalid(
                    "RoCE `ack_size_bytes` must be positive".to_owned(),
                ));
            }
            let duplicate_ack = roce.duplicate_ack.unwrap_or(true);
            if !duplicate_ack && retransmit_timeout_ns != 0 {
                return Err(CompileError::Unsupported(
                    "unsupported `duplicate_ack = false` with a retransmission timeout: a lost final ACK would never be repaired; it is allowed only with `retransmit_timeout_ns = 0`"
                        .to_owned(),
                ));
            }
            let window_bytes = roce.window_bytes.unwrap_or(0);
            let variable_window = roce.variable_window.unwrap_or(false);
            if variable_window && window_bytes == 0 {
                return Err(CompileError::Invalid(
                    "RoCE `variable_window = true` needs a window: set `window_bytes` above 0"
                        .to_owned(),
                ));
            }
            let recovery = match roce.recovery.unwrap_or(SourceRoceRecovery::GoBackN) {
                SourceRoceRecovery::GoBackN => {
                    if roce.reorder_packets.is_some() {
                        return Err(CompileError::Invalid(
                            "RoCE `reorder_packets` requires `recovery = \"selective\"`".to_owned(),
                        ));
                    }
                    if roce.retry_limit.is_some() {
                        return Err(CompileError::Invalid(
                            "RoCE `retry_limit` requires `recovery = \"selective\"`".to_owned(),
                        ));
                    }
                    RoceRecoveryKey::GoBackN
                }
                SourceRoceRecovery::Selective => {
                    if matches!(cc, SourceCongestionControl::Swift) {
                        return Err(CompileError::Unsupported(
                            "unsupported `recovery = \"selective\"` with `congestion_control = \"swift\"`: Swift uses Go-Back-N recovery on its queue pair"
                                .to_owned(),
                        ));
                    }
                    if matches!(control, RoceControlKey::Hpcc(_)) {
                        return Err(CompileError::Unsupported(
                            "unsupported `recovery = \"selective\"` with `congestion_control = \"hpcc\"` in `[flow.traffic.roce]`: HPCC requires Go-Back-N recovery"
                                .to_owned(),
                        ));
                    }
                    if retransmit_timeout_ns == 0 {
                        return Err(CompileError::Invalid(
                            "selective RoCE recovery requires a positive `retransmit_timeout_ns`"
                                .to_owned(),
                        ));
                    }
                    let reorder = roce.reorder_packets.ok_or_else(|| {
                        CompileError::Invalid(
                            "selective RoCE recovery requires `reorder_packets` in 1..=32640"
                                .to_owned(),
                        )
                    })?;
                    if reorder == 0 || reorder > u64::from(MAX_REORDER_PACKETS) {
                        return Err(CompileError::Invalid(format!(
                            "selective RoCE `reorder_packets` ({reorder}) must be in 1..={MAX_REORDER_PACKETS}"
                        )));
                    }
                    let retry_limit = roce.retry_limit.ok_or_else(|| {
                        CompileError::Invalid(
                            "selective RoCE recovery requires `retry_limit` in 1..=4294967295"
                                .to_owned(),
                        )
                    })?;
                    if retry_limit == 0 || retry_limit > u64::from(u32::MAX) {
                        return Err(CompileError::Invalid(format!(
                            "selective RoCE `retry_limit` ({retry_limit}) must be in 1..={}",
                            u32::MAX
                        )));
                    }
                    if ack_size_bytes < MIN_SELECTIVE_ACK_SIZE_BYTES {
                        return Err(CompileError::Invalid(format!(
                            "selective RoCE `ack_size_bytes` ({ack_size_bytes}) must be at least {MIN_SELECTIVE_ACK_SIZE_BYTES} bytes"
                        )));
                    }
                    if ack_every_packets != 1 {
                        return Err(CompileError::Unsupported(
                            "selective RoCE recovery requires `ack_every_packets = 1`".to_owned(),
                        ));
                    }
                    if !duplicate_ack {
                        return Err(CompileError::Unsupported(
                            "selective RoCE recovery requires `duplicate_ack = true`".to_owned(),
                        ));
                    }
                    RoceRecoveryKey::Selective {
                        reorder_packets: reorder as u16,
                        retry_limit: retry_limit as u32,
                    }
                }
            };
            let interval_ns = match control {
                RoceControlKey::Dcqcn(controller) => controller.pacing_interval_ns,
                RoceControlKey::LineRate { .. }
                | RoceControlKey::Swift(_)
                | RoceControlKey::Nscc(_)
                | RoceControlKey::Falcon(_)
                | RoceControlKey::Hpcc(_) => 0,
            };
            let key = RoceTrafficKey {
                control,
                retransmit_timeout_ns,
                ack_every_packets,
                nack_interval_ns: roce.nack_interval_ns.unwrap_or(500_000),
                duplicate_ack: KeyFlag(duplicate_ack),
                ack_size_bytes,
                window_bytes,
                variable_window: KeyFlag(variable_window),
                recovery,
            };
            let ordinal = roce_keys::intern(roce_keys, key);
            (
                TrafficKind::Roce(u64::try_from(ordinal).expect("key count fits u64")),
                interval_ns,
                Termination::Bytes(size),
            )
        }
    };

    Ok(TrafficKey {
        initial_delay_ns: optional_scaled_decimal(
            scenario_text,
            traffic.initial_delay.as_ref(),
            "0",
            1_000_000_000,
            "initial flow delay",
        )?,
        interval_ns,
        packet_size_bytes,
        termination,
        kind,
    })
}

fn validate_cubic_profile(
    cubic: Option<&SourceCubic>,
    scenario_text: &str,
) -> Result<(), CompileError> {
    let supported = cubic.is_none_or(|cubic| {
        cubic.beta.as_ref().is_none_or(|beta| {
            scaled_decimal(scenario_text, beta, 10, "TCP CUBIC beta").is_ok_and(|value| value == 7)
        }) && cubic.c.as_ref().is_none_or(|c| {
            scaled_decimal(scenario_text, c, 10, "TCP CUBIC c").is_ok_and(|value| value == 4)
        }) && cubic
            .fast_convergence
            .is_none_or(|fast_convergence| fast_convergence)
    });
    if supported {
        Ok(())
    } else {
        Err(CompileError::Unsupported(
            "unsupported TCP CUBIC parameters (expected beta=0.7, c=0.4, fast_convergence=true)"
                .to_owned(),
        ))
    }
}

enum ParsedSourceDistribution<'a> {
    DiscreteUniform { low: i64, high: i64 },
    Exp,
    Uniform { low: &'a str, high: &'a str },
}

/// Extract the text inside the braces of `arr_dist` or `pkt_size_dist`. A subtable or dotted key
/// provides only a header or key span. Require a single-line inline table with no comments or
/// trailing comma. TOML 1.1 allows those forms, but the exact readers split on `,` and `=` and
/// could mistake a commented-out field for the live value.
fn inline_distribution<'a>(
    distribution: &SourceDistributionInfo,
    name: &str,
    scenario_text: &'a str,
) -> Result<&'a str, CompileError> {
    let literal = scenario_text
        .get(distribution.span.clone())
        .ok_or_else(|| {
            CompileError::Invalid(
                "distribution source span is outside the scenario text".to_owned(),
            )
        })?;
    let refuse = |rule: &str| {
        let table = crate::utils::serde_fields::table_at(scenario_text, distribution.span.start);
        CompileError::Invalid(format!(
            "executor distributions must use {rule} in `{name}` (in {table})"
        ))
    };
    let body = literal
        .trim()
        .strip_prefix('{')
        .and_then(|body| body.strip_suffix('}'))
        .ok_or_else(|| refuse("an inline TOML table"))?;
    if body.contains(['#', '\n', '\r']) || body.trim_end().ends_with(',') {
        return Err(refuse(
            "a one-line inline TOML table without comments or a trailing comma",
        ));
    }
    Ok(body)
}

fn source_distribution<'a>(
    distribution: &SourceDistributionInfo,
    name: &str,
    scenario_text: &'a str,
) -> Result<ParsedSourceDistribution<'a>, CompileError> {
    if let Some(body) = check_distribution_keys(distribution, name, scenario_text)? {
        // The fast path has checked the bare keys and the double-quoted type.
        let field = |key: &str| {
            body.split(',').find_map(|entry| {
                let (k, v) = entry.split_once('=')?;
                (k.trim() == key).then(|| v.trim())
            })
        };
        let kind = field("type")
            .expect("checked distribution type")
            .trim_matches('"');
        return distribution_numbers(kind, field);
    }

    // TOML decodes quoted keys and escaped strings. Read numeric spans from
    // the original text so no exact decimal passes through binary64.
    let literal = &scenario_text[distribution.span.clone()];
    let decoded = toml::de::DeValue::parse(literal)?;
    let table = decoded.get_ref();
    let kind = table
        .get("type")
        .and_then(|v| v.get_ref().as_str())
        .ok_or_else(|| CompileError::Invalid("distribution `type` must be a string".into()))?;
    distribution_numbers(kind, |key| table.get(key).map(|v| &literal[v.span()]))
}

fn distribution_numbers<'a>(
    kind: &str,
    number: impl Fn(&str) -> Option<&'a str>,
) -> Result<ParsedSourceDistribution<'a>, CompileError> {
    let value = |field: &str| {
        number(field).ok_or_else(|| {
            CompileError::Invalid(format!("distribution `{kind}` is missing `{field}`"))
        })
    };
    match kind {
        "DiscreteUniform" => Ok(ParsedSourceDistribution::DiscreteUniform {
            low: exact_i64_literal(value("low")?, "DiscreteUniform low")?,
            high: exact_i64_literal(value("high")?, "DiscreteUniform high")?,
        }),
        "Uniform" => {
            let low = value("low")?;
            let high = value("high")?;
            parsed_decimal(low, "Uniform low")?;
            parsed_decimal(high, "Uniform high")?;
            Ok(ParsedSourceDistribution::Uniform { low, high })
        }
        "Exp" => {
            parsed_decimal(value("lambda")?, "Exp lambda")?;
            Ok(ParsedSourceDistribution::Exp)
        }
        unsupported => Err(CompileError::Unsupported(format!(
            "unsupported distribution type `{unsupported}`"
        ))),
    }
}

/// The fields of each distribution type and whether they are integers: those of
/// [`super::DistributionInfo`], the shared strict schema (`distribution_fields_match_the_shared_schema`
/// keeps the two equal). Only [`check_distribution_keys`]'s allocation-free fast path reads them.
const DISTRIBUTION_FIELDS: [(&str, &[&str], bool); 3] = [
    ("DiscreteUniform", &["low", "high"], true),
    ("Exp", &["lambda"], false),
    ("Uniform", &["low", "high"], false),
];

/// Whether `value`, a value of a document TOML already parsed, is a number the shared schema
/// takes: a decimal integer, or (unless `integer`) any TOML float or integer. Hex, octal, and
/// binary integers, and every non-number (string, table, array, boolean, date), say no and go
/// to the schema.
fn plain_number(value: &str, integer: bool) -> bool {
    let unsigned = value.strip_prefix(['+', '-']).unwrap_or(value);
    if integer {
        return !unsigned.is_empty() && unsigned.bytes().all(|b| b.is_ascii_digit() || b == b'_');
    }
    if unsigned == "inf" || unsigned == "nan" {
        return true;
    }
    let bytes = unsigned.as_bytes();
    !bytes.is_empty()
        && bytes[0].is_ascii_digit()
        && bytes.iter().enumerate().all(|(index, &b)| match b {
            b'0'..=b'9' | b'_' | b'.' | b'e' | b'E' => true,
            b'+' | b'-' => matches!(bytes[index - 1], b'e' | b'E'),
            _ => false,
        })
}

/// Whether an inline distribution table's keys (`body`, the text between its braces) are exactly `type` and its type's fields, each
/// once and each a plain number (a `key = value` list, as every scenario writes it): then the
/// shared schema accepts it. Anything else goes to the schema, which also accepts what this scan
/// cannot read.
fn distribution_keys_are_exact(body: &str) -> bool {
    let entries = || {
        body.split(',').map(|field| {
            field
                .split_once('=')
                .map(|(key, value)| (key.trim(), value.trim()))
        })
    };
    let Some(kind) = entries().find_map(|entry| {
        entry
            .filter(|(key, _)| *key == "type")
            .and_then(|(_, value)| value.strip_prefix('"')?.strip_suffix('"'))
    }) else {
        return false;
    };
    let Some((_, fields, integer)) = DISTRIBUTION_FIELDS.iter().find(|(name, ..)| *name == kind)
    else {
        return false;
    };
    let mut count = 0;
    for entry in entries() {
        let Some((key, value)) = entry else {
            return false;
        };
        if key != "type" && !(fields.contains(&key) && plain_number(value, *integer)) {
            return false;
        }
        count += 1;
    }
    count == fields.len() + 1
}

/// Refuses a distribution table whose keys are not exactly its type's: the shared, strict schema
/// (`DistributionInfo`, also legacy's) also checks ignored arrival distributions.
/// Return the bare-key body only when it needs no TOML decoding.
fn check_distribution_keys<'a>(
    distribution: &SourceDistributionInfo,
    name: &str,
    scenario_text: &'a str,
) -> Result<Option<&'a str>, CompileError> {
    let body = inline_distribution(distribution, name, scenario_text)?;
    // The common case, checked without allocating: exactly `type` and its type's fields.
    if distribution_keys_are_exact(body) {
        return Ok(Some(body));
    }
    let literal = &scenario_text[distribution.span.clone()];
    super::DistributionInfo::deserialize(toml::de::ValueDeserializer::parse(literal)?).map_err(
        |error| {
            let table =
                crate::utils::serde_fields::table_at(scenario_text, distribution.span.start);
            CompileError::Invalid(format!("{} in `{name}` (in {table})", error.message()))
        },
    )?;
    Ok(None)
}

fn exact_i64_literal(literal: &str, label: &str) -> Result<i64, CompileError> {
    let normalized = literal.trim().replace('_', "");
    let (negative, unsigned) = if let Some(unsigned) = normalized.strip_prefix('-') {
        (true, unsigned)
    } else {
        (false, normalized.strip_prefix('+').unwrap_or(&normalized))
    };
    let (radix, digits) = integer_radix(unsigned).unwrap_or((10, unsigned));
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_alphanumeric()) {
        return Err(CompileError::Invalid(format!(
            "{label} `{literal}` must be an integer"
        )));
    }
    let magnitude = i128::from_str_radix(digits, radix)
        .map_err(|_| CompileError::Invalid(format!("{label} `{literal}` exceeds i64")))?;
    let signed = if negative { -magnitude } else { magnitude };
    i64::try_from(signed)
        .map_err(|_| CompileError::Invalid(format!("{label} `{literal}` exceeds i64")))
}

/// Validate the transport even if fusion turns every collective into local delay.
pub(crate) fn workload_transport_mtu(
    flow_type: &str,
    priority: u8,
    text: &str,
) -> Result<u64, CompileError> {
    let kind = validate_collective_transport(Some(flow_type))?;
    if priority > 7 {
        return Err(CompileError::Invalid(
            "collective priority must be in IEEE 802.1Q range 0..=7".into(),
        ));
    }
    let mut traffic: SourceTraffic = toml::from_str(text)?;
    // As in workload_keys, the operation supplies the transfer size. The MTU is
    // independent of that size, including for a transfer shorter than one packet.
    traffic.size = Some(1);
    Ok(validate_traffic(
        traffic,
        kind,
        priority,
        text,
        &mut Vec::new(),
        "workload.traffic",
        false,
    )?
    .packet_size_bytes)
}

fn constant_packet_size_bytes(
    distribution: &SourceDistributionInfo,
    scenario_text: &str,
) -> Result<u64, CompileError> {
    match source_distribution(distribution, "pkt_size_dist", scenario_text)? {
        ParsedSourceDistribution::DiscreteUniform { low, high } if low == high => {
            u64::try_from(low).map_err(|_| {
                CompileError::Unsupported(format!(
                    "unsupported constant packet size `{low}`; Days executor v1 requires a positive integer byte size"
                ))
            }).and_then(|size| {
                if size == 0 {
                    Err(CompileError::Unsupported(
                        "unsupported constant packet size `0`; Days executor v1 requires a positive integer byte size"
                            .to_owned(),
                    ))
                } else {
                    Ok(size)
                }
            })
        }
        ParsedSourceDistribution::Uniform { low, high }
            if parsed_decimal(low, "packet size distribution")?
                == parsed_decimal(high, "packet size distribution")? =>
        {
            let size = scaled_decimal_literal(low, 1, "constant packet size")?;
            if size == 0 {
                return Err(CompileError::Unsupported(
                    "unsupported constant packet size `0`; Days executor v1 requires a positive integer byte size"
                        .to_owned(),
                ));
            }
            Ok(size)
        }
        ParsedSourceDistribution::DiscreteUniform { .. } => Err(CompileError::Unsupported(
            "unsupported nonconstant packet size distribution `DiscreteUniform`; Days executor v1 requires deterministic constant precomputed inputs"
                .to_owned(),
        )),
        ParsedSourceDistribution::Uniform { .. } => Err(CompileError::Unsupported(
            "unsupported nonconstant packet size distribution `Uniform`; Days executor v1 requires deterministic constant precomputed inputs"
                .to_owned(),
        )),
        ParsedSourceDistribution::Exp => Err(CompileError::Unsupported(
            "unsupported packet size distribution `Exp`; Days executor v1 requires deterministic constant precomputed inputs"
                .to_owned(),
        )),
    }
}

fn constant_distribution_scaled(
    distribution: &SourceDistributionInfo,
    name: &str,
    scenario_text: &str,
    scale: u64,
    label: &str,
) -> Result<u64, CompileError> {
    match source_distribution(distribution, name, scenario_text)? {
        ParsedSourceDistribution::DiscreteUniform { low, high } if low == high => {
            let value = u64::try_from(low).map_err(|_| {
                CompileError::Invalid(format!("{label} must be finite and nonnegative, got {low}"))
            })?;
            u128::from(value)
                .checked_mul(u128::from(scale))
                .and_then(|scaled| u64::try_from(scaled).ok())
                .ok_or_else(|| {
                    CompileError::Invalid(format!("{label} `{low}` exceeds the u64 representation"))
                })
        }
        ParsedSourceDistribution::Uniform { low, high }
            if parsed_decimal(low, label)? == parsed_decimal(high, label)? =>
        {
            scaled_decimal_literal(low, scale, label)
        }
        ParsedSourceDistribution::DiscreteUniform { .. } => {
            Err(CompileError::Unsupported(format!(
                "unsupported nonconstant {label} `DiscreteUniform`; Days executor v1 requires deterministic constant precomputed inputs"
            )))
        }
        ParsedSourceDistribution::Uniform { .. } => Err(CompileError::Unsupported(format!(
            "unsupported nonconstant {label} `Uniform`; Days executor v1 requires deterministic constant precomputed inputs"
        ))),
        ParsedSourceDistribution::Exp => Err(CompileError::Unsupported(format!(
            "unsupported {label} `Exp`; Days executor v1 requires deterministic constant precomputed inputs"
        ))),
    }
}

fn optional_scaled_decimal(
    scenario_text: &str,
    value: Option<&ExactDecimal>,
    default: &str,
    scale: u64,
    label: &str,
) -> Result<u64, CompileError> {
    match value {
        Some(value) => scaled_decimal(scenario_text, value, scale, label),
        None => scaled_decimal_literal(default, scale, label),
    }
}

fn scaled_decimal(
    scenario_text: &str,
    value: &ExactDecimal,
    scale: u64,
    label: &str,
) -> Result<u64, CompileError> {
    let literal = exact_decimal_literal(scenario_text, value, label)?;
    scaled_decimal_literal(literal, scale, label)
}

fn exact_decimal_literal<'a>(
    scenario_text: &'a str,
    value: &ExactDecimal,
    label: &str,
) -> Result<&'a str, CompileError> {
    scenario_text.get(value.span.clone()).ok_or_else(|| {
        CompileError::Invalid(format!("{label} source span is outside the scenario text"))
    })
}

#[derive(Debug, Eq, PartialEq)]
struct ParsedDecimal {
    negative: bool,
    digits: String,
    power: i64,
}

fn parsed_decimal(literal: &str, label: &str) -> Result<ParsedDecimal, CompileError> {
    let literal = literal.trim();
    let normalized = literal.replace('_', "");
    let (negative, unsigned) = if let Some(unsigned) = normalized.strip_prefix('-') {
        (true, unsigned)
    } else {
        (false, normalized.strip_prefix('+').unwrap_or(&normalized))
    };
    if matches!(unsigned, "inf" | "nan") {
        return Err(CompileError::Invalid(format!(
            "{label} must be finite and nonnegative, got {literal}"
        )));
    }

    if let Some((radix, digits)) = integer_radix(unsigned) {
        let value = u128::from_str_radix(digits, radix).map_err(|_| {
            CompileError::Invalid(format!(
                "{label} `{literal}` exceeds the exact integer representation"
            ))
        })?;
        return Ok(ParsedDecimal {
            negative: negative && value != 0,
            digits: value.to_string(),
            power: 0,
        });
    }

    let (mantissa, exponent) = split_decimal_exponent(unsigned, label, literal)?;
    let mut parts = mantissa.split('.');
    let whole = parts.next().unwrap_or_default();
    let fraction = parts.next().unwrap_or_default();
    if parts.next().is_some()
        || whole.is_empty() && fraction.is_empty()
        || !whole
            .bytes()
            .chain(fraction.bytes())
            .all(|byte| byte.is_ascii_digit())
    {
        return Err(CompileError::Invalid(format!(
            "{label} `{literal}` is not a decimal number"
        )));
    }
    let mut digits = format!("{whole}{fraction}");
    let significant_start = digits
        .bytes()
        .position(|byte| byte != b'0')
        .unwrap_or(digits.len());
    digits.drain(..significant_start);
    if digits.is_empty() {
        return Ok(ParsedDecimal {
            negative: false,
            digits: "0".to_owned(),
            power: 0,
        });
    }
    let exponent = exponent.map_or(Ok(0), |value| {
        value.parse::<i64>().map_err(|_| {
            let positive = !value.starts_with('-');
            decimal_range_error(label, literal, positive)
        })
    })?;
    let fraction_len = i64::try_from(fraction.len())
        .map_err(|_| decimal_range_error(label, literal, exponent.is_positive()))?;
    let mut power = exponent
        .checked_sub(fraction_len)
        .ok_or_else(|| decimal_range_error(label, literal, exponent.is_positive()))?;
    let trailing_zeros = digits
        .bytes()
        .rev()
        .take_while(|byte| *byte == b'0')
        .count();
    if trailing_zeros != 0 {
        digits.truncate(digits.len() - trailing_zeros);
        power = power
            .checked_add(i64::try_from(trailing_zeros).unwrap_or(i64::MAX))
            .ok_or_else(|| decimal_range_error(label, literal, true))?;
    }
    Ok(ParsedDecimal {
        negative,
        digits,
        power,
    })
}

fn scaled_decimal_literal(literal: &str, scale: u64, label: &str) -> Result<u64, CompileError> {
    let literal = literal.trim();
    let parsed = parsed_decimal(literal, label)?;
    if parsed.negative {
        return Err(CompileError::Invalid(format!(
            "{label} must be finite and nonnegative, got {literal}"
        )));
    }
    if parsed.digits == "0" {
        return Ok(0);
    }
    let scale_power = decimal_scale_power(scale).ok_or_else(|| {
        CompileError::Invalid(format!("{label} uses a non-decimal semantic scale {scale}"))
    })?;
    let decimal_shift = parsed
        .power
        .checked_add(scale_power)
        .ok_or_else(|| decimal_range_error(label, literal, parsed.power.is_positive()))?;
    let scaled_digits = if decimal_shift >= 0 {
        let zero_count = usize::try_from(decimal_shift)
            .map_err(|_| decimal_range_error(label, literal, true))?;
        if parsed.digits.len().saturating_add(zero_count) > 20 {
            return Err(decimal_range_error(label, literal, true));
        }
        let mut scaled = String::with_capacity(parsed.digits.len() + zero_count);
        scaled.push_str(&parsed.digits);
        scaled.extend(std::iter::repeat_n('0', zero_count));
        scaled
    } else {
        return Err(CompileError::Unsupported(format!(
            "unsupported {label} `{literal}`; exact representation requires an integer scaled value"
        )));
    };
    scaled_digits
        .parse::<u64>()
        .map_err(|_| decimal_range_error(label, literal, true))
}

fn exact_decimal_is_zero(
    scenario_text: &str,
    value: &ExactDecimal,
    label: &str,
) -> Result<bool, CompileError> {
    let value = parsed_decimal(exact_decimal_literal(scenario_text, value, label)?, label)?;
    Ok(value.digits == "0")
}

fn integer_radix(literal: &str) -> Option<(u32, &str)> {
    literal
        .strip_prefix("0x")
        .map(|digits| (16, digits))
        .or_else(|| literal.strip_prefix("0o").map(|digits| (8, digits)))
        .or_else(|| literal.strip_prefix("0b").map(|digits| (2, digits)))
}

fn decimal_scale_power(mut scale: u64) -> Option<i64> {
    let mut power = 0_i64;
    while scale > 1 && scale.is_multiple_of(10) {
        scale /= 10;
        power += 1;
    }
    (scale == 1).then_some(power)
}

fn split_decimal_exponent<'a>(
    literal: &'a str,
    label: &str,
    original: &str,
) -> Result<(&'a str, Option<&'a str>), CompileError> {
    let mut parts = literal.split(['e', 'E']);
    let mantissa = parts.next().unwrap_or_default();
    let exponent = match parts.next() {
        None => None,
        Some(value)
            if !value.is_empty()
                && !value.strip_prefix(['+', '-']).unwrap_or(value).is_empty()
                && value
                    .strip_prefix(['+', '-'])
                    .unwrap_or(value)
                    .bytes()
                    .all(|byte| byte.is_ascii_digit()) =>
        {
            Some(value)
        }
        Some(_) => {
            return Err(CompileError::Invalid(format!(
                "{label} `{original}` has an invalid decimal exponent"
            )));
        }
    };
    if parts.next().is_some() {
        return Err(CompileError::Invalid(format!(
            "{label} `{original}` has an invalid decimal exponent"
        )));
    }
    Ok((mantissa, exponent))
}

fn decimal_range_error(label: &str, literal: &str, positive: bool) -> CompileError {
    if positive {
        CompileError::Invalid(format!(
            "{label} `{literal}` exceeds the u64 representation"
        ))
    } else {
        CompileError::Unsupported(format!(
            "unsupported {label} `{literal}`; exact representation requires an integer scaled value"
        ))
    }
}

/// Resolves the configured propagation model against the built topology into a per-link delay.
///
/// Tiering is fat-tree-only on purpose: the tier names *are* fat-tree layer names, and inventing a
/// mapping for a topology whose layers are not those layers would be improvisation, not lowering.
fn link_delay_model(
    propagation: PropagationModel,
    profile: TopologyProfile,
) -> Result<LinkDelay, CompileError> {
    if let TopologyProfile::Rail(rail) = profile {
        if !matches!(propagation, PropagationModel::Undeclared) {
            return Err(CompileError::Unsupported(
                "unsupported `link.propagation_ns` or `link.propagation_tiers` on a SpectrumX \
                 topology; its link delays are `topology.spectrum_x.link_delay_ns`"
                    .to_owned(),
            ));
        }
        return Ok(LinkDelay::Rail {
            link_delay_ns: rail.link_delay_ns,
            nvlink_delay_ns: rail.nvlink_delay_ns,
        });
    }
    let tiers = match propagation {
        PropagationModel::Undeclared => return Ok(LinkDelay::Uniform(0)),
        PropagationModel::Uniform(propagation_ns) => {
            return Ok(LinkDelay::Uniform(propagation_ns));
        }
        PropagationModel::FatTreeTiers(tiers) => tiers,
    };
    let TopologyProfile::FatTree {
        edge_switches,
        aggregation_switches,
        ..
    } = profile
    else {
        return Err(CompileError::Unsupported(format!(
            "unsupported `link.propagation_tiers` on a {profile:?} topology; per-tier link delay \
             is defined only for the FatTree profile"
        )));
    };
    let core_boundary = edge_switches
        .checked_add(aggregation_switches)
        .ok_or_else(|| CompileError::Invalid("fat-tree layer boundary exceeds u64".to_owned()))?;
    Ok(LinkDelay::FatTreeTiers {
        tiers,
        core_boundary,
    })
}

/// Before custom edge overrides, use `switch.port_rate` or the rail fabric's separate rates for
/// NIC links and ASW–PSW uplinks.
#[derive(Clone, Copy, Debug)]
enum LinkRate {
    Uniform(u64),
    Rail {
        nic_bps: u64,
        uplink_bps: u64,
        nvlink_bps: u64,
    },
}

impl LinkRate {
    fn resolve(rate_bps: Option<u64>, profile: TopologyProfile) -> Result<Self, CompileError> {
        match (profile, rate_bps) {
            (TopologyProfile::Rail(rail), None) => Ok(Self::Rail {
                nic_bps: rail.nic_rate_bps,
                uplink_bps: rail.uplink_rate_bps,
                nvlink_bps: rail.nvlink_rate_bps,
            }),
            (TopologyProfile::Rail(_), Some(_)) => Err(CompileError::Unsupported(
                "unsupported `switch.port_rate` on a SpectrumX topology; its link rates are \
                 `topology.spectrum_x.nic_rate_bps` and `uplink_rate_bps`"
                    .to_owned(),
            )),
            (_, Some(rate_bps)) => Ok(Self::Uniform(rate_bps)),
            (_, None) => parse_rate("", None).map(Self::Uniform),
        }
    }

    fn of(self, key: LinkKey) -> u64 {
        match self {
            Self::Uniform(rate_bps) => rate_bps,
            Self::Rail {
                nic_bps,
                uplink_bps,
                nvlink_bps,
            } => match (key.source, key.target) {
                (PhysicalNodeKey::Host(_), PhysicalNodeKey::Host(_)) => nvlink_bps,
                (PhysicalNodeKey::Host(_), _) | (_, PhysicalNodeKey::Host(_)) => nic_bps,
                (PhysicalNodeKey::Switch(_), PhysicalNodeKey::Switch(_)) => uplink_bps,
            },
        }
    }
}

/// Propagation model resolved against one built topology.
#[derive(Clone, Copy, Debug)]
enum LinkDelay {
    Uniform(u64),
    FatTreeTiers {
        tiers: SourcePropagationTiers,
        /// First aggregation-to-core switch identity: `edge_switches + aggregation_switches`.
        core_boundary: u64,
    },
    /// On a rail fabric, NIC and ASW–PSW links share SimAI's `latency`. A same-server notification
    /// takes two NVLink hops through the server's NVSwitch.
    Rail {
        link_delay_ns: u64,
        nvlink_delay_ns: u64,
    },
}

impl LinkDelay {
    fn of(self, key: LinkKey) -> u64 {
        match self {
            Self::Uniform(propagation_ns) => propagation_ns,
            Self::Rail {
                link_delay_ns,
                nvlink_delay_ns,
            } => match (key.source, key.target) {
                (PhysicalNodeKey::Host(_), PhysicalNodeKey::Host(_)) => 2 * nvlink_delay_ns,
                _ => link_delay_ns,
            },
            Self::FatTreeTiers {
                tiers,
                core_boundary,
            } => match (key.source, key.target) {
                (PhysicalNodeKey::Host(_), _) | (_, PhysicalNodeKey::Host(_)) => {
                    tiers.host_to_edge_ns
                }
                (PhysicalNodeKey::Switch(left), PhysicalNodeKey::Switch(right)) => {
                    if left.max(right) < core_boundary {
                        tiers.edge_to_aggregation_ns
                    } else {
                        tiers.aggregation_to_core_ns
                    }
                }
            },
        }
    }
}

fn lower_impl<const ROUTES: bool, const STAGES: bool>(
    model: SupportedModel,
    graph: &petgraph::graph::UnGraph<usize, ()>,
    hosts: HostAttachments,
    profile: TopologyProfile,
    route_workers: RouteWorkers,
    inputs: &mut Option<LoweringWitnesses>,
) -> Result<(SimulationImage, BTreeMap<PhysicalNodeKey, NodeDisplay>), CompileError> {
    let mut model = model;
    // Empty random sets have no member keys to record their place in the shared RNG stream.
    // Count them only for the routing witness, before preparation consumes the declarations.
    let empty_random_sets = if ROUTES {
        model
            .flow_sets
            .iter()
            .filter(|set| set.flow_count == 0 && set.pairing == PairingPolicy::Random)
            .count()
    } else {
        0
    };
    let (fabric, workload) = prepare::<STAGES>(
        &mut model,
        graph,
        &hosts,
        profile,
        #[cfg(feature = "serving")]
        None,
    )?;
    let image = emit::<ROUTES, STAGES>(
        &model,
        graph,
        &fabric,
        workload,
        route_workers,
        (inputs, empty_random_sets),
        #[cfg(feature = "serving")]
        None,
    )?;
    Ok((image, fabric.display))
}

/// Stable physical identities are shared by every workload on a serving fabric.
struct Fabric {
    profile: TopologyProfile,
    host_topology_ids: BTreeSet<u64>,
    host_attachment_switches: BTreeMap<u64, u64>,
    switch_port_keys: BTreeSet<LpKey>,
    ids: StableIds,
    link_delay: LinkDelay,
    link_rate: LinkRate,
    display: BTreeMap<PhysicalNodeKey, NodeDisplay>,
}

struct PreparedWorkload {
    canonical: CanonicalFlows,
    notify: NotifyLowering,
    roce_keys: Vec<RoceTrafficKey>,
    groups_csv: String,
}

fn prepare<const STAGES: bool>(
    model: &mut SupportedModel,
    graph: &petgraph::graph::UnGraph<usize, ()>,
    hosts: &HostAttachments,
    profile: TopologyProfile,
    #[cfg(feature = "serving")] declarations: Option<&serving::Declarations>,
) -> Result<(Fabric, PreparedWorkload), CompileError> {
    if model.pfc.as_ref().is_some_and(|pfc| pfc.tiers.is_some())
        && !matches!(profile, TopologyProfile::Rail(_))
    {
        return Err(CompileError::Unsupported(
            "unsupported `link.pfc.by_tier` off the SpectrumX rail fabric; switch tiers are rail tiers".to_owned(),
        ));
    }
    if model.credit.is_some() {
        validate_credit_topology_scope(graph, profile)?;
    }
    if model
        .edge_attributes
        .as_ref()
        .is_some_and(|rows| profile != TopologyProfile::Custom || rows.len() != graph.edge_count())
    {
        return Err(CompileError::Invalid(
            "`link.edge_attributes` requires one row per custom graph edge".to_owned(),
        ));
    }
    let link_delay = link_delay_model(model.propagation, profile)?;
    let link_rate = LinkRate::resolve(model.rate_bps, profile)?;
    let switch_topology_ids = graph
        .node_indices()
        .map(|node| u64::try_from(node.index()))
        .collect::<Result<BTreeSet<_>, _>>()
        .map_err(|_| CompileError::Invalid("topology node identity exceeds u64".to_owned()))?;
    let host_count = hosts.len();
    let host_topology_ids = hosts
        .host_ids()
        .iter()
        .copied()
        .map(u64::try_from)
        .collect::<Result<BTreeSet<_>, _>>()
        .map_err(|_| CompileError::Invalid("host topology identity exceeds u64".to_owned()))?;
    if host_topology_ids.len() != host_count {
        return Err(CompileError::Unsupported(
            "unsupported duplicate host topology identity".to_owned(),
        ));
    }

    let host_attachment_switches = hosts
        .iter()
        .map(|host| {
            Ok((
                u64::try_from(host.host_id).map_err(|_| {
                    CompileError::Invalid("host topology identity exceeds u64".to_owned())
                })?,
                u64::try_from(host.switch_id).map_err(|_| {
                    CompileError::Invalid("host attachment switch identity exceeds u64".to_owned())
                })?,
            ))
        })
        .collect::<Result<BTreeMap<_, _>, CompileError>>()?;
    for (&host, &switch) in &host_attachment_switches {
        if !switch_topology_ids.contains(&switch) {
            return Err(CompileError::Invalid(format!(
                "host topology identity {host} attaches to missing switch {switch}"
            )));
        }
    }

    let mut link_keys = BTreeSet::new();
    let mut undirected_edges = BTreeSet::new();
    for edge in graph.edge_references() {
        let left = u64::try_from(edge.source().index())
            .map_err(|_| CompileError::Invalid("topology edge source exceeds u64".to_owned()))?;
        let right = u64::try_from(edge.target().index())
            .map_err(|_| CompileError::Invalid("topology edge target exceeds u64".to_owned()))?;
        // A two-site torus axis wraps onto the same neighbour. Keep its second
        // cable as a distinct pair of ports. The low 32 bits are the graph's
        // switch index, and shortest-path routing uses the untagged cable in
        // both directions. A one-site axis has two ends at the same switch.
        let pair = (left.min(right), left.max(right));
        let (left, right) = if left == right {
            if profile != TopologyProfile::Torus {
                return Err(CompileError::Unsupported(format!(
                    "unsupported self-loop at switch topology identity {left}"
                )));
            }
            let port = 2 * edge.id().index() as u64 + 1;
            (left | (port << 32), right | ((port + 1) << 32))
        } else if !undirected_edges.insert(pair) {
            if profile != TopologyProfile::Torus {
                return Err(CompileError::Unsupported(format!(
                    "unsupported parallel physical links between switch topology identities {} and {}",
                    pair.0, pair.1
                )));
            }
            (left | (1 << 32), right | (1 << 32))
        } else {
            (left, right)
        };
        link_keys.insert(LinkKey {
            source: PhysicalNodeKey::Switch(left),
            target: PhysicalNodeKey::Switch(right),
        });
        link_keys.insert(LinkKey {
            source: PhysicalNodeKey::Switch(right),
            target: PhysicalNodeKey::Switch(left),
        });
    }
    for (&host, &switch) in &host_attachment_switches {
        link_keys.insert(LinkKey {
            source: PhysicalNodeKey::Host(host),
            target: PhysicalNodeKey::Switch(switch),
        });
        link_keys.insert(LinkKey {
            source: PhysicalNodeKey::Switch(switch),
            target: PhysicalNodeKey::Host(host),
        });
    }

    if model.routing == RoutingPolicy::Adaptive {
        adaptive::check_topology(profile, graph, hosts)?;
    }
    let switch_port_keys = link_keys
        .iter()
        .copied()
        .filter_map(|egress| match egress.source {
            PhysicalNodeKey::Switch(switch) if model.routing == RoutingPolicy::Adaptive => {
                Some(LpKey::Switch(switch))
            }
            PhysicalNodeKey::Switch(switch) => Some(LpKey::SwitchPort { switch, egress }),
            PhysicalNodeKey::Host(_) => None,
        })
        .collect::<BTreeSet<_>>();
    let node_keys = host_topology_ids
        .iter()
        .copied()
        .map(LpKey::Host)
        .chain(switch_port_keys.iter().copied())
        .collect::<Vec<_>>();
    let mut groups_csv = String::new();
    let mut canonical = canonical_flows::<STAGES>(
        std::mem::take(&mut model.explicit_flows),
        std::mem::take(&mut model.flow_sets),
        (
            std::mem::take(&mut model.collectives),
            std::mem::take(&mut model.computes),
            &model.streams,
        ),
        profile,
        (&host_topology_ids, hosts),
        model.seed,
        &mut groups_csv,
    )?;
    let notify = NotifyLowering::plan(&mut canonical.flows, profile)?;
    #[cfg(feature = "serving")]
    let notify = if let Some(declarations) = declarations {
        declarations.add_links(&mut link_keys);
        declarations.apply(notify, true)?
    } else {
        notify
    };
    for &(source, target) in notify.lanes.keys() {
        link_keys.insert(LinkKey {
            source: PhysicalNodeKey::Host(source),
            target: PhysicalNodeKey::Host(target),
        });
    }
    let ids = StableIds::new(node_keys, link_keys.iter().copied())?;
    let display = display::resolve(std::mem::take(&mut model.nodes), profile, &ids)?;
    let fabric = Fabric {
        profile,
        host_topology_ids,
        host_attachment_switches,
        switch_port_keys,
        ids,
        link_delay,
        link_rate,
        display,
    };
    Ok((
        fabric,
        PreparedWorkload {
            canonical,
            notify,
            roce_keys: std::mem::take(&mut model.roce_keys),
            groups_csv,
        },
    ))
}

impl Fabric {
    fn nodes(&self) -> Result<Vec<NodeDescriptor>, CompileError> {
        let Self {
            host_topology_ids,
            switch_port_keys,
            ids,
            ..
        } = self;
        let host_slots = dense_ids(host_topology_ids.iter().copied().map(LpKey::Host))?;
        let switch_slots = dense_ids(switch_port_keys.iter().copied())?;
        let nodes = ids
            .nodes()
            .map(|(key, id)| {
                let (kind, slot) = match key {
                    LpKey::Host(_) => (NodeKind::Host, host_slots[&key]),
                    LpKey::SwitchPort { .. } | LpKey::Switch(_) => {
                        (NodeKind::Switch, switch_slots[&key])
                    }
                };
                let state_slot = u32::try_from(slot).map_err(|_| {
                    CompileError::Invalid(format!("{kind:?} state slot exceeds u32"))
                })?;
                Ok(NodeDescriptor {
                    id,
                    kind,
                    state_slot,
                })
            })
            .collect::<Result<Vec<_>, CompileError>>()?;
        Ok(nodes)
    }

    fn ports(
        &self,
        model: &SupportedModel,
        graph: &petgraph::graph::UnGraph<usize, ()>,
    ) -> Result<(Vec<SwitchState>, Vec<LinkDescriptor>), CompileError> {
        let Self {
            switch_port_keys,
            ids,
            link_rate,
            link_delay,
            ..
        } = self;
        let queue = |egress| SwitchQueueState {
            egress_link: Some(egress),
            scheduler: model.scheduler.clone(),
            queue_capacity_packets: model.queue_capacity_packets,
            drop_mark: model.drop_mark,
            pfc: None,
            queue: VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
        };
        let mut switch_states: Vec<SwitchState> = switch_port_keys
            .iter()
            .map(|key| {
                let (switch, queues) = match *key {
                    LpKey::SwitchPort { switch, egress } => (switch, vec![queue(ids.link(egress))]),
                    LpKey::Switch(switch) => (switch, ids.links_from(switch).map(queue).collect()),
                    LpKey::Host(_) => unreachable!("the keys are those of switches"),
                };
                SwitchState {
                    // Discard the port tag on parallel torus links.
                    physical_switch: switch & u64::from(u32::MAX),
                    queues,
                    next_origin_seq: 0,
                    arrived_packets: 0,
                    dropped_packets: 0,
                    departed_packets: 0,
                }
            })
            .collect();
        let mut links = ids
            .links()
            .map(|(key, id)| LinkDescriptor {
                id,
                source: ids.node(LpKey::for_link_source(key)),
                target: ids.node(LpKey::for_link_target(key)),
                rate_bps: link_rate.of(key),
                propagation_ns: link_delay.of(key),
            })
            .collect::<Vec<_>>();
        if let Some(rows) = &model.edge_attributes {
            // The custom builder inserts edges in TOML order. Stable link IDs instead sort
            // by endpoint, so resolve both directions before deriving policies and channels.
            for edge in graph.edge_references() {
                let row = &rows[edge.id().index()];
                let a = PhysicalNodeKey::Switch(edge.source().index() as u64);
                let b = PhysicalNodeKey::Switch(edge.target().index() as u64);
                for (source, target) in [(a, b), (b, a)] {
                    let id = ids.link(LinkKey { source, target });
                    let link = &mut links[id.0 as usize];
                    link.propagation_ns = row.propagation_ns.get();
                    if let Some(rate) = row.rate_bps {
                        link.rate_bps = rate.get();
                    }
                }
            }
        }
        // Apply ECN rows by egress link rate in a separate pass only when configured. Keeping the
        // initial port map infallible preserves its exact size hint and avoids reallocations.
        if let Some(rows) = &model.ecn_by_rate {
            for queue in switch_states.iter_mut().flat_map(|state| &mut state.queues) {
                let egress = queue.egress_link.expect("each port owns an egress");
                let rate_bps = links[egress.0 as usize].rate_bps;
                let policy = *rows.get(&rate_bps).ok_or_else(|| {
                    CompileError::Invalid(format!(
                        "`switch.ecn_by_rate` has no row for a {rate_bps} b/s egress link"
                    ))
                })?;
                queue.drop_mark = DropMarkPolicy::EcnRamp(policy);
            }
        }
        Ok((switch_states, links))
    }
}

/// Both the ordinary compiler and the serving scheduler emit their normalized operations here.
fn emit<const ROUTES: bool, const STAGES: bool>(
    model: &SupportedModel,
    graph: &petgraph::graph::UnGraph<usize, ()>,
    fabric: &Fabric,
    workload: PreparedWorkload,
    route_workers: RouteWorkers,
    (inputs, empty_random_sets): (&mut Option<LoweringWitnesses>, usize),
    #[cfg(feature = "serving")] mut serving: Option<&mut serving::Emission<'_>>,
) -> Result<SimulationImage, CompileError> {
    let Fabric {
        profile,
        host_topology_ids,
        host_attachment_switches,
        ids,
        link_rate,
        ..
    } = fabric;
    let profile = *profile;
    let PreparedWorkload {
        canonical,
        notify,
        roce_keys,
        groups_csv,
    } = workload;
    let CanonicalFlows {
        flows,
        collectives: collective_table,
        computes: compute_table,
        seeded: seeded_all_to_alls,
        streams: stage_streams,
    } = canonical;
    let has_plb = roce_keys.iter().any(|key| key.control.plb().is_some());
    #[cfg(feature = "serving")]
    if has_plb && serving.is_some() {
        return Err(CompileError::Unsupported(
            "serving grafts do not support PLB".into(),
        ));
    }
    if model.routing == RoutingPolicy::Adaptive {
        adaptive::check_uses(adaptive::Uses {
            bbr: flows.iter().any(|flow| bbr::is_bbr_flow(&flow.traffic)),
            #[cfg(feature = "serving")]
            serving_graft: serving.is_some(),
            ecmp_manifest: ROUTES,
            ..Default::default()
        })?;
    }
    if (ROUTES || model.credit.is_some())
        && roce_keys
            .iter()
            .any(|key| matches!(key.control, RoceControlKey::Nscc(_)))
    {
        return Err(CompileError::Unsupported(
            if ROUTES {
                "ECMP manifest checker cannot replay NSCC ACKs"
            } else {
                "NSCC does not support link credits"
            }
            .into(),
        ));
    }
    if ROUTES
        && roce_keys
            .iter()
            .any(|key| matches!(key.control, RoceControlKey::Falcon(_)))
    {
        return Err(CompileError::Unsupported(
            "ECMP manifest export does not support Falcon flows".into(),
        ));
    }
    if (ROUTES || model.credit.is_some())
        && flows
            .iter()
            .any(|flow| matches!(flow.traffic.kind, TrafficKind::Tcp(_, KeyFlag(true))))
    {
        if flows.iter().any(|flow| bbr::is_bbr_flow(&flow.traffic)) {
            return Err(CompileError::Unsupported(
                if ROUTES {
                    "ECMP manifest export does not support BBR"
                } else {
                    "BBR does not support link credits"
                }
                .into(),
            ));
        }
        return Err(CompileError::Unsupported(
            if ROUTES {
                "ECMP manifest export does not support SACK"
            } else {
                "SACK does not support link credits"
            }
            .into(),
        ));
    }
    if ROUTES {
        if has_plb {
            return Err(CompileError::Unsupported(
                "ECMP manifest export does not support PLB".into(),
            ));
        }
        if model.trim.is_some() {
            return Err(CompileError::Unsupported(
                "ECMP manifest export does not support switch.trim".into(),
            ));
        }
        if !STAGES && model.routing == RoutingPolicy::ShortestPath {
            return Err(CompileError::Unsupported(
                "ECMP manifest export requires `routing.policy = \"FatTreeEcmp\"` or \"SimAiEcmp\""
                    .to_owned(),
            ));
        }
        let routing = build_routing_inputs(
            model.routing,
            model.seed,
            profile,
            graph.node_count() as u64,
            host_attachment_switches,
            ids,
            &flows,
            &collective_table,
            &roce_keys,
            empty_random_sets,
        )?;
        let (stages_csv, rail_csv) = if STAGES {
            (
                witnesses::stages_csv(&flows, &notify),
                witnesses::rail_csv(profile),
            )
        } else {
            Default::default()
        };
        *inputs = Some(LoweringWitnesses {
            routing,
            groups_csv,
            stages_csv,
            rail_csv,
        });
    }
    // Flow `i` of the sorted table is `FlowId(i)`; predecessors resolve by key position.
    let flow_ids = CanonicalFlowIds::new(&flows)?;
    let routed_flows = flows.iter().enumerate().filter(|(_, flow)| flow.routed());
    // ShortestPath consumes its route table in flow order and reverses the forward switch path for
    // feedback. The ECMP policies route each flow themselves once the descriptors exist.
    let shortest = model.routing == RoutingPolicy::ShortestPath;
    let route_table = if shortest {
        compute_shortest_path_route_table_with(
            graph,
            routed_flows.map(|(index, flow)| {
                (
                    index,
                    NodeIndex::new(host_attachment_switches[&flow.source] as usize),
                    NodeIndex::new(host_attachment_switches[&flow.target] as usize),
                )
            }),
            route_workers,
        )
        .map_err(|error| match error {
            RouteTableError::Unreachable(index) => unreachable_flow(&flows[index]),
            RouteTableError::DuplicateKey(_) => {
                CompileError::Invalid("duplicate internal flow route key".to_string())
            }
            RouteTableError::UnsupportedTopology => CompileError::Invalid(
                "shortest-path certificate failed on the switch graph".to_owned(),
            ),
        })?
    } else {
        BTreeMap::new()
    };
    let mut flow_descriptors = descriptors::descriptors(&flows, ids, &roce_keys);
    // The route table holds every routed flow, keyed in flow order.
    for (index, switch_path) in route_table {
        let flow = &flows[index];
        let reverse_switch_path = switch_path.iter().rev().copied().collect::<Vec<_>>();
        descriptors::set_route(
            &mut flow_descriptors,
            index,
            routes::image_route(ids, flow.source, flow.target, &switch_path),
            routes::image_route(ids, flow.target, flow.source, &reverse_switch_path),
        );
    }
    let refused = |refusal| match refusal {
        routes::Refusal::NotRail => CompileError::Unsupported(
            "unsupported `routing.policy = \"SimAiEcmp\"` on a topology that is not the \
             SpectrumX rail fabric"
                .to_owned(),
        ),
        routes::Refusal::Endpoint => {
            CompileError::Invalid("SimAI routes connect GPUs of the rail fabric".to_owned())
        }
        routes::Refusal::NotFatTree => CompileError::Unsupported(
            "unsupported `routing.policy = \"FatTreeEcmp\"` on a topology that is not a canonical \
             fat tree; equal-cost multipath selection is defined only for the FatTree profile"
                .to_owned(),
        ),
        routes::Refusal::Unreachable(index) => unreachable_flow(&flows[index]),
    };
    match model.routing {
        // `check_uses` has refused a graft of an adaptive image.
        RoutingPolicy::ShortestPath | RoutingPolicy::Adaptive => {}
        RoutingPolicy::SimAiEcmp => {
            // A serving fragment continues the ports of its private ordinal copy.
            let mut ordinals = BTreeMap::new();
            #[cfg(feature = "serving")]
            if let Some(plan) = serving.as_deref_mut() {
                ordinals = std::mem::take(&mut plan.ordinals);
            }
            routes::simai(
                profile,
                flows.as_slice(),
                &mut ordinals,
                ids,
                flow_descriptors.as_mut_slice(),
            )
            .map_err(refused)?;
            #[cfg(feature = "serving")]
            if let Some(plan) = serving.as_deref_mut() {
                plan.ordinals = ordinals;
            }
        }
        RoutingPolicy::FatTreeEcmp => routes::fat_tree(
            graph,
            flows.as_slice(),
            &EcmpHashes {
                flows: &flows,
                attachments: host_attachment_switches,
                // The hash stands in for a switch's header hash. It is taken from the flow's own
                // semantic key, so it is a pure function of the scenario text.
                seed: model.seed ^ 0x4543_4d50_5f48_4153,
                collectives: &collective_table,
                computes: &compute_table,
                roce_keys: &roce_keys,
            },
            ids,
            flow_descriptors.as_mut_slice(),
        )
        .map_err(refused)?,
        RoutingPolicy::Spray(_) =>
        {
            #[cfg(feature = "serving")]
            if serving.is_some() {
                return Err(CompileError::Unsupported(
                    "serving grafts do not support `routing.policy = \"Spray\"`".to_owned(),
                ));
            }
        }
    }
    let spray_image = if has_plb
        || matches!(
            model.routing,
            RoutingPolicy::Spray(_) | RoutingPolicy::Adaptive
        ) {
        let config = match model.routing {
            RoutingPolicy::Spray(config) => config,
            RoutingPolicy::Adaptive => days_executor::SprayConfig::ADAPTIVE,
            _ => days_executor::SprayConfig::STATIC,
        };
        Some(spray::build_spray_image(
            config,
            model.seed,
            profile,
            graph,
            host_topology_ids,
            host_attachment_switches,
            ids,
            &flows,
            &collective_table,
            &compute_table,
            &roce_keys,
            flow_descriptors.as_mut_slice(),
        )?)
    } else {
        None
    };
    validate_input_bounds(&flows)?;

    // Payload IDs need only the stride. Materialize node slots at their first use below.
    let node_count = u64::try_from(ids.nodes().len())
        .map_err(|_| CompileError::Invalid("node count exceeds u64".to_owned()))?;

    // The exact size of every host's tables. A stage notify has no receiver state: its one
    // arrival carries the whole chunk.
    let mut table_counts = BTreeMap::<LpKey, HostTableCounts>::new();
    for flow in &flows {
        table_counts
            .entry(LpKey::Host(flow.source))
            .or_default()
            .generators += 1;
        if flow.notify_delay_ns().is_some() {
            continue;
        }
        if matches!(flow.traffic.kind, TrafficKind::Constant) {
            continue;
        }
        let counts = table_counts.entry(LpKey::Host(flow.target)).or_default();
        match flow.traffic.kind {
            TrafficKind::Roce(ordinal) => {
                let roce = roce_key(&roce_keys, ordinal);
                if matches!(roce.control, RoceControlKey::Falcon(_)) {
                    // `SimulationImage::enable_falcon` sets up both ends.
                } else if matches!(roce.control, RoceControlKey::Swift(_)) {
                    counts.swift_receivers += 1;
                } else if matches!(roce.recovery, RoceRecoveryKey::Selective { .. }) {
                    counts.roce_selective_receivers += 1;
                    table_counts
                        .entry(LpKey::Host(flow.source))
                        .or_default()
                        .roce_selective_senders += 1;
                } else {
                    counts.roce_receivers += 1;
                }
            }
            TrafficKind::Tcp(..) => counts.tcp_receivers += 1,
            TrafficKind::Constant => {}
        }
    }
    // Each host's generator table and stage table.
    let mut generators_by_source = table_counts
        .iter()
        .filter(|(_, counts)| counts.generators != 0)
        .map(|(&host, counts)| (host, HostTables::with_capacity(counts.generators)))
        .collect::<BTreeMap<_, _>>();
    let mut nscc_hosts = BTreeMap::<LpKey, days_executor::roce_selective::NsccHost>::new();
    let mut swift_receivers_by_target = BTreeMap::<LpKey, Vec<SwiftReceiverState>>::new();
    for (&host, counts) in &table_counts {
        if counts.swift_receivers != 0 {
            swift_receivers_by_target.insert(host, Vec::with_capacity(counts.swift_receivers));
        }
    }
    let mut falcon_pairs = Vec::new();
    let mut bbr_senders = Vec::new();
    let mut payload_sequences = BTreeMap::<LpKey, u64>::new();
    let mut initial_packets = Vec::with_capacity(flows.len());
    let mut initial_event_inputs = Vec::<(LpKey, u64, FlowId, PayloadId, EventKind)>::new();
    // The predecessor runs of join stages, in flow order.
    let mut stage_joins = Vec::new();
    for (flow, descriptor) in flows.iter().zip(&flow_descriptors) {
        let source = LpKey::Host(flow.source);
        if let Some(delay_ns) = flow.notify_delay_ns() {
            let stage = flow
                .collective
                .as_deref()
                .expect("a stage notify carries a collective stage");
            let lane_ns = notify.lanes[&(flow.source, flow.target)];
            // A stage without predecessors starts with its collective (an ungated root). Root
            // messages start at the same initial delay as the collective's fabric roots; the
            // sender's timer runs `delay - lane`, then its notify crosses the lane in `lane`.
            let root = stage.local.is_none() && stage.inbound.is_none();
            let Some((lead_ns, start)) = notify::timer(
                delay_ns,
                lane_ns,
                flow.traffic.initial_delay_ns,
                root,
                model.stop_time_ns,
            ) else {
                return Err(CompileError::Invalid(format!(
                    "stage notify timer of flow {} -> {} exceeds u64",
                    flow.source, flow.target
                )));
            };
            let next_emission = match start {
                notify::Start::Blocked => ScheduledEmission {
                    status: GeneratorStatus::Blocked,
                    departure_time_ns: 0,
                    payload: PayloadId(0),
                },
                notify::Start::Stopped(due_ns) => ScheduledEmission {
                    status: GeneratorStatus::Stopped,
                    departure_time_ns: due_ns,
                    payload: PayloadId(0),
                },
                notify::Start::Scheduled(root_timer_ns) => {
                    // Its notify names the sender's timer and then crosses to the target.
                    let sequence = payload_sequences.entry(source).or_default();
                    let payload = allocate_payload_id(
                        ids.node(source),
                        node_count,
                        *sequence,
                        "stage notify payload sequence",
                    )?;
                    *sequence = sequence.checked_add(1).ok_or_else(|| {
                        CompileError::Invalid(format!(
                            "stage notify payload sequence overflow at {source:?}"
                        ))
                    })?;
                    initial_packets.push(PacketDescriptor {
                        id: payload,
                        flow: descriptor.id,
                        size_bytes: stage.chunk_bytes,
                        ecn_marked: false,
                        kind: PacketKind::StageNotify,
                    });
                    initial_event_inputs.push((
                        source,
                        root_timer_ns,
                        descriptor.id,
                        payload,
                        EventKind::PacingTimer,
                    ));
                    ScheduledEmission {
                        status: GeneratorStatus::Scheduled,
                        departure_time_ns: root_timer_ns,
                        payload,
                    }
                }
            };
            let (identity, dependencies) = collective_stage_record(
                stage,
                rendezvous_join::identity(&flow.key, &collective_table),
                &flow_ids,
                &mut stage_joins,
            )?;
            generators_by_source
                .get_mut(&source)
                .expect("every source host's tables were counted")
                .push((
                    FlowGeneratorState {
                        flow: descriptor.id,
                        packets_emitted: 0,
                        bytes_emitted: 0,
                        next_emission,
                        rng_state: generator_seed(
                            model.seed,
                            &flow.key,
                            &collective_table,
                            compute_table.as_slice(),
                            &roce_keys,
                        ),
                        feedback: GeneratorFeedbackState {
                            arrivals: 0,
                            outstanding_bytes: 0,
                            unacknowledged_bytes: 0,
                        },
                        kind: FlowGeneratorKind::Constant(ConstantGenerator {
                            // A stage notify's lane latency (the image's one record of it per message).
                            first_departure_ns: lane_ns,
                            interval_ns: lead_ns,
                            packet_size_bytes: stage.chunk_bytes,
                            termination: GeneratorTermination::Bytes(stage.chunk_bytes),
                        }),
                    },
                    Some(CollectiveStage {
                        role: StageRole::Collective(identity),
                        dependencies,
                        activated: root,
                    }),
                ));
            continue;
        }
        if let Some(compute) = &flow.compute {
            let root = compute.local.is_none() && compute.inbound.is_none();
            let next_emission = if !root {
                ScheduledEmission {
                    status: GeneratorStatus::Blocked,
                    departure_time_ns: 0,
                    payload: PayloadId(0),
                }
            } else if compute.duration_ns > model.stop_time_ns {
                ScheduledEmission {
                    status: GeneratorStatus::Stopped,
                    departure_time_ns: compute.duration_ns,
                    payload: PayloadId(0),
                }
            } else {
                // A root compute interval starts at time zero; its zero-byte token names the
                // timer event that completes it and is never enqueued or transmitted.
                let sequence = payload_sequences.entry(source).or_default();
                let payload = allocate_payload_id(
                    ids.node(source),
                    node_count,
                    *sequence,
                    "compute timer payload sequence",
                )?;
                *sequence = sequence.checked_add(1).ok_or_else(|| {
                    CompileError::Invalid(format!(
                        "compute timer payload sequence overflow at {source:?}"
                    ))
                })?;
                initial_packets.push(PacketDescriptor {
                    id: payload,
                    flow: descriptor.id,
                    size_bytes: 0,
                    ecn_marked: false,
                    kind: PacketKind::Data,
                });
                initial_event_inputs.push((
                    source,
                    compute.duration_ns,
                    descriptor.id,
                    payload,
                    EventKind::PacingTimer,
                ));
                ScheduledEmission {
                    status: GeneratorStatus::Scheduled,
                    departure_time_ns: compute.duration_ns,
                    payload,
                }
            };
            let local = flow_ids.resolve(&compute.local, &mut stage_joins)?;
            let inbound = flow_ids.resolve(&compute.inbound, &mut stage_joins)?;
            generators_by_source
                .get_mut(&source)
                .expect("every source host's tables were counted")
                .push((
                    FlowGeneratorState {
                        flow: descriptor.id,
                        packets_emitted: 0,
                        bytes_emitted: 0,
                        next_emission,
                        rng_state: generator_seed(
                            model.seed,
                            &flow.key,
                            &collective_table,
                            compute_table.as_slice(),
                            &roce_keys,
                        ),
                        feedback: GeneratorFeedbackState {
                            arrivals: 0,
                            outstanding_bytes: 0,
                            unacknowledged_bytes: 0,
                        },
                        kind: FlowGeneratorKind::Constant(ConstantGenerator {
                            first_departure_ns: 0,
                            interval_ns: compute.duration_ns,
                            packet_size_bytes: 0,
                            termination: GeneratorTermination::Bytes(0),
                        }),
                    },
                    Some(CollectiveStage {
                        role: StageRole::Compute(ComputeStage {
                            compute_id: compute.compute_id,
                            group_size: compute.group_size,
                            rank: compute.rank,
                            duration_ns: compute.duration_ns,
                        }),
                        dependencies: StageDependencies {
                            local,
                            inbound,
                            inbound_predecessor_bytes: compute.inbound_predecessor_bytes,
                            inbound_bytes_received: 0,
                            local_completed: 0,
                        },
                        activated: root,
                    }),
                ));
            continue;
        }
        let emission_count = packet_count(&flow.traffic);
        // Nothing has run at lowering, so a stage is ready exactly when it waits for nothing.
        let collective_ready = flow
            .collective
            .as_ref()
            .is_none_or(|stage| stage.local.is_none() && stage.inbound.is_none());
        let mut sender: Option<FlowGeneratorKind> = None;
        let next_emission = if let TrafficKind::Roce(ordinal) = flow.traffic.kind {
            let roce = roce_key(&roce_keys, ordinal);
            let Termination::Bytes(total) = flow.traffic.termination else {
                unreachable!("RoCE validation requires byte termination")
            };
            if let RoceControlKey::Falcon(FalconKey(ref key)) = roce.control {
                let start_ns = flow.traffic.initial_delay_ns;
                let control = falcon::lowered_control(
                    key,
                    flow.traffic.packet_size_bytes,
                    total,
                    descriptor.route.len(),
                    start_ns.max(model.stop_time_ns),
                )?;
                let mut token = |host: LpKey, kind: PacketKind| {
                    let label = "Falcon timer token payload sequence";
                    let sequence = payload_sequences.entry(host).or_default();
                    let id = allocate_payload_id(ids.node(host), node_count, *sequence, label)?;
                    *sequence = sequence.checked_add(1).ok_or_else(|| {
                        CompileError::Invalid(format!("{label} overflow at {host:?}"))
                    })?;
                    initial_packets.push(PacketDescriptor {
                        id,
                        flow: descriptor.id,
                        size_bytes: 0,
                        ecn_marked: false,
                        kind,
                    });
                    Ok::<_, CompileError>(id)
                };
                let pace = token(source, PacketKind::FalconPacingTimer)?;
                let ack = token(LpKey::Host(flow.target), PacketKind::FalconAckTimer)?;
                let armed = collective_ready && start_ns <= model.stop_time_ns;
                if armed {
                    initial_event_inputs.push((
                        source,
                        start_ns,
                        descriptor.id,
                        pace,
                        EventKind::PacingTimer,
                    ));
                }
                let control = SwiftGenerator {
                    pacing_timer_payload: pace,
                    ..control
                };
                falcon_pairs.push((
                    descriptor.id,
                    days_executor::falcon::new_sender(control, key.config),
                    days_executor::falcon::new_receiver(&control, key.config, ack),
                ));
                sender = Some(FlowGeneratorKind::Falcon(FalconHandle {
                    mtu_bytes: flow.traffic.packet_size_bytes,
                    total_bytes: total,
                    pacing_timer_payload: pace,
                    timer_ns: None,
                    pacer_armed: armed,
                }));
                ScheduledEmission {
                    status: match (collective_ready, armed) {
                        (false, _) => GeneratorStatus::Blocked,
                        (true, true) => GeneratorStatus::Scheduled,
                        (true, false) => GeneratorStatus::Stopped,
                    },
                    departure_time_ns: if collective_ready { start_ns } else { 0 },
                    payload: pace,
                }
            } else if let RoceControlKey::Swift(ref swift) = roce.control {
                if model.stop_time_ns > SWIFT_MAX_TIME_NS {
                    return Err(CompileError::Invalid(format!(
                        "Swift requires simulation stop time <= {SWIFT_MAX_TIME_NS} ns"
                    )));
                }
                if flow.traffic.initial_delay_ns > SWIFT_MAX_TIME_NS {
                    return Err(CompileError::Invalid(format!(
                        "Swift flow initial delay exceeds {SWIFT_MAX_TIME_NS} ns"
                    )));
                }
                let forward_hops = u32::try_from(descriptor.route.len()).map_err(|_| {
                    CompileError::Invalid("Swift forward route length exceeds u32".to_owned())
                })?;
                let hop_total = swift
                    .hop_ns
                    .checked_mul(u64::from(forward_hops))
                    .ok_or_else(|| {
                        CompileError::Invalid(
                            "Swift `hop_ns * forward_hops` exceeds u64".to_owned(),
                        )
                    })?;
                swift
                    .base_target_ns
                    .checked_add(hop_total)
                    .and_then(|v| v.checked_add(swift.flow_scale_ns))
                    .ok_or_else(|| {
                        CompileError::Invalid(
                            "Swift `base_target_ns + hop_ns * forward_hops + flow_scale_ns` exceeds u64"
                                .to_owned(),
                        )
                    })?;
                let seq = payload_sequences.entry(source).or_default();
                let pace_token = allocate_payload_id(
                    ids.node(source),
                    node_count,
                    *seq,
                    "Swift pacing token payload sequence",
                )?;
                *seq = seq.checked_add(1).ok_or_else(|| {
                    CompileError::Invalid(format!(
                        "Swift pacing token payload sequence overflow at {source:?}"
                    ))
                })?;
                let target = LpKey::Host(flow.target);
                let target_seq = payload_sequences.entry(target).or_default();
                let drain_token = allocate_payload_id(
                    ids.node(target),
                    node_count,
                    *target_seq,
                    "Swift drain token payload sequence",
                )?;
                *target_seq = target_seq.checked_add(1).ok_or_else(|| {
                    CompileError::Invalid(format!(
                        "Swift drain token payload sequence overflow at {target:?}"
                    ))
                })?;
                initial_packets.push(PacketDescriptor {
                    id: pace_token,
                    flow: descriptor.id,
                    size_bytes: 0,
                    ecn_marked: false,
                    kind: PacketKind::SwiftPacingTimer,
                });
                initial_packets.push(PacketDescriptor {
                    id: drain_token,
                    flow: descriptor.id,
                    size_bytes: 0,
                    ecn_marked: false,
                    kind: PacketKind::SwiftDrainTimer,
                });
                let start_ns = flow.traffic.initial_delay_ns;
                let armed = start_ns <= model.stop_time_ns;
                if armed {
                    initial_event_inputs.push((
                        source,
                        start_ns,
                        descriptor.id,
                        pace_token,
                        EventKind::PacingTimer,
                    ));
                }
                sender = Some(FlowGeneratorKind::Swift(SwiftGenerator {
                    mtu_bytes: flow.traffic.packet_size_bytes,
                    total_bytes: total,
                    pacing_timer_payload: pace_token,
                    next_psn: 0,
                    snd_una: 0,
                    rto_ns: roce.retransmit_timeout_ns,
                    min_rto_ns: roce.retransmit_timeout_ns,
                    rto_deadline_ns: 0,
                    base_target_ns: swift.base_target_ns,
                    hop_ns: swift.hop_ns,
                    flow_scale_ns: swift.flow_scale_ns,
                    smoothed_rtt_ns: 0,
                    smoothed_delay_ns: 0,
                    fcwnd_q16: swift.initial_cwnd_q16,
                    ncwnd_q16: swift.initial_cwnd_q16,
                    fabric_marker_ns: 0,
                    nic_marker_ns: 0,
                    inter_packet_gap_ns: 0,
                    last_send_ns: 0,
                    min_cwnd_q16: swift.min_cwnd_q16,
                    max_cwnd_packets: u64::from(swift.max_cwnd_packets),
                    ai_q16: swift.ai_q16,
                    beta_q16: swift.beta_q16,
                    max_cut_q16: swift.max_cut_q16,
                    ema_q16: swift.ema_q16,
                    retransmit_count: 0,
                    forward_hops,
                    rx_target: swift.rx_target,
                    ncwnd_direction: SWIFT_NIC_INCREASE,
                    has_sample: false,
                    has_sent: false,
                    in_retransmit: false,
                    pacer_armed: armed,
                }));
                swift_receivers_by_target
                    .get_mut(&target)
                    .expect("every Swift target's receivers were counted")
                    .push(SwiftReceiverState {
                        flow: descriptor.id,
                        total_bytes: total,
                        mtu_bytes: flow.traffic.packet_size_bytes,
                        expected_psn: 0,
                        ack_every_packets: roce.ack_every_packets,
                        packets_since_ack: 0,
                        ack_size_bytes: roce.ack_size_bytes,
                        nack_interval_ns: roce.nack_interval_ns,
                        last_nack: None,
                        duplicate_ack: roce.duplicate_ack.0,
                        rx_packets: swift.rx_packets,
                        rx_bytes: swift.rx_bytes,
                        rx_service_bps: swift.rx_service_bps,
                        ema_q16: swift.ema_q16,
                        used_packets: 0,
                        used_bytes: 0,
                        ema_packets_q16: 0,
                        ema_bytes_q16: 0,
                        last_finish_ns: 0,
                        drain_timer_payload: drain_token,
                        drain_armed: false,
                        ring_head: 0,
                        ring_len: 0,
                        ring: vec![
                            SwiftRxReservation {
                                finish_ns: 0,
                                bytes: 0,
                            };
                            swift.rx_packets as usize
                        ],
                    });
                ScheduledEmission {
                    status: if armed {
                        GeneratorStatus::Scheduled
                    } else {
                        GeneratorStatus::Stopped
                    },
                    departure_time_ns: start_ns,
                    payload: pace_token,
                }
            } else {
                let egress = LinkKey {
                    source: PhysicalNodeKey::Host(flow.source),
                    target: PhysicalNodeKey::Switch(host_attachment_switches[&flow.source]),
                };
                let rate = link_rate.of(egress);
                // Allocate even a gated pair's token now so the executor can pin
                // it. The controller needs no token of its own.
                let label = if collective_ready {
                    "initial payload sequence"
                } else {
                    "RoCE stage token payload sequence"
                };
                let sequence = payload_sequences.entry(source).or_default();
                let token = allocate_payload_id(ids.node(source), node_count, *sequence, label)?;
                *sequence = sequence.checked_add(1).ok_or_else(|| {
                    CompileError::Invalid(format!("{label} overflow at {source:?}"))
                })?;
                match roce.control {
                    RoceControlKey::Hpcc(hpcc_key) => {
                        let hops = descriptor.route.len().saturating_sub(1);
                        if hops == 0 || descriptor.reverse_route.len() < 2 {
                            return Err(CompileError::Invalid(
                            "HPCC requires at least one switch hop on both forward and reverse routes"
                                .to_owned(),
                        ));
                        }
                        let max_rate_bps = if hpcc_key.max_rate_bps != 0 {
                            hpcc_key.max_rate_bps
                        } else {
                            rate
                        };
                        let min_rate_bps = if hpcc_key.min_rate_bps != 0 {
                            hpcc_key.min_rate_bps
                        } else {
                            100_000_000_u64.min(max_rate_bps).max(1)
                        };
                        let config = HpccConfig {
                            base_rtt_ns: hpcc_key.base_rtt_ns,
                            ai_bytes: hpcc_key.ai_bytes,
                            min_rate_bps,
                            max_rate_bps,
                            int_bytes_per_hop: hpcc_key.int_bytes_per_hop,
                            target_ppm: hpcc_key.target_ppm,
                            max_stage: hpcc_key.max_stage,
                        };
                        if !hpcc::valid_config(config) {
                            return Err(CompileError::Invalid(
                                "invalid HPCC configuration (check rates and BDP window)"
                                    .to_owned(),
                            ));
                        }
                        let int_wire =
                            hpcc::int_wire_bytes(config, hops as u64).ok_or_else(|| {
                                CompileError::Invalid(
                                    "HPCC INT wire overhead overflows u64".to_owned(),
                                )
                            })?;
                        let wire_mtu = hpcc::data_wire_bytes(
                            config,
                            hops as u64,
                            flow.traffic.packet_size_bytes,
                        )
                        .ok_or_else(|| {
                            CompileError::Invalid("HPCC wire MTU overflows u64".to_owned())
                        })?;
                        let interval_ns = hpcc::pacing_interval_ns(wire_mtu, config.max_rate_bps)
                            .ok_or_else(|| {
                            CompileError::Invalid("HPCC pacing interval overflows u64".to_owned())
                        })?;
                        if !hpcc::can_reach_acks(
                            config,
                            flow.traffic.packet_size_bytes,
                            total,
                            roce.retransmit_timeout_ns,
                            roce.ack_every_packets,
                        ) {
                            return Err(CompileError::Invalid(
                            "HPCC with retransmit_timeout_ns = 0 cannot reach ack_every_packets at W_min"
                                .to_owned(),
                        ));
                        }
                        let init = hpcc::initial_control_state(config);
                        let gated = !collective_ready;
                        let first = if gated {
                            0
                        } else {
                            flow.traffic.initial_delay_ns
                        };
                        let hpcc_sender = HpccGenerator {
                            pacer: RocePacer {
                                first_pacing_time_ns: first,
                                pacing_interval_ns: interval_ns,
                                mtu_bytes: flow.traffic.packet_size_bytes,
                                total_bytes: total,
                            },
                            config,
                            pacing_timer_payload: token,
                            next_psn: 0,
                            snd_una: 0,
                            rto_deadline_ns: 0,
                            rto_ns: roce.retransmit_timeout_ns,
                            window_bytes: init.window_bytes,
                            reference_window_bytes: init.reference_window_bytes,
                            current_rate_bps: init.current_rate_bps,
                            last_update_seq: 0,
                            smoothed_u_q32: init.smoothed_u_q32,
                            int_wire_bytes: int_wire,
                            inc_stage: 0,
                            pacer_armed: !gated,
                        };
                        let status = if gated {
                            GeneratorStatus::Blocked
                        } else {
                            GeneratorStatus::Scheduled
                        };
                        let emission = ScheduledEmission {
                            status,
                            departure_time_ns: first,
                            payload: token,
                        };
                        initial_packets.push(PacketDescriptor {
                            id: token,
                            flow: descriptor.id,
                            size_bytes: 0,
                            ecn_marked: false,
                            kind: PacketKind::HpccPacingTimer,
                        });
                        if !gated {
                            initial_event_inputs.push((
                                source,
                                first,
                                descriptor.id,
                                token,
                                EventKind::PacingTimer,
                            ));
                        }
                        sender = Some(FlowGeneratorKind::Hpcc(hpcc_sender));
                        emission
                    }
                    RoceControlKey::Swift(_) | RoceControlKey::Falcon(_) => {
                        unreachable!("a Swift or Falcon sender is lowered above")
                    }
                    RoceControlKey::Dcqcn(_)
                    | RoceControlKey::LineRate { .. }
                    | RoceControlKey::Nscc(_) => {
                        let mut rate = rate;
                        if let RoceControlKey::Nscc(key) = roce.control {
                            if flow.traffic.initial_delay_ns > days_executor::nscc::MAX_TIME_NS {
                                return Err(CompileError::Invalid(
                                    "NSCC initial delay exceeds 41 bits".into(),
                                ));
                            }
                            let peer = LinkKey {
                                source: PhysicalNodeKey::Host(flow.target),
                                target: PhysicalNodeKey::Switch(
                                    host_attachment_switches[&flow.target],
                                ),
                            };
                            rate = rate.min(link_rate.of(peer));
                            let config = nscc::nscc_config(
                                key,
                                rate,
                                flow.traffic.packet_size_bytes,
                                total,
                                model.stop_time_ns,
                            )?;
                            let RoceRecoveryKey::Selective {
                                reorder_packets, ..
                            } = roce.recovery
                            else {
                                return Err(CompileError::Invalid(
                                    "NSCC requires selective recovery".into(),
                                ));
                            };
                            let start = if collective_ready {
                                flow.traffic.initial_delay_ns
                            } else {
                                0
                            };
                            nscc_hosts.entry(source).or_default().senders.insert(
                                descriptor.id,
                                days_executor::nscc::NsccSender::new(
                                    descriptor.id,
                                    config,
                                    start,
                                    u32::from(reorder_packets),
                                ),
                            );
                            nscc_hosts
                                .entry(LpKey::Host(flow.target))
                                .or_default()
                                .received
                                .insert(descriptor.id, 0);
                        }
                        let pacer = roce_pacer(roce, &flow.traffic, rate)
                            .map_err(|error| error.message(rate))?;
                        let opening = initial_roce(
                            roce,
                            pacer,
                            descriptor.id,
                            token,
                            flow.traffic.packet_size_bytes,
                            total,
                            flow.traffic.initial_delay_ns,
                            !collective_ready,
                        );
                        initial_packets.push(opening.token);
                        if let Some(kind) = opening.first {
                            initial_event_inputs.push((
                                source,
                                opening.emission.departure_time_ns,
                                descriptor.id,
                                token,
                                kind,
                            ));
                        }
                        sender = Some(FlowGeneratorKind::Roce(opening.sender));
                        opening.emission
                    }
                }
            }
        } else if emission_count == 0 {
            ScheduledEmission {
                status: GeneratorStatus::Finished,
                departure_time_ns: 0,
                payload: PayloadId(0),
            }
        } else if !collective_ready {
            ScheduledEmission {
                status: GeneratorStatus::Blocked,
                departure_time_ns: 0,
                payload: PayloadId(0),
            }
        } else {
            let sequence = payload_sequences.entry(source).or_default();
            let payload = allocate_payload_id(
                ids.node(source),
                node_count,
                *sequence,
                "initial payload sequence",
            )?;
            *sequence = sequence.checked_add(1).ok_or_else(|| {
                CompileError::Invalid(format!("initial payload sequence overflow at {source:?}"))
            })?;
            let initial_size_bytes = match (flow.traffic.kind, &flow.traffic.termination) {
                (TrafficKind::Tcp(..), Termination::Bytes(total_bytes)) => {
                    flow.traffic.packet_size_bytes.min(*total_bytes)
                }
                _ => flow.traffic.packet_size_bytes,
            };
            let packet_kind = match flow.traffic.kind {
                TrafficKind::Constant => PacketKind::Data,
                TrafficKind::Tcp(..) => PacketKind::TcpData(TcpDataHeader {
                    sequence: 0,
                    sent_time_ns: flow.traffic.initial_delay_ns,
                    retransmission: false,
                }),
                TrafficKind::Roce(_) => unreachable!("queue pairs allocate a timer token above"),
            };
            initial_packets.push(PacketDescriptor {
                id: payload,
                flow: descriptor.id,
                size_bytes: initial_size_bytes,
                ecn_marked: false,
                kind: packet_kind,
            });
            initial_event_inputs.push((
                source,
                flow.traffic.initial_delay_ns,
                descriptor.id,
                payload,
                EventKind::PacketArrival,
            ));
            ScheduledEmission {
                status: GeneratorStatus::Scheduled,
                departure_time_ns: flow.traffic.initial_delay_ns,
                payload,
            }
        };
        if bbr::is_bbr_flow(&flow.traffic) {
            let sequence = payload_sequences.entry(source).or_default();
            let node = ids.node(source);
            let token = allocate_payload_id(node, node_count, *sequence, "BBR token sequence")?;
            *sequence = sequence.checked_add(1).ok_or_else(|| {
                CompileError::Invalid(format!("BBR token sequence overflow at {source:?}"))
            })?;
            initial_packets.push(PacketDescriptor {
                id: token,
                flow: descriptor.id,
                size_bytes: 0,
                ecn_marked: false,
                kind: PacketKind::TcpPacingTimer,
            });
            let seed = generator_seed(
                model.seed,
                &flow.key,
                &collective_table,
                compute_table.as_slice(),
                &roce_keys,
            );
            bbr_senders.push((descriptor.id, bbr::sender(model.seed, seed, flow, token)));
        }
        let collective_stage = flow
            .collective
            .as_deref()
            .map(|stage| {
                collective_stage_record(
                    stage,
                    rendezvous_join::identity(&flow.key, &collective_table),
                    &flow_ids,
                    &mut stage_joins,
                )
            })
            .transpose()?;
        generators_by_source
            .get_mut(&source)
            .expect("every source host's tables were counted")
            .push((
                FlowGeneratorState {
                    // Every collective stage is a TCP or RoCE generator whose dependencies live in this record;
                    // compute stages build theirs in the compute branch above.
                    flow: descriptor.id,
                    packets_emitted: 0,
                    bytes_emitted: 0,
                    next_emission,
                    rng_state: generator_seed(
                        model.seed,
                        &flow.key,
                        &collective_table,
                        compute_table.as_slice(),
                        &roce_keys,
                    ),
                    feedback: GeneratorFeedbackState {
                        arrivals: 0,
                        outstanding_bytes: 0,
                        unacknowledged_bytes: 0,
                    },
                    kind: {
                        match flow.traffic.kind {
                            TrafficKind::Constant => {
                                FlowGeneratorKind::Constant(ConstantGenerator {
                                    first_departure_ns: flow.traffic.initial_delay_ns,
                                    interval_ns: flow.traffic.interval_ns,
                                    packet_size_bytes: flow.traffic.packet_size_bytes,
                                    termination: match flow.traffic.termination {
                                        Termination::Bytes(bytes) => {
                                            GeneratorTermination::Bytes(bytes)
                                        }
                                        Termination::DurationNs(duration_ns) => {
                                            GeneratorTermination::DurationNs(duration_ns)
                                        }
                                    },
                                })
                            }
                            TrafficKind::Tcp(algorithm, _) => {
                                let Termination::Bytes(total_bytes) = flow.traffic.termination
                                else {
                                    unreachable!("TCP validation requires byte termination")
                                };
                                let control = match algorithm {
                                    TcpAlgorithm::Reno => {
                                        TcpCongestionControl::reno(flow.traffic.packet_size_bytes)
                                    }
                                    TcpAlgorithm::Cubic => {
                                        TcpCongestionControl::cubic(flow.traffic.packet_size_bytes)
                                    }
                                    TcpAlgorithm::Dctcp => {
                                        TcpCongestionControl::dctcp(flow.traffic.packet_size_bytes)
                                    }
                                    TcpAlgorithm::Bbr => days_executor::sack::bbr::initial_control(
                                        flow.traffic.packet_size_bytes,
                                    ),
                                };
                                FlowGeneratorKind::Tcp(TcpGenerator::new(
                                    total_bytes,
                                    flow.traffic.packet_size_bytes,
                                    40,
                                    control,
                                ))
                            }
                            TrafficKind::Roce(_) => sender.expect("a RoCE flow carries its sender"),
                        }
                    },
                },
                collective_stage.map(|(identity, dependencies)| CollectiveStage {
                    role: StageRole::Collective(identity),
                    dependencies,
                    activated: collective_ready && emission_count != 0,
                }),
            ));
    }
    // Distinct payload IDs make the unstable sort equivalent to a stable sort without its scratch
    // buffer.
    initial_packets.sort_unstable_by_key(|packet| packet.id);
    // Only flows with an initial packet use the reserved slot. Drop unused capacity before moving
    // the table into the image.
    initial_packets.shrink_to_fit();
    stage_joins.shrink_to_fit();

    let mut origin_sequences = BTreeMap::<LpKey, u64>::new();
    // Each flow has at most one initial event, so `(source, time, flow)` is unique. An unstable
    // sort gives the same order without a scratch buffer.
    initial_event_inputs.sort_unstable_by(|left, right| {
        left.0
            .cmp(&right.0)
            .then_with(|| left.1.cmp(&right.1))
            .then_with(|| left.2.cmp(&right.2))
    });
    let mut initial_events = Vec::with_capacity(initial_event_inputs.len());
    for (source, time_ns, _, payload, kind) in initial_event_inputs {
        let sequence = origin_sequences.entry(source).or_default();
        let origin_seq = *sequence;
        *sequence = sequence.checked_add(1).ok_or_else(|| {
            CompileError::Invalid(format!("initial origin sequence overflow at {source:?}"))
        })?;
        let origin_node = ids.node(source);
        initial_events.push(Event {
            key: EventKey {
                time_ns,
                phase: event_phase(kind),
                origin_node,
                origin_seq,
            },
            target: origin_node,
            kind,
            payload,
        });
    }
    // Event keys are distinct (origin sequences are per origin node), so unstable is stable here.
    initial_events.sort_unstable_by_key(|event| event.key);

    // Each target host's receivers, in canonical `FlowId` order, each table at its exact counted
    // length: one allocation per host and kind it receives, none elsewhere.
    let mut tcp_receivers_by_target = BTreeMap::<LpKey, Vec<TcpReceiverState>>::new();
    let mut roce_receivers_by_target = BTreeMap::<LpKey, Vec<RoceReceiverState>>::new();
    let mut roce_selective_senders_by_source =
        BTreeMap::<LpKey, Vec<RoceSelectiveSenderState>>::new();
    let mut roce_selective_receivers_by_target =
        BTreeMap::<LpKey, Vec<RoceSelectiveReceiverState>>::new();
    for (&host, counts) in &table_counts {
        if counts.tcp_receivers != 0 {
            tcp_receivers_by_target.insert(host, Vec::with_capacity(counts.tcp_receivers));
        }
        if counts.roce_receivers != 0 {
            roce_receivers_by_target.insert(host, Vec::with_capacity(counts.roce_receivers));
        }
        if counts.roce_selective_senders != 0 {
            roce_selective_senders_by_source
                .insert(host, Vec::with_capacity(counts.roce_selective_senders));
        }
        if counts.roce_selective_receivers != 0 {
            roce_selective_receivers_by_target
                .insert(host, Vec::with_capacity(counts.roce_selective_receivers));
        }
    }
    drop(table_counts);
    let mut sack_flows = Vec::new();
    for (flow, descriptor) in flows.iter().zip(&flow_descriptors) {
        if flow.notify_delay_ns().is_some() {
            // A stage notify needs no receiver state: its one arrival carries the whole chunk.
            continue;
        }
        if let TrafficKind::Roce(ordinal) = flow.traffic.kind {
            let roce = roce_key(&roce_keys, ordinal);
            if !matches!(
                roce.control,
                RoceControlKey::Swift(_) | RoceControlKey::Falcon(_)
            ) {
                let Termination::Bytes(total_bytes) = flow.traffic.termination else {
                    unreachable!("RoCE validation requires byte termination")
                };
                match roce.recovery {
                    RoceRecoveryKey::GoBackN => {
                        let mut receiver = initial_roce_receiver(descriptor.id, total_bytes, roce);
                        if let Some(per_hop) = roce.control.hpcc_int_bytes_per_hop() {
                            let hops = descriptor.route.len().saturating_sub(1) as u64;
                            let overhead = hops.checked_mul(per_hop).ok_or_else(|| {
                                CompileError::Invalid(
                                    "HPCC INT wire overhead overflows u64".to_owned(),
                                )
                            })?;
                            receiver.ack_size_bytes = receiver
                                .ack_size_bytes
                                .checked_add(overhead)
                                .ok_or_else(|| {
                                    CompileError::Invalid(
                                        "HPCC feedback wire size overflows u64".to_owned(),
                                    )
                                })?;
                        }
                        roce_receivers_by_target
                            .get_mut(&LpKey::Host(flow.target))
                            .expect("every RoCE target's receivers were counted")
                            .push(receiver);
                    }
                    RoceRecoveryKey::Selective {
                        reorder_packets,
                        retry_limit,
                    } => {
                        roce_selective_senders_by_source
                            .get_mut(&LpKey::Host(flow.source))
                            .expect("every selective RoCE source's senders were counted")
                            .push(RoceSelectiveSenderState::new(
                                descriptor.id,
                                u32::from(reorder_packets),
                                retry_limit,
                            ));
                        roce_selective_receivers_by_target
                            .get_mut(&LpKey::Host(flow.target))
                            .expect("every selective RoCE target's receivers were counted")
                            .push(RoceSelectiveReceiverState::new(
                                descriptor.id,
                                total_bytes,
                                flow.traffic.packet_size_bytes,
                                u32::from(reorder_packets),
                                roce.ack_size_bytes,
                            ));
                    }
                }
            }
        }
        if let TrafficKind::Tcp(_, KeyFlag(sack)) = flow.traffic.kind {
            if sack && flow.routed() {
                sack_flows.push(descriptor.id);
            }
            tcp_receivers_by_target
                .get_mut(&LpKey::Host(flow.target))
                .expect("every TCP target's receivers were counted")
                .push(TcpReceiverState::new(descriptor.id, 40));
        }
    }

    let mut host_states = host_topology_ids
        .iter()
        .map(|host| {
            let node_key = LpKey::Host(*host);
            let switch = host_attachment_switches[host];
            let egress_key = LinkKey {
                source: PhysicalNodeKey::Host(*host),
                target: PhysicalNodeKey::Switch(switch),
            };
            let HostTables { generators, stages } =
                generators_by_source.remove(&node_key).unwrap_or_default();
            Ok(HostState {
                egress_link: ids.link(egress_key),
                queue: VecDeque::new(),
                in_service: None,
                tx_ready_pending: false,
                generators,
                stages,
                tcp_receivers: TcpReceivers::from_vec(
                    tcp_receivers_by_target
                        .remove(&node_key)
                        .unwrap_or_default(),
                ),
                // One allocation on a host that receives queue pairs, none elsewhere; at its exact
                // length, so the boxed slice keeps the allocation.
                roce_receivers: roce_receivers_by_target
                    .remove(&node_key)
                    .map(Vec::into_boxed_slice),
                roce_selective: {
                    let senders = roce_selective_senders_by_source.remove(&node_key);
                    let receivers = roce_selective_receivers_by_target.remove(&node_key);
                    if senders.is_some() || receivers.is_some() {
                        let rows = days_executor::roce_selective::SelectiveRows {
                            senders: senders.unwrap_or_default().into_boxed_slice(),
                            receivers: receivers.unwrap_or_default().into_boxed_slice(),
                        };
                        Some(Box::new(HostSelectiveRoceState::new(
                            rows,
                            nscc_hosts.remove(&node_key),
                        )))
                    } else {
                        None
                    }
                },
                swift_receivers: swift_receivers_by_target.remove(&node_key).map(|rows| {
                    Box::new(SwiftHostReceivers {
                        receivers: rows.into_boxed_slice(),
                        falcon: None,
                    })
                }),
                pfc: None,
                next_origin_seq: origin_sequences.get(&node_key).copied().unwrap_or(0),
                next_payload_seq: payload_sequences.get(&node_key).copied().unwrap_or(0),
                sourced_packets: 0,
                departed_packets: 0,
                received_packets: 0,
            })
        })
        .collect::<Result<Vec<_>, CompileError>>()?;
    #[cfg(feature = "serving")]
    let cached = serving.as_ref().and_then(|plan| plan.tables);
    #[cfg(feature = "serving")]
    let (mut switch_states, links) = match cached {
        // The validation pass borrows pristine switch state from the compiler.
        Some(tables) => (Vec::new(), tables.links.clone()),
        None => fabric.ports(model, graph)?,
    };
    #[cfg(not(feature = "serving"))]
    let (mut switch_states, links) = fabric.ports(model, graph)?;
    if let Some(plan) = spray_image.as_ref().filter(|plan| plan.adaptive()) {
        adaptive::accept(&plan.fabric, &links, &flows, &roce_keys)?;
    }
    let path_row = |index: usize| {
        spray_image
            .as_ref()
            .map(|plan| &plan.flows[index])
            .filter(|sf| sf.routed())
    };
    let mut pair_hops = spray_image
        .as_ref()
        .map(|spray| spray::PairHopCache::new(&spray.fabric));
    let mut channel_keys = BTreeSet::<(LinkId, NodeId)>::new();
    let mut min_packet_size_by_link = BTreeMap::<LinkId, u64>::new();
    for (flow_idx, (flow, input)) in flow_descriptors.iter().zip(&flows).enumerate() {
        if packet_count(&input.traffic) == 0 || input.notify_delay_ns().is_some() {
            continue;
        }
        let mut trim_size = None;
        let data_min_size = match input.traffic.kind {
            // Both controllers may fill the exact remaining congestion-window bytes, so even a
            // byte-aligned total/MSS pair can legally produce a one-byte intermediate segment.
            TrafficKind::Tcp(..) => 1,
            // A queue pair's packets are a full MTU or the short last one, retransmissions
            // included, so its channels keep the exact bound.
            TrafficKind::Roce(ordinal) => {
                let Termination::Bytes(total_bytes) = input.traffic.termination else {
                    unreachable!("RoCE validation requires byte termination")
                };
                let payload_min = match total_bytes % input.traffic.packet_size_bytes {
                    0 => input.traffic.packet_size_bytes,
                    tail => tail,
                };
                let roce = roce_key(&roce_keys, ordinal);
                if matches!(roce.recovery, RoceRecoveryKey::Selective { .. }) {
                    trim_size = model.trim.map(trim::SourceTrim::size);
                }
                let overhead = roce
                    .control
                    .hpcc_int_bytes_per_hop()
                    .map(|b| (flow.route.len().saturating_sub(1) as u64).saturating_mul(b))
                    .unwrap_or(0);
                payload_min.saturating_add(overhead)
            }
            TrafficKind::Constant => input.traffic.packet_size_bytes,
        };
        // A header can first appear on the first switch egress. Replies never shrink.
        let minimum = |link: &LinkDescriptor, back: bool, bytes: u64| match trim_size {
            Some(size) if !back && link.source != flow.source => size.min(bytes),
            _ => bytes,
        };
        if let (Some(sf), Some(cache)) = (path_row(flow_idx), pair_hops.as_mut()) {
            let data = (false, flow.target, data_min_size, "data");
            let reply = input
                .traffic
                .feedback_frame(&roce_keys)
                .map(|(size, kind)| (true, flow.source, size, kind));
            for (back, end, size, kind) in std::iter::once(data).chain(reply) {
                for &(link_id, next_link) in cache.edges(sf.slots(back)) {
                    let link = links.get(link_id.0 as usize).ok_or_else(|| {
                        CompileError::Invalid(format!(
                            "flow {:?} references missing link {link_id:?}",
                            flow.id
                        ))
                    })?;
                    link.delay_ns(size).map_err(|error| {
                        CompileError::Invalid(format!(
                            "link {link_id:?} delay overflows for flow {:?} {kind} packet: {error}",
                            flow.id
                        ))
                    })?;
                    let target = next_link.map_or(end, |next| links[next.0 as usize].source);
                    channel_keys.insert((link_id, target));
                    let size = minimum(link, back, size);
                    min_packet_size_by_link
                        .entry(link_id)
                        .and_modify(|s| *s = (*s).min(size))
                        .or_insert(size);
                }
            }
            continue;
        }
        let mut routed_packets = vec![(flow.route.as_slice(), flow.target, data_min_size, "data")];
        if let Some((mut size, kind)) = input.traffic.feedback_frame(&roce_keys) {
            if let TrafficKind::Roce(ordinal) = input.traffic.kind {
                if let Some(per_hop) = roce_key(&roce_keys, ordinal)
                    .control
                    .hpcc_int_bytes_per_hop()
                {
                    let overhead =
                        (flow.route.len().saturating_sub(1) as u64).saturating_mul(per_hop);
                    size = size.saturating_add(overhead);
                }
            }
            routed_packets.push((flow.reverse_route.as_slice(), flow.source, size, kind));
        }
        for (route, terminal, packet_size_bytes, direction) in routed_packets {
            for (index, link_id) in route.iter().enumerate() {
                let link = links.get(link_id.0 as usize).ok_or_else(|| {
                    CompileError::Invalid(format!(
                        "flow {:?} references missing link {link_id:?}",
                        flow.id
                    ))
                })?;
                link.delay_ns(packet_size_bytes).map_err(|error| {
                    CompileError::Invalid(format!(
                        "link {link_id:?} delay overflows for flow {:?} {direction} packet: {error}",
                        flow.id
                    ))
                })?;
                let target = route
                    .get(index + 1)
                    .map_or(terminal, |next| links[next.0 as usize].source);
                channel_keys.insert((*link_id, target));
                let packet_size_bytes = minimum(link, terminal == flow.source, packet_size_bytes);
                min_packet_size_by_link
                    .entry(*link_id)
                    .and_modify(|size| *size = (*size).min(packet_size_bytes))
                    .or_insert(packet_size_bytes);
            }
        }
    }
    let mut channels = channel_keys
        .into_iter()
        .map(|(link_id, target)| {
            let link = links[link_id.0 as usize];
            let minimum = min_packet_size_by_link[&link_id];
            // Decision 812. Even a full-sized RoCE message can end in a one-byte packet.
            #[cfg(feature = "serving")]
            let minimum = if serving.is_some() { 1 } else { minimum };
            RemoteChannel::for_packet_link_to(link, target, minimum).map_err(|error| {
                CompileError::Invalid(format!(
                    "failed to derive channel for link {link_id:?} to node {target:?}: {error}"
                ))
            })
        })
        .collect::<Result<Vec<_>, CompileError>>()?;
    // Each ordered host pair with same-server messages shares one out-of-band lane. A notification
    // takes exactly the lane latency, like a PFC frame on a control lane.
    for (&(source, target), &lane_ns) in &notify.lanes {
        channels.push(RemoteChannel {
            source: ids.node(LpKey::Host(source)),
            target: ids.node(LpKey::Host(target)),
            link: ids.link(LinkKey {
                source: PhysicalNodeKey::Host(source),
                target: PhysicalNodeKey::Host(target),
            }),
            event_kind: EventKind::RemoteArrival,
            min_delay_ns: lane_ns,
        });
    }

    #[cfg(feature = "serving")]
    let nodes = match cached {
        Some(tables) => tables.nodes.clone(),
        None => fabric.nodes()?,
    };
    #[cfg(not(feature = "serving"))]
    let nodes = fabric.nodes()?;
    let pfc = model.pfc.as_ref();
    #[cfg(feature = "serving")]
    let (pfc, packet_channels) = if let Some(tables) = cached {
        for &slot in &tables.pfc_hosts {
            host_states[slot].pfc = Some(Box::default());
        }
        let packets = std::mem::take(&mut channels);
        channels.reserve_exact(tables.controls.len() + packets.len());
        channels.extend_from_slice(&tables.controls);
        (None, packets)
    } else if serving.is_some() {
        (pfc, std::mem::take(&mut channels))
    } else {
        (pfc, Vec::new())
    };
    if let Some(pfc) = pfc {
        let mut monitored_paths = BTreeSet::<(LinkId, NodeId)>::new();
        // With Adaptive the process no longer identifies a single egress. Keep the
        // possible outputs of each input, separately from the one return lane.
        let mut adaptive_ports = BTreeSet::new();
        let mut max_frame_by_link_priority = BTreeMap::<(LinkId, usize), u64>::new();
        for (flow_idx, (descriptor, input)) in flow_descriptors.iter().zip(&flows).enumerate() {
            // Data uses the flow's class along the forward path. Receiver feedback uses the
            // feedback class on the reverse path.
            let priority = usize::from(descriptor.priority);
            let hpcc_overhead = match input.traffic.kind {
                TrafficKind::Roce(ordinal) => roce_key(&roce_keys, ordinal)
                    .control
                    .hpcc_int_bytes_per_hop()
                    .map(|b| (descriptor.route.len().saturating_sub(1) as u64).saturating_mul(b))
                    .unwrap_or(0),
                _ => 0,
            };
            if pfc.xoff[priority] != 0 {
                // A short queue pair never puts a full MTU on the wire, even on a retry.
                let mtu = input.traffic.packet_size_bytes;
                let data_size = match (input.traffic.kind, &input.traffic.termination) {
                    (TrafficKind::Roce(_), Termination::Bytes(total)) => {
                        mtu.min(*total).saturating_add(hpcc_overhead)
                    }
                    _ => mtu,
                };
                if let (Some(sf), Some(cache)) = (path_row(flow_idx), pair_hops.as_mut()) {
                    for &(link_id, _) in cache.edges(sf.slots(false)) {
                        max_frame_by_link_priority
                            .entry((link_id, priority))
                            .and_modify(|maximum| *maximum = (*maximum).max(data_size))
                            .or_insert(data_size);
                    }
                } else {
                    for link_id in &descriptor.route {
                        max_frame_by_link_priority
                            .entry((*link_id, priority))
                            .and_modify(|maximum| *maximum = (*maximum).max(data_size))
                            .or_insert(data_size);
                    }
                }
            }
            let feedback_priority = usize::from(descriptor.feedback_priority);
            let feedback = input.traffic.feedback_frame(&roce_keys);
            if let Some((feedback_size, _)) = feedback.filter(|_| pfc.xoff[feedback_priority] != 0)
            {
                let is_falcon = match input.traffic.kind {
                    TrafficKind::Roce(ordinal) => matches!(
                        roce_key(&roce_keys, ordinal).control,
                        RoceControlKey::Falcon(_)
                    ),
                    _ => false,
                };
                let feedback_size =
                    if matches!(input.traffic.kind, TrafficKind::Tcp(_, KeyFlag(true))) {
                        feedback_size + days_executor::sack::option_bytes(4)
                    } else if is_falcon {
                        falcon::MAX_REPLY_BYTES
                    } else {
                        feedback_size.saturating_add(hpcc_overhead)
                    };
                let mut note = |link_id| {
                    max_frame_by_link_priority
                        .entry((link_id, feedback_priority))
                        .and_modify(|maximum| *maximum = (*maximum).max(feedback_size))
                        .or_insert(feedback_size);
                };
                if let (Some(sf), Some(cache)) = (path_row(flow_idx), pair_hops.as_mut()) {
                    for &(link, _) in cache.edges(sf.slots(true)) {
                        note(link);
                    }
                } else {
                    descriptor.reverse_route.iter().copied().for_each(note);
                }
            }
            // A switch egress LP monitors each controlled link that feeds it: a switch-to-switch
            // link, and with `host_links` the host-to-switch link that starts a route.
            let monitored = |controlled: LinkDescriptor, downstream: NodeId| {
                nodes[downstream.0 as usize].kind == NodeKind::Switch
                    && match nodes[controlled.source.0 as usize].kind {
                        NodeKind::Switch => true,
                        NodeKind::Host => pfc.host_links,
                    }
            };
            if let (Some(sf), Some(cache)) = (path_row(flow_idx), pair_hops.as_mut()) {
                for reply in [false, true] {
                    if reply && feedback.is_none() {
                        continue;
                    }
                    for &(from, to) in cache.edges(sf.slots(reply)) {
                        let Some(to) = to else {
                            continue;
                        };
                        let controlled = links[from.0 as usize];
                        let downstream = links[to.0 as usize].source;
                        if monitored(controlled, downstream) {
                            monitored_paths.insert((controlled.id, downstream));
                            if model.routing == RoutingPolicy::Adaptive {
                                adaptive_ports.insert((from, to));
                            }
                        }
                    }
                }
                continue;
            } else {
                for pair in descriptor.route.windows(2) {
                    let controlled = links[pair[0].0 as usize];
                    let downstream = links[pair[1].0 as usize].source;
                    if monitored(controlled, downstream) {
                        monitored_paths.insert((controlled.id, downstream));
                    }
                }
            }
            if feedback.is_some() {
                for pair in descriptor.reverse_route.windows(2) {
                    let controlled = links[pair[0].0 as usize];
                    let downstream = links[pair[1].0 as usize].source;
                    if monitored(controlled, downstream) {
                        monitored_paths.insert((controlled.id, downstream));
                    }
                }
            }
        }
        #[cfg(feature = "serving")]
        if let Some(plan) = &serving {
            plan.declarations.monitors(
                pfc,
                &links,
                &nodes,
                &switch_states,
                &mut monitored_paths,
                &mut max_frame_by_link_priority,
            );
        }
        for (controlled_id, downstream) in monitored_paths {
            let max_frame_bytes = std::array::from_fn(|priority| {
                max_frame_by_link_priority
                    .get(&(controlled_id, priority))
                    .copied()
                    .unwrap_or(0)
            });
            let controlled = links[controlled_id.0 as usize];
            let upstream = nodes[controlled.source.0 as usize];
            let downstream_physical =
                switch_states[nodes[downstream.0 as usize].state_slot as usize].physical_switch;
            // The target LP is the switch port for the reverse direction of
            // this very cable, even when the switches share two physical links.
            let target_port = nodes[controlled.target.0 as usize].state_slot as usize;
            let reverse_id = switch_states[target_port]
                .queues
                .iter()
                .filter_map(|q| q.egress_link)
                .find(|id| links[id.0 as usize].target == controlled.source)
                .expect("the switch owns the reverse egress");
            let reverse = links[reverse_id.0 as usize];
            let control_channel_index = u32::try_from(channels.len()).map_err(|_| {
                CompileError::Invalid("PFC control channel table exceeds u32".to_owned())
            })?;
            channels.push(RemoteChannel {
                source: downstream,
                target: controlled.source,
                link: reverse.id,
                event_kind: EventKind::RemoteArrival,
                min_delay_ns: reverse.delay_ns(64).map_err(|error| {
                    CompileError::Invalid(format!(
                        "PFC reverse channel for controlled link {controlled_id:?} overflows: {error}"
                    ))
                })?,
            });

            let upstream_slot = upstream.state_slot as usize;
            match upstream.kind {
                NodeKind::Switch => {
                    let upstream_queue = switch_states[upstream_slot]
                        .queues
                        .iter_mut()
                        .find(|queue| queue.egress_link == Some(controlled_id))
                        .expect("lowered switch egress owns the controlled link");
                    upstream_queue
                        .pfc
                        .get_or_insert_with(|| SwitchLinkControl::Pfc(PfcQueueState::default()));
                }
                NodeKind::Host => {
                    host_states[upstream_slot]
                        .pfc
                        .get_or_insert_with(Box::default);
                }
            }

            let (xoff_threshold_bytes, xon_threshold_bytes, buffer_capacity_bytes) =
                pfc.thresholds(profile, downstream_physical, controlled.rate_bps)?;
            let downstream_slot = nodes[downstream.0 as usize].state_slot as usize;
            for queue in &mut switch_states[downstream_slot].queues {
                let out = queue.egress_link.expect("lowered switch port");
                if model.routing == RoutingPolicy::Adaptive
                    && !adaptive_ports.contains(&(controlled_id, out))
                {
                    continue;
                }
                queue
                    .pfc
                    .get_or_insert_with(|| SwitchLinkControl::Pfc(PfcQueueState::default()));
                queue
                    .pfc_state_mut()
                    .expect("PFC queue holds PFC control state")
                    .ingresses
                    .push(PfcIngressState {
                        controlled_link: controlled_id,
                        control_channel_index,
                        buffer_capacity_bytes,
                        max_frame_bytes,
                        xoff_threshold_bytes,
                        xon_threshold_bytes,
                        occupancy_bytes: [0; 8],
                        pause_asserted: [false; 8],
                    });
            }
        }
    }

    if let Some(credit) = model.credit {
        let mut monitored_paths = BTreeSet::<(LinkId, NodeId)>::new();
        for (flow_idx, (descriptor, input)) in flow_descriptors.iter().zip(&flows).enumerate() {
            if graph.node_count() > 1 {
                validate_credit_route_up_down(
                    profile,
                    descriptor.id,
                    &descriptor.route,
                    &links,
                    &nodes,
                    &switch_states,
                )?;
                validate_credit_route_up_down(
                    profile,
                    descriptor.id,
                    &descriptor.reverse_route,
                    &links,
                    &nodes,
                    &switch_states,
                )?;
            }
            if let (Some(sf), Some(cache)) = (path_row(flow_idx), pair_hops.as_mut()) {
                let feedback = input.traffic.feedback_frame(&roce_keys);
                for reply in [false, true] {
                    if reply && feedback.is_none() {
                        continue;
                    }
                    for &(from, to) in cache.edges(sf.slots(reply)) {
                        let Some(to) = to else {
                            continue;
                        };
                        let owner = links[to.0 as usize].source;
                        if nodes[owner.0 as usize].kind == NodeKind::Switch {
                            monitored_paths.insert((from, owner));
                        }
                    }
                }
            } else {
                credit::monitors(
                    &descriptor.route,
                    &descriptor.reverse_route,
                    input.traffic.feedback_frame(&roce_keys).is_some(),
                    |link| {
                        let owner = links[link.0 as usize].source;
                        (owner, nodes[owner.0 as usize].kind == NodeKind::Switch)
                    },
                    &mut |link, owner| {
                        monitored_paths.insert((link, owner));
                    },
                );
            }
        }
        let egress_state = CreditEgressState::new(credit.initial_credits, credit.unit_bytes);
        for (controlled_id, downstream) in monitored_paths {
            let controlled = links[controlled_id.0 as usize];
            let upstream = nodes[controlled.source.0 as usize];
            let target_port = nodes[controlled.target.0 as usize].state_slot as usize;
            let reverse_id = switch_states[target_port].queues[0]
                .egress_link
                .expect("each switch port owns its reverse egress");
            let reverse = links[reverse_id.0 as usize];
            let control_channel_index = u32::try_from(channels.len()).map_err(|_| {
                CompileError::Invalid("credit control channel table exceeds u32".to_owned())
            })?;
            channels.push(RemoteChannel {
                source: downstream,
                target: controlled.source,
                link: reverse.id,
                event_kind: EventKind::RemoteArrival,
                min_delay_ns: reverse
                    .delay_ns(CREDIT_RETURN_FRAME_BYTES)
                    .map_err(|error| {
                        CompileError::Invalid(format!(
                            "credit reverse channel for controlled link {controlled_id:?} overflows: {error}"
                        ))
                    })?,
            });

            let upstream_slot = upstream.state_slot as usize;
            match upstream.kind {
                NodeKind::Switch => {
                    let upstream_queue = switch_states[upstream_slot]
                        .queues
                        .iter_mut()
                        .find(|queue| queue.egress_link == Some(controlled_id))
                        .expect("lowered switch egress owns the controlled link");
                    upstream_queue
                        .pfc
                        .get_or_insert_with(|| SwitchLinkControl::Credit(Box::default()));
                    upstream_queue
                        .credit_state_mut()
                        .expect("credit queue holds credit control state")
                        .egress
                        .get_or_insert(egress_state);
                }
                NodeKind::Host => {
                    let slot = &mut host_states[upstream_slot].pfc;
                    if slot.is_none() {
                        *slot = Some(Box::new(HostPfcState::with_credit(egress_state)));
                    }
                }
            }

            let downstream_slot = nodes[downstream.0 as usize].state_slot as usize;
            let downstream_queue = switch_states[downstream_slot]
                .queues
                .first_mut()
                .expect("lowered switch LP owns one queue");
            downstream_queue
                .pfc
                .get_or_insert_with(|| SwitchLinkControl::Credit(Box::default()));
            downstream_queue
                .credit_state_mut()
                .expect("credit queue holds credit control state")
                .ingresses
                .push(CreditIngressState::new(
                    controlled_id,
                    control_channel_index,
                    credit.unit_bytes,
                    credit.coalesce_units,
                ));
        }
    }

    // Attach actor-local HPCC host and switch INT state only to LPs participating in HPCC flows.
    fn ensure_host_hpcc(host_state: &mut HostState) -> &mut HostHpccState {
        if host_state.pfc.is_none() {
            host_state.pfc = Some(Box::new(HostPfcState {
                paused_by_controller: Default::default(),
                waiting: Default::default(),
                next: 0,
                extra: Some(Box::new(HostLinkExtra::Hpcc(HostHpccState {
                    link_pfc: false,
                    histories: Vec::new(),
                    live_int: Vec::new(),
                }))),
            }));
        }
        host_state
            .pfc
            .as_deref_mut()
            .expect("host pfc installed")
            .ensure_hpcc_mut()
    }
    let ensure_switch_int = |queue: &mut SwitchQueueState, stamps: bool| {
        let existing = queue.pfc.take();
        queue.pfc = Some(match existing {
            None => SwitchLinkControl::Int(Box::new(SwitchIntState {
                tx_bytes: 0,
                stamps,
                live_int: Vec::new(),
            })),
            Some(SwitchLinkControl::Pfc(pfc)) => {
                SwitchLinkControl::PfcInt(Box::new(PfcIntQueueState {
                    pfc,
                    int: SwitchIntState {
                        tx_bytes: 0,
                        stamps,
                        live_int: Vec::new(),
                    },
                }))
            }
            Some(SwitchLinkControl::Credit(credit)) => {
                SwitchLinkControl::CreditInt(Box::new(CreditIntQueueState {
                    credit: *credit,
                    int: SwitchIntState {
                        tx_bytes: 0,
                        stamps,
                        live_int: Vec::new(),
                    },
                }))
            }
            Some(SwitchLinkControl::Trim(_) | SwitchLinkControl::Sack(_)) => {
                unreachable!("trim and SACK state are installed after INT")
            }
            Some(SwitchLinkControl::Int(mut int)) => {
                int.stamps |= stamps;
                SwitchLinkControl::Int(int)
            }
            Some(SwitchLinkControl::PfcInt(mut both)) => {
                both.int.stamps |= stamps;
                SwitchLinkControl::PfcInt(both)
            }
            Some(SwitchLinkControl::CreditInt(mut both)) => {
                both.int.stamps |= stamps;
                SwitchLinkControl::CreditInt(both)
            }
        });
    };
    // One history for each HPCC sender. A stage notify has the traffic of its collective, but
    // no sender, no route and no receiver.
    let mut hpcc_flows = host_states
        .iter()
        .flat_map(|host_state| &host_state.generators)
        .filter(|sender| matches!(sender.kind, FlowGeneratorKind::Hpcc(_)))
        .map(|sender| sender.flow)
        .collect::<Vec<_>>();
    hpcc_flows.sort_unstable();
    for flow in hpcc_flows {
        let descriptor = &flow_descriptors[flow.0 as usize];
        let src_slot = nodes[descriptor.source.0 as usize].state_slot as usize;
        let hpcc_src = ensure_host_hpcc(&mut host_states[src_slot]);
        hpcc_src.histories.push(HpccSenderHistory {
            flow: descriptor.id,
            entries: Vec::new(),
        });
        let dst_slot = nodes[descriptor.target.0 as usize].state_slot as usize;
        let _ = ensure_host_hpcc(&mut host_states[dst_slot]);

        for &link_id in descriptor.route.iter().skip(1) {
            let sw = nodes[links[link_id.0 as usize].source.0 as usize];
            let q = switch_states[sw.state_slot as usize]
                .queues
                .iter_mut()
                .find(|q| q.egress_link == Some(link_id))
                .expect("lowered forward switch egress exists");
            ensure_switch_int(q, true);
        }
        for &link_id in descriptor.reverse_route.iter().skip(1) {
            let sw = nodes[links[link_id.0 as usize].source.0 as usize];
            let q = switch_states[sw.state_slot as usize]
                .queues
                .iter_mut()
                .find(|q| q.egress_link == Some(link_id))
                .expect("lowered reverse switch egress exists");
            ensure_switch_int(q, false);
        }
    }

    // The senders of a host wait for its card in this state, also without link flow control.
    for host_state in &mut host_states {
        let mut kinds = host_state.generators.iter().map(|sender| &sender.kind);
        if host_state.pfc.is_none()
            && kinds.any(|kind| {
                matches!(
                    kind,
                    FlowGeneratorKind::Roce(_)
                        | FlowGeneratorKind::Swift(_)
                        | FlowGeneratorKind::Falcon(_)
                )
            })
        {
            host_state.pfc = Some(Box::default());
        }
    }

    #[cfg(feature = "serving")]
    if let Some(plan) = serving {
        // Credit controls cannot join cached serving control tables; no serving fabric uses them.
        if model.credit.is_some() {
            return Err(CompileError::Unsupported(
                "serving grafts do not support credit flow control".to_owned(),
            ));
        }
        plan.controls = channels.len();
        channels.extend(packet_channels);
    }
    drop(pair_hops);
    let mut image = SimulationImage {
        stop_time_ns: model.stop_time_ns,
        nodes,
        host_states,
        switch_states,
        flows: flow_descriptors,
        initial_packets,
        links,
        channels,
        initial_events,
        seed: model.seed,
        stage_joins,
        seeded_all_to_alls,
        stage_streams: stage_streams.into_boxed_slice(),
        spray: spray_image.map(Box::new),
    };
    // The same point applies to the shared ramp and to every per-rate ramp.
    if model.mark_at_departure {
        for queue in image.switch_states.iter_mut().flat_map(|s| &mut s.queues) {
            if let DropMarkPolicy::EcnRamp(ramp) = queue.drop_mark {
                queue.drop_mark = DropMarkPolicy::EcnRampAtDeparture(ramp);
            }
        }
    }
    if let Some(table) = &model.trim {
        let config = trim::parse_trim_config(table, &days_executor::validate::trim::facts(&image))?;
        for state in &mut image.switch_states {
            for queue in &mut state.queues {
                queue.pfc = Some(days_executor::SwitchLinkControl::Trim(Box::new(
                    days_executor::trim::TrimQueueState::new(config),
                )));
            }
        }
    }
    #[cfg(feature = "serving")]
    if !sack_flows.is_empty() || !falcon_pairs.is_empty() {
        if let Some(tables) = cached {
            image.switch_states = tables.switches.clone();
        }
    }
    for id in sack_flows {
        image
            .enable_sack(id)
            .map_err(|e| CompileError::Invalid(e.into()))?;
    }
    for (id, sender) in bbr_senders {
        image
            .enable_bbr(id, sender)
            .map_err(|e| CompileError::Invalid(e.into()))?;
    }
    for (id, sender, receiver) in falcon_pairs {
        image
            .enable_falcon(id, sender, receiver)
            .map_err(|e| CompileError::Invalid(e.into()))?;
    }
    Ok(image)
}

fn validate_credit_topology_scope(
    graph: &petgraph::graph::UnGraph<usize, ()>,
    profile: TopologyProfile,
) -> Result<(), CompileError> {
    if credit::topology(profile, graph.node_count(), graph.edge_count(), || {
        petgraph::algo::connected_components(graph)
    }) {
        return Ok(());
    }
    let reason = match profile {
        TopologyProfile::Torus => "Torus topology",
        TopologyProfile::Dragonfly { .. } => "Dragonfly topology",
        TopologyProfile::Custom => "cyclic custom switch graph",
        _ => unreachable!("tiered credit topology"),
    };
    Err(CompileError::Unsupported(format!(
        "multi-tier credit domain requires up/down routing; {reason} is not up/down"
    )))
}

fn validate_credit_route_up_down(
    profile: TopologyProfile,
    flow_id: FlowId,
    route: &[LinkId],
    links: &[LinkDescriptor],
    nodes: &[NodeDescriptor],
    switch_states: &[SwitchState],
) -> Result<(), CompileError> {
    let mut seen = BTreeSet::new();
    credit::route(
        profile,
        route,
        |link| {
            let node = nodes[links[link.0 as usize].source.0 as usize];
            (node.kind == NodeKind::Switch)
                .then(|| switch_states[node.state_slot as usize].physical_switch)
        },
        |id| seen.insert(id),
    )
    .map_err(|error| {
        let reason = match error {
            credit::PathError::Identity => {
                return CompileError::Invalid("switch identity exceeds u32".to_owned());
            }
            credit::PathError::FatTree => "violates FatTree up/down tier monotonicity".to_owned(),
            credit::PathError::Rail => {
                "violates SpectrumX rail up/down tier monotonicity".to_owned()
            }
            credit::PathError::Repeated(id) => format!("revisits switch {id}"),
        };
        CompileError::Unsupported(format!(
            "multi-tier credit domain requires up/down routing; flow {flow_id:?} {reason}"
        ))
    })
}

#[cold]
#[allow(clippy::too_many_arguments)]
fn build_routing_inputs(
    routing: RoutingPolicy,
    seed: u64,
    profile: TopologyProfile,
    switches: u64,
    host_attachment_switches: &BTreeMap<u64, u64>,
    ids: &StableIds,
    flows: &[FlowInput],
    collectives: &[CollectiveKey],
    roce_keys: &[RoceTrafficKey],
    empty_random_sets: usize,
) -> Result<super::ecmp_manifest::EcmpInputManifest, CompileError> {
    use super::ecmp_manifest::{
        EcmpDcqcnInputs, EcmpFlowInputs, EcmpFlowKeyInputs, EcmpHostAttachment, EcmpInputManifest,
        EcmpManifestPolicy, EcmpPhysicalEndpoint, EcmpPhysicalLink, EcmpTerminationInputs,
        EcmpTopologyParams, EcmpTrafficInputs, EcmpTrafficKindInputs,
    };

    let (policy, topology) = match (routing, profile) {
        (RoutingPolicy::ShortestPath, _) => (
            EcmpManifestPolicy::ShortestPath,
            EcmpTopologyParams::Graph { switches },
        ),
        // The router validates both explicit and generated fabrics with 5 * (k / 2)² switches.
        (RoutingPolicy::FatTreeEcmp, _) => (
            EcmpManifestPolicy::FatTreeEcmp,
            EcmpTopologyParams::FatTree {
                k: 2 * (switches / 5).isqrt(),
            },
        ),
        (RoutingPolicy::SimAiEcmp, TopologyProfile::Rail(rail)) => (
            EcmpManifestPolicy::SimAiEcmp,
            EcmpTopologyParams::SpectrumX {
                gpus: rail.gpus,
                gpus_per_server: rail.gpus_per_server,
                nics_per_asw: rail.nics_per_asw,
                asws: rail.asws,
                psws: rail.psws,
            },
        ),
        _ => {
            return Err(CompileError::Unsupported(
                "ECMP manifest export supports only FatTreeEcmp on FatTree or SimAiEcmp on SpectrumX"
                    .to_owned(),
            ));
        }
    };

    let hosts = host_attachment_switches
        .iter()
        .map(|(&host_id, &switch_id)| EcmpHostAttachment {
            host_id,
            host_lp: ids.node(LpKey::Host(host_id)),
            switch_id,
        })
        .collect();

    let links = ids
        .links()
        .filter(|(key, _)| {
            !matches!(
                (key.source, key.target),
                (PhysicalNodeKey::Host(_), PhysicalNodeKey::Host(_))
            )
        })
        .map(|(key, link_id)| {
            let endpoint = |node: PhysicalNodeKey| match node {
                PhysicalNodeKey::Host(id) => EcmpPhysicalEndpoint::Host(id),
                PhysicalNodeKey::Switch(id) => EcmpPhysicalEndpoint::Switch(id),
            };
            EcmpPhysicalLink {
                link_id,
                source: endpoint(key.source),
                target: endpoint(key.target),
                sending_lp: ids.node(LpKey::for_link_source(key)),
            }
        })
        .collect();

    let dcqcn_inputs = |dcqcn: DcqcnTrafficKey| EcmpDcqcnInputs {
        initial_rate_bps: dcqcn.initial_rate_bps,
        minimum_rate_bps: dcqcn.minimum_rate_bps,
        maximum_rate_bps: dcqcn.maximum_rate_bps,
        additive_rate_bps: dcqcn.additive_rate_bps,
        hyper_rate_bps: dcqcn.hyper_rate_bps,
        g_q63: dcqcn.g_q63,
        alpha_interval_ns: dcqcn.alpha_interval_ns,
        decrease_interval_ns: dcqcn.decrease_interval_ns,
        increase_interval_ns: dcqcn.increase_interval_ns,
        fast_recovery_steps: dcqcn.fast_recovery_steps,
        clamp_target_rate: dcqcn.clamp_target_rate.0,
        pacing_interval_ns: dcqcn.pacing_interval_ns,
        feedback_priority: dcqcn.feedback_priority,
    };

    let traffic_inputs = |traffic: &TrafficKey| EcmpTrafficInputs {
        initial_delay_ns: traffic.initial_delay_ns,
        interval_ns: traffic.interval_ns,
        packet_size_bytes: traffic.packet_size_bytes,
        termination: match traffic.termination {
            Termination::Bytes(bytes) => EcmpTerminationInputs::Bytes(bytes),
            Termination::DurationNs(ns) => EcmpTerminationInputs::DurationNs(ns),
        },
        kind: match traffic.kind {
            TrafficKind::Constant => EcmpTrafficKindInputs::Constant,
            TrafficKind::Tcp(TcpAlgorithm::Reno, _) => EcmpTrafficKindInputs::TcpReno,
            TrafficKind::Tcp(TcpAlgorithm::Cubic, _) => EcmpTrafficKindInputs::TcpCubic,
            TrafficKind::Tcp(TcpAlgorithm::Dctcp, _) => EcmpTrafficKindInputs::TcpDctcp,
            TrafficKind::Tcp(TcpAlgorithm::Bbr, _) => {
                unreachable!("the manifest export refuses BBR")
            }
            TrafficKind::Roce(ordinal) => {
                let roce = roce_key(roce_keys, ordinal);
                match roce.control {
                    RoceControlKey::Dcqcn(dcqcn) => EcmpTrafficKindInputs::RoceDcqcn {
                        dcqcn: dcqcn_inputs(dcqcn),
                        retransmit_timeout_ns: roce.retransmit_timeout_ns,
                        ack_every_packets: roce.ack_every_packets,
                        nack_interval_ns: roce.nack_interval_ns,
                        duplicate_ack: roce.duplicate_ack.0,
                        ack_size_bytes: roce.ack_size_bytes,
                        window_bytes: roce.window_bytes,
                        variable_window: roce.variable_window.0,
                    },
                    RoceControlKey::LineRate { feedback_priority } => {
                        EcmpTrafficKindInputs::RoceLineRate {
                            feedback_priority,
                            retransmit_timeout_ns: roce.retransmit_timeout_ns,
                            ack_every_packets: roce.ack_every_packets,
                            nack_interval_ns: roce.nack_interval_ns,
                            duplicate_ack: roce.duplicate_ack.0,
                            ack_size_bytes: roce.ack_size_bytes,
                            window_bytes: roce.window_bytes,
                            variable_window: roce.variable_window.0,
                        }
                    }
                    RoceControlKey::Swift(ref swift) => EcmpTrafficKindInputs::RoceSwift {
                        swift: super::EcmpSwiftInputs {
                            base_target_ns: swift.base_target_ns,
                            hop_ns: swift.hop_ns,
                            flow_scale_ns: swift.flow_scale_ns,
                            min_cwnd_q16: swift.min_cwnd_q16,
                            max_cwnd_packets: u64::from(swift.max_cwnd_packets),
                            initial_cwnd_q16: swift.initial_cwnd_q16,
                            ai_q16: swift.ai_q16,
                            beta_q16: swift.beta_q16,
                            max_cut_q16: swift.max_cut_q16,
                            ema_q16: swift.ema_q16,
                            rx_packets: swift.rx_packets,
                            rx_bytes: swift.rx_bytes,
                            rx_service_bps: swift.rx_service_bps,
                            rx_target: swift.rx_target,
                            feedback_priority: swift.feedback_priority,
                        },
                        retransmit_timeout_ns: roce.retransmit_timeout_ns,
                        ack_every_packets: roce.ack_every_packets,
                        nack_interval_ns: roce.nack_interval_ns,
                        duplicate_ack: roce.duplicate_ack.0,
                        ack_size_bytes: roce.ack_size_bytes,
                    },
                    RoceControlKey::Nscc(_) | RoceControlKey::Falcon(_) => {
                        unreachable!("NSCC and Falcon manifests are rejected before routing")
                    }
                    RoceControlKey::Hpcc(hpcc_key) => EcmpTrafficKindInputs::RoceHpcc {
                        base_rtt_ns: hpcc_key.base_rtt_ns,
                        target_ppm: hpcc_key.target_ppm,
                        ai_bytes: hpcc_key.ai_bytes,
                        max_stage: hpcc_key.max_stage,
                        min_rate_bps: (hpcc_key.min_rate_bps != 0).then_some(hpcc_key.min_rate_bps),
                        max_rate_bps: (hpcc_key.max_rate_bps != 0).then_some(hpcc_key.max_rate_bps),
                        int_bytes_per_hop: hpcc_key.int_bytes_per_hop,
                        feedback_priority: hpcc_key.feedback_priority,
                        retransmit_timeout_ns: roce.retransmit_timeout_ns,
                        ack_every_packets: roce.ack_every_packets,
                        nack_interval_ns: roce.nack_interval_ns,
                        duplicate_ack: roce.duplicate_ack.0,
                        ack_size_bytes: roce.ack_size_bytes,
                    },
                }
            }
        },
    };

    let mut flow_inputs = Vec::with_capacity(flows.len());
    for (index, flow) in flows.iter().enumerate() {
        let routed = flow.compute.is_none() && flow.notify_delay_ns().is_none();
        let (key, traffic) = if !routed {
            (EcmpFlowKeyInputs::NonRouted, None)
        } else {
            match &flow.key {
                FlowKey::Explicit {
                    semantic,
                    duplicate_ordinal,
                } => (
                    EcmpFlowKeyInputs::Explicit {
                        priority: semantic.priority,
                        duplicate_ordinal: *duplicate_ordinal,
                    },
                    Some(traffic_inputs(&semantic.traffic)),
                ),
                FlowKey::SetMember {
                    semantic,
                    duplicate_ordinal,
                    member_ordinal,
                    ..
                } => (
                    EcmpFlowKeyInputs::SetMember {
                        flow_count: semantic.flow_count,
                        priority: semantic.priority,
                        pairing: semantic.pairing,
                        duplicate_ordinal: *duplicate_ordinal,
                        member_ordinal: *member_ordinal,
                    },
                    Some(traffic_inputs(&semantic.traffic)),
                ),
                FlowKey::CollectiveStage {
                    collective,
                    duplicate_ordinal,
                    stage,
                } => {
                    let semantic = &collectives[usize::try_from(*collective)
                        .expect("collective ordinal indexes the in-memory collective table")];
                    let (phase, channel, rank, step) = stage.seed_fields();
                    (
                        EcmpFlowKeyInputs::CollectiveStage {
                            flow_count: semantic.flow_count,
                            duplicate_ordinal: *duplicate_ordinal,
                            phase,
                            channel,
                            rank,
                            step,
                        },
                        Some(traffic_inputs(&semantic.traffic)),
                    )
                }
                FlowKey::ComputeStage { .. } => (EcmpFlowKeyInputs::NonRouted, None),
            }
        };
        flow_inputs.push(EcmpFlowInputs {
            flow_id: index as u64,
            routed,
            source_host: flow.source,
            target_host: flow.target,
            key,
            traffic,
        });
    }

    Ok(EcmpInputManifest {
        policy,
        seed,
        topology,
        hosts,
        links,
        empty_random_sets,
        flows: flow_inputs,
    })
}

/// The stage identity and pristine prerequisite state of one collective stage.
fn collective_stage_record(
    stage: &CollectiveStageInput,
    task: Option<days_executor::RendezvousStage>,
    flow_ids: &CanonicalFlowIds<'_>,
    stage_joins: &mut Vec<FlowId>,
) -> Result<(CollectiveStageIdentity, StageDependencies), CompileError> {
    identities::record(flow_ids, stage, task, stage_joins).map_err(unstored)
}

/// Model a collective message between ranks on one server as a delayed notification. The NVLink
/// model gives each message a delay `d`. For each ordered host pair, set the shared lane latency
/// to the smallest such delay minus one nanosecond. The sender's timer accounts for the remainder,
/// always at least one nanosecond. Adding the same lane latency to each timer preserves arrival
/// order and supplies a lower bound for the safe horizon.
struct NotifyLowering {
    /// Lane latency per ordered (source, target) host pair.
    lanes: BTreeMap<(u64, u64), u64>,
}

impl NotifyLowering {
    /// Marks each same-server collective stage with its message delay (its sidecar's
    /// `notify_delay_ns`) and collects the lanes ([`notify::plan`]). Off the rail fabric it
    /// touches nothing.
    fn plan(flows: &mut [FlowInput], profile: TopologyProfile) -> Result<Self, CompileError> {
        let mut lanes = BTreeMap::new();
        let mut loads = notify::Loads {
            outgoing: BTreeMap::new(),
            incoming: BTreeMap::new(),
        };
        notify::plan(profile, flows, &mut BTreeMap::new(), &mut loads, &mut lanes).map_err(
            |refusal| {
                let stage = |index: usize| {
                    let flow = &flows[index];
                    let stage = flow
                        .collective
                        .as_deref()
                        .expect("NVLink lowering refuses only collective stages");
                    (flow, stage)
                };
                CompileError::Invalid(match refusal {
                    notify::Refusal::Outgoing(index) => {
                        let (flow, stage) = stage(index);
                        format!(
                            "NVLink outgoing load of host {} in collective {} overflows",
                            flow.source, stage.collective_id
                        )
                    }
                    notify::Refusal::Incoming(index) => {
                        let (flow, stage) = stage(index);
                        format!(
                            "NVLink incoming load of host {} in collective {} overflows",
                            flow.target, stage.collective_id
                        )
                    }
                    notify::Refusal::Delay(index) => {
                        let (flow, stage) = stage(index);
                        format!(
                            "NVLink delay of a {}-byte message from host {} to host {} overflows",
                            stage.chunk_bytes, flow.source, flow.target
                        )
                    }
                })
            },
        )?;
        Ok(Self { lanes })
    }
}

impl notify::Messages for [FlowInput] {
    fn count(&self) -> usize {
        self.len()
    }

    fn message(&self, index: usize) -> Option<notify::Message> {
        let flow = &self[index];
        let stage = flow.collective.as_deref()?;
        Some(notify::Message {
            source: flow.source,
            target: flow.target,
            all_to_all: stage.algorithm == CollectiveAlgorithm::AllToAll,
            collective: stage.collective_id,
            rank: stage.position.rank,
            bytes: stage.chunk_bytes,
            mtu: flow.traffic.packet_size_bytes,
        })
    }

    fn notify(&mut self, index: usize, delay_ns: u64) {
        self[index]
            .collective
            .as_deref_mut()
            .expect("only collective stages lower to notifies")
            .notify_delay_ns = Some(delay_ns);
    }
}

impl<K: Ord, V: Copy> notify::Table<K, V> for BTreeMap<K, V> {
    fn get(&self, key: K) -> Option<V> {
        BTreeMap::get(self, &key).copied()
    }

    fn put(&mut self, key: K, value: V) {
        self.insert(key, value);
    }
}

/// A collective key as the single-server fold reads it.
fn ring_view(key: &CollectiveKey) -> notify::Ring<'_> {
    let Termination::Bytes(bytes) = key.traffic.termination else {
        unreachable!("collective validation requires byte termination")
    };
    notify::Ring {
        ring: admission::is_ring(key.algorithm),
        all_reduce: key.algorithm == CollectiveAlgorithm::RingAllReduce,
        hosts: &key.sources,
        channels: key.channels().len(),
        bytes,
        mtu: key.traffic.packet_size_bytes,
        offset: key.traffic.initial_delay_ns,
        gated: !after_names(key.after.as_ref()).is_empty(),
    }
}

impl notify::Rings for [CollectiveKey] {
    fn count(&self) -> usize {
        self.len()
    }

    fn ring(&self, index: usize) -> notify::Ring<'_> {
        ring_view(&self[index])
    }
}

fn single_server_ring(key: &CollectiveKey, locality: ServerLocality) -> bool {
    notify::single_server(&locality, &ring_view(key))
}

/// Fold each single-server ring into one compute delay per rank ([`notify::fold`]). Preserve the
/// group's name, ranks and `after` dependencies so successors wait for each rank's delay.
fn single_server_delays<const CAPTURE: bool>(
    collectives: Vec<CollectiveKey>,
    computes: &mut Vec<ComputeKey>,
    locality: ServerLocality,
    folded: &mut BTreeMap<String, CollectiveKey>,
) -> Result<Vec<CollectiveKey>, CompileError> {
    let delays = notify::fold(&locality, collectives.as_slice()).map_err(|refusal| {
        CompileError::Invalid(match refusal {
            notify::FoldRefusal::Delay {
                index,
                channels,
                message,
            } => {
                let key = &collectives[index];
                let Termination::Bytes(total_bytes) = key.traffic.termination else {
                    unreachable!("collective validation requires byte termination")
                };
                format!(
                    "single-server collective of {total_bytes} bytes over {} ranks and {channels} \
                     channels has no message delay (a message of {message} bytes)",
                    key.flow_count
                )
            }
            notify::FoldRefusal::Completion(_) => {
                "single-server collective completion exceeds u64 ns".into()
            }
        })
    })?;
    if CAPTURE {
        // Preserve each folded ring's pre-fold declaration for the compute id assigned after
        // sorting.
        for (index, key) in collectives.iter().enumerate() {
            if delays[index].is_some() {
                folded.insert(FoldNames.name_of(key, index), key.clone());
            }
        }
    }
    Ok(plan::fold(
        &mut collectives.into_iter(),
        &delays,
        &FoldNames,
        computes,
    ))
}

/// The internal names of unnamed folded rings ([`plan::Fresh`]).
struct FoldNames;

impl FoldNames {
    /// A folded ring's name: its own, or the internal one.
    fn name_of(&self, key: &CollectiveKey, index: usize) -> String {
        match &key.name {
            Some(name) => name.clone(),
            None => plan::Fresh::name(self, index),
        }
    }
}

impl plan::Fresh for FoldNames {
    fn name(&self, index: usize) -> String {
        format!("\u{0}single-server collective {index}")
    }
}

impl plan::Keys for std::vec::IntoIter<CollectiveKey> {
    fn next(&mut self) -> CollectiveKey {
        Iterator::next(self).expect("the fold gives every collective a delay or none")
    }
}

/// The canonically ordered flow inputs and the collective keys their stage keys index.
struct CanonicalFlows {
    flows: Vec<FlowInput>,
    /// The normalized collective keys, sorted and distinct: `FlowKey::CollectiveStage::collective`
    /// indexes this table.
    collectives: Vec<CollectiveKey>,
    /// The compute keys, sorted: `FlowKey::ComputeStage::compute` indexes this table.
    computes: Vec<ComputeKey>,
    /// Each seeded all-to-all's matrix parameters, ascending by collective id.
    seeded: Vec<days_executor::SeededCollective>,
    /// The issue stream of each stage group on a stream other than 0, ascending.
    streams: Vec<days_executor::StageStream>,
}

/// Ordinal of `compute` in the sorted `table`.
fn compute_ordinal(table: &[ComputeKey], compute: &ComputeKey) -> u64 {
    let index = table
        .binary_search(compute)
        .expect("every compute key is in the compute table");
    u64::try_from(index).expect("the compute table length fits u64")
}

/// Ordinal of `semantic` in the sorted distinct `table`.
fn collective_ordinal(table: &[CollectiveKey], semantic: &CollectiveKey) -> u64 {
    let index = table
        .binary_search(semantic)
        .expect("every normalized collective key is in the distinct-key table");
    u64::try_from(index).expect("the collective table length fits u64")
}

fn canonical_flows<const CAPTURE: bool>(
    explicit: Vec<ExplicitFlowKey>,
    flow_sets: Vec<FlowSetKey>,
    (mut collectives, mut computes, streams): (
        Vec<CollectiveKey>,
        Vec<ComputeKey>,
        &BTreeMap<String, u32>,
    ),
    profile: TopologyProfile,
    (hosts, host_attachments): (&BTreeSet<u64>, &HostAttachments),
    seed: u64,
    groups_csv: &mut String,
) -> Result<CanonicalFlows, CompileError> {
    computes.sort_unstable();
    let mut rng = SmallRng::seed_from_u64(seed);
    let mut flows = flow_sets::build(explicit, flow_sets, host_attachments, &mut rng)
        .map_err(|error| CompileError::Invalid(error.to_string()))?;
    let stage_start = flows.len();

    // Resolve defaults before assigning identities or testing locality.
    let tools = AdmissionTools { hosts };
    let mut needs_matrix_certificates = false;
    let nvls_id_fits = collectives.len() <= 1 << 30;
    let mut has_rendezvous = false;
    for semantic in &mut collectives {
        // A gated collective starts on the completion of the groups it follows, never on a clock.
        if semantic.traffic.initial_delay_ns > 0 && !after_names(semantic.after.as_ref()).is_empty()
        {
            return Err(CompileError::Invalid(
                "a collective with `after` cannot have a positive `initial_delay`: it starts when \
                 the groups in `after` are complete"
                    .into(),
            ));
        }
        if semantic.rendezvous.is_some() {
            has_rendezvous = true;
            needs_matrix_certificates = true;
        }
        admission::participants(semantic, &tools).map_err(|refusal| {
            CompileError::Invalid(match refusal {
                admission::Rejection::HostCount => format!(
                    "collective flow_count {} must match the {} configured hosts when sources/sinks are omitted",
                    semantic.flow_count,
                    hosts.len()
                ),
                admission::Rejection::Participant(participant) => format!(
                    "collective participant {participant} must be a configured host attachment"
                ),
                _ => "collective participants must be unique".to_owned(),
            })
        })?;
        if semantic.algorithm == CollectiveAlgorithm::TreeAllReduce {
            trees::place(semantic, profile)?;
            needs_matrix_certificates = true;
        } else if semantic.algorithm == CollectiveAlgorithm::HierarchicalAllReduce {
            hierarchy::place(semantic, profile)?;
            needs_matrix_certificates |= semantic.flow_count > 1;
        } else if semantic.algorithm == CollectiveAlgorithm::NvlsAllReduce {
            if !nvls_id_fits {
                return Err(CompileError::Invalid(
                    "NVLS private timer group exceeds 30 bits".into(),
                ));
            }
            nvls::place(semantic, profile)?;
            needs_matrix_certificates = true;
        } else if semantic.algorithm == CollectiveAlgorithm::Broadcast {
            needs_matrix_certificates |= semantic.flow_count > 1;
        } else if days_executor::recursive::selected(semantic.algorithm) {
            recursive::place(semantic);
            needs_matrix_certificates |= semantic.flow_count > 1;
        }
    }
    collectives.sort_unstable();
    for compute in &computes {
        if let Some(host) = compute.hosts.iter().find(|host| !hosts.contains(host)) {
            return Err(CompileError::Invalid(format!(
                "compute `{}` host {host} must be a configured host attachment",
                compute.name
            )));
        }
    }
    let broadcast_locality = match profile {
        TopologyProfile::Rail(rail) if has_rendezvous => Some(ServerLocality::new(rail)),
        _ => None,
    };
    // Validate the DAG with its declared kinds. A folded ring may neither bypass the
    // compute-gate rule nor satisfy it for a successor. Only the references change.
    let mut groups = resolve_stage_groups(&collectives, &computes, broadcast_locality)?;
    let mut folded = BTreeMap::new();
    if let TopologyProfile::Rail(rail) = profile {
        let locality = ServerLocality::new(rail);
        if collectives
            .iter()
            .any(|key| single_server_ring(key, locality))
        {
            if collectives
                .iter()
                .any(|key| key.rendezvous.is_some() && single_server_ring(key, locality))
            {
                return Err(rendezvous::Refusal::Local.into());
            }
            drop(groups);
            collectives =
                single_server_delays::<CAPTURE>(collectives, &mut computes, locality, &mut folded)?;
            computes.sort_unstable();
            // The fold keeps every name, host list and `after` list, so the folded plan passes
            // the same rules; checking it again gives the expansions a resolved plan.
            groups = resolve_stage_groups(&collectives, &computes, broadcast_locality)?;
        }
    }
    // The folded rings are gone and a single rank has no stages, so these rings have some.
    if collectives.iter().any(|key| {
        key.flow_count > 1
            && key.channels().len() == 1
            && key.chunk == CollectiveChunkPolicy::EqualRemainderLast
    }) {
        return Err(CompileError::Invalid(
            "a collective of one explicit ring channel requires chunk = \"UniformFloor\"; for EqualRemainderLast, omit `channels` and list the ring in `sources` and `sinks`"
                .to_owned(),
        ));
    }

    if CAPTURE {
        *groups_csv = witnesses::groups_csv(&collectives, &computes, streams, &folded);
    }
    let collective_table = collectives
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect::<Vec<_>>();
    // Rings in rank order (every TOML ring without `channels`) need no layout table.
    let layouts = if collective_table.iter().any(CollectiveLayout::needed) {
        let matrices = SeededMatrices::of(
            collective_table
                .iter()
                .filter_map(|key| Some((key.seeded()?, key.flow_count))),
        );
        collective_table
            .iter()
            .map(|semantic| {
                CollectiveLayout::of(semantic, &matrices).map_err(|error| {
                    CompileError::Invalid(match error {
                        stages::LayoutError::Group => "collective group exceeds usize".to_owned(),
                        stages::LayoutError::Seeded => {
                            "seeded all-to-all has too few positive-weight experts or its matrix is too large"
                                .to_owned()
                        }
                    })
                })
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        Vec::new()
    };
    let plan = StagePlan {
        groups: &groups,
        collectives: &collective_table,
        layouts: &layouts,
        computes: &computes,
    };
    let stages = collectives
        .iter()
        .map(|semantic| {
            collective_stage_count(
                semantic,
                plan.layout(collective_ordinal(&collective_table, semantic)),
            )
        })
        .chain(computes.iter().map(|compute| compute.hosts.len() as u64))
        .try_fold(0_u64, u64::checked_add)
        .and_then(|count| usize::try_from(count).ok())
        .ok_or_else(|| {
            CompileError::Invalid("stage count exceeds the platform index domain".to_owned())
        })?;
    flows
        .try_reserve_exact(stages)
        .map_err(|error| CompileError::Invalid(format!("stage table is too large: {error}")))?;
    let identities::Expanded {
        mut flows,
        mut seeded,
        streams: stage_streams,
    } = identities::expand(
        &plan,
        &Declared {
            collectives: &collectives,
            table: &collective_table,
            streams,
        },
        &computes,
        (flows, collective_table.len()),
    )
    .map_err(|refusal| match refusal {
        identities::Unexpanded::GroupSize => {
            CompileError::Invalid("collective group size exceeds u32".to_owned())
        }
        identities::Unexpanded::Join => join_overflow(entries::Overflow),
    })?;

    if needs_matrix_certificates {
        // A matrix with only self copies emits no stages but can still pass
        // an entry on to a subset of hosts. Keep its declaration for imports.
        seeded.clear();
        for (index, semantic) in collectives.iter().enumerate() {
            if let Some(matrix) = semantic.seeded() {
                seeded.push(days_executor::SeededCollective {
                    collective_id: index as u64,
                    matrix: *matrix,
                });
            }
        }
    }

    debug_assert_eq!(
        flows.len(),
        flows.capacity(),
        "the flow table was reserved at its exact length"
    );
    if has_rendezvous {
        rendezvous_join::expand(&mut flows, stage_start, &plan, &collectives, profile)?;
    }
    // Explicit flows and set members already have their final IDs. Both kinds of
    // stage key sort after them. CanonicalFlowIds::new checks the complete order.
    flows[stage_start..].sort_unstable_by(|left, right| left.key.cmp(&right.key));
    Ok(CanonicalFlows {
        flows,
        collectives: collective_table,
        computes,
        seeded,
        streams: stage_streams,
    })
}

/// The tables the expansions read: the stage groups and the collectives' layouts.
struct StagePlan<'a> {
    groups: &'a BTreeMap<&'a str, StageGroup<'a>>,
    collectives: &'a [CollectiveKey],
    /// One per collective, or empty when every collective has the identity layout.
    layouts: &'a [CollectiveLayout],
    computes: &'a [ComputeKey],
}

/// The copies of each seeded routing from rank to rank, from the executor's shared implementation.
/// Collectives that differ only in `transpose` and `bytes_per_copy` share one routing.
struct SeededMatrices(BTreeMap<(SeededAllToAll, u64), Option<Vec<u64>>>);

impl SeededMatrices {
    fn of<'a>(declared: impl Iterator<Item = (&'a SeededAllToAll, u64)>) -> Self {
        let mut routings = BTreeMap::new();
        for (seeded, n) in declared {
            let routing = Self::routing(seeded);
            routings
                .entry((routing, n))
                .or_insert_with(|| routing.bytes(n));
        }
        Self(routings)
    }

    fn routing(seeded: &SeededAllToAll) -> SeededAllToAll {
        SeededAllToAll {
            transpose: false,
            bytes_per_copy: 1,
            ..*seeded
        }
    }
}

/// [`SeededAllToAll::bytes`]
impl stages::Matrices for SeededMatrices {
    fn bytes(&self, seeded: &SeededAllToAll, n: u64) -> Option<Vec<u64>> {
        let copies = self.0.get(&(Self::routing(seeded), n))?.as_ref()?;
        let n = n as usize;
        let scaled = |pair: usize| {
            let pair = if seeded.transpose {
                pair % n * n + pair / n
            } else {
                pair
            };
            copies[pair].checked_mul(seeded.bytes_per_copy)
        };
        (0..copies.len()).map(scaled).collect()
    }
}

/// The layout of a ring in rank order and of a send/recv.
static IDENTITY_LAYOUT: CollectiveLayout = CollectiveLayout::IDENTITY;

impl StagePlan<'_> {
    fn layout(&self, ordinal: u64) -> &CollectiveLayout {
        self.layouts
            .get(ordinal as usize)
            .unwrap_or(&IDENTITY_LAYOUT)
    }
}

/// The stage groups by name, for the dependency rules ([`entries`]).
impl entries::Groups for StagePlan<'_> {
    fn names<'a>(&self, after: &'a Option<AfterGroups>) -> &'a [String] {
        after_names(after.as_ref())
    }

    fn group(&self, name: &String) -> entries::Group {
        match self.groups[name.as_str()] {
            StageGroup::Compute(compute) => {
                entries::Group::Compute(compute_ordinal(self.computes, compute))
            }
            StageGroup::Collective(collective) => {
                entries::Group::Collective(collective_ordinal(self.collectives, collective))
            }
        }
    }

    fn lists(&self, names: &[String], name: &String) -> bool {
        names.contains(name)
    }

    fn hosts(&self, name: &String) -> &[u64] {
        match self.groups[name.as_str()] {
            StageGroup::Compute(compute) => &compute.hosts,
            StageGroup::Collective(collective) => &collective.sources,
        }
    }

    fn sorted(&self, mut table: entries::HostRanks) -> entries::HostRanks {
        table.sort_unstable();
        table
    }

    fn search(&self, table: &[(u64, u32)], host: u64) -> Option<usize> {
        table.binary_search_by_key(&host, |&(host, _)| host).ok()
    }

    fn collective(&self, ordinal: u64) -> (&CollectiveKey, &CollectiveLayout) {
        (&self.collectives[ordinal as usize], self.layout(ordinal))
    }
}

/// The refusal of a join whose inbound bytes exceed `u64`.
fn join_overflow(_: entries::Overflow) -> CompileError {
    CompileError::Invalid("inbound join bytes exceed u64".to_owned())
}

/// The collectives in key order and their tables ([`identities::Collectives`]).
struct Declared<'a> {
    collectives: &'a [CollectiveKey],
    /// The distinct keys, sorted.
    table: &'a [CollectiveKey],
    streams: &'a BTreeMap<String, u32>,
}

impl identities::Collectives for Declared<'_> {
    fn count(&self) -> usize {
        self.collectives.len()
    }

    fn key(&self, index: usize) -> &CollectiveKey {
        &self.collectives[index]
    }

    fn ordinal(&self, index: usize) -> u64 {
        collective_ordinal(self.table, &self.collectives[index])
    }

    fn stream(&self, name: &String) -> Option<u32> {
        self.streams.get(name).copied()
    }
}

/// A named stage group that `after` fields may reference.
#[derive(Clone, Copy)]
enum StageGroup<'a> {
    Collective(&'a CollectiveKey),
    Compute(&'a ComputeKey),
}

/// The stage groups in order, collectives then compute groups ([`plan::Plan`]).
struct GroupPlan<'a> {
    rail_broadcasts: BTreeMap<usize, Vec<u64>>,
    collectives: &'a [CollectiveKey],
    computes: &'a [ComputeKey],
}

impl<'a> GroupPlan<'a> {
    /// Group `group`, by kind.
    fn group(&self, group: usize) -> StageGroup<'a> {
        match self.collectives.get(group) {
            Some(collective) => StageGroup::Collective(collective),
            None => StageGroup::Compute(&self.computes[group - self.collectives.len()]),
        }
    }
}

impl plan::Plan for GroupPlan<'_> {
    fn count(&self) -> usize {
        self.collectives.len() + self.computes.len()
    }

    fn name(&self, group: usize) -> Option<&String> {
        match self.group(group) {
            StageGroup::Collective(collective) => collective.name.as_ref(),
            StageGroup::Compute(compute) => Some(&compute.name),
        }
    }

    fn hosts(&self, group: usize) -> &[u64] {
        match self.group(group) {
            StageGroup::Collective(collective) => plan::entry_hosts(
                collective,
                self.rail_broadcasts.get(&group).map(Vec::as_slice),
            ),
            StageGroup::Compute(compute) => &compute.hosts,
        }
    }

    fn rendezvous(&self, group: usize) -> bool {
        matches!(self.group(group), StageGroup::Collective(c) if c.rendezvous.is_some())
    }

    fn algorithm(&self, group: usize) -> Option<CollectiveAlgorithm> {
        match self.group(group) {
            StageGroup::Collective(collective) => Some(collective.algorithm),
            StageGroup::Compute(_) => None,
        }
    }

    fn after(&self, group: usize) -> &[String] {
        afters_of(&self.group(group))
    }
}

/// The stage groups by name ([`plan::Names`]).
struct GroupNames<'a, 'b> {
    plan: &'b GroupPlan<'a>,
    groups: BTreeMap<&'a str, StageGroup<'a>>,
}

impl plan::Names for GroupNames<'_, '_> {
    fn insert(&mut self, group: usize) -> bool {
        let group = self.plan.group(group);
        let name = match group {
            StageGroup::Collective(collective) => collective
                .name
                .as_deref()
                .expect("only named groups are added"),
            StageGroup::Compute(compute) => compute.name.as_str(),
        };
        self.groups.insert(name, group).is_none()
    }
}

/// The stage groups by name, for the `after` rules ([`groups::dependent`]).
struct GroupLookup<'a, 'b> {
    groups: &'b BTreeMap<&'a str, StageGroup<'a>>,
}

impl groups::Lookup for GroupLookup<'_, '_> {
    fn find(&self, name: &String) -> Option<groups::Found<'_>> {
        self.groups.get(name.as_str()).map(|group| match *group {
            StageGroup::Compute(compute) => groups::Found::Compute(&compute.hosts),
            StageGroup::Collective(collective) => {
                groups::Found::Collective(&collective.sources, collective.flow_count)
            }
        })
    }

    fn same(&self, a: &String, b: &String) -> bool {
        a == b
    }

    fn sorted(&self, hosts: &[u64]) -> Vec<u64> {
        let mut sorted = hosts.to_vec();
        sorted.sort_unstable();
        sorted
    }

    fn contains(&self, sorted: &[u64], host: u64) -> bool {
        sorted.binary_search(&host).is_ok()
    }
}

/// The groups' `after` edges by position in name order ([`groups::acyclic`]).
struct GroupGraph<'a, 'b> {
    groups: &'b BTreeMap<&'a str, StageGroup<'a>>,
    /// The group names, ascending.
    names: Vec<&'a str>,
}

impl groups::Graph for GroupGraph<'_, '_> {
    fn count(&self) -> usize {
        self.names.len()
    }

    fn degree(&self, node: usize) -> usize {
        afters_of(&self.groups[self.names[node]]).len()
    }

    fn edge(&self, node: usize, index: usize) -> usize {
        let name = &afters_of(&self.groups[self.names[node]])[index];
        self.names
            .binary_search(&name.as_str())
            .expect("group resolution checked every name")
    }
}

/// The names a group lists in `after`.
fn afters_of<'a>(group: &StageGroup<'a>) -> &'a [String] {
    match *group {
        StageGroup::Collective(collective) => after_names(collective.after.as_ref()),
        StageGroup::Compute(compute) => after_names(compute.after.as_ref()),
    }
}

/// Resolve `after` dependencies to distinct known groups and check for cycles.
/// Each predecessor must run on at least one starting host.
fn resolve_stage_groups<'a>(
    collectives: &'a [CollectiveKey],
    computes: &'a [ComputeKey],
    broadcast_locality: Option<ServerLocality>,
) -> Result<BTreeMap<&'a str, StageGroup<'a>>, CompileError> {
    let mut rail_broadcasts = BTreeMap::new();
    if let Some(locality) = broadcast_locality {
        for (group, key) in collectives.iter().enumerate() {
            if key.algorithm == CollectiveAlgorithm::Broadcast && key.rendezvous.is_some() {
                rail_broadcasts.insert(group, broadcast::entry_hosts(key, locality));
            }
        }
    }
    let plan = GroupPlan {
        rail_broadcasts,
        collectives,
        computes,
    };
    let mut names = GroupNames {
        plan: &plan,
        groups: BTreeMap::new(),
    };
    plan::index(&plan, &mut names).map_err(|group| {
        let name = plan::Plan::name(&plan, group).expect("only named groups are added");
        CompileError::Invalid(format!("stage group name `{name}` is used more than once"))
    })?;
    let groups = names.groups;
    let lookup = GroupLookup { groups: &groups };
    let edges = plan::check_all(&plan, &lookup).map_err(|(group, refusal)| {
        let (kind, label, hosts, algorithm) = match plan.group(group) {
            StageGroup::Collective(collective) => (
                "collective",
                collective.name.as_deref().unwrap_or("<unnamed>"),
                &collective.sources[..],
                Some(collective.algorithm),
            ),
            StageGroup::Compute(compute) => {
                ("compute", compute.name.as_str(), &compute.hosts[..], None)
            }
        };
        let names = plan::Plan::after(&plan, group);
        match refusal {
            groups::Unmet::Repeated(index) => CompileError::Invalid(format!(
                "{kind} `{label}` names stage group `{}` more than once",
                names[index]
            )),
            groups::Unmet::Unknown(index) => CompileError::Invalid(format!(
                "{kind} `{label}` depends on unknown stage group `{}`",
                names[index]
            )),
            groups::Unmet::Stageless(index) => CompileError::Invalid(format!(
                "{kind} `{label}` depends on collective `{}`, which has no stages",
                names[index]
            )),
            groups::Unmet::Disjoint(index) => CompileError::Invalid(if algorithm.is_some() {
                format!(
                    "collective `{label}` names stage group `{}`, which runs on none of the hosts it starts at",
                    names[index]
                )
            } else {
                format!(
                    "compute `{label}` names stage group `{}`, which runs on none of its hosts",
                    names[index]
                )
            }),
            groups::Unmet::Uncovered(rank) => CompileError::Invalid(format!(
                "{kind} `{label}` rank {rank} (host {}) starts after no operation its `after` lists",
                hosts[rank]
            )),
            groups::Unmet::Collective => CompileError::Unsupported(format!(
                "unsupported collective `{label}` dependency on collective `{}` alone; a collective follows at least one compute group",
                names[0]
            )),
        }
    })?;
    // Only named groups can be listed, so only their edges can close a cycle.
    if !edges {
        return Ok(groups);
    }
    let graph = GroupGraph {
        groups: &groups,
        names: groups.keys().copied().collect(),
    };
    groups::acyclic(&graph).map_err(|node| {
        CompileError::Invalid(format!(
            "stage group dependencies form a cycle through `{}`",
            graph.names[node]
        ))
    })?;
    Ok(groups)
}

fn validate_input_bounds(flows: &[FlowInput]) -> Result<(), CompileError> {
    let _input_count = flows.iter().try_fold(0_usize, |total, flow| {
        let count = packet_count(&flow.traffic);
        let count = usize::try_from(count).map_err(|_| {
            CompileError::Invalid("packet input count exceeds the platform index domain".to_owned())
        })?;
        total
            .checked_add(count)
            .ok_or_else(|| CompileError::Invalid("total packet input count overflow".to_owned()))
    })?;

    for flow in flows {
        let count = packet_count(&flow.traffic);
        if matches!(flow.traffic.kind, TrafficKind::Tcp(..)) {
            let Termination::Bytes(total_bytes) = flow.traffic.termination else {
                unreachable!("closed-loop validation requires byte termination")
            };
            flow.traffic
                .packet_size_bytes
                .checked_mul(count)
                .ok_or_else(|| {
                    CompileError::Invalid("closed-loop segment input count overflow".to_owned())
                })?;
            if total_bytes == 0 {
                return Err(CompileError::Invalid(
                    "closed-loop traffic `size` must be positive".to_owned(),
                ));
            }
            continue;
        }
        match flow.traffic.termination {
            Termination::DurationNs(duration_ns) => {
                flow.traffic
                    .initial_delay_ns
                    .checked_add(duration_ns)
                    .ok_or_else(|| {
                        CompileError::Invalid("flow duration end time exceeds u64".to_owned())
                    })?;
            }
            Termination::Bytes(_) => {}
        }
        flow.traffic
            .packet_size_bytes
            .checked_mul(count)
            .ok_or_else(|| CompileError::Invalid("flow byte count exceeds u64".to_owned()))?;
        let interval_steps = match flow.traffic.termination {
            Termination::Bytes(_) => count.saturating_sub(1),
            Termination::DurationNs(_) => count,
        };
        let interval_extent = flow
            .traffic
            .interval_ns
            .checked_mul(interval_steps)
            .ok_or_else(|| CompileError::Invalid("packet input time exceeds u64".to_owned()))?;
        flow.traffic
            .initial_delay_ns
            .checked_add(interval_extent)
            .ok_or_else(|| CompileError::Invalid("packet input time exceeds u64".to_owned()))?;
    }
    Ok(())
}

/// Create a pristine Mellanox DCQCN reaction point for a queue pair. Its timers start on
/// the first feedback.
fn lowered_dcqcn_controller(config: DcqcnTrafficKey) -> DcqcnController {
    let Ok(controller) = DcqcnController::new(dcqcn_controller_config(config)) else {
        unreachable!("validated DCQCN controller configuration")
    };
    controller
}

/// A queue pair's lowered pacer: its controller, its pacing interval and its mode.
#[derive(Clone, Copy)]
struct RocePacerKey {
    controller: DcqcnController,
    interval_ns: u64,
    congestion_control: RoceCongestionControl,
}

enum PacerError {
    Rate,
    Interval,
    Time,
}

impl PacerError {
    fn message(self, rate: u64) -> CompileError {
        CompileError::Invalid(match self {
            Self::Rate => format!(
                "a queue pair without congestion control needs a host line rate of at least 3 bit/s, got {rate}"
            ),
            Self::Interval => {
                "the time of a packet at the highest rate of a queue pair exceeds u64".to_owned()
            }
            Self::Time => "packet input time exceeds u64".to_owned(),
        })
    }
}

/// Use the DCQCN controller when configured, otherwise a controller with the line rate. The interval
/// is the time of a full packet at the highest rate of the controller, rounded up.
fn roce_pacer(
    roce: &RoceTrafficKey,
    traffic: &TrafficKey,
    line_rate_bps: u64,
) -> Result<RocePacerKey, PacerError> {
    let (controller, congestion_control) = match roce.control {
        RoceControlKey::Dcqcn(dcqcn) => (
            lowered_dcqcn_controller(dcqcn),
            RoceCongestionControl::Dcqcn,
        ),
        RoceControlKey::LineRate { .. } | RoceControlKey::Swift(_) | RoceControlKey::Nscc(_) => {
            let controller = DcqcnController::fixed_rate(line_rate_bps);
            let Ok(()) = controller.config.validate() else {
                return Err(PacerError::Rate);
            };
            let mode = match roce.control {
                RoceControlKey::Nscc(_) => RoceCongestionControl::Nscc,
                _ => RoceCongestionControl::None,
            };
            (controller, mode)
        }
        RoceControlKey::Hpcc(_) | RoceControlKey::Falcon(_) => {
            unreachable!("HPCC and Falcon pacers are lowered directly in their branches")
        }
    };
    let fastest = controller.config.maximum_rate_bps;
    let interval_ns =
        hpcc::pacing_interval_ns(traffic.packet_size_bytes, fastest).ok_or(PacerError::Interval)?;
    // Match the input-time bound for the interval of a plain source.
    let extent = interval_ns
        .checked_mul(packet_count(traffic).saturating_sub(1))
        .ok_or(PacerError::Time)?;
    traffic
        .initial_delay_ns
        .checked_add(extent)
        .ok_or(PacerError::Time)?;
    Ok(RocePacerKey {
        controller,
        interval_ns,
        congestion_control,
    })
}

struct RoceOpening {
    sender: RoceGenerator,
    emission: ScheduledEmission,
    token: PacketDescriptor,
    first: Option<EventKind>,
}

/// A gated stage owns its token from the outset. Its first pacing time
/// stays zero until release and no timer is scheduled yet.
#[allow(clippy::too_many_arguments)]
fn initial_roce(
    key: &RoceTrafficKey,
    pacer: RocePacerKey,
    flow: FlowId,
    token: PayloadId,
    mtu: u64,
    total: u64,
    start: u64,
    gated: bool,
) -> RoceOpening {
    let first = if gated { 0 } else { start };
    RoceOpening {
        sender: RoceGenerator {
            pacer: RocePacer {
                first_pacing_time_ns: first,
                pacing_interval_ns: pacer.interval_ns,
                mtu_bytes: mtu,
                total_bytes: total,
            },
            controller: pacer.controller,
            pacing_timer_payload: token,
            next_psn: 0,
            snd_una: 0,
            rto_deadline_ns: 0,
            rto_ns: key.retransmit_timeout_ns,
            pacer_armed: !gated,
            window_bytes: key.window_bytes,
            variable_window: key.variable_window.0,
            congestion_control: pacer.congestion_control,
        },
        emission: ScheduledEmission {
            status: if gated {
                GeneratorStatus::Blocked
            } else {
                GeneratorStatus::Scheduled
            },
            departure_time_ns: first,
            payload: token,
        },
        token: PacketDescriptor {
            id: token,
            flow,
            size_bytes: 0,
            ecn_marked: false,
            kind: PacketKind::RocePacingTimer,
        },
        first: if gated {
            None
        } else {
            Some(EventKind::PacingTimer)
        },
    }
}

fn initial_roce_receiver(
    flow: FlowId,
    total_bytes: u64,
    key: &RoceTrafficKey,
) -> RoceReceiverState {
    RoceReceiverState {
        flow,
        total_bytes,
        expected_psn: 0,
        ack_every_packets: key.ack_every_packets,
        packets_since_ack: 0,
        ack_size_bytes: key.ack_size_bytes,
        nack_interval_ns: key.nack_interval_ns,
        last_nack: None,
        duplicate_ack: key.duplicate_ack.0,
    }
}

fn packet_count(traffic: &TrafficKey) -> u64 {
    if matches!(traffic.kind, TrafficKind::Tcp(..) | TrafficKind::Roce(_)) {
        let Termination::Bytes(bytes) = traffic.termination else {
            unreachable!("closed-loop validation requires byte termination")
        };
        return bytes.div_ceil(traffic.packet_size_bytes);
    }
    let (extent, step) = match traffic.termination {
        Termination::Bytes(bytes) => (bytes, traffic.packet_size_bytes),
        Termination::DurationNs(duration_ns) => (duration_ns, traffic.interval_ns),
    };
    if extent == 0 {
        return 0;
    }
    1 + (extent - 1) / step
}

fn allocate_payload_id(
    source: NodeId,
    node_count: u64,
    local_sequence: u64,
    label: &str,
) -> Result<PayloadId, CompileError> {
    PayloadId::from_node_sequence(source, node_count, local_sequence).ok_or_else(|| {
        CompileError::Invalid(format!(
            "{label} overflow at node {source:?} sequence {local_sequence}"
        ))
    })
}

/// `collectives` is the table a `FlowKey::CollectiveStage` indexes and `computes` the one a
/// `FlowKey::ComputeStage` indexes; other keys read neither.
fn generator_seed<C: ComputeNames + ?Sized>(
    image_seed: u64,
    key: &FlowKey,
    collectives: &[CollectiveKey],
    computes: &C,
    roce_keys: &[RoceTrafficKey],
) -> u64 {
    let mut state = mix_seed(image_seed ^ 0x6a09_e667_f3bc_c909);
    match key {
        FlowKey::Explicit {
            semantic,
            duplicate_ordinal,
        } => {
            state = mix_seed(state ^ 0x4558_504c_4943_4954);
            state = mix_seed(state ^ semantic.source);
            state = mix_seed(state ^ semantic.target);
            if semantic.priority != 0 {
                state = mix_seed(state ^ u64::from(semantic.priority));
            }
            state = mix_traffic_seed(state, &semantic.traffic, roce_keys);
            state = mix_seed(state ^ *duplicate_ordinal);
        }
        FlowKey::SetMember {
            semantic,
            duplicate_ordinal,
            member_ordinal,
            source,
            target,
        } => {
            state = mix_seed(state ^ 0x5345_545f_4d45_4d42);
            state = mix_seed(state ^ semantic.flow_count);
            if semantic.priority != 0 {
                state = mix_seed(state ^ u64::from(semantic.priority));
            }
            // Only structural pairing adds a tag. Random pairing must keep its generator seeds.
            match semantic.pairing {
                PairingPolicy::Random => {}
                PairingPolicy::SwitchOffsetHalf => {
                    state = mix_seed(state ^ 0x5041_4952_5f4f_4646);
                }
                PairingPolicy::SameSwitchNext => {
                    state = mix_seed(state ^ 0x5041_4952_5f52_4143);
                }
            }
            state = mix_traffic_seed(state, &semantic.traffic, roce_keys);
            state = mix_words(
                state,
                &[*duplicate_ordinal, *member_ordinal, *source, *target],
            );
        }
        FlowKey::CollectiveStage {
            collective,
            duplicate_ordinal,
            stage,
        } => {
            let semantic = entry(collectives, *collective);
            state = mix_seed(state ^ 0x434f_4c4c_4543_5449);
            state = mix_seed(state ^ semantic.flow_count);
            state = mix_seed(state ^ *duplicate_ordinal);
            let (phase, channel, rank, step) = stage.seed_fields();
            state = mix_seed(state ^ u64::from(phase));
            // Channel 0 mixes nothing, so every single-ring stage keeps its seed.
            if channel != 0 {
                state = mix_seed(state ^ (u64::from(channel) << 32));
            }
            state = mix_seed(state ^ u64::from(rank));
            state = mix_seed(state ^ u64::from(step));
            state = mix_traffic_seed(state, &semantic.traffic, roce_keys);
        }
        FlowKey::ComputeStage { compute, rank } => {
            state = mix_seed(state ^ 0x434f_4d50_5554_4500);
            state = mix_bytes(state, computes.name(*compute));
            state = mix_seed(state ^ computes.duration_ns(*compute));
            state = mix_seed(state ^ u64::from(*rank));
        }
    }
    state
}

fn mix_plb_seed(state: u64, plb: Option<&PlbKey>) -> u64 {
    match plb {
        Some(PlbKey(plb)) => mix_words(
            state,
            &[
                0x504c_425f_4346_4700,
                plb.target_multiplier_q16 as u64,
                plb.congestion_threshold_q16 as u64,
                plb.attempt_threshold as u64,
            ],
        ),
        None => state,
    }
}

fn mix_traffic_seed(mut state: u64, traffic: &TrafficKey, roce_keys: &[RoceTrafficKey]) -> u64 {
    state = mix_seed(state ^ traffic.initial_delay_ns);
    state = mix_seed(state ^ traffic.interval_ns);
    state = mix_seed(state ^ traffic.packet_size_bytes);
    state = match traffic.termination {
        Termination::Bytes(bytes) => {
            state = mix_seed(state ^ 0x4259_5445_5300_0000);
            mix_seed(state ^ bytes)
        }
        Termination::DurationNs(duration_ns) => {
            state = mix_seed(state ^ 0x4455_5241_5449_4f4e);
            mix_seed(state ^ duration_ns)
        }
    };
    if matches!(traffic.kind, TrafficKind::Tcp(_, KeyFlag(true))) {
        state = mix_seed(state ^ 0x5443_505f_5341_434b); // TCP_SACK
    }
    match traffic.kind {
        TrafficKind::Constant => state,
        TrafficKind::Tcp(TcpAlgorithm::Reno, _) => mix_seed(state ^ 0x5450_435f_5245_4e4f),
        TrafficKind::Tcp(TcpAlgorithm::Cubic, _) => mix_seed(state ^ 0x5450_435f_4355_4249),
        TrafficKind::Tcp(TcpAlgorithm::Dctcp, _) => mix_seed(state ^ 0x5450_435f_4443_5443),
        TrafficKind::Tcp(TcpAlgorithm::Bbr, _) => mix_seed(state ^ 0x5450_435f_4242_5233), // BBR3
        // The key's content, not its ordinal, so a queue pair's seed and ECMP route do not
        // depend on the other RoCE keys of the scenario.
        TrafficKind::Roce(ordinal) => {
            let roce = roce_key(roce_keys, ordinal);
            state = mix_seed(state ^ 0x524f_4345_5f51_5000);
            // Mix the DCQCN controller words for a controlled pair. A line-rate pair contributes a
            // distinct tag and its feedback class.
            state = match roce.control {
                RoceControlKey::Dcqcn(dcqcn) => mix_words(state, &dcqcn.seed_words()),
                RoceControlKey::LineRate { feedback_priority } => mix_words(
                    state,
                    &[0x4e4f_4343_4c49_4e45, u64::from(feedback_priority)],
                ),
                RoceControlKey::Swift(ref swift) => {
                    state = mix_seed(state ^ 0x5357_4946_545f_4343);
                    state = mix_words(state, &swift.seed_words());
                    mix_plb_seed(state, swift.plb.as_ref())
                }
                RoceControlKey::Falcon(FalconKey(ref key)) => {
                    state = mix_words(state, &key.seed_words());
                    mix_plb_seed(state, key.swift.plb.as_ref())
                }
                RoceControlKey::Nscc(key) => mix_words(
                    state,
                    &[
                        0x4e53_4343_5f43_4300,
                        key.base_rtt_ns,
                        key.target_ns,
                        key.qa_threshold_ns,
                        u64::from(key.feedback_priority),
                    ],
                ),
                RoceControlKey::Hpcc(h) => mix_words(
                    state,
                    &[
                        0x4850_4343_494e_5400,
                        h.base_rtt_ns,
                        u64::from(h.target_ppm),
                        h.ai_bytes,
                        u64::from(h.max_stage),
                        h.min_rate_bps,
                        h.max_rate_bps,
                        h.int_bytes_per_hop,
                        u64::from(h.feedback_priority),
                    ],
                ),
            };
            state = mix_words(
                state,
                &[
                    roce.retransmit_timeout_ns,
                    roce.ack_every_packets,
                    roce.nack_interval_ns,
                    u64::from(roce.duplicate_ack.0),
                    roce.ack_size_bytes,
                ],
            );
            // Mix window parameters only for an active window so a disabled window leaves seeds
            // and ECMP routes unchanged.
            if roce.window_bytes != 0 {
                state = mix_words(
                    state,
                    &[roce.window_bytes, u64::from(roce.variable_window.0)],
                );
            }
            // Mix selective recovery parameters only when selective recovery is enabled so
            // Go-Back-N seeds and ECMP routes remain byte-identical.
            match roce.recovery {
                RoceRecoveryKey::GoBackN => {}
                RoceRecoveryKey::Selective {
                    reorder_packets,
                    retry_limit,
                } => {
                    state = mix_words(
                        state,
                        &[
                            0x5345_4c45_4354_4956,
                            u64::from(reorder_packets),
                            u64::from(retry_limit),
                        ],
                    );
                }
            }
            state
        }
    }
}

/// Absorbs each word in turn with [`mix_seed`].
fn mix_words(mut state: u64, words: &[u64]) -> u64 {
    let mut index = 0;
    while index < words.len() {
        state = mix_seed(state ^ words[index]);
        index += 1;
    }
    state
}

/// Absorbs each byte in turn with [`mix_seed`].
fn mix_bytes(mut state: u64, bytes: &[u8]) -> u64 {
    let mut index = 0;
    while index < bytes.len() {
        state = mix_seed(state ^ u64::from(bytes[index]));
        index += 1;
    }
    state
}

fn mix_seed(mut value: u64) -> u64 {
    value = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

#[cfg(test)]
mod tests {
    use super::{
        AfterGroups, CollectiveKey, ComputeKey, FlowInput, RoceTrafficKey, SeededMatrices,
        SourceFlow, SourceRoce, SourceTraffic, parsed_decimal, stages::Matrices,
    };

    const RAIL: &str = include_str!("../../configs/rail/rail_mini_tcp_allgather.toml");
    const SMOKE: &str = include_str!("../../configs/ci/executor_smoke.toml");
    const ENDPOINTS: &str = "sources = [0, 1, 2, 3, 4, 5, 6, 7]\nsinks = [1, 2, 3, 4, 5, 6, 7, 0]";

    fn lower(text: &str) -> Result<super::SimulationImage, super::CompileError> {
        super::compile_text(
            text,
            super::RouteWorkers::serial(),
            None,
            super::Backend::Scalar,
        )
        .map(|scenario| scenario.image.into_image())
    }

    #[test]
    fn tcp_ecn_requires_dctcp_at_both_endpoints() {
        let dctcp = include_str!("../../configs/dctcp.toml");
        for (config, reason) in [
            (format!("{dctcp}\necn = false"), "DCTCP requires ECN"),
            (format!("{dctcp}\ncubic = {{}}"), "CUBIC parameters"),
            (
                format!("{}\necn = true", dctcp.replace("DCTCP", "Reno")),
                "Reno and CUBIC have no ECN in Days",
            ),
            (
                format!("{}\necn = true", dctcp.replace("DCTCP", "CUBIC")),
                "Reno and CUBIC have no ECN in Days",
            ),
        ] {
            let error = lower(&config).unwrap_err();
            assert!(
                matches!(error, super::CompileError::Unsupported(ref s) if s.contains(reason)),
                "{error}"
            );
        }
    }

    #[test]
    fn seeded_collectives_of_one_routing_share_its_derivation() {
        let base = super::SeededAllToAll {
            seed: 7,
            matrix: 0,
            group: 1,
            transpose: false,
            experts: 16,
            topk: 3,
            tokens: 50,
            bytes_per_copy: 1,
            skew: super::RoutingSkew::Zipf1,
        };
        let (n, mut declared) = (8, Vec::new());
        // No matrix has 15 experts on 8 ranks.
        for (matrix, experts) in [(0, 16), (1, 16), (2, 15)] {
            for transpose in [false, true] {
                for bytes_per_copy in [1, 4_608, u64::MAX] {
                    declared.push(super::SeededAllToAll {
                        matrix,
                        experts,
                        transpose,
                        bytes_per_copy,
                        ..base
                    });
                }
            }
        }
        let matrices = SeededMatrices::of(declared.iter().map(|seeded| (seeded, n)));
        assert_eq!(matrices.0.len(), 3, "one derivation for each routing");
        for seeded in &declared {
            assert_eq!(matrices.bytes(seeded, n), seeded.bytes(n), "{seeded:?}");
        }
        assert!(matrices.bytes(&declared[4], n).is_some());
        assert!(matrices.bytes(&declared[5], n).is_none(), "overflow");
    }

    #[test]
    fn ecmp_only_refuses_shortest_path_before_capture() {
        let mut inputs = None;
        let result = super::compile_text_impl::<true, false>(
            include_str!("../../configs/leanguard/sched_fifo.toml"),
            super::RouteWorkers::serial(),
            None,
            super::Backend::Scalar,
            &mut inputs,
        );
        assert!(matches!(result, Err(super::CompileError::Unsupported(_))));
        assert!(inputs.is_none());
    }

    #[test]
    fn ecmp_only_leaves_stage_buffers_unallocated() {
        let mut inputs = None;
        super::compile_text_impl::<true, false>(
            include_str!("../../configs/rail/rail_mini_roce.toml"),
            super::RouteWorkers::serial(),
            None,
            super::Backend::Scalar,
            &mut inputs,
        )
        .unwrap();
        let inputs = inputs.unwrap();
        assert!(!inputs.routing.flows.is_empty());
        assert_eq!(inputs.groups_csv.capacity(), 0);
        assert_eq!(inputs.stages_csv.capacity(), 0);
        assert_eq!(inputs.rail_csv.capacity(), 0);
    }

    mod roce_bounds {
        use super::lower;
        use days_executor::{
            Backend, FlowGeneratorKind, GeneratorStatus, RunImage, SimulationImage, ValidatedImage,
            run_scalar, validate,
        };

        const LINE: &str = r#"
seed = 21
duration = 0.001
edges = [[0, 1]]
hosts = [0, 1]
[switch]
port_rate = 8000000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"
"#;

        const MARK: &str = r#"
ecn_capacity_bytes = 100000
ecn = { kmin_bytes = 1, kmax_bytes = 1, pmax = 1 }
"#;

        fn pair(total: u64, window: u64, cadence: u64, timeout: u64) -> String {
            format!(
                r#"
[[flow]]
flow_type = "RoCE"
graph = [[0, 1]]
[flow.traffic]
size = {total}
arr_dist = {{ type = "Uniform", low = 1, high = 1 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1000, high = 1000 }}
[flow.traffic.dcqcn]
max_rate_gbps = 8
[flow.traffic.roce]
window_bytes = {window}
ack_every_packets = {cadence}
retransmit_timeout_ns = {timeout}
"#
            )
        }

        #[test]
        fn zero_dcqcn_rate_is_refused_before_computing_a_packet_time() {
            let text = pair(1000, 0, 1, 0).replace("max_rate_gbps = 8", "max_rate_gbps = 0");
            let error = lower(&format!("{LINE}{text}")).unwrap_err();
            assert_eq!(
                error.to_string(),
                "invalid scenario: DCQCN rates must satisfy minimum <= initial <= maximum"
            );
        }

        #[test]
        fn dcqcn_flow_directs_users_to_the_queue_pair_controller() {
            let qp = pair(1000, 0, 1, 0);
            let (flow, _) = qp.split_once("[flow.traffic.roce]").unwrap();
            let text = format!("{LINE}{}", flow.replace("RoCE", "DCQCN"));
            for config in [
                text.as_str(),
                "[[flow_set]]\nflow_type = 'DCQCN'",
                "[[collective]]\nflow_type = 'DCQCN'",
                "[[collective_set]]\nunknown = true\nflow_type = 'DCQCN'",
                include_str!("../../configs/dcqcn_simple.toml"),
            ] {
                let error = lower(config).unwrap_err();
                assert_eq!(
                    error.to_string(),
                    r#"Use flow_type = "RoCE" with congestion_control = "dcqcn" instead of flow_type = "DCQCN"."#
                );
            }
        }

        #[test]
        fn typed_dcqcn_transport_reports_the_flow_type_before_the_traffic_table() {
            use crate::scenario::workload::{Transport, Workload};

            let workload = Workload {
                transports: vec![Transport {
                    flow_type: "DCQCN".into(),
                    priority: 0,
                    traffic: "[dcqcn]\nunknown = true".into(),
                }],
                ..Workload::default()
            };
            let error = super::super::workload_keys(
                &workload,
                &mut Vec::new(),
                &mut Default::default(),
                false,
            )
            .unwrap_err();
            assert_eq!(
                error.to_string(),
                super::super::dcqcn_flow_error().to_string()
            );
        }

        fn late_tcp(stop: &str, delay: &str, size: u64, propagation: u64) -> String {
            let line = LINE.replace("0.001", stop);
            let traffic = pair(size, 0, 1, 1);
            let (traffic, _) = traffic.split_once("[flow.traffic.dcqcn]").unwrap();
            let flow = traffic.replace("RoCE", "TCP");
            format!(
                "{line}[link]\npropagation_ns = {propagation}\n{flow}initial_delay = {delay}\n[flow.traffic.tcp]\ncc_algorithm = \"Reno\""
            )
        }

        #[test]
        fn late_tcp_rearm_respects_the_timer_horizon() {
            // Both initial deadlines fit. The first timeout backs off and the
            // second flow learns a larger RTO from its first advancing ACK.
            for (span, size, propagation) in [
                (1_000_000_000, 1000, 200_000_000),
                (800_000_000, 2000, 100_000_000),
            ] {
                let image = tcp_horizon_pair(1_000_000_000, |stop| {
                    late_tcp(&seconds(stop), &seconds(stop - span), size, propagation)
                });
                let first = image.stop_time_ns - span;
                let mut saved = checkpoint(image.clone(), first + 1);
                admits(&saved);
                assert_eq!(
                    checkpoint(saved.clone(), u64::MAX),
                    checkpoint(image, u64::MAX)
                );
                saved.stop_time_ns += TCP_SHIFT_NS;
                rejects_horizon(&saved);
            }
        }

        const TCP_SHIFT_NS: u64 = 120_000_000_000;

        fn seconds(t: u64) -> String {
            format!("{}.{:09}", t / 1_000_000_000, t % 1_000_000_000)
        }

        fn rejects_horizon(image: &SimulationImage) {
            for backend in BACKENDS {
                let error = validate(image, backend).unwrap_err();
                assert!(
                    error.to_string().contains("service and timer horizon"),
                    "{error}"
                );
                assert_eq!(
                    ValidatedImage::new(image.clone(), backend).unwrap_err(),
                    error
                );
            }
        }

        // Check the same configuration through lowering and every entry point.
        fn rejects_horizon_config(text: &str) {
            use super::super::{
                RouteWorkers, SupportedModel, build_graph_with_profile_from_str, lower_impl,
            };

            let error = lower(text).expect_err("work needs room for service and timers");
            assert!(
                error.to_string().contains("service and timer horizon"),
                "{error}"
            );

            let model =
                SupportedModel::from_source(toml::from_str(text).unwrap(), text, None).unwrap();
            let (graph, hosts, profile) = build_graph_with_profile_from_str(text).unwrap();
            let (seed, _) = lower_impl::<false, false>(
                model,
                &graph,
                hosts,
                profile,
                RouteWorkers::serial(),
                &mut None,
            )
            .unwrap();
            rejects_horizon(&seed);
        }

        // Shift both the stop and the sends earlier to exercise the accepted run.
        fn tcp_horizon_pair(headroom: u64, config: impl Fn(u64) -> String) -> SimulationImage {
            let stop = u64::MAX - headroom;
            rejects_horizon_config(&config(stop));
            let sibling = lower(&config(stop - TCP_SHIFT_NS)).unwrap();
            admits(&sibling);
            sibling
        }

        fn reload_through(mut saved: SimulationImage, cutoff: u64) -> SimulationImage {
            let whole = checkpoint(saved.clone(), cutoff);
            while let Some(event) = saved.initial_events.first() {
                let next = event.key.time_ns;
                if next > saved.stop_time_ns || next >= cutoff {
                    break;
                }
                saved = checkpoint(saved, next + 1);
                admits(&saved);
            }
            assert_eq!(saved, whole);
            saved
        }

        #[test]
        fn delta_time_two_tcp_acks() {
            for headroom in [4_150_000_000, 4_200_000_000] {
                let image = tcp_horizon_pair(headroom, |stop| {
                    late_tcp(
                        &seconds(stop),
                        &seconds(stop - 3_150_000_000),
                        1000,
                        700_000_000,
                    )
                });
                let cut = image.stop_time_ns - 3_150_000_000 + 3_100_003_001;
                let mut save = reload_through(image.clone(), cut);
                assert_eq!(
                    save.initial_packets
                        .iter()
                        .filter(|packet| {
                            matches!(packet.kind, days_executor::PacketKind::TcpAck(_))
                        })
                        .count(),
                    2
                );
                assert_eq!(
                    checkpoint(save.clone(), u64::MAX),
                    checkpoint(image, u64::MAX)
                );
                save.stop_time_ns += TCP_SHIFT_NS;
                rejects_horizon(&save);
            }
        }

        #[test]
        fn delta_time_tcp_with_reverse_flow() {
            for offset in [999_999_999, 1_000_000_000] {
                let image = tcp_horizon_pair(1_000_000_000, |stop| {
                    let time = seconds(stop);
                    let tcp = late_tcp(&time, &time, 1000, 0);
                    let traffic = pair(1000, 0, 1, 1);
                    let (traffic, _) = traffic.split_once("[flow.traffic.dcqcn]").unwrap();
                    let reverse = traffic
                        .replace("RoCE", "PacketDistribution")
                        .replace("[[0, 1]]", "[[1, 0]]");
                    format!(
                        "{tcp}\n{reverse}initial_delay = {}\n",
                        seconds(stop - offset)
                    )
                });
                let saved = reload_through(image, u64::MAX);
                assert!(saved.initial_events.iter().any(|event| {
                    event.kind == days_executor::EventKind::RetransmissionTimeout
                        && event.key.time_ns == u64::MAX - TCP_SHIFT_NS
                }));
            }
        }

        #[test]
        fn late_tcp_retransmissions_reload_at_every_cut() {
            // The original and its retries overlap in flight across three 800 ms hops.
            for (span, headroom) in [
                (1_500_000_000, 3_000_000_000),
                (1_500_000_000, 4_000_000_000),
                (2_999_999_999, 4_000_000_000),
                (3_000_000_000, 4_000_000_000),
            ] {
                let image = tcp_horizon_pair(headroom, |stop| {
                    late_tcp(&seconds(stop), &seconds(stop - span), 1000, 800_000_000)
                });
                reload_through(image, u64::MAX);
            }
        }

        #[test]
        fn late_tcp_preserves_exact_max_and_final_ack() {
            // The first two would install a timer at MAX (initial, then
            // backed off). The last ACK completes the final segment.
            for (headroom, span, propagation, pending) in [
                (1_000_000_000, 0, 0, true),
                (2_000_000_000, 1_000_000_000, 200_000_000, true),
                (1_000_000_000, 800_000_000, 100_000_000, false),
            ] {
                let image = tcp_horizon_pair(headroom, |stop| {
                    late_tcp(&seconds(stop), &seconds(stop - span), 1000, propagation)
                });
                let saved = reload_through(image, u64::MAX);
                assert_eq!(
                    saved.initial_events.iter().any(|event| {
                        event.kind == days_executor::EventKind::RetransmissionTimeout
                            && event.key.time_ns == u64::MAX - TCP_SHIFT_NS
                    }),
                    pending
                );
                if !pending {
                    assert!(saved.initial_events.is_empty());
                }
            }
        }

        fn checkpoint(mut image: SimulationImage, cutoff: u64) -> SimulationImage {
            let prefix = run_scalar(&image, Some(cutoff)).unwrap();
            image.host_states = prefix.host_states;
            image.switch_states = prefix.switch_states;
            image.initial_packets = prefix.resident_packets;
            image.initial_events = prefix.pending_events;
            image
        }

        const BACKENDS: [Backend; 5] = [
            Backend::Scalar,
            Backend::Cpu { workers: 1 },
            Backend::Cpu { workers: 2 },
            Backend::Metal,
            Backend::Cuda,
        ];

        fn admits(image: &SimulationImage) {
            for backend in BACKENDS {
                validate(image, backend).unwrap();
                let valid = ValidatedImage::new(image.clone(), backend).unwrap();
                RunImage::from(valid).validate_for(backend).unwrap();
            }
        }

        fn fast_line(stop: &str) -> String {
            LINE.replace("0.001", stop)
                .replace("port_rate = 8000000000", "port_rate = 400000000000")
        }

        fn staged_pair(stop: &str, phase1_ns: u64, phase2_ns: u64) -> String {
            let line = fast_line(stop);
            let qp = pair(2000, 0, 1, 20);
            let traffic = qp
                .split_once("[flow.traffic]")
                .unwrap()
                .1
                .replace("[flow.", "[collective.");
            format!(
                r#"{line}
[[compute]]
name = "phase1"
hosts = [0, 1]
duration_ns = {phase1_ns}
[[compute]]
name = "phase2"
hosts = [0, 1]
duration_ns = {phase2_ns}
after = "phase1"
[[collective]]
name = "grad"
after = "phase2"
collective_type = "AllGather"
flow_type = "RoCE"
flow_count = 2
sources = [0, 1]
sinks = [1, 0]
[collective.traffic]
initial_delay = 0.0
{traffic}ack_size_bytes = 40
"#
            )
        }

        #[test]
        fn stage_resumes_near_the_pacing_grid_limit() {
            stage_horizon_pair(2);
        }

        #[test]
        fn a_stage_can_restart_at_the_last_representable_grid_point() {
            stage_horizon_pair(1);
        }

        fn stage_horizon_pair(phase2_ns: u64) {
            // The original release plus the pacing interval is MAX or MAX + 1.
            // Both stops leave too little room for service and a further interval.
            let phase1 = u64::MAX / 2;
            rejects_horizon_config(&staged_pair("18446744073.709551435", phase1, phase2_ns));

            let earlier = phase1 - 4096;
            let release = earlier + phase2_ns;
            let image = lower(&staged_pair(&seconds(release + 1024), earlier, phase2_ns)).unwrap();
            admits(&image);
            let whole = run_scalar(&image, None).unwrap();
            assert!(whole.pending_events.is_empty());
            assert_eq!(whole.summary.dropped_packets, 0);
            for cut in [release, release + 20, release + 21] {
                let saved = checkpoint(image.clone(), cut);
                admits(&saved);
                let resumed = run_scalar(&saved, None).unwrap();
                assert_eq!(resumed.host_states, whole.host_states);
                assert_eq!(resumed.pending_events, whole.pending_events);
            }
        }

        fn timed_pairs(stop: &str) -> SimulationImage {
            let line = fast_line(stop);
            let qp = pair(1000, 0, 1, 1);
            lower(&format!(
                "{line}{qp}ack_size_bytes = 40\n{qp}ack_size_bytes = 60"
            ))
            .unwrap()
        }

        #[test]
        fn timed_ack_resumes_with_the_same_origin_sequence() {
            let image = timed_pairs("2294656558.491050076");
            admits(&image);
            let whole = run_scalar(&image, None).unwrap();
            assert_eq!(whole.host_states[0].next_origin_seq, 139);
            assert_eq!(whole.summary.dropped_packets, 0);
            assert!(whole.pending_events.is_empty());
            let saved = checkpoint(image, 86);
            assert_eq!(saved.host_states[0].next_origin_seq, 139);
            admits(&saved);
            let resumed = run_scalar(&saved, None).unwrap();
            assert_eq!(resumed.host_states, whole.host_states);
            assert_eq!(resumed.pending_events, whole.pending_events);
        }

        #[test]
        fn a_forwarded_packet_does_not_need_another_source_transmission() {
            // At this stop, the sender has exactly enough sequence space left after the first
            // transmission. Charging it for the forwarded packet would reject the checkpoint.
            let mut saved = checkpoint(timed_pairs("2294656558.491050076"), 21);
            saved.stop_time_ns += 18;
            let source = &saved.host_states[0];
            assert!(source.queue.is_empty());
            assert!(source.in_service.is_some());
            assert_eq!(source.next_origin_seq, 31);
            admits(&saved);
            saved.host_states[0].next_origin_seq += 1;
            admits(&saved);
            saved.host_states[0].next_origin_seq += 1;
            let error = validate(&saved, Backend::Scalar).unwrap_err();
            assert!(
                error.to_string().contains("origin sequence space"),
                "{error}"
            );
        }

        #[test]
        fn the_first_pending_timeout_can_fire_at_the_stop() {
            let mut image = lower(&format!("{LINE}{}", pair(1000, 0, 1, 1))).unwrap();
            image.stop_time_ns = 1;
            let mut saved = checkpoint(image, 1);
            assert_eq!(saved.initial_events[0].key.time_ns, 1);
            saved.host_states[0].next_origin_seq = u64::MAX - 35;
            admits(&saved);
            saved.host_states[0].next_origin_seq += 1;
            let error = validate(&saved, Backend::Scalar).unwrap_err();
            assert!(
                error.to_string().contains("reserving 35 generated events"),
                "{error}"
            );
        }

        #[test]
        fn review_saved_ack() {
            let line = LINE.replace("duration = 0.001", "duration = 307.429743090");
            let qp = pair(1000, 0, 1, 0);
            let image = lower(&format!(
                "{line}{qp}ack_size_bytes = 40\n[link]\npropagation_ns = 10000000"
            ))
            .unwrap();
            admits(&image);
            let whole = run_scalar(&image, None).unwrap();
            assert!(whole.pending_events.is_empty());
            assert_eq!(
                whole.host_states[0].generators[0].next_emission.status,
                GeneratorStatus::Finished
            );
            for cut in [1000, 30_004_000, 55_000_000, 60_004_120] {
                let saved = checkpoint(image.clone(), cut);
                admits(&saved);
                let resumed = run_scalar(&saved, None).unwrap();
                assert_eq!(resumed.host_states, whole.host_states);
                assert_eq!(resumed.switch_states, whole.switch_states);
                assert_eq!(resumed.resident_packets, whole.resident_packets);
                assert_eq!(resumed.pending_events, whole.pending_events);
            }
        }

        #[test]
        fn review_shared_priority() {
            for (total, maximum) in [(1, 40), (41, 41), (64, 64), (65, 64)] {
                let qp = pair(total, 0, 1, 0).replace("1000", "64")
                    + "ack_size_bytes = 40\nfeedback_priority = 0\n";
                let reverse = qp.replace("[[0, 1]]", "[[1, 0]]");
                let with_capacity = |capacity: u64| {
                    let pfc = PFC
                        .replace("3000, 100, 100", "100, 0, 0")
                        .replace("6000, 500, 500", &format!("{capacity}, 0, 0"));
                    lower(&format!("{LINE}{qp}{reverse}{pfc}"))
                };
                let capacity = 100 + 2 * maximum - 1 + 64;
                let image = with_capacity(capacity).unwrap();
                admits(&image);
                let mut count = 0;
                for ingress in image
                    .switch_states
                    .iter()
                    .flat_map(|s| &s.queues)
                    .flat_map(|q| q.pfc_state())
                    .flat_map(|p| &p.ingresses)
                {
                    assert_eq!(ingress.max_frame_bytes, [maximum, 0, 0, 0, 0, 0, 0, 0]);
                    count += 1;
                }
                assert_eq!(count, 4);
                let result = run_scalar(&image, None).unwrap();
                assert_eq!(
                    result.summary.feedback_packets,
                    2 * u128::from(total.div_ceil(64))
                );
                assert!(result.pending_events.is_empty());
                let err = with_capacity(capacity - 1).unwrap_err();
                assert!(err.to_string().contains("headroom"), "{err}");
            }
        }

        #[test]
        fn first_ack_must_fit_without_a_timeout() {
            for (total, cadence) in [(1001, 3), (3000, 2)] {
                let bad = pair(total, 1000, cadence, 0);
                let err = lower(&format!("{LINE}{bad}")).unwrap_err();
                assert!(err.to_string().contains("ack_every_packets"), "{err}");
            }
            // The initial rate halves the configured variable window.
            let scaled =
                pair(3000, 2000, 2, 0).replace("max_rate_gbps", "rate_gbps = 4\nmax_rate_gbps");
            assert!(
                lower(&format!("{LINE}{scaled}variable_window = true"))
                    .unwrap_err()
                    .to_string()
                    .contains("ack_every_packets")
            );
        }

        #[test]
        fn a_crossing_packet_or_final_tail_can_trigger_the_first_ack() {
            for (total, window, cadence, timeout) in [
                (3000, 1001, 2, 0),
                (1001, 1001, 3, 0),
                (999, 1, 3, 0),
                (3000, 0, 3, 0),
                (3000, 1000, 1, 0),
                (3000, 1000, 2, 10_000),
            ] {
                let qp = pair(total, window, cadence, timeout);
                let image = lower(&format!("{LINE}{qp}")).unwrap();
                let result = run_scalar(&image, None).unwrap();
                let sender = &result.host_states[0].generators[0];
                assert_eq!(sender.next_emission.status, GeneratorStatus::Finished);
                assert_eq!(sender.bytes_emitted, total);
                assert_eq!(result.summary.dropped_packets, 0);
                assert!(result.pending_events.is_empty());
                if timeout == 0 {
                    assert_eq!(
                        sender.feedback.arrivals,
                        total.div_ceil(1000).div_ceil(cadence)
                    );
                }
            }
        }

        #[test]
        fn direct_and_cached_admission_agree_at_the_window_boundary() {
            let qp = pair(3000, 1001, 2, 0);
            let image = lower(&format!("{LINE}{qp}")).unwrap();
            let mut invalid = image.clone();
            let FlowGeneratorKind::Roce(ref mut sender) = invalid.host_states[0].generators[0].kind
            else {
                unreachable!()
            };
            sender.window_bytes = 1000;
            admits(&image);
            for backend in BACKENDS {
                let error = validate(&invalid, backend).unwrap_err();
                assert!(error.to_string().contains("ack_every_packets"), "{error}");
                assert_eq!(
                    ValidatedImage::new(invalid.clone(), backend).unwrap_err(),
                    error
                );
            }
        }

        fn variable(total: u64, window: u64, timeout: u64, controller: &str) -> String {
            let qp = pair(total, window, 2, timeout).replace(
                "max_rate_gbps = 8",
                &format!("{controller}\nrate_decrease_interval_ns = 900\ng = 0"),
            );
            format!("{LINE}{MARK}{qp}variable_window = true\nack_size_bytes = 40")
        }

        #[test]
        fn review_variable_progress() {
            let config = variable(12000, 2000, 0, "max_rate_gbps = 8");
            for text in [config.clone(), config.replace(MARK, "")] {
                let err = lower(&text).unwrap_err();
                assert!(err.to_string().contains("ack_every_packets"), "{err}");
            }
        }

        #[test]
        fn review_variable_floor() {
            // Averaging the two integer halves can drop below the configured minimum,
            // shrinking the 1,001-byte window to exactly one MTU.
            let rates =
                "min_rate_gbps = 7.999999999\nmax_rate_gbps = 7.999999999\nrp_timer_ns = 50";
            let err = lower(&variable(12000, 1001, 0, rates)).unwrap_err();
            assert!(err.to_string().contains("ack_every_packets"), "{err}");
            let image = lower(&variable(12000, 1002, 0, rates)).unwrap();
            admits(&image);
            assert_eq!(
                run_scalar(&image, None).unwrap().host_states[0].generators[0]
                    .next_emission
                    .status,
                GeneratorStatus::Finished
            );
        }

        #[test]
        fn a_shorter_final_group_does_not_have_to_fit_the_initial_cadence() {
            let config = variable(5000, 3000, 0, "max_rate_gbps = 8\nmin_rate_gbps = 4.1")
                .replace("ack_every_packets = 2", "ack_every_packets = 3");
            let image = lower(&config).unwrap();
            let saved = checkpoint(image, 6121);
            let sender = &saved.host_states[0].generators[0];
            let FlowGeneratorKind::Roce(roce) = sender.kind else {
                unreachable!()
            };
            assert_eq!(sender.feedback.arrivals, 1);
            assert_eq!(roce.controller.current_rate_bps, 4_100_000_000);
            admits(&saved);
            let result = run_scalar(&saved, None).unwrap();
            assert_eq!(
                result.host_states[0].generators[0].next_emission.status,
                GeneratorStatus::Finished
            );
        }

        #[test]
        fn a_rate_cut_after_the_first_ack_keeps_the_checkpoint_valid() {
            // With a timeout the sender can still park and recover after a rate cut.
            let config = variable(12000, 2000, 10000, "max_rate_gbps = 8");
            let image = lower(&config).unwrap();
            let saved = checkpoint(image, 5121);
            let sender = &saved.host_states[0].generators[0];
            let FlowGeneratorKind::Roce(roce) = sender.kind else {
                unreachable!()
            };
            assert_eq!(sender.feedback.arrivals, 1);
            assert_eq!(roce.controller.current_rate_bps, 4_000_000_000);
            for image in [
                saved,
                // A single final packet can trigger the last ACK even at the floor.
                lower(&variable(3000, 2000, 0, "max_rate_gbps = 8")).unwrap(),
                lower(&variable(
                    12000,
                    2000,
                    0,
                    "max_rate_gbps = 8\nmin_rate_gbps = 4.1",
                ))
                .unwrap(),
            ] {
                admits(&image);
                let result = run_scalar(&image, None).unwrap();
                assert_eq!(
                    result.host_states[0].generators[0].next_emission.status,
                    GeneratorStatus::Finished
                );
                assert!(result.pending_events.is_empty());
                assert_eq!(result.summary.dropped_packets, 0);
            }
        }

        const PFC: &str = r#"
[link]
mode = "Pfc"
[link.pfc]
host_links = true
xoff = [3000, 100, 100, 0, 0, 0, 0, 0]
xon = [0, 0, 0, 0, 0, 0, 0, 0]
buffer_capacity = [6000, 500, 500, 0, 0, 0, 0, 0]
"#;

        fn host_pfc_pairs(stop: &str, delay_ns: u64) -> SimulationImage {
            let line = fast_line(stop);
            let mut qp = pair(1000, 0, 1, 1) + "ack_size_bytes = 64\n";
            if delay_ns != 0 {
                qp = qp.replace(
                    "[flow.traffic]",
                    &format!("[flow.traffic]\ninitial_delay = 0.{delay_ns:09}"),
                );
            }
            lower(&format!("{line}{PFC}{qp}{qp}")).unwrap()
        }

        fn check_host_pfc_restart(stop: &str, delay_ns: u64) {
            let image = host_pfc_pairs(stop, delay_ns);
            admits(&image);
            let whole = run_scalar(&image, None).unwrap();
            assert!(whole.pending_events.is_empty());
            let saved = checkpoint(image, 21 + delay_ns);
            assert_eq!(saved.host_states[0].next_origin_seq, 31);
            assert!(saved.host_states[0].pfc.is_some());
            admits(&saved);
            let resumed = run_scalar(&saved, None).unwrap();
            assert_eq!(resumed.host_states, whole.host_states);
            assert_eq!(resumed.switch_states, whole.switch_states);
            assert_eq!(resumed.resident_packets, whole.resident_packets);
            assert_eq!(resumed.pending_events, whole.pending_events);
        }

        #[test]
        fn host_pfc_restart_near_the_origin_limit() {
            check_host_pfc_restart("2293515364.131487201", 0);
            check_host_pfc_restart("2293515364.131487202", 0);
        }

        #[test]
        fn delayed_host_pfc_restart_near_the_origin_limit() {
            check_host_pfc_restart("2293515364.131487203", 1);
        }

        #[test]
        fn host_pfc_every_cut_near_the_last_admitted_stop() {
            for (stop, delay) in [("2293515364.131487102", 0), ("2293515364.131487103", 1)] {
                let mut image = host_pfc_pairs(stop, delay);
                let whole = run_scalar(&image, None).unwrap();
                for cut in (0..=90).chain([999, 1000, 1001]) {
                    let saved = checkpoint(image.clone(), cut + delay);
                    admits(&saved);
                    let resumed = run_scalar(&saved, None).unwrap();
                    assert_eq!(resumed.host_states, whole.host_states);
                    assert_eq!(resumed.switch_states, whole.switch_states);
                    assert_eq!(resumed.resident_packets, whole.resident_packets);
                    assert_eq!(resumed.pending_events, whole.pending_events);
                }
                image.stop_time_ns += 101;
                for backend in BACKENDS {
                    let error = validate(&image, backend).unwrap_err();
                    assert!(
                        error.to_string().contains("generated-event count"),
                        "{error}"
                    );
                    assert_eq!(
                        ValidatedImage::new(image.clone(), backend).unwrap_err(),
                        error
                    );
                }
            }
        }

        #[test]
        fn three_queue_pairs_resume_near_the_origin_sequence_limit() {
            for (stop, rto_ns, cursor) in [
                ("2268005444.248335401", 58, 78),
                ("2270837054.183577255", 68, 78),
                ("2271532077.074155710", 71, 78),
                ("2289672199.306094654", 0, 37),
            ] {
                let line = fast_line(stop);
                let qp = pair(2000, 0, 1, 1) + "ack_size_bytes = 64\n";
                let third = pair(2000, 0, 1, rto_ns) + "ack_size_bytes = 64\n";
                let image = lower(&format!("{line}{PFC}{qp}{qp}{third}")).unwrap();
                admits(&image);
                let whole = run_scalar(&image, None).unwrap();
                assert!(whole.pending_events.is_empty());
                for cut in [40, 41, 42, 59, 61, rto_ns, rto_ns + 1, 1000, 1001] {
                    let saved = checkpoint(image.clone(), cut);
                    if cut == 41 {
                        assert_eq!(saved.host_states[0].next_origin_seq, cursor);
                    }
                    admits(&saved);
                    let resumed = run_scalar(&saved, None).unwrap();
                    assert_eq!(resumed.host_states, whole.host_states);
                    assert_eq!(resumed.switch_states, whole.switch_states);
                    assert_eq!(resumed.resident_packets, whole.resident_packets);
                    assert_eq!(resumed.pending_events, whole.pending_events);
                }
            }
        }

        fn mixed_pfc_timers(stop: &str, extra_route: Option<&str>) -> SimulationImage {
            let line = fast_line(stop);
            let pfc = PFC
                .replace("[link]", "[link]\npropagation_ns = 50")
                .replace("6000, 500, 500", "30000, 30000, 30000");
            let timed = pair(2000, 0, 1, 1) + "ack_size_bytes = 64\n";
            let untimed = pair(2000, 0, 1, 0) + "ack_size_bytes = 64\n";
            let mut text = format!("{line}{pfc}{timed}{timed}{untimed}{untimed}{untimed}");
            if let Some(route) = extra_route {
                text.push_str(&untimed.replace("[[0, 1]]", route));
                if route == "[[0, 2]]" {
                    text = text
                        .replace("edges = [[0, 1]]", "edges = [[0, 1],[0, 2]]")
                        .replace("hosts = [0, 1]", "hosts = [0, 1, 2]")
                        .replace("30000, 30000, 30000", "100000, 100000, 100000");
                }
            }
            lower(&text).unwrap()
        }

        #[test]
        fn mixed_pfc_timers_resume_with_packets_in_flight() {
            let image = mixed_pfc_timers("2282024379.750052771", None);
            admits(&image);
            let whole = run_scalar(&image, None).unwrap();
            assert!(whole.pending_events.is_empty());
            for cut in [41, 61, 81, 101, 121] {
                let saved = checkpoint(image.clone(), cut);
                if cut == 81 {
                    assert_eq!(saved.host_states[0].next_origin_seq, 47);
                }
                admits(&saved);
                let resumed = run_scalar(&saved, None).unwrap();
                assert_eq!(resumed.host_states, whole.host_states);
                assert_eq!(resumed.switch_states, whole.switch_states);
                assert_eq!(resumed.resident_packets, whole.resident_packets);
                assert_eq!(resumed.pending_events, whole.pending_events);
            }
        }

        #[test]
        fn bidirectional_host_pfc_preserves_state_across_reload() {
            check_mixed_pfc_reload("2280331797.232159160", "[[1, 0]]", 17);
        }

        #[test]
        fn two_host_pfc_controllers_preserve_state_across_reload() {
            check_mixed_pfc_reload("2278219596.604860009", "[[0, 2]]", 18);
        }

        fn check_mixed_pfc_reload(stop: &str, route: &str, cursor: u64) {
            let image = mixed_pfc_timers(stop, Some(route));
            admits(&image);
            let whole = run_scalar(&image, None).unwrap();
            assert!(whole.pending_events.is_empty());
            for cut in [40, 41, 61, 81, 101, 120, 150, 211, 231, 283, 400, 10_001] {
                let saved = checkpoint(image.clone(), cut);
                if cut == 41 {
                    assert_eq!(saved.host_states[0].next_origin_seq, cursor);
                }
                admits(&saved);
                let resumed = run_scalar(&saved, None).unwrap();
                assert_eq!(resumed.host_states, whole.host_states);
                assert_eq!(resumed.switch_states, whole.switch_states);
                assert_eq!(resumed.resident_packets, whole.resident_packets);
                assert_eq!(resumed.pending_events, whole.pending_events);
            }
        }

        #[test]
        fn host_pfc_reserves_invalidated_resume_wakeups() {
            use days_executor::{
                Event, EventKey, EventKind, PacketDescriptor, PacketKind, PayloadId, PfcHeader,
                event_phase,
            };

            let line = fast_line("0.000000999");
            let qp = pair(1000, 0, 1, 0) + "ack_size_bytes = 64\n";
            let image = lower(&format!("{line}{PFC}{qp}{qp}")).unwrap();
            let mut saved = checkpoint(image, 1);
            // The first pair's frame is on the wire, and the second pair waits for the card.
            let waiting = &saved.host_states[0].pfc.as_deref().unwrap().waiting;
            assert_eq!(
                waiting
                    .iter()
                    .map(std::collections::BTreeSet::len)
                    .sum::<usize>(),
                1
            );
            assert!(saved.host_states[0].in_service.is_some());
            let flow = &saved.flows[0];
            let controller = saved.links[flow.route[1].0 as usize].source;
            let slot = saved.nodes[controller.0 as usize].state_slot;
            let next = &mut saved.switch_states[slot as usize].next_origin_seq;
            // Pause the class before completion. Twice, a RESUME issues
            // TxReady and a same-instant PAUSE prevents it starting service.
            for (time_ns, pause) in [
                (2, true),
                (22, false),
                (22, true),
                (23, false),
                (23, true),
                (24, false),
            ] {
                let payload =
                    PayloadId::from_node_sequence(controller, saved.nodes.len() as u64, *next)
                        .unwrap();
                saved.initial_packets.push(PacketDescriptor {
                    id: payload,
                    flow: flow.id,
                    size_bytes: 64,
                    ecn_marked: false,
                    kind: PacketKind::Pfc(PfcHeader {
                        controlled_link: flow.route[0],
                        priority: flow.priority,
                        pause,
                    }),
                });
                saved.initial_events.push(Event {
                    key: EventKey {
                        time_ns,
                        phase: event_phase(EventKind::RemoteArrival),
                        origin_node: controller,
                        origin_seq: *next,
                    },
                    target: flow.source,
                    kind: EventKind::RemoteArrival,
                    payload,
                });
                *next += 1;
            }
            saved.initial_events.sort_unstable_by_key(|event| event.key);
            saved
                .initial_packets
                .sort_unstable_by_key(|packet| packet.id);
            admits(&saved);
            let result = run_scalar(&saved, None).unwrap();
            assert_eq!(
                result.host_states[0].next_origin_seq - saved.host_states[0].next_origin_seq,
                5
            );
            saved.host_states[0].next_origin_seq = u64::MAX - 4;
            for backend in BACKENDS {
                let error = validate(&saved, backend).unwrap_err();
                assert!(
                    error.to_string().contains("origin sequence space"),
                    "{error}"
                );
                assert_eq!(
                    ValidatedImage::new(saved.clone(), backend).unwrap_err(),
                    error
                );
            }
        }

        fn reject_fabricated_reply(image: &SimulationImage) {
            for backend in BACKENDS {
                let error = validate(image, backend).unwrap_err();
                assert!(error.to_string().contains("ack_size_bytes"), "{error}");
                assert_eq!(
                    ValidatedImage::new(image.clone(), backend).unwrap_err(),
                    error
                );
            }
        }

        #[test]
        fn reject_fabricated_ack_width() {
            let qp = pair(2000, 0, 2, 0);
            let image = lower(&format!("{LINE}{qp}ack_size_bytes = 40")).unwrap();
            let mut saved = checkpoint(image, 4001);
            admits(&saved);
            let ack = saved
                .initial_packets
                .iter_mut()
                .find(|p| matches!(p.kind, days_executor::PacketKind::RoceAck(_)))
                .unwrap();
            assert_eq!(ack.size_bytes, 40);
            ack.size_bytes = 64;
            reject_fabricated_reply(&saved);
        }

        #[test]
        fn reject_fabricated_nack_width() {
            let lossy = include_str!("../../configs/roce/roce_gbn_lossy.toml");
            for width in [40, 64, 80] {
                let text = lossy.replace(
                    "[flow.traffic.roce]",
                    &format!("[flow.traffic.roce]\nack_size_bytes = {width}"),
                );
                let mut saved = checkpoint(lower(&text).unwrap(), 256_100);
                admits(&saved);
                let nack = saved
                    .initial_packets
                    .iter_mut()
                    .find(|p| matches!(p.kind, days_executor::PacketKind::RoceNack(_)))
                    .unwrap();
                assert_eq!(nack.size_bytes, width);
                nack.size_bytes += 24;
                reject_fabricated_reply(&saved);
            }
        }

        #[test]
        fn reply_size_controls_both_lookahead_and_headroom() {
            let qp = pair(1001, 0, 1, 0);
            for size in [40, 64, 80] {
                let text = format!("{LINE}{qp}feedback_priority = 1\nack_size_bytes = {size}");
                let image = lower(&text).unwrap();
                for channel in &image.channels {
                    let reverse = image.flows[0].reverse_route.contains(&channel.link);
                    // At one byte/ns the minimum data delay is the one-byte tail.
                    assert_eq!(channel.min_delay_ns, if reverse { size } else { 1 });
                }

                // XOFF + two frames minus one byte + the 64-byte reverse control.
                let capacity = 100 + 2 * size - 1 + 64;
                let with_capacity = |bytes: u64| {
                    lower(&format!(
                        "{text}{}",
                        PFC.replacen("500,", &format!("{bytes},"), 1)
                    ))
                };
                let exact = with_capacity(capacity).unwrap();
                let mut replies = 0;
                for ingress in exact
                    .switch_states
                    .iter()
                    .flat_map(|s| &s.queues)
                    .flat_map(|q| q.pfc_state())
                    .flat_map(|p| &p.ingresses)
                {
                    let control = &exact.channels[ingress.control_channel_index as usize];
                    assert_eq!(control.min_delay_ns, 64);
                    if exact.flows[0]
                        .reverse_route
                        .contains(&ingress.controlled_link)
                    {
                        assert_eq!(ingress.max_frame_bytes, [0, size, 0, 0, 0, 0, 0, 0]);
                        replies += 1;
                    } else {
                        assert_eq!(ingress.max_frame_bytes, [1000, 0, 0, 0, 0, 0, 0, 0]);
                    }
                }
                assert_eq!(replies, 2);
                let err = with_capacity(capacity - 1).unwrap_err();
                assert!(err.to_string().contains("headroom"), "{err}");
            }
        }

        #[test]
        fn one_reply_per_data_arrival_fits_the_feedback_counter() {
            let qp = pair(1000, 0, 1, 0);
            let mut image = lower(&format!("{LINE}{qp}")).unwrap();
            image.stop_time_ns = 999; // Exactly one pacing tick.
            image.host_states[0].generators[0].feedback.arrivals = u64::MAX - 1;
            admits(&image);
            // At the cut the only tick has fired. The resident data is counted once.
            let saved = checkpoint(image.clone(), 1);
            assert_eq!(saved.initial_events[0].key.time_ns, 1000);
            admits(&saved);
            image.host_states[0].generators[0].feedback.arrivals = u64::MAX;
            let err = validate(&image, Backend::Scalar).unwrap_err();
            assert!(err.to_string().contains("feedback arrivals"), "{err}");
        }

        #[test]
        fn an_ack_can_restart_a_parked_window_off_grid_at_the_stop() {
            let qp = pair(2000, 1000, 1, 0);
            let image = lower(&format!("{LINE}{qp}ack_size_bytes = 40")).unwrap();
            let mut saved = checkpoint(image, 3120);
            assert_eq!(saved.initial_events[0].key.time_ns, 3120);
            // The ACK is resident either way. Only the later stop permits its
            // same-instant restart and a second data packet with its own reply.
            saved.host_states[0].generators[0].feedback.arrivals = u64::MAX - 1;
            saved.stop_time_ns = 3119;
            admits(&saved);
            saved.stop_time_ns = 3120;
            let error = validate(&saved, Backend::Scalar).unwrap_err();
            assert!(
                error.to_string().contains("2 pending feedback arrivals"),
                "{error}"
            );
            saved.host_states[0].generators[0].feedback.arrivals = u64::MAX - 2;
            admits(&saved);
            let result = run_scalar(&saved, None).unwrap();
            assert_eq!(result.host_states[0].generators[0].bytes_emitted, 2000);
        }

        #[test]
        fn in_flight_ack_service_is_reserved_once() {
            let qp = pair(8000, 0, 1, 0);
            let image = lower(&format!("{LINE}{qp}ack_size_bytes = 40")).unwrap();
            let mut image = checkpoint(image, 3001);
            image.stop_time_ns = 7000;
            let ack = image
                .initial_packets
                .iter()
                .find(|p| matches!(p.kind, days_executor::PacketKind::RoceAck(_)))
                .unwrap();
            assert_eq!(ack.size_bytes, 40);

            // Four future ticks (4000 through 7000), three resident data packets
            // and one resident ACK can contribute eight reverse traversals.
            let link = image.flows[0].reverse_route[1];
            image.links[link.0 as usize].propagation_ns = u64::MAX / 8 - 100_000;
            validate(&image, Backend::Scalar).unwrap();
            image.links[link.0 as usize].propagation_ns = u64::MAX / 8;
            let err = validate(&image, Backend::Scalar).unwrap_err();
            assert!(err.to_string().contains("overflows"), "{err}");
        }
    }

    #[test]
    fn implicit_ring_set_matches_explicit_members_on_and_across_servers() {
        let (fabric, ring) = RAIL.split_once("[[collective]]").unwrap();
        let set = ring
            .replace(ENDPOINTS, "")
            .replace("[collective.", "[collective_set.");
        for per_server in [2, 8] {
            let fabric = fabric.replace(
                "gpus_per_server = 2",
                &format!("gpus_per_server = {per_server}"),
            );
            let implicit = lower(&format!(
                "{fabric}[[collective_set]]\ncollective_count = 2{set}"
            ))
            .unwrap();
            let explicit =
                lower(&format!("{fabric}[[collective]]{ring}[[collective]]{ring}")).unwrap();
            assert_eq!(implicit.initial_events.len(), 16);
            assert_eq!(implicit, explicit);
        }
    }

    #[test]
    fn only_omitted_ring_endpoints_default_to_all_hosts() {
        for ranks in ["sources = []", "sinks = []", "sources = []\nsinks = []"] {
            assert!(lower(&RAIL.replace(ENDPOINTS, ranks)).is_err());
        }
        let set = RAIL
            .replace("[[collective]]", "[[collective_set]]\ncollective_count = 1")
            .replace("[collective.", "[collective_set.")
            .replace(ENDPOINTS, "sources = [[]]\nsinks = [[]]");
        assert!(lower(&set).is_err());
    }

    #[test]
    fn empty_sets_still_validate_traffic_bounds() {
        let set = RAIL
            .replace("[[collective]]", "[[collective_set]]\ncollective_count = 0")
            .replace("[collective.", "[collective_set.")
            .replace(ENDPOINTS, "");
        assert!(lower(&set).unwrap().flows.is_empty());
        assert!(lower(&set.replace("size = 4008003", "size = 100\nduration = 1")).is_err());
    }

    #[test]
    fn local_ring_preserves_compute_gates_and_rejects_collective_only_edges() {
        let ring = RAIL
            .replace("flow_count = 8", "flow_count = 2")
            .replace(ENDPOINTS, "sources = [0, 1]\nsinks = [1, 0]");
        let (fabric, body) = ring.split_once("[[collective]]").unwrap();
        let gate = "[[compute]]\nname = 'gate'\nhosts = [1, 0]\nduration_ns = 10\n";
        let head = format!("{fabric}{gate}[[collective]]\nname = 'first'\nafter = 'gate'{body}");
        let delayed = format!("{head}[[collective]]\nafter = ['gate', 'first']{body}");
        let refusal = lower(&delayed).unwrap_err().to_string();
        assert!(
            refusal.contains("a collective with `after` cannot have a positive `initial_delay`"),
            "{refusal}"
        );
        // The refusals below need a text without the delay.
        let join = delayed.replace("0.000005", "0.0");
        let image = lower(&join).unwrap();
        assert_eq!(image.initial_events.len(), 2);
        assert!(
            image
                .initial_events
                .iter()
                .all(|event| event.key.time_ns == 10)
        );
        assert!(lower(&join.replace("['gate', 'first']", "'first'")).is_err());
        assert!(
            lower(&join.replace("duration_ns = 10", "duration_ns = 10\nafter = 'first'")).is_err()
        );
    }

    #[test]
    fn local_root_offset_is_checked_before_scheduling() {
        let local = RAIL.replace("gpus_per_server = 2", "gpus_per_server = 8");
        let late = lower(&local.replace("duration = 0.01", "duration = 0.000004")).unwrap();
        assert!(late.initial_events.is_empty());
        assert!(lower(&local.replace("0.000005", "18446744073.709551615")).is_err());
    }

    #[test]
    fn quoted_distribution_fields_preserve_exact_source_numbers() {
        let quoted = SMOKE
            .replace("type = \"Uniform\"", r#"'type' = "Uni\u0066orm""#)
            .replace("low =", r#""l\u006fw" ="#)
            .replace("high =", "'high' =");
        assert_eq!(lower(&quoted).unwrap(), lower(SMOKE).unwrap());
        // Both would round to 100,000 ns if converted through binary64.
        assert!(lower(&quoted.replace("0.0001", "0.0001000000000000000001")).is_err());
        assert!(lower(&quoted.replace("'high'", "'hgih'")).is_err());
    }

    #[test]
    fn duration_is_an_alternative_to_bytes_including_template_bytes() {
        assert!(lower(&SMOKE.replace("size = 4096", "duration = 0.00001")).is_ok());
        assert!(lower(&SMOKE.replace("size = 4096", "")).is_err());
        let template = include_str!("../../configs/workloads/inkling-mini.toml");
        assert!(lower(template).is_ok());
        let both = template.replace("initial_delay = 0.0", "initial_delay = 0.0\nduration = 0.1");
        assert!(lower(&both).is_err());
    }

    #[test]
    fn short_torus_axes_keep_both_ports_and_pair_each_reverse_link() {
        let custom = "edges = [[0, 1], [0, 2]]\nhosts = [0, 1, 2]";
        let torus = "[topology]\ncategory = 'Torus'\n[topology.torus]\ndim = 2\nn = 2";
        let text = SMOKE
            .replace(custom, "")
            .replace("[switch]", &format!("{torus}\n[switch]"));
        let image = lower(&text).unwrap();
        assert_eq!(image.links.len(), 24);
        assert_eq!(image.switch_states.len(), 20);
        for switch in 0..4 {
            assert_eq!(
                image
                    .switch_states
                    .iter()
                    .filter(|s| s.physical_switch == switch)
                    .count(),
                5
            );
        }
        for link in &image.links {
            let reverse = image
                .links
                .iter()
                .filter(|r| r.source == link.target && r.target == link.source);
            assert_eq!(reverse.count(), 1);
        }
        assert_eq!(image.flows[0].route, image.flows[1].reverse_route);
        assert_eq!(image.flows[1].route, image.flows[0].reverse_route);
        let pfc = r#"
[link]
mode = "Pfc"
[link.pfc]
xoff = [3000,0,0,0,0,0,0,0]
xon = [1000,0,0,0,0,0,0,0]
buffer_capacity = [100000,0,0,0,0,0,0,0]
"#;
        let image = lower(&format!("{text}{pfc}")).unwrap();
        let mut monitors = 0;
        for port in &image.switch_states {
            if let Some(pfc) = port.queues[0].pfc_state() {
                for ingress in &pfc.ingresses {
                    let link = image.links[ingress.controlled_link.0 as usize];
                    let control = image.channels[ingress.control_channel_index as usize];
                    let reverse = image.links[control.link.0 as usize];
                    assert_eq!((reverse.source, reverse.target), (link.target, link.source));
                    monitors += 1;
                }
            }
        }
        assert_eq!(monitors, 2);
        // Parallel edges are generated by the torus only.
        assert!(lower(&SMOKE.replace("[0, 2]", "[1, 0], [0, 2]")).is_err());
    }

    #[test]
    fn singleton_torus_has_two_distinct_ports_per_axis() {
        let text = r#"
seed = 7
duration = 0.001
[topology]
category = "Torus"
[topology.torus]
dim = 3
n = 1
[switch]
port_rate = 8000000
capacity = 100
discipline = "FIFO"
drop = "TailDrop"
[[compute]]
name = "local"
duration_ns = 10
hosts = [0]
"#;
        let image = lower(text).unwrap();
        assert_eq!(image.host_states.len(), 1);
        assert_eq!(image.switch_states.len(), 7);
        assert_eq!(image.links.len(), 8);
        assert!(image.links.iter().all(|link| link.source != link.target));
    }

    /// The one-byte congestion control enum must fit in `SourceRoce`'s padding. Growing this table
    /// would increase the cost of every source flow, including flows without RoCE.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn the_congestion_control_key_costs_the_source_tables_nothing() {
        assert!(std::mem::size_of::<SourceRoce>() <= 128);
        assert!(std::mem::size_of::<SourceTraffic>() <= 544);
        assert!(std::mem::size_of::<SourceFlow>() <= 720);
        assert_eq!(std::mem::size_of::<RoceTrafficKey>(), 160);
    }

    /// Lowering copies a key per group. Keep optional channel rings and seeded sizes behind a
    /// single pointer, and keep one or several `after` names within the space of a single name.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn stage_group_keys_keep_their_size() {
        for (name, size, bound) in [
            ("CollectiveKey", std::mem::size_of::<CollectiveKey>(), 256),
            ("ComputeKey", std::mem::size_of::<ComputeKey>(), 80),
            (
                "Option<AfterGroups>",
                std::mem::size_of::<Option<AfterGroups>>(),
                24,
            ),
        ] {
            assert!(size <= bound, "{name} grew to {size} B, above {bound} B");
        }
    }

    /// Both stage records store predecessor keys. Bound their sizes on 64-bit targets so the cost
    /// per stage stays small even when nearly every flow is a stage. A full `FlowKey` would also
    /// carry data that only explicit flows and flow sets need.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn stage_sidecars_hold_compact_predecessor_keys() {
        use super::{CollectiveStageInput, ComputeStageInput, PredecessorKeys, StageKey};
        assert!(std::mem::size_of::<StageKey>() <= 32);
        assert!(std::mem::size_of::<PredecessorKeys>() <= 32);
        let (collective, compute) = (
            std::mem::size_of::<CollectiveStageInput>(),
            std::mem::size_of::<ComputeStageInput>(),
        );
        assert!(
            collective <= 144 && compute <= 96,
            "stage sidecars grew to {collective} B and {compute} B: keep predecessors as stage keys"
        );
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn collective_declaration_budget() {
        let bytes = std::mem::size_of::<super::SourceCollective>();
        let set = std::mem::size_of::<super::SourceCollectiveSet>();
        eprintln!("collective declaration {bytes} B, collective set {set} B");
        assert!(bytes <= 864, "collective declaration widened to {bytes} B");
        assert!(set <= 688, "collective set widened to {set} B");
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn flow_input_carries_its_stage_sidecars_out_of_line() {
        const FLOW_INPUT_MAX_BYTES: usize = 200;
        let size = std::mem::size_of::<FlowInput>();
        assert!(
            size <= FLOW_INPUT_MAX_BYTES,
            "FlowInput grew to {size} B, above {FLOW_INPUT_MAX_BYTES} B: keep per-flow sidecars \
             boxed so flows without stages do not pay for them"
        );
    }

    #[test]
    fn nonzero_decimal_exponents_outside_i64_keep_directional_errors() {
        let positive = parsed_decimal("1e9223372036854775808", "probe")
            .expect_err("positive exponent outside i64 must reject")
            .to_string();
        assert_eq!(
            positive,
            "invalid scenario: probe `1e9223372036854775808` exceeds the u64 representation"
        );

        let negative = parsed_decimal("1e-9223372036854775809", "probe")
            .expect_err("negative exponent outside i64 must reject")
            .to_string();
        assert_eq!(
            negative,
            "unsupported probe `1e-9223372036854775809`; exact representation requires an integer scaled value"
        );
    }

    /// `DISTRIBUTION_FIELDS` (the allocation-free fast path's table) equals the shared strict
    /// schema `DistributionInfo`: each type takes exactly its listed fields, refuses every other
    /// type's, and the schema has no type the table lacks.
    #[test]
    fn distribution_fields_match_the_shared_schema() {
        // The fast path reads the text between an inline table's braces.
        let exact = |table: &str| {
            super::distribution_keys_are_exact(
                table
                    .strip_prefix('{')
                    .and_then(|t| t.strip_suffix('}'))
                    .expect("braces"),
            )
        };
        let parse = |table: &str| {
            #[derive(serde::Deserialize)]
            struct Probe {
                #[allow(dead_code)]
                distribution: crate::scenario::DistributionInfo,
            }
            toml::from_str::<Probe>(&format!("distribution = {table}"))
                .map(|_| ())
                .map_err(|e| e.to_string())
        };
        let every_field = super::DISTRIBUTION_FIELDS
            .iter()
            .flat_map(|(_, fields, _)| fields.iter().copied())
            .collect::<std::collections::BTreeSet<_>>();
        for (kind, fields, integer) in super::DISTRIBUTION_FIELDS {
            // Values: the fast path says yes only where the schema does.
            for value in [
                "1",
                "-2",
                "+3",
                "1_000",
                "1.5",
                "-0.25",
                "1e3",
                "2.5E-3",
                "inf",
                "-nan",
                "0x10",
                "0o7",
                "true",
                "\"1\"",
                "[1]",
                "{ a = 1 }",
                "1979-05-27",
                "07:32:00",
            ] {
                let table = fields
                    .iter()
                    .map(|field| format!(", {field} = {value}"))
                    .collect::<String>();
                let table = format!("{{ type = \"{kind}\"{table} }}");
                if exact(&table) {
                    parse(&table).unwrap_or_else(|error| panic!("{table}: {error}"));
                }
                assert_eq!(
                    super::plain_number(value, integer),
                    exact(&table),
                    "{table}"
                );
            }
            let own = fields
                .iter()
                .map(|field| format!(", {field} = 1"))
                .collect::<String>();
            parse(&format!("{{ type = \"{kind}\"{own} }}"))
                .unwrap_or_else(|error| panic!("{kind} takes {fields:?}: {error}"));
            assert!(exact(&format!("{{ type = \"{kind}\"{own} }}")));
            for other in every_field.iter().filter(|field| !fields.contains(field)) {
                let table = format!("{{ type = \"{kind}\"{own}, {other} = 1 }}");
                assert!(parse(&table).is_err(), "{kind} refuses {other}");
                assert!(!exact(&table));
            }
        }
        let unknown = parse("{ type = \"Unknown\" }").expect_err("an unknown type");
        for (kind, ..) in super::DISTRIBUTION_FIELDS {
            assert!(unknown.contains(&format!("`{kind}`")), "{unknown}");
        }
        assert_eq!(
            unknown.matches('`').count(),
            2 * (super::DISTRIBUTION_FIELDS.len() + 1)
        );
    }
}
