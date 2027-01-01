//! Immutable, backend-neutral simulation image records.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use crate::{
    CreditIntQueueState, DcqcnController, DropMarkPolicy, Event, EventKind, FlowId, HostHpccState,
    HpccDataHeader, HpccGenerator, LinkId, NodeId, NodeKind, PayloadId, PfcIntQueueState,
    SchedulerKind, SwitchIntState, TcpCongestionControl, TimeError, link_arrival_time_ns,
};

/// The plan's default constant propagation delay for a directed link.
pub const fn default_propagation_ns() -> u64 {
    0
}

/// Semantic identity and role-specific state location of one logical process.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NodeDescriptor {
    pub id: NodeId,
    pub kind: NodeKind,
    /// Index into `SimulationImage::host_states` or `switch_states`, selected by `kind`.
    pub state_slot: u32,
}

/// The larger table uses the spare representation of a non-null slice. A host without
/// SACK still holds just a boxed slice, with the original allocation and Debug output.
#[derive(Clone, Eq, PartialEq)]
pub enum TcpReceivers {
    Plain(Box<[TcpReceiverState]>),
    WithSack(Box<SackHost>),
}

#[derive(Clone, Default, Eq, PartialEq)]
pub struct SackHost {
    pub rows: Box<[TcpReceiverState]>,
    pub senders: BTreeMap<FlowId, crate::sack::SackSender>,
    pub receivers: BTreeMap<FlowId, crate::sack::SackReceiver>,
    pub live: SackReplies,
    /// What the senders with BBR keep beside their row in `senders`, or `None` without one.
    pub bbr: Option<Box<BbrHost>>,
}

/// The senders of one host that use BBR.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BbrHost {
    pub senders: BTreeMap<FlowId, crate::sack::bbr::BbrSender>,
}

/// A host without BBR has the text that it had before BBR.
impl fmt::Debug for SackHost {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut text = formatter.debug_struct("SackHost");
        text.field("rows", &self.rows)
            .field("senders", &self.senders)
            .field("receivers", &self.receivers)
            .field("live", &self.live);
        if let Some(host) = &self.bbr {
            text.field("bbr", host);
        }
        text.finish()
    }
}

impl SackHost {
    #[allow(clippy::question_mark)]
    pub fn bbr_sender(&self, flow: FlowId) -> Option<&crate::sack::bbr::BbrSender> {
        match &self.bbr {
            Some(host) => host.senders.get(&flow),
            None => None,
        }
    }
}

/// The count travels in the packet header. The triggering length stays here at full width
/// because a stage can finish on either kind of ACK.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SackReply {
    pub acknowledged_bytes: u64,
    pub ranges: [crate::sack::Range; 4],
}

impl SackReply {
    /// The row beside an extended ACK of Falcon: the two words of its bitmap. A TCP ACK answers at
    /// least one byte, so zero bytes tell the two apart.
    pub fn of_bitmap(bitmap: [u64; 2]) -> Self {
        let none = crate::sack::Range { start: 0, end: 0 };
        let words = crate::sack::Range {
            start: bitmap[0],
            end: bitmap[1],
        };
        Self {
            acknowledged_bytes: 0,
            ranges: [words, none, none, none],
        }
    }

    pub fn is_bitmap(&self) -> bool {
        self.acknowledged_bytes == 0
    }

    pub fn bitmap(&self) -> [u64; 2] {
        [self.ranges[0].start, self.ranges[0].end]
    }
}

pub type SackReplies = BTreeMap<PayloadId, SackReply>;
/// Only reverse-path ports of a SACK or Falcon flow own a table of rows. Keep independent
/// queue mechanisms in the same box so the ordinary port keeps its size.
#[derive(Clone, Default, Debug, Eq, PartialEq)]
pub struct SackPort {
    pub live: SackReplies,
    pub pfc: Option<Box<PfcQueueState>>,
    pub int: Option<Box<SwitchIntState>>,
    pub trim: Option<Box<crate::trim::TrimQueueState>>,
}

impl Default for TcpReceivers {
    fn default() -> Self {
        Self::Plain(Box::default())
    }
}

impl TcpReceivers {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_vec(values: Vec<TcpReceiverState>) -> Self {
        Self::Plain(values.into_boxed_slice())
    }

    pub fn sack(&self) -> Option<&SackHost> {
        match self {
            Self::Plain(_) => None,
            Self::WithSack(host) => Some(host),
        }
    }

    pub fn sack_mut(&mut self) -> Option<&mut SackHost> {
        match self {
            Self::Plain(_) => None,
            Self::WithSack(host) => Some(host),
        }
    }

    fn enable_sack(&mut self) -> &mut SackHost {
        if let Self::Plain(rows) = self {
            *self = Self::WithSack(Box::new(SackHost {
                rows: std::mem::take(rows),
                ..Default::default()
            }));
        }
        self.sack_mut().expect("SACK table installed")
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    pub fn push(&mut self, value: TcpReceiverState) {
        let rows = match self {
            Self::Plain(rows) => rows,
            Self::WithSack(host) => &mut host.rows,
        };
        let mut values = std::mem::take(rows).into_vec();
        values.push(value);
        *rows = values.into_boxed_slice();
    }
}

impl std::ops::Deref for TcpReceivers {
    type Target = [TcpReceiverState];

    #[inline(always)]
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Plain(rows) => rows,
            Self::WithSack(host) => &host.rows,
        }
    }
}

impl std::ops::DerefMut for TcpReceivers {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut Self::Target {
        match self {
            Self::Plain(rows) => rows,
            Self::WithSack(host) => &mut host.rows,
        }
    }
}

impl From<Vec<TcpReceiverState>> for TcpReceivers {
    fn from(values: Vec<TcpReceiverState>) -> Self {
        Self::from_vec(values)
    }
}

impl<'a> IntoIterator for &'a TcpReceivers {
    type Item = &'a TcpReceiverState;
    type IntoIter = std::slice::Iter<'a, TcpReceiverState>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut TcpReceivers {
    type Item = &'a mut TcpReceiverState;
    type IntoIter = std::slice::IterMut<'a, TcpReceiverState>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<const N: usize> PartialEq<[TcpReceiverState; N]> for TcpReceivers {
    fn eq(&self, other: &[TcpReceiverState; N]) -> bool {
        &**self == other.as_slice()
    }
}

impl fmt::Debug for TcpReceivers {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Plain(rows) => rows.fmt(formatter),
            Self::WithSack(host) => host.fmt(formatter),
        }
    }
}

/// Target-owned Swift queue-pair receivers in canonical `FlowId` order, boxed behind a single
/// pointer so non-Swift hosts pay 8 bytes and zero allocations.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SwiftHostReceivers {
    pub receivers: Box<[SwiftReceiverState]>,
    /// The ends of Falcon flows on this host, or `None` on a host without one.
    pub falcon: Option<Box<FalconHost>>,
}

/// The ends of Falcon flows on one host. Each belongs to this host alone.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct FalconHost {
    pub senders: BTreeMap<FlowId, crate::falcon::FalconSender>,
    pub receivers: BTreeMap<FlowId, crate::falcon::FalconReceiver>,
    /// The bitmaps of the extended ACKs that this host holds.
    pub live: SackReplies,
}

/// Host-owned semantic state.
#[derive(Clone, Eq, PartialEq)]
pub struct HostState {
    pub egress_link: LinkId,
    pub queue: VecDeque<PayloadId>,
    pub in_service: Option<PayloadId>,
    pub tx_ready_pending: bool,
    /// Source-owned flow generators in canonical `FlowId` order.
    pub generators: Vec<FlowGeneratorState>,
    /// Collective or compute stage records of the generators, by generator position.
    ///
    /// A host without stage generators keeps this table empty. Otherwise it holds one entry
    /// per generator, `Some` for each stage and `None` for each plain flow. A plain flow on a
    /// stage host therefore costs one 136-byte `Option<CollectiveStage>` entry. Validation
    /// enforces these two shapes (`HostState::stages_are_canonical`) so the per-generator
    /// `Debug` output determines the table.
    pub stages: Vec<Option<CollectiveStage>>,
    /// Target-owned TCP cumulative-ACK state in canonical `FlowId` order.
    pub tcp_receivers: TcpReceivers,
    /// Target-owned RoCE queue-pair receivers in canonical `FlowId` order, or `None` on a host
    /// that receives no queue pair.
    ///
    /// Receivers are fixed at lowering, so a boxed slice holds them: a host without one pays the
    /// 16-B pointer and no allocation, and a host with any pays one allocation. `validate` refuses
    /// `Some` of an empty slice, so `None` is the only empty shape.
    pub roce_receivers: Option<Box<[RoceReceiverState]>>,
    /// Owner-local selective-recovery state (R25) for a host that owns at least one selective
    /// RoCE sender or receiver, or `None` otherwise (8 B, zero allocation when unused).
    pub roce_selective: Option<Box<crate::HostSelectiveRoceState>>,
    /// Target-owned Swift queue-pair receivers in canonical `FlowId` order, or `None` on a host
    /// that receives no Swift flow (8 B, zero allocation when unused). A host with Falcon flows
    /// has its ends here too. `validate` refuses `Some` of an empty slice without them.
    pub swift_receivers: Option<Box<SwiftHostReceivers>>,
    /// Host egress state for PFC (`[link.pfc] host_links`), hop-by-hop credits or the card that
    /// serves RoCE senders. A host with none of them pays for the 8-byte pointer only.
    pub pfc: Option<Box<HostPfcState>>,
    pub next_origin_seq: u64,
    /// Per-node packet identity cursor. Every generated packet consumes one sequence value.
    pub next_payload_seq: u64,
    pub sourced_packets: u64,
    pub departed_packets: u64,
    pub received_packets: u64,
}

impl HostState {
    /// The Falcon ends of this host.
    pub fn falcon(&self) -> Option<&FalconHost> {
        match &self.swift_receivers {
            Some(swift) => swift.falcon.as_deref(),
            None => None,
        }
    }

    pub fn falcon_mut(&mut self) -> Option<&mut FalconHost> {
        match &mut self.swift_receivers {
            Some(swift) => match &mut swift.falcon {
                Some(falcon) => Some(falcon),
                None => None,
            },
            None => None,
        }
    }

    /// The stage record of the generator at `position`, or `None` for an ungated generator.
    pub fn stage(&self, position: usize) -> Option<CollectiveStage> {
        self.stages.get(position).copied().flatten()
    }

    /// Dependency state of the stage at `position`, or `None` for an ungated generator.
    pub fn stage_dependencies(&self, position: usize) -> Option<StageDependencies> {
        self.stage(position).map(|stage| stage.dependencies)
    }

    /// Writes dependency state back into the stage record at `position`.
    ///
    /// # Panics
    ///
    /// Panics when the generator at `position` is not a stage; callers obtain `dependencies` from
    /// [`Self::stage_dependencies`].
    pub fn set_stage_dependencies(&mut self, position: usize, dependencies: StageDependencies) {
        self.stages
            .get_mut(position)
            .and_then(Option::as_mut)
            .expect("set_stage_dependencies requires a stage record")
            .dependencies = dependencies;
    }

    /// Each generator with its stage record, in table order.
    pub fn generators_with_stages(
        &self,
    ) -> impl Iterator<Item = (&FlowGeneratorState, Option<CollectiveStage>)> {
        self.generators
            .iter()
            .enumerate()
            .map(|(position, generator)| (generator, self.stage(position)))
    }

    /// Each generator with its stage record, both writable, in table order. On a host whose stage
    /// table is empty every generator pairs with `None`.
    pub fn generators_with_stages_mut(
        &mut self,
    ) -> impl Iterator<Item = (&mut FlowGeneratorState, Option<&mut CollectiveStage>)> {
        self.generators.iter_mut().zip(
            self.stages
                .iter_mut()
                .map(Option::as_mut)
                .chain(std::iter::repeat_with(|| None)),
        )
    }

    /// Whether the stage table has one of its two accepted shapes: empty, or one entry per
    /// generator with at least one stage.
    pub fn stages_are_canonical(&self) -> bool {
        canonical_stages(self.generators.len(), self.stages.len(), || {
            self.stages.iter().any(Option::is_some)
        })
    }

    /// Host-link PFC egress state, or `None` when the host has no PFC state or uses hop-by-hop
    /// credit flow control instead.
    #[inline(always)]
    pub fn pfc_state(&self) -> Option<&HostPfcState> {
        self.pfc.as_deref().filter(|pfc| pfc.is_pfc())
    }

    /// Mutable host-link PFC egress state, or `None` when absent or credit-controlled.
    #[inline(always)]
    pub fn pfc_state_mut(&mut self) -> Option<&mut HostPfcState> {
        self.pfc.as_deref_mut().filter(|pfc| pfc.is_pfc())
    }

    /// Host-link hop-by-hop credit egress state, or `None` when absent or PFC-controlled.
    #[inline(always)]
    pub fn credit_state(&self) -> Option<&CreditEgressState> {
        match self.pfc.as_deref() {
            Some(link) => link.credit_state(),
            None => None,
        }
    }

    /// Mutable host-link hop-by-hop credit egress state, or `None` when absent or PFC-controlled.
    #[inline(always)]
    pub fn credit_state_mut(&mut self) -> Option<&mut CreditEgressState> {
        match &mut self.pfc {
            Some(link) => link.credit_state_mut(),
            None => None,
        }
    }

    /// Host-owned HPCC sender history and live INT prefixes, or `None` on non-HPCC hosts.
    #[inline(always)]
    pub fn hpcc_state(&self) -> Option<&HostHpccState> {
        match self.pfc.as_deref() {
            Some(link) => link.hpcc_state(),
            None => None,
        }
    }

    /// Mutable host-owned HPCC sender history and live INT prefixes.
    #[inline(always)]
    pub fn hpcc_state_mut(&mut self) -> Option<&mut HostHpccState> {
        match &mut self.pfc {
            Some(link) => link.hpcc_state_mut(),
            None => None,
        }
    }

    /// Whether this host owns any selective-recovery RoCE sender or receiver.
    #[inline(always)]
    pub fn has_selective_roce(&self) -> bool {
        self.roce_selective.is_some()
    }

    pub fn nscc(&self) -> Option<&crate::roce_selective::NsccHost> {
        match &self.roce_selective {
            Some(rows) => rows.nscc(),
            None => None,
        }
    }

    /// Looks up a selective-recovery RoCE sender by `flow`.
    #[inline(always)]
    pub fn selective_sender(&self, flow: FlowId) -> Option<&crate::RoceSelectiveSenderState> {
        let senders = &self.roce_selective.as_deref()?.senders;
        let idx = senders.binary_search_by_key(&flow, |s| s.flow).ok()?;
        Some(&senders[idx])
    }

    /// Looks up a selective-recovery RoCE receiver by `flow`.
    #[inline(always)]
    pub fn selective_receiver(&self, flow: FlowId) -> Option<&crate::RoceSelectiveReceiverState> {
        let receivers = &self.roce_selective.as_deref()?.receivers;
        let idx = receivers.binary_search_by_key(&flow, |r| r.flow).ok()?;
        Some(&receivers[idx])
    }
}

/// A host's generator table as `Debug` renders it: each generator with its stage record inline.
///
/// The rendering is the one every image and result fingerprint used when the record was a
/// generator field, byte for byte; neither the stage table nor a position appears in it.
struct GeneratorsWithStages<'a>(&'a HostState);

impl fmt::Debug for GeneratorsWithStages<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let state = self.0;
        formatter
            .debug_list()
            .entries(
                state
                    .generators
                    .iter()
                    .enumerate()
                    .map(|(position, generator)| GeneratorWithStage {
                        generator,
                        stage: state.stage(position),
                    }),
            )
            .finish()
    }
}

/// One generator and its stage record, rendered as the generator alone was when it held the record.
struct GeneratorWithStage<'a> {
    generator: &'a FlowGeneratorState,
    stage: Option<CollectiveStage>,
}

impl fmt::Debug for GeneratorWithStage<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let generator = self.generator;
        let mut debug = formatter.debug_struct("FlowGeneratorState");
        debug
            .field("flow", &generator.flow)
            .field("packets_emitted", &generator.packets_emitted)
            .field("bytes_emitted", &generator.bytes_emitted)
            .field("next_emission", &generator.next_emission)
            .field("rng_state", &generator.rng_state)
            .field("feedback", &generator.feedback)
            .field("kind", &generator.kind);
        // Omit absent stages to preserve the frozen image bytes for ordinary flows.
        if self.stage.is_some() {
            debug.field("stage", &self.stage);
        }
        debug.finish()
    }
}

impl fmt::Debug for HostState {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("HostState");
        debug
            .field("egress_link", &self.egress_link)
            .field("queue", &self.queue)
            .field("in_service", &self.in_service)
            .field("tx_ready_pending", &self.tx_ready_pending)
            // Each generator with its stage record inline; the stage table is not printed.
            .field("generators", &GeneratorsWithStages(self))
            .field("tcp_receivers", &self.tcp_receivers);
        // Omit absent RoCE receivers to preserve the frozen image bytes.
        if let Some(receivers) = &self.roce_receivers {
            debug.field("roce_receivers", receivers);
        }
        // Omit absent selective RoCE state to preserve the frozen image bytes.
        if let Some(selective) = &self.roce_selective {
            debug.field("roce_selective", selective);
        }
        // Omit absent Swift receivers to preserve the frozen image bytes.
        if let Some(swift) = &self.swift_receivers {
            if !swift.receivers.is_empty() || swift.falcon.is_none() {
                debug.field("swift_receivers", &swift.receivers);
            }
            if let Some(falcon) = &swift.falcon {
                debug.field("falcon", falcon);
            }
        }
        // Omitting the absent host-link PFC state preserves every image byte without it.
        if let Some(pfc) = &self.pfc {
            debug.field("pfc", pfc);
        }
        debug
            .field("next_origin_seq", &self.next_origin_seq)
            .field("next_payload_seq", &self.next_payload_seq)
            .field("sourced_packets", &self.sourced_packets)
            .field("departed_packets", &self.departed_packets)
            .field("received_packets", &self.received_packets)
            .finish()
    }
}

/// One switch-port-owned TailDrop egress queue with discipline-owned service state.
#[derive(Clone, Eq, PartialEq)]
pub struct SwitchQueueState {
    /// `None` is used only by terminal hand-built fixtures whose flow ends at the switch.
    pub egress_link: Option<LinkId>,
    pub scheduler: SchedulerKind,
    /// Maximum queued packets. A value of zero denotes an unbounded queue.
    pub queue_capacity_packets: u64,
    /// Deterministic admission/marking policy. TailDrop preserves the original capacity field.
    pub drop_mark: DropMarkPolicy,
    /// Optional IEEE 802.1Qbb PFC pause and ingress state, stored inline, or hop-by-hop
    /// credit flow control. The capacity niche in `Vec` keeps `Option<SwitchLinkControl>`
    /// at 216 bytes and `SwitchQueueState` at 496 bytes.
    pub pfc: Option<SwitchLinkControl>,
    pub queue: VecDeque<PayloadId>,
    /// Packet committed to the non-preemptive transmission currently in progress.
    pub in_service: Option<PayloadId>,
    /// Whether this queue already owns a future `TxReady` decision point.
    pub tx_ready_pending: bool,
}

impl SwitchQueueState {
    pub fn trim_state(&self) -> Option<&crate::trim::TrimQueueState> {
        match &self.pfc {
            Some(SwitchLinkControl::Trim(port)) => Some(port),
            Some(SwitchLinkControl::Sack(port)) => port.trim.as_deref(),
            _ => None,
        }
    }

    /// Both waiting classes, excluding the single packet in service.
    pub(crate) fn waiting(&self) -> impl Iterator<Item = PayloadId> + '_ {
        self.queue
            .iter()
            .chain(self.trim_state().into_iter().flat_map(|port| &port.high))
            .copied()
    }

    #[inline(always)]
    pub fn pfc_state(&self) -> Option<&PfcQueueState> {
        SwitchLinkControl::pfc_in::<true>(&self.pfc)
    }

    #[inline(always)]
    pub fn pfc_state_mut(&mut self) -> Option<&mut PfcQueueState> {
        SwitchLinkControl::pfc_in_mut::<true>(&mut self.pfc)
    }

    #[inline(always)]
    pub fn credit_state(&self) -> Option<&CreditQueueState> {
        SwitchLinkControl::credit_in::<true>(&self.pfc)
    }

    #[inline(always)]
    pub fn credit_state_mut(&mut self) -> Option<&mut CreditQueueState> {
        SwitchLinkControl::credit_in_mut::<true>(&mut self.pfc)
    }

    #[inline(always)]
    pub fn int_state(&self) -> Option<&SwitchIntState> {
        match &self.pfc {
            Some(SwitchLinkControl::Int(int)) => Some(int),
            Some(SwitchLinkControl::Sack(port)) => port.int.as_deref(),
            Some(SwitchLinkControl::PfcInt(both)) => Some(&both.int),
            Some(SwitchLinkControl::CreditInt(both)) => Some(&both.int),
            _ => None,
        }
    }

    #[inline(always)]
    pub fn int_state_mut(&mut self) -> Option<&mut SwitchIntState> {
        match &mut self.pfc {
            Some(SwitchLinkControl::Int(int)) => Some(int),
            Some(SwitchLinkControl::Sack(port)) => match &mut port.int {
                Some(state) => Some(state),
                None => None,
            },
            Some(SwitchLinkControl::PfcInt(both)) => Some(&mut both.int),
            Some(SwitchLinkControl::CreditInt(both)) => Some(&mut both.int),
            _ => None,
        }
    }
}

impl fmt::Debug for SwitchQueueState {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("SwitchQueueState");
        debug
            .field("egress_link", &self.egress_link)
            .field("scheduler", &self.scheduler)
            .field("queue_capacity_packets", &self.queue_capacity_packets);
        if self.drop_mark != DropMarkPolicy::TailDrop {
            debug.field("drop_mark", &self.drop_mark);
        }
        match &self.pfc {
            None => {}
            Some(SwitchLinkControl::Sack(port)) => {
                debug.field("sack", port);
            }
            Some(SwitchLinkControl::Trim(port)) => {
                debug.field("trim", port);
            }
            Some(SwitchLinkControl::Pfc(pfc)) => {
                debug.field("pfc", &Some(pfc));
            }
            Some(SwitchLinkControl::Credit(credit)) => {
                debug.field("credit", credit);
            }
            Some(SwitchLinkControl::Int(int)) => {
                debug.field("int", int);
            }
            Some(SwitchLinkControl::PfcInt(both)) => {
                debug.field("pfc", &Some(&both.pfc));
                debug.field("int", &both.int);
            }
            Some(SwitchLinkControl::CreditInt(both)) => {
                debug.field("credit", &both.credit);
                debug.field("int", &both.int);
            }
        }
        debug
            .field("queue", &self.queue)
            .field("in_service", &self.in_service)
            .field("tx_ready_pending", &self.tx_ready_pending)
            .finish()
    }
}

/// Queue-level link flow control and optional HPCC INT state owned by a switch egress queue.
/// `Pfc` stays 216 B inline (zero extra allocation on PFC runs); Credit and INT combinations are
/// boxed (8 B). `Option<SwitchLinkControl>` stays 216 B via `PfcQueueState::ingresses`'s `Vec`
/// capacity niche.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SwitchLinkControl {
    Pfc(PfcQueueState),
    Credit(Box<CreditQueueState>),
    Int(Box<SwitchIntState>),
    PfcInt(Box<PfcIntQueueState>),
    CreditInt(Box<CreditIntQueueState>),
    Trim(Box<crate::trim::TrimQueueState>),
    Sack(Box<SackPort>),
}

impl SwitchLinkControl {
    pub(crate) fn trim_mut(control: &mut Option<Self>) -> Option<&mut crate::trim::TrimQueueState> {
        match control {
            Some(Self::Trim(port)) => Some(port),
            Some(Self::Sack(port)) => match &mut port.trim {
                Some(state) => Some(state),
                None => None,
            },
            _ => None,
        }
    }

    /// A queue's PFC state as a run's handlers read it. A run without HPCC has no INT variant, so
    /// with `HPCC` false the test for one compiles away.
    #[inline(always)]
    pub(crate) fn pfc_in<const HPCC: bool>(control: &Option<Self>) -> Option<&PfcQueueState> {
        match control {
            Some(Self::Pfc(pfc)) => Some(pfc),
            Some(Self::PfcInt(both)) if HPCC => Some(&both.pfc),
            Some(Self::Sack(port)) => port.pfc.as_deref(),
            _ => None,
        }
    }

    /// Mutable [`Self::pfc_in`].
    #[inline(always)]
    pub(crate) fn pfc_in_mut<const HPCC: bool>(
        control: &mut Option<Self>,
    ) -> Option<&mut PfcQueueState> {
        match control {
            Some(Self::Pfc(pfc)) => Some(pfc),
            Some(Self::PfcInt(both)) if HPCC => Some(&mut both.pfc),
            Some(Self::Sack(port)) => match &mut port.pfc {
                Some(state) => Some(state),
                None => None,
            },
            _ => None,
        }
    }

    /// A queue's credit state as a run's handlers read it; see [`Self::pfc_in`].
    #[inline(always)]
    pub(crate) fn credit_in<const HPCC: bool>(control: &Option<Self>) -> Option<&CreditQueueState> {
        match control {
            Some(Self::Credit(credit)) => Some(credit),
            Some(Self::CreditInt(both)) if HPCC => Some(&both.credit),
            _ => None,
        }
    }

    /// Mutable [`Self::credit_in`].
    #[inline(always)]
    pub(crate) fn credit_in_mut<const HPCC: bool>(
        control: &mut Option<Self>,
    ) -> Option<&mut CreditQueueState> {
        match control {
            Some(Self::Credit(credit)) => Some(credit),
            Some(Self::CreditInt(both)) if HPCC => Some(&mut both.credit),
            _ => None,
        }
    }
}

impl From<PfcQueueState> for SwitchLinkControl {
    fn from(pfc: PfcQueueState) -> Self {
        Self::Pfc(pfc)
    }
}

/// Wire size of a credit-return control frame, matching the 64-byte PFC frame shape so the
/// reverse control channel keeps the same positive lookahead bound.
pub const CREDIT_RETURN_FRAME_BYTES: u64 = 64;

/// The upstream host or switch egress LP owns the credit counter for its outgoing link.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CreditEgressState {
    /// Free buffer units currently available at the downstream ingress of the controlled link.
    pub available_credits: u64,
    /// Initial credit grant (one buffer pool per input link, in MTU credit units).
    pub initial_credits: u64,
    /// Size of one credit unit in bytes (MTU units).
    pub unit_bytes: u64,
}

impl CreditEgressState {
    /// The link starts with its entire grant available to its single upstream owner.
    pub const fn new(initial_credits: u64, unit_bytes: u64) -> Self {
        Self {
            initial_credits,
            available_credits: initial_credits,
            unit_bytes,
        }
    }

    /// Credit units required by a packet of `size_bytes`.
    #[inline(always)]
    pub const fn packet_units(self, size_bytes: u64) -> u64 {
        if size_bytes == 0 {
            0
        } else {
            size_bytes.div_ceil(self.unit_bytes)
        }
    }
}

/// Downstream per-input-link credit-return state owned by one switch egress LP.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CreditIngressState {
    pub controlled_link: LinkId,
    /// Index of the reverse control lane in `SimulationImage::channels`.
    pub control_channel_index: u32,
    /// Size of one credit unit in bytes (matches the upstream link's `unit_bytes`).
    pub unit_bytes: u64,
    /// Fixed coalescing threshold `m` in credit units (`>= 1`).
    pub coalesce_units: u64,
    /// Credit units of packets from `controlled_link` currently queued in this egress queue.
    pub occupancy_units: u64,
    /// Dequeued credit units from `controlled_link` waiting for coalesced return.
    pub pending_return_units: u64,
}

impl CreditIngressState {
    /// Start one empty downstream tracker without creating another grant.
    pub const fn new(
        controlled_link: LinkId,
        control_channel_index: u32,
        unit_bytes: u64,
        coalesce_units: u64,
    ) -> Self {
        Self {
            controlled_link,
            control_channel_index,
            unit_bytes,
            coalesce_units,
            occupancy_units: 0,
            pending_return_units: 0,
        }
    }

    /// Credit units accounted to a packet of `size_bytes`.
    #[inline(always)]
    pub const fn packet_units(self, size_bytes: u64) -> u64 {
        if size_bytes == 0 {
            0
        } else {
            size_bytes.div_ceil(self.unit_bytes)
        }
    }
}

/// Hop-by-hop credit state owned by one switch egress queue (reusing the PFC paused-queue path).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CreditQueueState {
    /// Upstream credit counter when this queue's egress link is credited (`Switch -> Switch`), or
    /// `None` when the egress link terminates at a host.
    pub egress: Option<CreditEgressState>,
    /// Downstream return trackers for each credited incoming link feeding this queue.
    pub ingresses: Vec<CreditIngressState>,
}

/// Optional host-level credit and/or HPCC INT extensions boxed inside `HostPfcState`.
/// Keeps `HostPfcState` at 392 B (zero byte growth on PFC-only runs) and `HostState` at 208 B.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HostLinkExtra {
    Credit(CreditEgressState),
    Hpcc(HostHpccState),
    CreditHpcc {
        credit: CreditEgressState,
        hpcc: HostHpccState,
    },
}

/// PFC, hop-by-hop credit, and/or HPCC state for one host's outgoing link.
///
/// Downstream switch egress LPs assert pause per priority, as for a switch queue
/// (`PfcQueueState::paused_by_controller`). Every host with RoCE senders has this state, also
/// without link flow control: it holds the senders that wait for the network card and the place
/// where the round among them goes on (`scalar::card`).
#[derive(Clone, Default, Eq, PartialEq)]
pub struct HostPfcState {
    /// Downstream controller LPs currently asserting pause for each priority. A priority remains
    /// paused until every asserting controller has resumed.
    pub paused_by_controller: [BTreeSet<NodeId>; 8],
    /// The places of the RoCE senders that wait for the card, by data class. A place is a position
    /// in the host's generators, which are in the order of their flows.
    pub waiting: [BTreeSet<usize>; 8],
    /// Optional credit and/or HPCC state. Boxed behind one pointer so `HostPfcState` stays 400 B
    /// and `HostState` stays 208 B.
    pub extra: Option<Box<HostLinkExtra>>,
    /// Where the round goes on: the place after the sender served last. The queue of the host has
    /// the last place, so after a packet of the queue the round starts again at 0.
    pub next: usize,
}

impl fmt::Debug for HostPfcState {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("HostPfcState");
        debug
            .field("paused_by_controller", &self.paused_by_controller)
            // The name is that of the recorded results of hosts without RoCE senders.
            .field("pause_parked", &self.waiting);
        if self.next != 0 {
            debug.field("next", &self.next);
        }
        // Omitting absent fields preserves every frozen PFC and Credit image and result byte.
        match self.extra.as_deref() {
            None => {}
            Some(HostLinkExtra::Credit(credit)) => {
                debug.field("credit", credit);
            }
            Some(HostLinkExtra::Hpcc(hpcc)) => {
                debug.field("hpcc", hpcc);
            }
            Some(HostLinkExtra::CreditHpcc { credit, hpcc }) => {
                debug.field("credit", credit);
                debug.field("hpcc", hpcc);
            }
        }
        debug.finish()
    }
}

impl HostPfcState {
    #[allow(clippy::len_zero)] // The proofs model the length of a set.
    pub fn is_paused(&self, priority: usize) -> bool {
        self.paused_by_controller[priority].len() != 0
    }

    #[inline(always)]
    pub fn is_pfc(&self) -> bool {
        match &self.extra {
            None => true,
            Some(extra) => match &**extra {
                HostLinkExtra::Hpcc(hpcc) => hpcc.link_pfc,
                HostLinkExtra::Credit(_) | HostLinkExtra::CreditHpcc { .. } => false,
            },
        }
    }

    #[inline(always)]
    pub fn has_credit(&self) -> bool {
        matches!(
            self.extra.as_deref(),
            Some(HostLinkExtra::Credit(_) | HostLinkExtra::CreditHpcc { .. })
        )
    }

    #[inline(always)]
    pub fn has_link_control(&self) -> bool {
        self.is_pfc() || self.has_credit()
    }

    #[inline(always)]
    pub fn credit_state(&self) -> Option<&CreditEgressState> {
        match &self.extra {
            None => None,
            Some(extra) => match &**extra {
                HostLinkExtra::Credit(credit) | HostLinkExtra::CreditHpcc { credit, .. } => {
                    Some(credit)
                }
                HostLinkExtra::Hpcc(_) => None,
            },
        }
    }

    #[inline(always)]
    pub fn credit_state_mut(&mut self) -> Option<&mut CreditEgressState> {
        match &mut self.extra {
            Some(extra) => match &mut **extra {
                HostLinkExtra::Credit(credit) | HostLinkExtra::CreditHpcc { credit, .. } => {
                    Some(credit)
                }
                HostLinkExtra::Hpcc(_) => None,
            },
            None => None,
        }
    }

    #[inline(always)]
    pub fn hpcc_state(&self) -> Option<&HostHpccState> {
        match self.extra.as_deref() {
            Some(HostLinkExtra::Hpcc(hpcc) | HostLinkExtra::CreditHpcc { hpcc, .. }) => Some(hpcc),
            _ => None,
        }
    }

    #[inline(always)]
    pub fn hpcc_state_mut(&mut self) -> Option<&mut HostHpccState> {
        match &mut self.extra {
            Some(extra) => match &mut **extra {
                HostLinkExtra::Hpcc(hpcc) | HostLinkExtra::CreditHpcc { hpcc, .. } => Some(hpcc),
                HostLinkExtra::Credit(_) => None,
            },
            None => None,
        }
    }

    /// Construct a credit-controlled host state (no PFC, no HPCC).
    pub fn with_credit(credit: CreditEgressState) -> Self {
        Self {
            paused_by_controller: std::array::from_fn(|_| BTreeSet::new()),
            waiting: std::array::from_fn(|_| BTreeSet::new()),
            extra: Some(Box::new(HostLinkExtra::Credit(credit))),
            next: 0,
        }
    }

    /// Attach or retrieve mutable HPCC state on this host, preserving existing PFC or credit state.
    pub fn ensure_hpcc_mut(&mut self) -> &mut HostHpccState {
        let existing_extra = self.extra.take();
        let next = match existing_extra.map(|b| *b) {
            None => HostLinkExtra::Hpcc(HostHpccState {
                link_pfc: true,
                histories: Vec::new(),
                live_int: Vec::new(),
            }),
            Some(HostLinkExtra::Credit(credit)) => HostLinkExtra::CreditHpcc {
                credit,
                hpcc: HostHpccState::default(),
            },
            Some(already @ (HostLinkExtra::Hpcc(_) | HostLinkExtra::CreditHpcc { .. })) => already,
        };
        self.extra = Some(Box::new(next));
        self.hpcc_state_mut().expect("hpcc state was installed")
    }
}

/// Controller-scoped per-priority pause state owned by one switch egress queue.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PfcQueueState {
    /// Downstream controller LPs currently asserting pause for each priority. A priority remains
    /// paused until every asserting controller has resumed.
    pub paused_by_controller: [BTreeSet<NodeId>; 8],
    /// Downstream buffer monitors, one for each PFC-controlled incoming link feeding this queue.
    pub ingresses: Vec<PfcIngressState>,
}

impl PfcQueueState {
    #[allow(clippy::len_zero)] // The proofs model the length of a set.
    pub fn is_paused(&self, priority: usize) -> bool {
        self.paused_by_controller[priority].len() != 0
    }
}

/// Exact byte-accounting state for one PFC-controlled incoming link.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PfcIngressState {
    pub controlled_link: LinkId,
    /// Index of the reverse control lane in `SimulationImage::channels`.
    pub control_channel_index: u32,
    pub buffer_capacity_bytes: [u64; 8],
    /// Maximum reachable frame size for each enabled priority on the controlled link. Disabled or
    /// unreachable priorities use zero.
    pub max_frame_bytes: [u64; 8],
    /// A zero XOFF threshold disables PFC for that priority.
    pub xoff_threshold_bytes: [u64; 8],
    pub xon_threshold_bytes: [u64; 8],
    pub occupancy_bytes: [u64; 8],
    pub pause_asserted: [bool; 8],
}

/// Switch-port-owned state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SwitchState {
    /// Stable physical topology identity shared by every egress LP of the same switch.
    pub physical_switch: u64,
    /// Lowered images contain exactly one queue, or one per link with adaptive routing. Hand-built images with zero queues remain useful
    /// for terminal validation fixtures.
    pub queues: Vec<SwitchQueueState>,
    /// Deterministic child-emission sequence owned only by this LP.
    pub next_origin_seq: u64,
    pub arrived_packets: u64,
    pub dropped_packets: u64,
    pub departed_packets: u64,
}

/// Stable endpoints and canonical directed routes for one flow.
#[derive(Clone, Eq, PartialEq)]
pub struct FlowDescriptor {
    pub id: FlowId,
    pub source: NodeId,
    pub target: NodeId,
    /// IEEE 802.1Q priority code point used by link-level eligibility mechanisms.
    pub priority: u8,
    /// Priority code point of the flow's receiver feedback: RoCE ACKs and NACKs.
    ///
    /// Equal to `priority` unless a RoCE queue pair names another class; every other packet of
    /// the flow, TCP ACKs included, uses `priority` (see [`Self::packet_priority`]).
    pub feedback_priority: u8,
    /// Echo each data segment's CE bit in its ACK (RFC 8257 §3.2).
    pub dctcp: bool,
    /// Canonical data-packet route from source to target.
    pub route: Vec<LinkId>,
    /// Canonical feedback-packet route from target back to source.
    pub reverse_route: Vec<LinkId>,
}

impl fmt::Debug for FlowDescriptor {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("FlowDescriptor");
        debug
            .field("id", &self.id)
            .field("source", &self.source)
            .field("target", &self.target);
        if self.priority != 0 {
            debug.field("priority", &self.priority);
        }
        // Omit the default feedback priority to preserve the frozen image bytes.
        if self.feedback_priority != self.priority {
            debug.field("feedback_priority", &self.feedback_priority);
        }
        if self.dctcp {
            debug.field("dctcp", &self.dctcp);
        }
        debug
            .field("route", &self.route)
            .field("reverse_route", &self.reverse_route)
            .finish()
    }
}

impl FlowDescriptor {
    /// The PFC priority class of a packet of this flow.
    ///
    /// Receiver feedback (a RoCE ACK or NACK) rides `feedback_priority`; every other
    /// packet rides `priority`. Derived from the flow and the packet kind, so no packet carries a
    /// priority field. Called on every PFC-monitored switch arrival and service decision, so it
    /// must inline (`packet_priority_is_force_inlined` checks the attribute).
    #[inline(always)]
    pub const fn packet_priority(&self, kind: PacketKind) -> u8 {
        match kind {
            PacketKind::RoceAck(_)
            | PacketKind::RoceNack(_)
            | PacketKind::RoceSelectiveAck(_)
            | PacketKind::RoceNsccAck(_)
            | PacketKind::RoceSelectiveNack(_)
            | PacketKind::SwiftAck(_)
            | PacketKind::SwiftNack(_)
            | PacketKind::SwiftResourceNack(_)
            | PacketKind::HpccAck(_)
            | PacketKind::HpccNack(_)
            | PacketKind::FalconAck(_)
            | PacketKind::FalconExtendedAck(_)
            | PacketKind::FalconNack(_) => self.feedback_priority,
            _ => self.priority,
        }
    }
}

/// Whether a generator owns a scheduled emission or is waiting without local work.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneratorStatus {
    Scheduled = 0,
    Blocked = 1,
    Finished = 2,
    /// Emission remains under the traffic termination but lies beyond the scenario stop.
    Stopped = 3,
}

/// The next packet already produced by a generator for a future emission transition.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScheduledEmission {
    pub status: GeneratorStatus,
    /// Meaningful only when `status == GeneratorStatus::Scheduled`.
    pub departure_time_ns: u64,
    /// Meaningful only when `status == GeneratorStatus::Scheduled`.
    pub payload: PayloadId,
}

/// Feedback-owned transport state reserved by every generator kind.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GeneratorFeedbackState {
    pub arrivals: u64,
    pub outstanding_bytes: u64,
    pub unacknowledged_bytes: u64,
}

/// Closed termination modes supported by the constant generator.
#[repr(C, u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneratorTermination {
    Bytes(u64),
    DurationNs(u64),
}

/// Fixed-width parameters for the v1 constant generator.
///
/// Two stage kinds use this generator as a timer without sending packets over the fabric.
/// A compute stage has zero bytes, no departure and a compute duration of `interval_ns`.
/// For a same-server collective notification, `packet_size_bytes` and the byte termination
/// both equal the chunk size. The NVLink delay is the sender's lead (`interval_ns`) plus
/// the host pair's lane latency (`first_departure_ns`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ConstantGenerator {
    pub first_departure_ns: u64,
    pub interval_ns: u64,
    pub packet_size_bytes: u64,
    pub termination: GeneratorTermination,
}

/// Collective algorithm tag retained as image data. Runtime execution is driven by resolved stage
/// dependencies rather than algorithm-specific branches.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CollectiveAlgorithm {
    RingAllReduce = 0,
    AllGather = 1,
    /// One ring phase: rank r ends holding the reduced chunk it owns.
    ReduceScatter = 2,
    /// One message per ordered pair of ranks, all independent.
    AllToAll = 3,
    /// One message from the group's rank 0 to its rank 1.
    SendRecv = 4,
    /// Paired reduction and broadcast trees, one stripe per channel.
    TreeAllReduce = 5,
    /// Recursive halving followed by recursive doubling.
    RecursiveAllReduce = 6,
    /// Recursive halving in bit-reversed block order.
    RecursiveReduceScatter = 7,
    /// Reverse exchanges from one rank-ordered block per participant.
    RecursiveAllGather = 8,
    /// Local scatter, one AllReduce per rail and local gather.
    HierarchicalAllReduce = 9,
    /// One path per stripe, starting at the designated root.
    Broadcast = 10,
    /// Single-domain NVLink SHARP AllReduce.
    NvlsAllReduce = 11,
}

/// Resolved phase tag for one collective stage.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CollectivePhase {
    ReduceScatter = 0,
    AllGather = 1,
    /// An all-to-all's one phase: `step` is the offset `k` of the destination `rank + k`.
    AllToAll = 2,
    /// A send/recv's one phase.
    SendRecv = 3,
    /// Toward the tree root. The step is the cyclic distance to the parent.
    Reduce = 4,
    /// From the root. Step identifies the child on a tree or the hop on a path.
    Broadcast = 5,
}

/// Chunk partition policy retained explicitly in every stage image.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CollectiveChunkPolicy {
    EqualRemainderLast = 0,
    /// Every message carries `floor(floor(S / n) / c)` bytes (`c` channels), the remainder
    /// unsent: SimAI's NCCL flow model. An all-to-all's pairs carry `floor(S / n)`.
    UniformFloor = 1,
    /// An all-to-all's per-pair bytes from a seeded routing matrix (`scenario::alltoall`).
    Seeded = 2,
}

/// Logical communication-channel policy retained explicitly in every stage image.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CollectiveChannelPolicy {
    RingNext = 0,
    /// Several rings over the same ranks, each its own order; `channel` names the ring.
    Channels = 1,
    /// Every ordered pair of ranks (an all-to-all).
    AllPairs = 2,
    /// The one pair rank 0 to rank 1 (a send/recv).
    Pair = 3,
    /// Even and odd channels use complementary trees of the same nodes.
    Tree = 4,
    /// One logical channel. The exchange distance selects the peer.
    Recursive = 5,
    /// One channel with physical and participating widths in its high and low halves.
    Hierarchy = 6,
    /// Ordered stripes. The last receiver does not send back to the root.
    Broadcast = 7,
    /// Dense interval of nonempty head slots, starting at the server width.
    Nvls = 8,
}

/// The predecessors of one kind (local or inbound) of a dependency-gated stage.
///
/// Most stages wait for at most one stage of each kind, held inline. A join (the stage after an
/// all-to-all or a multi-channel ring, or after several stage groups) waits for several; their
/// flows are the run `[first, first + count)` of [`SimulationImage::stage_joins`], ascending and
/// distinct. The predecessor graph is fixed at lowering, so the run is immutable image data that
/// no host state carries.
#[repr(C, u8)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum StagePredecessors {
    #[default]
    None,
    One(FlowId),
    Join {
        first: u32,
        count: u32,
    },
}

impl StagePredecessors {
    /// How many predecessors of this kind the stage waits for.
    pub const fn count(self) -> u32 {
        match self {
            Self::None => 0,
            Self::One(_) => 1,
            Self::Join { count, .. } => count,
        }
    }

    /// The single predecessor held inline; `None` for no predecessor and for a join.
    pub const fn one(self) -> Option<FlowId> {
        match self {
            Self::One(flow) => Some(flow),
            _ => None,
        }
    }

    /// A join's run of [`SimulationImage::stage_joins`] (`joins`); empty for `None` and `One`.
    ///
    /// A run outside `joins` yields nothing; validation rejects it before any run.
    pub fn join_run(self, joins: &[FlowId]) -> &[FlowId] {
        match self {
            Self::None => &[],
            Self::One(_) => &[],
            Self::Join { first, count } => {
                let end = first as usize + count as usize;
                if end <= joins.len() {
                    &joins[first as usize..end]
                } else {
                    &[]
                }
            }
        }
    }

    /// Each predecessor flow, in ascending order.
    pub fn iter(self, joins: &[FlowId]) -> impl Iterator<Item = FlowId> + '_ {
        let one = match self {
            Self::One(flow) => Some(flow),
            _ => None,
        };
        one.into_iter().chain(self.join_run(joins).iter().copied())
    }
}

/// Prerequisite state of one dependency-gated stage, owned by the stage's source host LP.
///
/// Local predecessors run on the same host; the stage counts those that completed. Inbound
/// predecessors are stages on other hosts whose flows target this host; their completion is
/// observed through ordinary delivery at this host, so no cross-LP state is shared, and the stage
/// counts the bytes they delivered in order. A stage is released once every local predecessor
/// completed and every inbound byte arrived.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StageDependencies {
    pub local: StagePredecessors,
    pub inbound: StagePredecessors,
    /// Bytes the inbound predecessors must deliver to this host: their totals, summed.
    pub inbound_predecessor_bytes: u64,
    /// Inbound bytes delivered so far: the sum of the receivers' in-order frontiers of the
    /// inbound predecessors (TCP's next expected sequence, a RoCE queue pair's expected PSN).
    pub inbound_bytes_received: u64,
    /// Local predecessors complete so far.
    pub local_completed: u32,
}

impl StageDependencies {
    /// Whether every local predecessor completed.
    pub const fn local_complete(self) -> bool {
        self.local_completed == self.local.count()
    }

    /// Whether every inbound predecessor delivered its bytes.
    pub const fn inbound_complete(self) -> bool {
        self.inbound_bytes_received == self.inbound_predecessor_bytes
    }

    pub const fn prerequisites_complete(self) -> bool {
        self.local_complete() && self.inbound_complete()
    }
}

/// A network message becomes one reverse grant and one data flow per chunk.
/// Local messages keep their original position and may wait on network chunks.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum RendezvousTask {
    Local,
    Cts = 6,
    Data = 7,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RendezvousStage {
    pub task: RendezvousTask,
    pub slots: u8,
    pub consumes: bool,
    pub connection: u32,
    pub chunk: u32,
}

/// Original message position and the byte interval carried by this flow.
/// Grouping the fixed-width fields keeps the optional task in the old padding.
#[repr(C)]
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct CollectiveStageIdentity {
    pub collective_id: u64,
    pub declared_total_bytes: u64,
    pub chunk_offset_bytes: u64,
    pub chunk_bytes: u64,
    /// A hierarchy carries the physical server width and selected lane count here.
    pub channel: u32,
    pub group_size: u32,
    pub rank: u32,
    /// One-based phase step of the message.
    pub step: u32,
    pub algorithm: CollectiveAlgorithm,
    pub phase: CollectivePhase,
    pub chunk_policy: CollectiveChunkPolicy,
    pub channel_policy: CollectiveChannelPolicy,
    pub rendezvous: Option<RendezvousStage>,
}

impl CollectiveStageIdentity {
    /// Physical phase, channel, rank and step, as used in routing and traces.
    pub fn flow_position(self) -> (u8, u32, u32, u32) {
        match self.rendezvous {
            Some(p) if p.task != RendezvousTask::Local => (p.task as u8, 0, p.connection, p.chunk),
            _ => (self.phase as u8, self.channel, self.rank, self.step),
        }
    }
}

// Complete-state fingerprints include this text in its original field order.
impl fmt::Debug for CollectiveStageIdentity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut record = f.debug_struct("CollectiveStageIdentity");
        record
            .field("collective_id", &self.collective_id)
            .field("algorithm", &self.algorithm)
            .field("channel", &self.channel)
            .field("group_size", &self.group_size)
            .field("declared_total_bytes", &self.declared_total_bytes)
            .field("rank", &self.rank)
            .field("phase", &self.phase)
            .field("step", &self.step)
            .field("chunk_policy", &self.chunk_policy)
            .field("channel_policy", &self.channel_policy)
            .field("chunk_offset_bytes", &self.chunk_offset_bytes)
            .field("chunk_bytes", &self.chunk_bytes);
        if let Some(task) = self.rendezvous {
            record.field("rendezvous", &task);
        }
        record.finish()
    }
}

/// A delay-only stage: a compute interval of `duration_ns` that sends no bytes.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComputeStage {
    /// Scenario-local identity of the compute group this stage belongs to.
    pub compute_id: u64,
    pub group_size: u32,
    pub rank: u32,
    pub duration_ns: u64,
}

impl ComputeStage {
    /// Receiver consumption timers have their own band below the NVLS timers.
    pub const CONSUMPTION: u64 = 1 << 61;

    pub fn consumption_of(self) -> Option<u64> {
        let id = self.compute_id.checked_sub(Self::CONSUMPTION)?;
        (id < Self::CONSUMPTION).then_some(id)
    }
}

/// What a dependency-gated generator does once its prerequisites complete.
#[repr(C, u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StageRole {
    /// One collective stage whose bytes are carried by the generator's transport.
    Collective(CollectiveStageIdentity),
    /// A timer-only compute interval.
    Compute(ComputeStage),
}

/// Dependency record attached to an ordinary transport or timer generator.
///
/// The lowerer resolves algorithms, chunks, channels, and dependencies into these records. A
/// source LP needs no shared mutable collective object: ordinary delivery at this host satisfies
/// the inbound prerequisite of the next local stage.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CollectiveStage {
    pub role: StageRole,
    pub dependencies: StageDependencies,
    /// Whether the prerequisites have released the stage. Transport generators revisit `Blocked`
    /// while waiting for feedback, so status alone cannot distinguish a stage that never started.
    pub activated: bool,
}

/// Closed generator transition set. New traffic families require an explicit image variant.
#[repr(C, u8)]
// Image state is deliberately pointer-free and Copy across every backend boundary.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FlowGeneratorKind {
    Constant(ConstantGenerator) = 0,
    Tcp(TcpGenerator) = 1,
    // Codes 2 and 3 are reserved.
    Roce(RoceGenerator) = 4,
    Swift(SwiftGenerator) = 5,
    Hpcc(HpccGenerator) = 6,
    Falcon(FalconHandle) = 7,
}

/// The place of a Falcon sender among the generators of its host. Its state is in [`FalconHost`].
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FalconHandle {
    pub mtu_bytes: u64,
    pub total_bytes: u64,
    /// Stable zero-byte token of the sender's pacing timer and retransmission timeout
    /// (`PacketKind::FalconPacingTimer`).
    pub pacing_timer_payload: PayloadId,
    /// When the sender's one pending retransmission timeout comes.
    pub timer_ns: Option<u64>,
    pub pacer_armed: bool,
}

/// Source-owned Swift delay-based congestion controller and Go-Back-N sender state (200 B).
///
/// Fits inside the 256-byte `FlowGeneratorKind` payload without growing `FlowGeneratorState`
/// (344 B). All windows and gains use exact Q16.16 fixed point.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftGenerator {
    pub mtu_bytes: u64,
    pub total_bytes: u64,
    /// Stable zero-byte token for the sender's pacing timer and retransmission timeout
    /// (`PacketKind::SwiftPacingTimer`).
    pub pacing_timer_payload: PayloadId,
    /// Byte offset of the next packet to transmit.
    pub next_psn: u64,
    /// Cumulative acknowledgment frontier.
    pub snd_una: u64,
    /// Active retransmission timeout duration (0 disables timeouts).
    pub rto_ns: u64,
    /// Configured minimum retransmission timeout floor (0 disables timeouts).
    pub min_rto_ns: u64,
    /// Deadline of the armed retransmission timeout (0 when unarmed).
    pub rto_deadline_ns: u64,
    pub base_target_ns: u64,
    pub hop_ns: u64,
    pub flow_scale_ns: u64,
    pub smoothed_rtt_ns: u64,
    pub smoothed_delay_ns: u64,
    pub fcwnd_q16: u64,
    pub ncwnd_q16: u64,
    pub fabric_marker_ns: u64,
    pub nic_marker_ns: u64,
    pub inter_packet_gap_ns: u64,
    pub last_send_ns: u64,
    pub min_cwnd_q16: u64,
    pub max_cwnd_packets: u64,
    pub ai_q16: u32,
    pub beta_q16: u32,
    pub max_cut_q16: u32,
    pub ema_q16: u32,
    pub retransmit_count: u32,
    pub forward_hops: u32,
    pub rx_target: u8,
    /// `0` = Increase, `1` = Decrease (Falcon §10.3.1).
    pub ncwnd_direction: u8,
    pub has_sample: bool,
    pub has_sent: bool,
    pub in_retransmit: bool,
    pub pacer_armed: bool,
}

/// What sets the turns of a RoCE sender: its next frame leaves at the earliest when the time of a
/// full frame at the present rate has passed since its last frame (`roce::turn_ns`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RocePacer {
    /// The time of the last frame, or the start of the flow before the first one.
    pub first_pacing_time_ns: u64,
    /// The time of a full frame at the highest rate: the least gap between two frames.
    pub pacing_interval_ns: u64,
    /// The packet size of every packet but a short last one.
    pub mtu_bytes: u64,
    pub total_bytes: u64,
}

/// Congestion control for a RoCE queue pair.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum RoceCongestionControl {
    /// The Mellanox-form DCQCN controller takes ECN feedback from ACKs and NACKs.
    #[default]
    Dcqcn = 0,
    /// No congestion control: the pair paces at a fixed rate (its host's line rate, as lowered).
    /// Its `controller` is [`DcqcnController::fixed_rate`], never armed, and its sender ignores
    /// the ECN echo, so no controller transition ever runs (switches still mark its data and its
    /// receiver still echoes the mark).
    None = 1,
    /// Per-pair window control from delay, ECN and selective recovery.
    Nscc = 2,
}

/// A RoCE queue pair: a reliable flow with Go-back-N, under DCQCN or without congestion control.
///
/// The exact Mellanox-form DCQCN reaction point (`controller`, with lazy timers and no timer event)
/// paces a Go-back-N sender. A PSN is the byte offset of a packet's first byte, and packet `psn`
/// is `min(mtu_bytes, total_bytes - psn)` bytes, so a retransmission is a pure function of its
/// PSN and no segment ledger exists. The high-water mark is `FlowGeneratorState::bytes_emitted`,
/// which counts first transmissions only, as TCP's does.
///
/// A pair without congestion control (`congestion_control == None`) uses an inert fixed-rate
/// controller. The mode byte fits in tail padding. Only fixed-rate
/// pairs print the mode in `Debug`, preserving the complete-state bytes of DCQCN pairs.
#[repr(C)]
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct RoceGenerator {
    pub pacer: RocePacer,
    pub controller: DcqcnController,
    /// Stable zero-byte token of the pacing tick and the retransmission timeout
    /// (`PacketKind::RocePacingTimer`).
    pub pacing_timer_payload: PayloadId,
    /// PSN of the next packet the pacer sends.
    pub next_psn: u64,
    /// Cumulative acknowledgment: every byte below it is acknowledged.
    pub snd_una: u64,
    /// Deadline of the armed retransmission timeout; meaningful only while `rto_ns != 0` and
    /// `snd_una < bytes_emitted`, and zero otherwise.
    pub rto_deadline_ns: u64,
    /// Fixed retransmission timeout (no backoff); zero turns the timeout off, so only a NACK
    /// recovers a loss and a lost last packet stalls the queue pair for the rest of the run.
    pub rto_ns: u64,
    /// The window in bytes (SimAI `m_win`). Zero disables it.
    pub window_bytes: u64,
    /// Whether exactly one pacing tick is pending. A sender that waits for the card or rests has
    /// none.
    pub pacer_armed: bool,
    /// Whether the window scales with the controller's rate (SimAI `m_var_win`).
    pub variable_window: bool,
    /// DCQCN or fixed-rate pacing without congestion control.
    pub congestion_control: RoceCongestionControl,
}

/// Keep the derived field order and append `congestion_control` only for fixed-rate pairs.
/// The DCQCN representation must match the derived output of a struct without that field.
impl fmt::Debug for RoceGenerator {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("RoceGenerator");
        debug
            .field("pacer", &self.pacer)
            .field("controller", &self.controller)
            .field("pacing_timer_payload", &self.pacing_timer_payload)
            .field("next_psn", &self.next_psn)
            .field("snd_una", &self.snd_una)
            .field("rto_deadline_ns", &self.rto_deadline_ns)
            .field("rto_ns", &self.rto_ns)
            .field("window_bytes", &self.window_bytes)
            .field("pacer_armed", &self.pacer_armed)
            .field("variable_window", &self.variable_window);
        if self.congestion_control != RoceCongestionControl::Dcqcn {
            debug.field("congestion_control", &self.congestion_control);
        }
        debug.finish()
    }
}

/// Mutable generator state owned exclusively by the source host LP.
#[repr(C)]
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct FlowGeneratorState {
    pub flow: FlowId,
    pub packets_emitted: u64,
    pub bytes_emitted: u64,
    pub next_emission: ScheduledEmission,
    /// Per-flow deterministic stream state derived from the image seed and semantic flow key.
    pub rng_state: u64,
    pub feedback: GeneratorFeedbackState,
    pub kind: FlowGeneratorKind,
}

/// A generator alone, without its host's stage table, renders with no stage record.
impl fmt::Debug for FlowGeneratorState {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        GeneratorWithStage {
            generator: self,
            stage: None,
        }
        .fmt(formatter)
    }
}

/// One active source-owned retransmission timer.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpTimerState {
    pub attempt: PayloadId,
    pub sequence: u64,
    pub deadline_ns: u64,
    pub generation: u64,
    pub rto_ns: u64,
}

/// Fixed-width source-owned TCP transport and congestion state.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpGenerator {
    pub total_bytes: u64,
    pub mss_bytes: u64,
    pub ack_size_bytes: u64,
    pub next_sequence: u64,
    pub highest_ack: u64,
    pub bytes_in_flight: u64,
    pub duplicate_acks: u64,
    pub recovery_high_sequence: u64,
    pub last_attempt: PayloadId,
    pub timer_generation: u64,
    pub active_timer: Option<TcpTimerState>,
    pub srtt_ns: u64,
    pub rtt_var_ns: u64,
    pub rto_ns: u64,
    pub control: TcpCongestionControl,
}

impl TcpGenerator {
    pub const INITIAL_RTO_NS: u64 = 1_000_000_000;

    pub const fn new(
        total_bytes: u64,
        mss_bytes: u64,
        ack_size_bytes: u64,
        control: TcpCongestionControl,
    ) -> Self {
        Self {
            total_bytes,
            mss_bytes,
            ack_size_bytes,
            next_sequence: 0,
            highest_ack: 0,
            bytes_in_flight: 0,
            duplicate_acks: 0,
            recovery_high_sequence: 0,
            last_attempt: PayloadId(0),
            timer_generation: 0,
            active_timer: None,
            srtt_ns: 0,
            rtt_var_ns: 0,
            rto_ns: Self::INITIAL_RTO_NS,
            control,
        }
    }
}

/// One target-side received byte range, represented half-open as `[start, end)`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpReceiveRange {
    pub start: u64,
    pub end: u64,
}

/// Target-owned cumulative ACK state for one TCP flow.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TcpReceiverState {
    pub flow: FlowId,
    pub ack_size_bytes: u64,
    pub next_expected_sequence: u64,
    pub out_of_order: Vec<TcpReceiveRange>,
}

impl TcpReceiverState {
    pub const fn new(flow: FlowId, ack_size_bytes: u64) -> Self {
        Self {
            flow,
            ack_size_bytes,
            next_expected_sequence: 0,
            out_of_order: Vec::new(),
        }
    }
}

/// The last NACK a RoCE receiver sent: the expected PSN it carried and when.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceNackMark {
    pub expected_psn: u64,
    pub time_ns: u64,
}

/// Target-owned Go-back-N receiver for one RoCE queue pair. Its ACKs and NACKs echo the
/// triggering packet's ECN mark.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceReceiverState {
    pub flow: FlowId,
    pub total_bytes: u64,
    /// The in-order frontier: every byte below it has arrived in order.
    pub expected_psn: u64,
    /// In-order packets per cumulative ACK; at least one.
    pub ack_every_packets: u64,
    /// In-order packets since the last ACK or NACK.
    pub packets_since_ack: u64,
    /// Wire size of an ACK or NACK.
    pub ack_size_bytes: u64,
    /// Minimum spacing of two NACKs for the same expected PSN.
    pub nack_interval_ns: u64,
    pub last_nack: Option<RoceNackMark>,
    /// Whether a packet below the frontier elicits a cumulative ACK; `false` only with the
    /// sender's retransmission timeout off.
    pub duplicate_ack: bool,
}

/// One FIFO receiver buffer reservation held by a Swift receiver pool pair.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SwiftRxReservation {
    pub finish_ns: u64,
    pub bytes: u64,
}

/// Target-owned Swift receiver: Go-Back-N frontier plus per-flow Rx packet and byte pools
/// with bounded FIFO release ring and occupancy EMAs (Falcon §10.2).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SwiftReceiverState {
    pub flow: FlowId,
    pub total_bytes: u64,
    pub mtu_bytes: u64,
    pub expected_psn: u64,
    pub ack_every_packets: u64,
    pub packets_since_ack: u64,
    pub ack_size_bytes: u64,
    pub nack_interval_ns: u64,
    pub last_nack: Option<RoceNackMark>,
    pub duplicate_ack: bool,
    /// Stable zero-byte token for the receiver's single earliest drain event
    /// (`PacketKind::SwiftDrainTimer`).
    pub drain_timer_payload: PayloadId,
    pub rx_packets: u64,
    pub rx_bytes: u64,
    pub rx_service_bps: u64,
    pub ema_q16: u32,
    pub used_packets: u64,
    pub used_bytes: u64,
    pub ema_packets_q16: u64,
    pub ema_bytes_q16: u128,
    pub last_finish_ns: u64,
    pub drain_armed: bool,
    pub ring_head: u32,
    pub ring_len: u32,
    /// Fixed-length (`rx_packets`) bounded index ring; empty slots hold `(0, 0)`.
    pub ring: Vec<SwiftRxReservation>,
}

/// Immutable per-packet data referenced by a persistent event payload.
///
/// Lowered images retain only the first scheduled packet for each active flow. Later records are
/// produced by the source generator and live only while the packet is scheduled or in flight.
#[repr(C)]
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct PacketDescriptor {
    pub id: PayloadId,
    pub flow: FlowId,
    pub size_bytes: u64,
    /// CE on data, or the end-to-end ECE echo on a DCTCP ACK. The kind distinguishes
    /// the two. A pure ACK is always Not-ECT and a queue cannot mark it.
    pub ecn_marked: bool,
    pub kind: PacketKind,
}

impl fmt::Debug for PacketDescriptor {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("PacketDescriptor");
        debug
            .field("id", &self.id)
            .field("flow", &self.flow)
            .field("size_bytes", &self.size_bytes);
        if self.ecn_marked {
            debug.field("ecn_marked", &self.ecn_marked);
        }
        debug.field("kind", &self.kind).finish()
    }
}

/// PFC control payload carried by an ordinary reverse-channel `RemoteArrival`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PfcHeader {
    pub controlled_link: LinkId,
    pub priority: u8,
    pub pause: bool,
}

/// Credit-return control payload carried by an ordinary reverse-channel `RemoteArrival`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CreditReturnHeader {
    pub controlled_link: LinkId,
    pub credits: u64,
}

/// Exact ECN codepoint represented by packet kind plus the persistent congestion bit.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EcnCodepoint {
    NotEct = 0,
    Ect0 = 1,
    Ce = 3,
}

/// TCP data metadata independent of the transmission-attempt `PayloadId`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpDataHeader {
    pub sequence: u64,
    pub sent_time_ns: u64,
    pub retransmission: bool,
}

/// TCP cumulative-ACK metadata carried by a feedback packet.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpAckHeader {
    pub acknowledgment: u64,
    pub acknowledged_bytes: u64,
    pub echoed_sent_time_ns: u64,
}

/// RoCE queue-pair data metadata independent of the transmission-attempt `PayloadId`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceDataHeader {
    /// Byte offset of the packet's first byte.
    pub psn: u64,
    pub sent_time_ns: u64,
    pub retransmission: bool,
}

/// A cumulative ACK or NACK carries the in-order frontier and the triggering packet's send
/// time, size and ECN echo. The echo supplies congestion feedback as in HPCC and SimAI's
/// ACK `FLAG_CNP`. Lowering bounds the MTU by `u32::MAX`, so the packet size fits in 32 bits
/// and the header fits in the 24 B reserved by each packet descriptor.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceAckHeader {
    pub acknowledgment: u64,
    pub echoed_sent_time_ns: u64,
    pub acknowledged_bytes: u32,
    pub ce_echo: bool,
}

/// Why a targeted NACK was sent: `pds.nack_code` of UE 1.1, Table 3-68.
#[repr(u8)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoceNackReason {
    /// The packet was not trimmed.
    Missing = 0,
    /// `UET_TRIMMED`: a switch before the last one trimmed the packet.
    Trimmed = 1,
    /// `UET_TRIMMED_LASTHOP`: the last switch trimmed the packet.
    TrimmedLastHop = 2,
}

/// The NACK of selective recovery. `acknowledgment` is the PSN of the packet that the sender must
/// send again.
#[repr(C)]
#[derive(Clone, Copy, Eq, PartialEq)]
pub struct RoceSelectiveNackHeader {
    pub acknowledgment: u64,
    pub echoed_sent_time_ns: u64,
    pub acknowledged_bytes: u32,
    pub ce_echo: bool,
    pub reason: RoceNackReason,
    /// The packet was a retransmission.
    pub retransmission: bool,
}

/// The fingerprint of a run hashes this text. Without packet trimming it is the text of a
/// [`RoceAckHeader`], which this NACK carried before it had a header of its own.
impl std::fmt::Debug for RoceSelectiveNackHeader {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut header = formatter.debug_struct("RoceAckHeader");
        header
            .field("acknowledgment", &self.acknowledgment)
            .field("echoed_sent_time_ns", &self.echoed_sent_time_ns)
            .field("acknowledged_bytes", &self.acknowledged_bytes)
            .field("ce_echo", &self.ce_echo);
        if self.reason != RoceNackReason::Missing || self.retransmission {
            header
                .field("reason", &self.reason)
                .field("retransmission", &self.retransmission);
        }
        header.finish()
    }
}

/// RoCE data that a switch cut down to its headers. The packet keeps its congestion mark.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RoceTrimmedHeader {
    pub psn: u64,
    pub sent_time_ns: u64,
    pub retransmission: bool,
    /// The last switch of the path trimmed it.
    pub last_hop: bool,
}

pub use crate::nscc::RoceNsccAckHeader;

/// The ACK of a TCP flow with selective acknowledgments. Its blocks do not fit in a packet
/// descriptor and travel in a table beside it.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TcpSackAckHeader {
    pub acknowledgment: u64,
    pub echoed_sent_time_ns: u64,
    /// The number of blocks, at most four (RFC 2018 §3).
    pub block_count: u8,
}

/// Swift data packet metadata (24 B). `t1_ns` is stamped at sender host `TxReady`
/// (`departed = true`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftDataHeader {
    pub psn: u64,
    pub t1_ns: u64,
    pub retransmission: bool,
    pub departed: bool,
}

/// Swift feedback packet metadata (24 B) shared by `SwiftAck`, `SwiftNack` and
/// `SwiftResourceNack`. `meta` packs `turnaround_or_t2_ns` (bits `0..56`), `rx_buffer_level`
/// (bits `56..61`), and `departed` (bit `61`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SwiftAckHeader {
    pub acknowledgment: u64,
    pub t1_ns: u64,
    pub meta: u64,
}

/// Closed packet direction used to route ordinary data and feedback packets.
#[repr(C, u8)]
#[derive(Clone, Copy, Debug, Eq)]
pub enum PacketKind {
    Data = 0,
    Feedback = 1,
    TcpData(TcpDataHeader) = 2,
    TcpAck(TcpAckHeader) = 3,
    Pfc(PfcHeader) = 4,
    // Codes 5 and 6 are reserved.
    RoceData(RoceDataHeader) = 7,
    RoceAck(RoceAckHeader) = 8,
    /// A cumulative NACK: `acknowledgment` is the expected PSN the sender rewinds to.
    RoceNack(RoceAckHeader) = 9,
    /// A source-local zero-byte token of a RoCE pacer. It is never enqueued or transmitted.
    RocePacingTimer = 10,
    /// A same-server collective notification names the sender's timer and then travels out
    /// of band on the host pair's lane. The whole chunk (`size_bytes`) arrives at once.
    /// The notification requires no queueing, link transmission or acknowledgment.
    StageNotify = 11,
    /// On dequeue, the downstream switch egress LP returns credits to the upstream link
    /// owner over the reverse control channel.
    CreditReturn(CreditReturnHeader) = 12,
    /// Selective ACK carrying cumulative byte frontier, trigger identity, and trigger-relative
    /// 64-bit SACK bitmap (UE 1.0.2 §§3.5.10.6, 3.5.11.4.5–7, 3.5.11.14).
    RoceSelectiveAck(crate::RoceSelectiveAckHeader) = 13,
    /// Targeted selective NACK naming the specific missing byte PSN in `acknowledgment`
    /// (UE 1.0.2 §§3.5.12.7, 3.5.15.2).
    RoceSelectiveNack(RoceSelectiveNackHeader) = 14,
    /// Swift data packet carrying PSN and wire-departure timestamp `T1`.
    SwiftData(SwiftDataHeader) = 15,
    /// Swift cumulative ACK carrying frontier, echoed `T1`, turnaround `T3 - T2`, and RX level.
    SwiftAck(SwiftAckHeader) = 16,
    /// Swift ordinary Go-Back-N NACK (non-resource-exhaustion).
    SwiftNack(SwiftAckHeader) = 17,
    /// Swift NIC resource-exhaustion NACK (Falcon §10.3.3).
    SwiftResourceNack(SwiftAckHeader) = 18,
    /// Source-local zero-byte token for Swift pacing and retransmission timeout events.
    SwiftPacingTimer = 19,
    /// Target-local zero-byte token for Swift receiver pool FIFO drain events.
    SwiftDrainTimer = 20,
    /// HPCC RoCE data packet carrying application payload plus configured INT wire overhead.
    HpccData(HpccDataHeader) = 21,
    /// HPCC cumulative ACK echoing the triggering data packet's INT prefix.
    HpccAck(RoceAckHeader) = 22,
    /// HPCC cumulative NACK echoing the triggering data packet's INT prefix.
    HpccNack(RoceAckHeader) = 23,
    /// A source-local zero-byte token of an HPCC pacer. Never enqueued or transmitted.
    HpccPacingTimer = 24,
    /// RoCE data that a switch trimmed. It travels on as data does.
    RoceTrimmed(RoceTrimmedHeader) = 25,
    /// Selective ACK that also carries the signals of NSCC.
    RoceNsccAck(RoceNsccAckHeader) = 26,
    /// TCP cumulative ACK with selective acknowledgment blocks.
    TcpSackAck(TcpSackAckHeader) = 27,
    /// Falcon data packet with its number, the bits AR and ER, and the departure time `T1`.
    FalconData(crate::falcon::FalconDataHeader) = 28,
    /// Falcon ACK. The first word of a Falcon reply is a `falcon::reply_word`.
    FalconAck(SwiftAckHeader) = 29,
    /// Falcon extended ACK. Its bitmap travels in a table beside it ([`SackReply::of_bitmap`]).
    FalconExtendedAck(SwiftAckHeader) = 30,
    /// Falcon NACK of a packet that found no place in the receive buffer.
    FalconNack(SwiftAckHeader) = 31,
    /// Source-local zero-byte token of a Falcon sender's tick and timeout.
    FalconPacingTimer = 32,
    /// Target-local zero-byte token of a Falcon receiver's coalesced ACK.
    FalconAckTimer = 33,
    /// Source-local zero-byte token of the event at which pacing lets a packet of a BBR flow leave.
    TcpPacingTimer = 34,
}

impl PartialEq for PacketKind {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Data, Self::Data)
            | (Self::Feedback, Self::Feedback)
            | (Self::RocePacingTimer, Self::RocePacingTimer)
            | (Self::StageNotify, Self::StageNotify)
            | (Self::SwiftPacingTimer, Self::SwiftPacingTimer)
            | (Self::SwiftDrainTimer, Self::SwiftDrainTimer)
            | (Self::HpccPacingTimer, Self::HpccPacingTimer)
            | (Self::FalconPacingTimer, Self::FalconPacingTimer)
            | (Self::FalconAckTimer, Self::FalconAckTimer)
            | (Self::TcpPacingTimer, Self::TcpPacingTimer) => true,
            (Self::TcpData(a), Self::TcpData(b)) => a == b,
            (Self::TcpAck(a), Self::TcpAck(b)) => a == b,
            (Self::Pfc(a), Self::Pfc(b)) => a == b,
            (Self::RoceData(a), Self::RoceData(b)) => a == b,
            (Self::RoceAck(a), Self::RoceAck(b))
            | (Self::RoceNack(a), Self::RoceNack(b))
            | (Self::HpccAck(a), Self::HpccAck(b))
            | (Self::HpccNack(a), Self::HpccNack(b)) => a == b,
            (Self::RoceSelectiveAck(a), Self::RoceSelectiveAck(b)) => a == b,
            (Self::RoceSelectiveNack(a), Self::RoceSelectiveNack(b)) => a == b,
            (Self::CreditReturn(a), Self::CreditReturn(b)) => a == b,
            (Self::SwiftData(a), Self::SwiftData(b)) => a == b,
            (Self::SwiftAck(a), Self::SwiftAck(b))
            | (Self::SwiftNack(a), Self::SwiftNack(b))
            | (Self::SwiftResourceNack(a), Self::SwiftResourceNack(b))
            | (Self::FalconAck(a), Self::FalconAck(b))
            | (Self::FalconExtendedAck(a), Self::FalconExtendedAck(b))
            | (Self::FalconNack(a), Self::FalconNack(b)) => a == b,
            (Self::FalconData(a), Self::FalconData(b)) => a == b,
            (Self::HpccData(a), Self::HpccData(b)) => a == b,
            (Self::RoceTrimmed(a), Self::RoceTrimmed(b)) => a == b,
            (Self::RoceNsccAck(a), Self::RoceNsccAck(b)) => a == b,
            (Self::TcpSackAck(a), Self::TcpSackAck(b)) => a == b,
            _ => false,
        }
    }
}

impl PacketKind {
    #[inline(always)]
    pub const fn travels_forward(self) -> bool {
        self.is_data() || matches!(self, Self::RoceTrimmed(_))
    }

    /// Only intact data can take a new CE mark or join the low class.
    #[inline(always)]
    pub const fn is_data(self) -> bool {
        matches!(
            self,
            Self::Data
                | Self::TcpData(_)
                | Self::RoceData(_)
                | Self::SwiftData(_)
                | Self::HpccData(_)
                | Self::FalconData(_)
        )
    }

    /// Out-of-band link flow-control frame (`Pfc` or `CreditReturn`) travelling on a reverse
    /// control channel rather than a flow's data/feedback route.
    #[inline(always)]
    pub const fn is_control_frame(self) -> bool {
        matches!(self, Self::Pfc(_) | Self::CreditReturn(_))
    }

    #[inline(always)]
    pub const fn is_feedback(self) -> bool {
        matches!(
            self,
            Self::Feedback
                | Self::TcpAck(_)
                | Self::Pfc(_)
                | Self::CreditReturn(_)
                | Self::RoceAck(_)
                | Self::RoceNack(_)
                | Self::RoceSelectiveAck(_)
                | Self::RoceSelectiveNack(_)
                | Self::SwiftAck(_)
                | Self::SwiftNack(_)
                | Self::SwiftResourceNack(_)
                | Self::HpccAck(_)
                | Self::HpccNack(_)
                | Self::RoceNsccAck(_)
                | Self::TcpSackAck(_)
                | Self::FalconAck(_)
                | Self::FalconExtendedAck(_)
                | Self::FalconNack(_)
        )
    }

    /// A host NIC serves RoCE, Swift and HPCC ACKs and NACKs ahead of other queued
    /// packets. [`FlowDescriptor::packet_priority`] assigns only these kinds to
    /// `feedback_priority`. The broader `is_feedback` also includes TCP ACKs, PFC frames, credit
    /// returns and constant-generator feedback.
    #[inline(always)]
    pub const fn is_roce_control(self) -> bool {
        matches!(
            self,
            Self::RoceAck(_)
                | Self::RoceNack(_)
                | Self::RoceSelectiveAck(_)
                | Self::RoceNsccAck(_)
                | Self::RoceSelectiveNack(_)
                | Self::HpccAck(_)
                | Self::HpccNack(_)
                | Self::SwiftAck(_)
                | Self::SwiftNack(_)
                | Self::SwiftResourceNack(_)
                | Self::FalconAck(_)
                | Self::FalconExtendedAck(_)
                | Self::FalconNack(_)
        )
    }

    /// A zero-byte local timer token: never enqueued, transmitted or delivered.
    #[inline(always)]
    pub const fn is_timer_token(self) -> bool {
        matches!(
            self,
            Self::RocePacingTimer
                | Self::SwiftPacingTimer
                | Self::SwiftDrainTimer
                | Self::HpccPacingTimer
                | Self::FalconPacingTimer
                | Self::FalconAckTimer
                | Self::TcpPacingTimer
        )
    }

    pub const fn code(self) -> u8 {
        match self {
            Self::Data => 0,
            Self::Feedback => 1,
            Self::TcpData(_) => 2,
            Self::TcpAck(_) => 3,
            Self::Pfc(_) => 4,
            Self::RoceData(_) => 7,
            Self::RoceAck(_) => 8,
            Self::RoceNack(_) => 9,
            Self::RocePacingTimer => 10,
            Self::StageNotify => 11,
            Self::CreditReturn(_) => 12,
            Self::RoceSelectiveAck(_) => 13,
            Self::RoceSelectiveNack(_) => 14,
            Self::SwiftData(_) => 15,
            Self::SwiftAck(_) => 16,
            Self::SwiftNack(_) => 17,
            Self::SwiftResourceNack(_) => 18,
            Self::SwiftPacingTimer => 19,
            Self::SwiftDrainTimer => 20,
            Self::HpccData(_) => 21,
            Self::HpccAck(_) => 22,
            Self::HpccNack(_) => 23,
            Self::HpccPacingTimer => 24,
            Self::RoceTrimmed(_) => 25,
            Self::RoceNsccAck(_) => 26,
            Self::TcpSackAck(_) => 27,
            Self::FalconData(_) => 28,
            Self::FalconAck(_) => 29,
            Self::FalconExtendedAck(_) => 30,
            Self::FalconNack(_) => 31,
            Self::FalconPacingTimer => 32,
            Self::FalconAckTimer => 33,
            Self::TcpPacingTimer => 34,
        }
    }
}

impl PacketDescriptor {
    pub const fn ecn_codepoint(self) -> EcnCodepoint {
        if !self.kind.travels_forward() {
            EcnCodepoint::NotEct
        } else if self.ecn_marked {
            EcnCodepoint::Ce
        } else {
            EcnCodepoint::Ect0
        }
    }

    /// Applies CE only to ECN-capable data. NotEct control/feedback remains unchanged.
    pub fn mark_ecn(&mut self) -> bool {
        if self.kind.is_data() {
            self.ecn_marked = true;
            true
        } else {
            false
        }
    }
}

/// Immutable configuration of one constant-rate, directed, non-preemptive link.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LinkDescriptor {
    pub id: LinkId,
    /// Logical process that owns transmission on this physical directed link.
    pub source: NodeId,
    /// A logical-process representative of the physical receiving node. Packet delivery uses the
    /// route-selected `RemoteChannel::target`, which may be another egress LP at that same switch.
    pub target: NodeId,
    pub rate_bps: u64,
    pub propagation_ns: u64,
}

impl LinkDescriptor {
    /// Computes serialization plus propagation without an absolute start time.
    pub fn delay_ns(&self, bytes: u64) -> Result<u64, TimeError> {
        link_arrival_time_ns(0, bytes, self.rate_bps, self.propagation_ns)
    }

    /// Computes packet arrival using this link's constant rate and propagation delay.
    pub fn arrival_time_ns(&self, start_time_ns: u64, bytes: u64) -> Result<u64, TimeError> {
        link_arrival_time_ns(start_time_ns, bytes, self.rate_bps, self.propagation_ns)
    }
}

/// Declared lower-bound channel for one kind of cross-node event.
#[repr(C)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RemoteChannel {
    pub source: NodeId,
    /// Route-selected receiver LP after crossing `link`.
    pub target: NodeId,
    /// Directed physical link supplying serialization rate and propagation delay.
    pub link: LinkId,
    pub event_kind: EventKind,
    pub min_delay_ns: u64,
}

impl RemoteChannel {
    /// Constructs the canonical packet channel for a link and its admitted minimum packet size.
    pub fn for_packet_link(
        link: LinkDescriptor,
        min_packet_size_bytes: u64,
    ) -> Result<Self, TimeError> {
        Self::for_packet_link_to(link, link.target, min_packet_size_bytes)
    }

    /// Constructs a packet channel whose physical link feeds a route-selected downstream LP.
    pub fn for_packet_link_to(
        link: LinkDescriptor,
        target: NodeId,
        min_packet_size_bytes: u64,
    ) -> Result<Self, TimeError> {
        Ok(Self {
            source: link.source,
            target,
            link: link.id,
            event_kind: EventKind::RemoteArrival,
            min_delay_ns: link.delay_ns(min_packet_size_bytes)?,
        })
    }
}

/// One immutable semantic image containing every host and switch logical process.
#[derive(Clone, Eq, PartialEq)]
pub struct SimulationImage {
    /// Inclusive configured simulation endpoint in integer nanoseconds.
    pub stop_time_ns: u64,
    pub nodes: Vec<NodeDescriptor>,
    pub host_states: Vec<HostState>,
    pub switch_states: Vec<SwitchState>,
    pub flows: Vec<FlowDescriptor>,
    /// Packet records needed by initial events or preloaded mutable state, never a whole-run table.
    pub initial_packets: Vec<PacketDescriptor>,
    pub links: Vec<LinkDescriptor>,
    pub channels: Vec<RemoteChannel>,
    pub initial_events: Vec<Event>,
    pub seed: u64,
    /// The predecessor runs of join stages ([`StagePredecessors::Join`]), fixed at lowering and
    /// read-only; empty, with no allocation, in an image without a join.
    pub stage_joins: Vec<FlowId>,
    /// Seeded all-to-all parameters in ascending collective ID order. The stages carry the
    /// matrix byte counts, and LeanGuard recomputes each pair's count from the parameters in
    /// the progress certificate. Tree images retain matrices with only self copies,
    /// which can propagate waits without emitting a stage. Empty without allocation
    /// if there is no seeded all-to-all.
    pub seeded_all_to_alls: Vec<SeededCollective>,
    /// Nonzero issue streams by stage group, in ascending operation order. At each host,
    /// sizing counts the widest operation on each stream once. The table stays empty without
    /// allocation when every group uses stream 0.
    pub stage_streams: Box<[StageStream]>,
    /// Per-packet spraying tables and initial ordinals/choices (R26); `None` on static images
    /// (zero allocation, omitted from `Debug` when absent).
    pub spray: Option<Box<crate::SprayImage>>,
}

/// A stage group: a collective by its id, or a compute group by its id.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum StageOperation {
    Collective(u64),
    Compute(u64),
}

/// A stage group's issue stream (nonzero).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StageStream {
    pub operation: StageOperation,
    pub stream: u32,
}

/// One seeded all-to-all's routing-matrix parameters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SeededCollective {
    pub collective_id: u64,
    pub matrix: crate::SeededAllToAll,
}

impl fmt::Debug for SimulationImage {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("SimulationImage");
        debug
            .field("stop_time_ns", &self.stop_time_ns)
            .field("nodes", &self.nodes)
            .field("host_states", &self.host_states)
            .field("switch_states", &self.switch_states)
            .field("flows", &self.flows)
            .field("initial_packets", &self.initial_packets)
            .field("links", &self.links)
            .field("channels", &self.channels)
            .field("initial_events", &self.initial_events)
            .field("seed", &self.seed);
        // Omitting the empty additive field preserves every image byte without a join.
        if !self.stage_joins.is_empty() {
            debug.field("stage_joins", &self.stage_joins);
        }
        if !self.seeded_all_to_alls.is_empty() {
            debug.field("seeded_all_to_alls", &self.seeded_all_to_alls);
        }
        if !self.stage_streams.is_empty() {
            debug.field("stage_streams", &self.stage_streams);
        }
        if let Some(spray) = &self.spray {
            debug.field("spray", spray);
        }
        debug.finish()
    }
}

pub(crate) fn marks_at_departure(queues: &[SwitchQueueState]) -> bool {
    let mut i = 0;
    while i < queues.len() {
        if matches!(
            queues[i].drop_mark,
            crate::DropMarkPolicy::EcnRampAtDeparture(_)
        ) {
            return true;
        }
        i += 1;
    }
    false
}

impl SimulationImage {
    /// Validation requires one setting on every switch egress.
    pub fn trim_config(&self) -> Option<crate::trim::TrimConfig> {
        Some(
            self.switch_states
                .first()?
                .queues
                .first()?
                .trim_state()?
                .config,
        )
    }

    pub(crate) fn marks_at_departure(&self) -> bool {
        let mut i = 0;
        while i < self.switch_states.len() {
            if marks_at_departure(&self.switch_states[i].queues) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether any host in this image owns selective-recovery RoCE state.
    pub fn has_selective_roce(&self) -> bool {
        let mut i = 0;
        while i < self.host_states.len() {
            if self.host_states[i].has_selective_roce() {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Set up one canonical flow after its host tables and reverse routes are known.
    pub fn enable_sack(&mut self, id: FlowId) -> Result<(), &'static str> {
        let flow = self.flows.get(id.0 as usize).ok_or("unknown SACK flow")?;
        for (node, source) in [(flow.source, true), (flow.target, false)] {
            let host = self
                .nodes
                .get(node.0 as usize)
                .filter(|n| n.kind == NodeKind::Host)
                .and_then(|n| self.host_states.get_mut(n.state_slot as usize))
                .ok_or("missing SACK endpoint")?;
            let table = host.tcp_receivers.enable_sack();
            if source {
                table.senders.entry(id).or_default();
            } else {
                table.receivers.entry(id).or_default();
            }
        }
        self.open_reply_rows(id)
    }

    /// Let a flow with selective acknowledgements use BBR. Its generator has the control of
    /// `sack::bbr::initial_control`, and its token is among the packets.
    pub fn enable_bbr(
        &mut self,
        id: FlowId,
        sender: crate::sack::bbr::BbrSender,
    ) -> Result<(), &'static str> {
        let flow = self.flows.get(id.0 as usize).ok_or("unknown BBR flow")?;
        let slot = self
            .nodes
            .get(flow.source.0 as usize)
            .ok_or("missing BBR sender")?
            .state_slot as usize;
        let table = self
            .host_states
            .get_mut(slot)
            .and_then(|host| host.tcp_receivers.sack_mut())
            .ok_or("BBR needs selective acknowledgements")?;
        table.bbr.get_or_insert_default().senders.insert(id, sender);
        Ok(())
    }

    pub fn has_bbr(&self) -> bool {
        let mut i = 0;
        while i < self.host_states.len() {
            if let Some(table) = self.host_states[i].tcp_receivers.sack() {
                if table.bbr.is_some() {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    // The proof extraction has no model of `?` on an `Option`.
    pub fn bbr_sender(&self, flow: FlowId) -> Option<&crate::sack::bbr::BbrSender> {
        if flow.0 as usize >= self.flows.len() {
            return None;
        }
        let source = self.flows[flow.0 as usize].source.0 as usize;
        if source >= self.nodes.len() {
            return None;
        }
        let state = self.nodes[source].state_slot as usize;
        if state >= self.host_states.len() {
            return None;
        }
        match self.host_states[state].tcp_receivers.sack() {
            Some(table) => table.bbr_sender(flow),
            None => None,
        }
    }

    /// Set up one Falcon flow whose generator, receiving token and reverse routes are known.
    pub fn enable_falcon(
        &mut self,
        id: FlowId,
        sender: crate::falcon::FalconSender,
        receiver: crate::falcon::FalconReceiver,
    ) -> Result<(), &'static str> {
        let flow = self.flows.get(id.0 as usize).ok_or("unknown Falcon flow")?;
        let (source, target) = (flow.source, flow.target);
        self.falcon_host(source)?.senders.insert(id, sender);
        self.falcon_host(target)?.receivers.insert(id, receiver);
        self.open_reply_rows(id)
    }

    fn falcon_host(&mut self, node: NodeId) -> Result<&mut FalconHost, &'static str> {
        let host = self
            .nodes
            .get(node.0 as usize)
            .filter(|n| n.kind == NodeKind::Host)
            .and_then(|n| self.host_states.get_mut(n.state_slot as usize))
            .ok_or("missing Falcon endpoint")?;
        Ok(host
            .swift_receivers
            .get_or_insert_default()
            .falcon
            .get_or_insert_default())
    }

    /// Every switch port that a reply of the flow can pass gets a table for the rows beside it.
    fn open_reply_rows(&mut self, id: FlowId) -> Result<(), &'static str> {
        let flow = &self.flows[id.0 as usize];
        for &link in self.link_union(flow, true).as_ref() {
            let node = self
                .links
                .get(link.0 as usize)
                .and_then(|l| self.nodes.get(l.source.0 as usize))
                .ok_or("missing SACK reverse link")?;
            if node.kind != NodeKind::Switch {
                continue;
            }
            let port = self
                .switch_states
                .get_mut(node.state_slot as usize)
                .and_then(|s| s.queues.first_mut())
                .ok_or("missing SACK port")?;
            use SwitchLinkControl as Link;
            if matches!(port.pfc, Some(Link::Sack(_))) {
                continue;
            }
            let mut state = SackPort::default();
            match port.pfc.take() {
                None => {}
                Some(Link::Pfc(pfc)) => state.pfc = Some(Box::new(pfc)),
                Some(Link::Int(int)) => state.int = Some(int),
                Some(Link::PfcInt(both)) => {
                    state.pfc = Some(Box::new(both.pfc));
                    state.int = Some(Box::new(both.int));
                }
                Some(Link::Trim(trim)) => state.trim = Some(trim),
                other => {
                    port.pfc = other;
                    return Err("SACK does not support link credits");
                }
            }
            port.pfc = Some(Link::Sack(Box::new(state)));
        }
        Ok(())
    }

    pub fn has_nscc(&self) -> bool {
        let mut i = 0;
        while i < self.host_states.len() {
            if self.host_states[i].nscc().is_some() {
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn has_sack(&self) -> bool {
        let mut i = 0;
        while i < self.host_states.len() {
            if self.host_states[i].tcp_receivers.sack().is_some() {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether a reply can have a row beside it, see [`SackPort::live`].
    pub(crate) fn has_reply_rows(&self) -> bool {
        self.has_sack() || self.has_falcon()
    }

    pub fn has_falcon(&self) -> bool {
        let mut i = 0;
        while i < self.host_states.len() {
            if self.host_states[i].falcon().is_some() {
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn falcon_sender(&self, flow: FlowId) -> Option<&crate::falcon::FalconSender> {
        let descriptor = self.flows.get(flow.0 as usize)?;
        let node = self.nodes.get(descriptor.source.0 as usize)?;
        self.host_states
            .get(node.state_slot as usize)?
            .falcon()?
            .senders
            .get(&flow)
    }

    pub fn sack_sender(&self, flow: FlowId) -> Option<&crate::sack::SackSender> {
        let descriptor = self.flows.get(flow.0 as usize)?;
        let node = self.nodes.get(descriptor.source.0 as usize)?;
        self.host_states
            .get(node.state_slot as usize)?
            .tcp_receivers
            .sack()?
            .senders
            .get(&flow)
    }

    /// Whether a flow has a PLB sender.
    pub fn has_plb(&self) -> bool {
        let Some(plan) = &self.spray else {
            return false;
        };
        let mut i = 0;
        while i < plan.flows.len() {
            if plan.flows[i].plb.is_some() {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Whether the switches choose the way of each packet.
    pub fn has_adaptive(&self) -> bool {
        match &self.spray {
            Some(plan) => plan.adaptive(),
            None => false,
        }
    }

    /// Whether any packet paths are chosen at transmission (spraying or PLB).
    #[inline(always)]
    pub fn has_spray(&self) -> bool {
        self.spray.is_some()
    }
}

fn canonical_stages(generators: usize, slots: usize, occupied: impl FnOnce() -> bool) -> bool {
    slots == 0 || (slots == generators && occupied())
}

#[cfg(test)]
mod tests {
    use super::{
        CollectiveStage, FlowDescriptor, HostPfcState, HostState, LinkId, PacketKind,
        RoceGenerator, RoceReceiverState, StageDependencies,
    };
    use std::collections::VecDeque;

    /// Force inline `FlowDescriptor::packet_priority` to avoid a function call at every
    /// PFC-monitored switch arrival and service decision.
    #[test]
    fn packet_priority_is_force_inlined() {
        let source = include_str!("image.rs");
        assert!(
            source.contains("#[inline(always)]\n    pub const fn packet_priority("),
            "`FlowDescriptor::packet_priority` must be #[inline(always)]"
        );
    }

    /// The congestion-control mode fits in the queue pair's tail padding. Stage records
    /// live separately so each flow pays for its generator only.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn the_queue_pair_mode_costs_no_byte() {
        assert_eq!(std::mem::size_of::<RoceGenerator>(), 224);
        assert_eq!(std::mem::size_of::<super::FlowGeneratorKind>(), 264);
        assert_eq!(std::mem::size_of::<super::FlowGeneratorState>(), 344);
        assert_eq!(std::mem::size_of::<super::RoceCongestionControl>(), 1);
    }

    /// DCQCN pairs keep the derived `Debug` bytes of the struct without the mode field.
    /// A fixed-rate pair appends its mode.
    #[test]
    fn dcqcn_queue_pair_preserves_derived_debug_format() {
        mod expected_dcqcn_debug {
            #[allow(dead_code)]
            #[derive(Debug)]
            pub struct RoceGenerator {
                pub pacer: crate::RocePacer,
                pub controller: crate::DcqcnController,
                pub pacing_timer_payload: crate::PayloadId,
                pub next_psn: u64,
                pub snd_una: u64,
                pub rto_deadline_ns: u64,
                pub rto_ns: u64,
                pub window_bytes: u64,
                pub pacer_armed: bool,
                pub variable_window: bool,
            }
        }
        let roce = RoceGenerator {
            pacer: super::RocePacer {
                first_pacing_time_ns: 1,
                pacing_interval_ns: 2,
                mtu_bytes: 3,
                total_bytes: 4,
            },
            controller: crate::DcqcnController::fixed_rate(1_000),
            pacing_timer_payload: super::PayloadId(6),
            next_psn: 7,
            snd_una: 8,
            rto_deadline_ns: 9,
            rto_ns: 10,
            window_bytes: 11,
            pacer_armed: true,
            variable_window: false,
            congestion_control: super::RoceCongestionControl::Dcqcn,
        };
        let mirror = expected_dcqcn_debug::RoceGenerator {
            pacer: roce.pacer,
            controller: roce.controller,
            pacing_timer_payload: roce.pacing_timer_payload,
            next_psn: roce.next_psn,
            snd_una: roce.snd_una,
            rto_deadline_ns: roce.rto_deadline_ns,
            rto_ns: roce.rto_ns,
            window_bytes: roce.window_bytes,
            pacer_armed: roce.pacer_armed,
            variable_window: roce.variable_window,
        };
        assert_eq!(format!("{roce:#?}"), format!("{mirror:#?}"));
        assert_eq!(format!("{roce:?}"), format!("{mirror:?}"));
        let none = RoceGenerator {
            congestion_control: super::RoceCongestionControl::None,
            ..roce
        };
        let expected = format!("{mirror:?}");
        assert_eq!(
            format!("{none:?}"),
            format!(
                "{}, congestion_control: None }}",
                expected.trim_end_matches(" }")
            )
        );
    }

    #[test]
    fn a_nack_without_a_reason_prints_as_a_roce_ack() {
        let nack = super::RoceSelectiveNackHeader {
            acknowledgment: 5,
            echoed_sent_time_ns: 6,
            acknowledged_bytes: 7,
            ce_echo: true,
            reason: super::RoceNackReason::Missing,
            retransmission: false,
        };
        let ack = super::RoceAckHeader {
            acknowledgment: 5,
            echoed_sent_time_ns: 6,
            acknowledged_bytes: 7,
            ce_echo: true,
        };
        assert_eq!(format!("{nack:?}"), format!("{ack:?}"));
        assert_eq!(format!("{nack:#?}"), format!("{ack:#?}"));
        let trimmed = super::RoceSelectiveNackHeader {
            reason: super::RoceNackReason::Trimmed,
            ..nack
        };
        assert_ne!(format!("{trimmed:?}"), format!("{ack:?}"));
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn roce_queue_pairs_grow_no_per_flow_record() {
        let checks = [
            ("RoceGenerator", std::mem::size_of::<RoceGenerator>(), 224),
            ("FlowDescriptor", std::mem::size_of::<FlowDescriptor>(), 80),
            ("HostState", std::mem::size_of::<HostState>(), 208),
            (
                "RoceReceiverState",
                std::mem::size_of::<RoceReceiverState>(),
                88,
            ),
            ("PacketKind", std::mem::size_of::<PacketKind>(), 32),
        ];
        for (name, size, bound) in checks {
            assert!(
                size <= bound,
                "{name} grew to {size} B, above its {bound} B budget"
            );
        }
    }

    /// The Mellanox-form controller fits 80 B of configuration and 56 B of state into 136 B.
    /// Four flags follow the `u32` stage. Deriving the frozen state from the generator avoids
    /// a fifth flag that would round the controller up to 144 B.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn mellanox_dcqcn_state_fits_its_budgets() {
        let checks = [
            (
                "DcqcnController",
                std::mem::size_of::<super::DcqcnController>(),
                136,
            ),
            ("RoceGenerator", std::mem::size_of::<RoceGenerator>(), 224),
            (
                "RoceReceiverState",
                std::mem::size_of::<RoceReceiverState>(),
                88,
            ),
            (
                "RoceAckHeader",
                std::mem::size_of::<super::RoceAckHeader>(),
                24,
            ),
            ("PacketKind", std::mem::size_of::<PacketKind>(), 32),
        ];
        for (name, size, bound) in checks {
            assert!(
                size <= bound,
                "{name} grew to {size} B, above its {bound} B budget"
            );
        }
    }

    /// A host without link flow control uses only the 8-byte `HostState::pfc` pointer and
    /// makes no allocation for it. Its `Debug` output omits the absent field.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn host_pfc_state_is_one_optional_box() {
        assert_eq!(std::mem::size_of::<Option<Box<HostPfcState>>>(), 8);
        let host = HostState {
            egress_link: LinkId(0),
            queue: VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
            generators: Vec::new(),
            stages: Vec::new(),
            tcp_receivers: super::TcpReceivers::new(),
            roce_receivers: None,
            roce_selective: None,
            swift_receivers: None,
            pfc: None,
            next_origin_seq: 0,
            next_payload_seq: 0,
            sourced_packets: 0,
            departed_packets: 0,
            received_packets: 0,
        };
        assert!(
            !format!("{host:#?}").contains("pfc"),
            "Debug output must omit the PFC field when host-link PFC is disabled"
        );
    }

    /// A gated RoCE stage keeps the queue pair's anchors at zero and its pacer parked.
    /// `CollectiveStage::activated` records release. RoCE adds a `stage_kind` value without
    /// adding fields. Storing join counts in the progress record and reading predecessor
    /// lists from the image keeps that record within 256 B.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn roce_collective_stages_grow_no_stage_record() {
        let checks = [
            (
                "CollectiveStage",
                std::mem::size_of::<CollectiveStage>(),
                136,
            ),
            (
                "Option<CollectiveStage>",
                std::mem::size_of::<Option<CollectiveStage>>(),
                136,
            ),
            (
                "StageDependencies",
                std::mem::size_of::<StageDependencies>(),
                56,
            ),
            (
                "CollectiveProgressRecord",
                std::mem::size_of::<crate::CollectiveProgressRecord>(),
                256,
            ),
        ];
        for (name, size, bound) in checks {
            assert!(
                size <= bound,
                "{name} grew to {size} B, above its {bound} B budget"
            );
        }
    }

    /// Hop-by-hop credit state must fit the existing host, switch, queue and packet budgets.
    /// A host using PFC must omit the absent credit field from its `Debug` output.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn credit_state_preserves_host_and_packet_kind_budgets_and_pfc_debug() {
        assert_eq!(std::mem::size_of::<HostState>(), 208);
        assert_eq!(std::mem::size_of::<super::SwitchState>(), 64);
        assert_eq!(std::mem::size_of::<super::SwitchQueueState>(), 496);
        assert_eq!(std::mem::size_of::<super::PfcQueueState>(), 216);
        assert_eq!(std::mem::size_of::<Option<super::SwitchLinkControl>>(), 216);
        assert_eq!(std::mem::size_of::<PacketKind>(), 32);
        assert_eq!(std::mem::size_of::<super::CreditReturnHeader>(), 16);
        let pfc_host = HostPfcState::default();
        assert!(!format!("{pfc_host:#?}").contains("credit"));
    }
}
