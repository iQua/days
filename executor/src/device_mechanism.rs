//! Transport row codecs and plain-kernel checks shared by Metal and CUDA.
//!
//! Both device backends use the same 43-word generator row and the same 7-word per-flow receiver
//! row in the transport plane, so the host packing and readback of transport state live here once.
//! The word layout is mirrored by `cuda_kernels.cu` and `metal_kernels.metal`.
//!
//! A RoCE generator uses words `12..=15` for pacing, `16..=17` for sequence numbers and
//! `20..=35` for the Mellanox-form DCQCN controller. The receiver row points to the queue
//! pair's receiver state. Words `4..=6` stay zero for the TCP receive-range compaction pass.

pub(crate) use crate::kernel_modules::{
    MECHANISM_ADAPTIVE, MECHANISM_BBR, MECHANISM_CREDIT, MECHANISM_FALCON, MECHANISM_HPCC,
    MECHANISM_MARK_AT_DEPARTURE, MECHANISM_NSCC, MECHANISM_PLB, MECHANISM_ROCE_SELECTIVE,
    MECHANISM_SPRAY, MECHANISM_SWIFT, MECHANISM_TCP_SACK, MECHANISM_TRIM,
};
use crate::tcp::{TcpCubic, TcpReno};
use crate::{FlowGeneratorKind, PacketKind, SimulationImage, TcpCongestionControl, TcpPhase};

/// A host or switch has PFC state, or the image contains a resident PFC frame.
pub(crate) const MECHANISM_PFC: u64 = 4;
/// The image contains a RoCE queue-pair generator, receiver, packet or pacing token.
/// Host-link PFC independently sets [`MECHANISM_PFC`].
pub(crate) const MECHANISM_ROCE: u64 = 8;
/// A host has a collective or compute stage. Stage tables keep their shape for the whole run.
/// Even a compute-only image needs the mechanisms build to dispatch its stage timers.
pub(crate) const MECHANISM_STAGES: u64 = 16;
/// A switch queue uses ECN step or ramp marking (`crate::ecn_ramp`). The plain build uses
/// TailDrop alone. Queue policies are fixed for the run.
pub(crate) const MECHANISM_ECN: u64 = 32;
/// DCTCP observes every advancing ACK, including on a path with no marking queue.
pub(crate) const MECHANISM_DCTCP: u64 = 128;
/// The round kernel reported by both device backends. The mechanisms kernel has
/// separate builds for PFC and credit, which cannot occur in the same image.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RoundKernel {
    /// No optional mechanisms compiled in.
    Plain,
    /// Optional transport mechanisms and the image's link control compiled in.
    Mechanisms,
}

impl RoundKernel {
    /// The mechanisms build if and only if the image holds any mechanism state (`mechanism_flags`).
    pub fn for_image(image: &SimulationImage) -> Self {
        Self::from_flags(mechanism_flags(image))
    }

    pub(crate) fn from_flags(flags: u64) -> Self {
        if flags == 0 {
            Self::Plain
        } else {
            Self::Mechanisms
        }
    }
}

/// Derives the mechanism flags from the image for host-side kernel selection.
/// The flags occupy no device storage.
pub(crate) fn mechanism_flags(image: &SimulationImage) -> u64 {
    // Classify link control during the existing host, packet and queue walks.
    // Separate presence checks would scan the whole image again on plain runs.
    let mut flags = 0;
    for state in &image.host_states {
        if let Some(table) = state.tcp_receivers.sack() {
            flags |= MECHANISM_TCP_SACK;
            if table.bbr.is_some() {
                flags |= MECHANISM_BBR;
            }
        }
        if let Some(control) = state.pfc.as_deref() {
            if control.has_credit() {
                flags |= MECHANISM_CREDIT;
            } else if control.is_pfc() {
                flags |= MECHANISM_PFC;
            }
            if control.hpcc_state().is_some() {
                flags |= MECHANISM_HPCC;
            }
        }
        // Stage presence takes one length check per host in the same pass.
        if !state.stages.is_empty() {
            flags |= MECHANISM_STAGES;
        }
        if state.roce_receivers.is_some() {
            flags |= MECHANISM_ROCE;
        }
        if state.roce_selective.is_some() {
            flags |= MECHANISM_ROCE | MECHANISM_ROCE_SELECTIVE;
            if state.nscc().is_some() {
                flags |= MECHANISM_NSCC;
            }
        }
        if let Some(swift) = &state.swift_receivers {
            if swift.falcon.is_none() || !swift.receivers.is_empty() {
                flags |= MECHANISM_SWIFT;
            }
            if swift.falcon.is_some() {
                flags |= MECHANISM_FALCON;
            }
        }
        for generator in &state.generators {
            match generator.kind {
                FlowGeneratorKind::Roce(_) => flags |= MECHANISM_ROCE,
                FlowGeneratorKind::Swift(_) => flags |= MECHANISM_SWIFT,
                FlowGeneratorKind::Falcon(_) => flags |= MECHANISM_FALCON,
                FlowGeneratorKind::Hpcc(_) => flags |= MECHANISM_ROCE | MECHANISM_HPCC,
                FlowGeneratorKind::Tcp(crate::TcpGenerator {
                    control: TcpCongestionControl::Dctcp(..),
                    ..
                }) => flags |= MECHANISM_DCTCP,
                FlowGeneratorKind::Constant(_) | FlowGeneratorKind::Tcp(_) => {}
            }
        }
    }
    for packet in &image.initial_packets {
        flags |= match packet.kind {
            PacketKind::Pfc(_) => MECHANISM_PFC,
            PacketKind::CreditReturn(_) => MECHANISM_CREDIT,
            PacketKind::RoceData(_)
            | PacketKind::RoceAck(_)
            | PacketKind::RoceNack(_)
            | PacketKind::RocePacingTimer => MECHANISM_ROCE,
            PacketKind::RoceSelectiveAck(_) | PacketKind::RoceSelectiveNack(_) => {
                MECHANISM_ROCE | MECHANISM_ROCE_SELECTIVE
            }
            PacketKind::SwiftData(_)
            | PacketKind::SwiftAck(_)
            | PacketKind::SwiftNack(_)
            | PacketKind::SwiftResourceNack(_)
            | PacketKind::SwiftPacingTimer
            | PacketKind::SwiftDrainTimer => MECHANISM_SWIFT,
            PacketKind::HpccData(_)
            | PacketKind::HpccAck(_)
            | PacketKind::HpccNack(_)
            | PacketKind::HpccPacingTimer => MECHANISM_ROCE | MECHANISM_HPCC,
            PacketKind::RoceTrimmed(_) => {
                MECHANISM_ROCE | MECHANISM_ROCE_SELECTIVE | MECHANISM_TRIM
            }
            PacketKind::RoceNsccAck(_) => {
                MECHANISM_ROCE | MECHANISM_ROCE_SELECTIVE | MECHANISM_NSCC
            }
            PacketKind::TcpSackAck(_) => MECHANISM_TCP_SACK,
            PacketKind::FalconData(_)
            | PacketKind::FalconAck(_)
            | PacketKind::FalconExtendedAck(_)
            | PacketKind::FalconNack(_)
            | PacketKind::FalconPacingTimer
            | PacketKind::FalconAckTimer => MECHANISM_FALCON,
            PacketKind::TcpPacingTimer => MECHANISM_BBR,
            // The host's stage table already sets `MECHANISM_STAGES` for a stage notification.
            PacketKind::StageNotify => 0,
            PacketKind::Data
            | PacketKind::Feedback
            | PacketKind::TcpData(_)
            | PacketKind::TcpAck(_) => 0,
        };
    }
    for queue in image.switch_states.iter().flat_map(|state| &state.queues) {
        flags |= match &queue.pfc {
            // The hosts say whose rows the port holds: those of TCP or of Falcon.
            Some(crate::SwitchLinkControl::Sack(port)) => {
                (if port.pfc.is_some() { MECHANISM_PFC } else { 0 })
                    | if port.int.is_some() {
                        MECHANISM_HPCC
                    } else {
                        0
                    }
                    | if port.trim.is_some() {
                        MECHANISM_TRIM
                    } else {
                        0
                    }
            }
            Some(crate::SwitchLinkControl::Trim(_)) => MECHANISM_TRIM,
            Some(crate::SwitchLinkControl::Pfc(_)) => MECHANISM_PFC,
            Some(crate::SwitchLinkControl::Credit(_)) => MECHANISM_CREDIT,
            Some(crate::SwitchLinkControl::Int(_)) => MECHANISM_HPCC,
            Some(crate::SwitchLinkControl::PfcInt(_)) => MECHANISM_PFC | MECHANISM_HPCC,
            Some(crate::SwitchLinkControl::CreditInt(_)) => MECHANISM_CREDIT | MECHANISM_HPCC,
            None => 0,
        };
        flags |= match queue.drop_mark {
            crate::DropMarkPolicy::EcnRampAtDeparture(_) => {
                MECHANISM_ECN | MECHANISM_MARK_AT_DEPARTURE
            }
            crate::DropMarkPolicy::EcnRamp(_) => MECHANISM_ECN,
            crate::DropMarkPolicy::TailDrop => 0,
        };
    }
    if image.spray.is_some() {
        flags |= MECHANISM_SPRAY;
        if image.has_plb() {
            flags |= MECHANISM_PLB;
        }
        if image.has_adaptive() {
            flags |= MECHANISM_ADAPTIVE;
        }
    }
    flags
}

// Generator kinds 2 and 3 are reserved.
/// Generator kind of a RoCE queue pair.
pub(crate) const GENERATOR_KIND_ROCE: u64 = 4;
/// Generator kind of a Swift delay-based RoCE queue pair.
pub(crate) const GENERATOR_KIND_SWIFT: u64 = 5;
/// Generator kind of an HPCC queue pair.
pub(crate) const GENERATOR_KIND_HPCC: u64 = crate::device_hpcc::GENERATOR_KIND_HPCC;

// Word layout shared by both device plans and kernels; `plan_check_word_indices_match_both_kernels`
// pins each against `cuda_kernels.cu` and `metal_kernels.metal`.
const PLAN_NONE: u64 = u64::MAX;
const G_VALID: usize = 0;
const G_OWNER: usize = 1;
const G_KIND: usize = 11;
const G_CONTROL: usize = 31;
const PLAN_GENERATOR_WORDS: usize = 43;
const PLAN_NODE_WORDS: usize = 11;
const N_SERVICE_VALID: usize = 4;
const PLAN_FLOW_WORDS: usize = 6;
const PLAN_QUEUE_META_WORDS: usize = 5;
const PLAN_ARENA_META_WORDS: usize = 4;
const PLAN_TCP_RECEIVER_WORDS: usize = 7;
const PK_KIND: usize = 10;
const PK_KIND_MASK: u64 = !(1_u64 << 63);
const PFC_PACKET: u64 = 4;
// Packet kinds 5 and 6 are reserved.
const ROCE_DATA_PACKET: u64 = 7;
const ROCE_ACK_PACKET: u64 = 8;
const ROCE_NACK_PACKET: u64 = 9;
const ROCE_PACING_TIMER_PACKET: u64 = 10;
/// Stage notification (`PacketKind::StageNotify`).
const STAGE_NOTIFY_PACKET: u64 = 11;
/// Hop-by-hop credit return (`PacketKind::CreditReturn`).
const CREDIT_RETURN_PACKET: u64 = 12;
const ROCE_SELECTIVE_ACK_PACKET: u64 = 13;
const ROCE_SELECTIVE_NACK_PACKET: u64 = 14;
const ROCE_NSCC_ACK_PACKET: u64 = 26;
const SWIFT_DATA_PACKET: u64 = 15;
const SWIFT_ACK_PACKET: u64 = 16;
const SWIFT_NACK_PACKET: u64 = 17;
const SWIFT_RESOURCE_NACK_PACKET: u64 = 18;
const SWIFT_PACING_TIMER_PACKET: u64 = 19;
const SWIFT_DRAIN_TIMER_PACKET: u64 = 20;
const HPCC_DATA_PACKET: u64 = crate::device_hpcc::HPCC_DATA_PACKET;
const HPCC_ACK_PACKET: u64 = crate::device_hpcc::HPCC_ACK_PACKET;
const HPCC_NACK_PACKET: u64 = crate::device_hpcc::HPCC_NACK_PACKET;
const HPCC_PACING_TIMER_PACKET: u64 = crate::device_hpcc::HPCC_PACING_TIMER_PACKET;

/// The planes of one uploaded device plan that the plain-kernel check reads, in the word layout
/// both device backends share (`cuda_kernels.cu` and `metal_kernels.metal`). Each backend fills it
/// from its own plan, reading its own params indices.
pub(crate) struct UploadedPlan<'a> {
    /// Raw `params[P_PFC_OFFSET]`. This is `NONE` without link control, an untagged PFC offset
    /// or a credit offset with bit 63 set.
    pub(crate) pfc_offset: u64,
    /// `params[P_TCP_RECEIVER_OFFSET]`: the per-flow receiver rows in `tcp_state`, or `NONE`.
    pub(crate) receiver_offset: u64,
    /// `params[P_ROCE_OFFSET]`: the RoCE receiver region in `tcp_state`, or `NONE` without
    /// queue-pair receivers.
    pub(crate) roce_offset: u64,
    /// `params[P_STAGE_OFFSET]` holds the stage offset in `tcp_state` or `NONE` without stages.
    pub(crate) stage_offset: u64,
    /// `params[P_SPRAY_OFFSET]` holds the spray offset in `tcp_state` or `NONE` without spraying.
    pub(crate) spray_offset: u64,
    /// `params[P_HPCC_OFFSET]` holds the HPCC region offset in `tcp_state` or `NONE` without HPCC.
    pub(crate) hpcc_offset: u64,
    pub(crate) node_count: usize,
    pub(crate) flow_count: usize,
    pub(crate) node_state: &'a [u64],
    pub(crate) generators: &'a [u64],
    pub(crate) flows: &'a [u64],
    pub(crate) fel_meta: &'a [u64],
    pub(crate) fel_records: &'a [u64],
    pub(crate) queue_meta: &'a [u64],
    pub(crate) queue_records: &'a [u64],
    pub(crate) in_service: &'a [u64],
    pub(crate) stream_state: &'a [u64],
    pub(crate) stream_records: &'a [u64],
    /// Stream layout: channel streams, then one service stream per LP, then one generator stream
    /// per flow. `stream_count` is zero when streams are disabled.
    pub(crate) stream_count: usize,
    pub(crate) service_stream_base: usize,
    pub(crate) generator_stream_base: usize,
    pub(crate) tcp_state: &'a [u64],
}

/// Why the plain round kernel may not run an uploaded plan.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlainKernelRefusal {
    /// The plain kernel lacks the stage pass needed to release gated stages and handle
    /// compute timers.
    StageRegion,
    /// The plan carries a PFC or credit region.
    PfcRegion,
    /// The plan carries a RoCE receiver region.
    RoceRegion,
    /// The plan carries a per-packet spraying region.
    SprayRegion,
    /// The plan carries an HPCC INT/history region.
    HpccRegion,
    /// A TCP generator needs the DCTCP observation window.
    DctcpGenerator { flow: u64, owner: u64 },
    /// A TCP receiver must echo CE on its ACKs.
    DctcpReceiver { flow: u64, target: u64 },
    /// A valid generator row is a RoCE queue pair.
    RoceGenerator { flow: u64, owner: u64 },
    /// A valid generator row is an HPCC queue pair.
    HpccGenerator { flow: u64, owner: u64 },
    /// A flow's receiver row carries the RoCE queue-pair receiver marker.
    RoceReceiver { flow: u64, target: u64 },
    /// A valid generator row is a Swift delay-based RoCE queue pair.
    SwiftGenerator { flow: u64, owner: u64 },
    /// A flow's receiver row carries the Swift receiver marker.
    SwiftReceiver { flow: u64, target: u64 },
    /// A live row carries an invalid tag or a metadata index points outside its plane.
    MalformedPlan,
    /// A live packet requires a transition omitted from the plain kernel.
    MechanismPacket {
        arena: PlanArena,
        lp: Option<u64>,
        kind: u64,
    },
}

/// The plan arenas whose live records the check walks.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PlanArena {
    FallbackHeap,
    ChannelStream,
    GeneratorStream,
    Queue,
    InService,
}

impl PlainKernelRefusal {
    /// The LP the refusal concerns, where there is one.
    pub(crate) fn node(self) -> Option<crate::NodeId> {
        match self {
            Self::StageRegion
            | Self::PfcRegion
            | Self::RoceRegion
            | Self::SprayRegion
            | Self::HpccRegion
            | Self::MalformedPlan => None,
            Self::DctcpGenerator { owner, .. }
            | Self::RoceGenerator { owner, .. }
            | Self::SwiftGenerator { owner, .. }
            | Self::HpccGenerator { owner, .. } => Some(crate::NodeId(owner)),
            Self::DctcpReceiver { target, .. }
            | Self::RoceReceiver { target, .. }
            | Self::SwiftReceiver { target, .. } => Some(crate::NodeId(target)),
            Self::MechanismPacket { lp, .. } => lp.map(crate::NodeId),
        }
    }
}

/// Checks the encoded plan before launching the plain round kernel.
///
/// [`RoundKernel::for_image`] selects a kernel from the input image. This independent check
/// reads the uploaded words, so it can also catch a misencoded tag or an unexpected region.
/// It returns the first refusal in scan order.
///
/// 1. A stage region would need the stage pass to release gated stages and handle compute timers.
/// 2. Any `P_PFC_OFFSET` other than `NONE` denotes a link-control region, including a tagged
///    credit offset. Both forms require the mechanisms kernel.
/// 3. A RoCE region would need queue-pair receiver handling.
/// 4. A DCTCP or queue-pair generator or receiver needs mechanism transitions.
///    Generator rows are checked first, then receiver rows, each in flow order.
/// 5. A live PFC frame, RoCE packet or pacing token, stage notification or credit return
///    requires mechanism dispatch. The scan masks the ECN bit and checks the fallback heaps,
///    channel and generator streams, queues and valid in-service records in that order.
///
/// The plain kernel cannot introduce these regions, change the generator and receiver types
/// or create these packet kinds. Free slots may contain stale records, so only live entries
/// count. ECN policy is checked separately by image selection.
pub(crate) fn plain_round_kernel_refusal(plan: &UploadedPlan<'_>) -> Option<PlainKernelRefusal> {
    // A plan whose metas point outside its planes cannot be checked; refuse it rather than accept.
    scan_uploaded_plan(plan).unwrap_or(Some(PlainKernelRefusal::MalformedPlan))
}

/// A meta or row index that points outside its plane.
struct OutsidePlane;

fn scan_uploaded_plan(plan: &UploadedPlan<'_>) -> Result<Option<PlainKernelRefusal>, OutsidePlane> {
    use crate::device_event_record::{
        EVENT_WORDS, StoredEventClass, decode_event_record, stored_event_words,
    };

    if plan.stage_offset != PLAN_NONE {
        return Ok(Some(PlainKernelRefusal::StageRegion));
    }
    if plan.pfc_offset != PLAN_NONE {
        return Ok(Some(PlainKernelRefusal::PfcRegion));
    }
    if plan.roce_offset != PLAN_NONE {
        return Ok(Some(PlainKernelRefusal::RoceRegion));
    }
    if plan.spray_offset != PLAN_NONE {
        return Ok(Some(PlainKernelRefusal::SprayRegion));
    }
    if plan.hpcc_offset != PLAN_NONE {
        return Ok(Some(PlainKernelRefusal::HpccRegion));
    }
    for flow in 0..plan.flow_count {
        let row = words(
            plan.generators,
            flow * PLAN_GENERATOR_WORDS,
            PLAN_GENERATOR_WORDS,
        )?;
        if row[G_VALID] != 0
            && row[G_KIND] == 1
            && row[G_CONTROL] == 0
            && row[G_CONTROL + CTL_DCTCP_ALPHA] != 0
        {
            return Ok(Some(PlainKernelRefusal::DctcpGenerator {
                flow: flow as u64,
                owner: row[G_OWNER],
            }));
        }
        if row[G_VALID] != 0 && matches!(row[G_KIND], 2 | 3) {
            return Ok(Some(PlainKernelRefusal::MalformedPlan));
        }
        if row[G_VALID] != 0 && row[G_KIND] == GENERATOR_KIND_ROCE {
            return Ok(Some(PlainKernelRefusal::RoceGenerator {
                flow: flow as u64,
                owner: row[G_OWNER],
            }));
        }
        if row[G_VALID] != 0 && row[G_KIND] == GENERATOR_KIND_SWIFT {
            return Ok(Some(PlainKernelRefusal::SwiftGenerator {
                flow: flow as u64,
                owner: row[G_OWNER],
            }));
        }
        if row[G_VALID] != 0 && row[G_KIND] == GENERATOR_KIND_HPCC {
            return Ok(Some(PlainKernelRefusal::HpccGenerator {
                flow: flow as u64,
                owner: row[G_OWNER],
            }));
        }
    }
    if plan.receiver_offset != PLAN_NONE {
        for flow in 0..plan.flow_count {
            let row = add(
                plan.receiver_offset,
                (flow * PLAN_TCP_RECEIVER_WORDS) as u64,
            )?;
            let marker = words(plan.tcp_state, row as usize, 1)?[0];
            if marker == DCTCP_RECEIVER_MARKER {
                return Ok(Some(PlainKernelRefusal::DctcpReceiver {
                    flow: flow as u64,
                    target: flow_word(plan, flow, 1)?,
                }));
            }
            if marker == ROCE_RECEIVER_MARKER || marker == ROCE_SELECTIVE_RECEIVER_MARKER {
                return Ok(Some(PlainKernelRefusal::RoceReceiver {
                    flow: flow as u64,
                    target: flow_word(plan, flow, 1)?,
                }));
            }
            if marker == SWIFT_RECEIVER_MARKER {
                return Ok(Some(PlainKernelRefusal::SwiftReceiver {
                    flow: flow as u64,
                    target: flow_word(plan, flow, 1)?,
                }));
            }
            // Only an empty row or a TCP receiver is valid in a plain plan.
            if marker > 1 {
                return Ok(Some(PlainKernelRefusal::MalformedPlan));
            }
        }
    }

    let refuse = |arena, lp, packet_kind: u64| {
        let kind = packet_kind & PK_KIND_MASK;
        if matches!(kind, 5 | 6) {
            return Some(PlainKernelRefusal::MalformedPlan);
        }
        matches!(
            kind,
            PFC_PACKET
                | ROCE_DATA_PACKET
                | ROCE_ACK_PACKET
                | ROCE_NACK_PACKET
                | ROCE_PACING_TIMER_PACKET
                | STAGE_NOTIFY_PACKET
                | CREDIT_RETURN_PACKET
                | ROCE_SELECTIVE_ACK_PACKET
                | ROCE_SELECTIVE_NACK_PACKET
                | ROCE_NSCC_ACK_PACKET
                | SWIFT_DATA_PACKET
                | SWIFT_ACK_PACKET
                | SWIFT_NACK_PACKET
                | SWIFT_RESOURCE_NACK_PACKET
                | SWIFT_PACING_TIMER_PACKET
                | SWIFT_DRAIN_TIMER_PACKET
                | HPCC_DATA_PACKET
                | HPCC_ACK_PACKET
                | HPCC_NACK_PACKET
                | HPCC_PACING_TIMER_PACKET
        )
        .then_some(PlainKernelRefusal::MechanismPacket { arena, lp, kind })
    };
    // The fallback heap: each LP's records occupy `offset..offset + count`.
    for lp in 0..plan.node_count {
        let meta = words(
            plan.fel_meta,
            lp * PLAN_ARENA_META_WORDS,
            PLAN_ARENA_META_WORDS,
        )?;
        for slot in meta[0]..add(meta[0], meta[3])? {
            let record = words(plan.fel_records, index(slot, EVENT_WORDS)?, EVENT_WORDS)?;
            if let Some(refusal) = refuse(PlanArena::FallbackHeap, Some(lp as u64), record[PK_KIND])
            {
                return Ok(Some(refusal));
            }
        }
    }
    // Channel and generator streams: rings of encoded records at word offset `meta[0]`, decoded as
    // the readback decodes them. Service streams carry no packet kind: TX_COMPLETE hydrates from
    // `in_service`, checked below.
    for stream in 0..plan.stream_count {
        let (class, arena, flow) = if stream < plan.service_stream_base {
            (StoredEventClass::Channel, PlanArena::ChannelStream, None)
        } else if stream < plan.generator_stream_base {
            continue;
        } else {
            let flow = stream - plan.generator_stream_base;
            (
                StoredEventClass::Generator,
                PlanArena::GeneratorStream,
                Some(flow),
            )
        };
        let lp = flow.map(|flow| flow_word(plan, flow, 0)).transpose()?;
        let meta = words(
            plan.stream_state,
            stream * PLAN_ARENA_META_WORDS,
            PLAN_ARENA_META_WORDS,
        )?;
        let (source, capacity, head, count) = (meta[0], meta[1].max(1), meta[2], meta[3]);
        let record_words = stored_event_words(class);
        for live in 0..count {
            let physical = add(head, live)? % capacity;
            let start = add(source, index(physical, record_words)? as u64)?;
            let encoded = words(plan.stream_records, start as usize, record_words)?;
            let record = decode_event_record(
                encoded,
                class,
                lp.unwrap_or(0),
                flow.map(|flow| flow as u64),
                None,
            );
            if let Some(refusal) = refuse(arena, lp, record[PK_KIND]) {
                return Ok(Some(refusal));
            }
        }
    }
    // Queues: each LP's ring of full records.
    for lp in 0..plan.node_count {
        let meta = words(
            plan.queue_meta,
            lp * PLAN_QUEUE_META_WORDS,
            PLAN_QUEUE_META_WORDS,
        )?;
        let (offset, capacity, head, count) = (meta[0], meta[1].max(1), meta[2], meta[3]);
        for live in 0..count {
            let slot = add(offset, add(head, live)? % capacity)?;
            let record = words(plan.queue_records, index(slot, EVENT_WORDS)?, EVENT_WORDS)?;
            if let Some(refusal) = refuse(PlanArena::Queue, Some(lp as u64), record[PK_KIND]) {
                return Ok(Some(refusal));
            }
        }
    }
    // In-service rows, live while the LP's service is valid.
    for lp in 0..plan.node_count {
        if words(plan.node_state, lp * PLAN_NODE_WORDS + N_SERVICE_VALID, 1)?[0] == 0 {
            continue;
        }
        let record = words(plan.in_service, lp * EVENT_WORDS, EVENT_WORDS)?;
        if let Some(refusal) = refuse(PlanArena::InService, Some(lp as u64), record[PK_KIND]) {
            return Ok(Some(refusal));
        }
    }
    Ok(None)
}

/// `plane[start..start + len]`, or [`OutsidePlane`].
fn words(plane: &[u64], start: usize, len: usize) -> Result<&[u64], OutsidePlane> {
    start
        .checked_add(len)
        .and_then(|end| plane.get(start..end))
        .ok_or(OutsidePlane)
}

fn add(left: u64, right: u64) -> Result<u64, OutsidePlane> {
    left.checked_add(right).ok_or(OutsidePlane)
}

/// The word offset of record `slot` of `record_words` words.
fn index(slot: u64, record_words: usize) -> Result<usize, OutsidePlane> {
    usize::try_from(slot)
        .ok()
        .and_then(|slot| slot.checked_mul(record_words))
        .ok_or(OutsidePlane)
}

fn flow_word(plan: &UploadedPlan<'_>, flow: usize, word: usize) -> Result<u64, OutsidePlane> {
    Ok(words(plan.flows, flow * PLAN_FLOW_WORDS + word, 1)?[0])
}

// TCP uses the same 12-word controller in both plans. Word 0 holds zero for the Reno
// family or CUBIC's estimate plus one. In a Reno row the four spare words form the
// DCTCP observation window. Alpha plus one distinguishes a decayed estimate from Reno.
const CTL_DCTCP_ALPHA: usize = 8;
const CTL_DCTCP_WINDOW_END: usize = 9;
const CTL_DCTCP_BYTES_ACKED: usize = 10;
const CTL_DCTCP_BYTES_MARKED: usize = 11;
pub(crate) const DCTCP_RECEIVER_MARKER: u64 = 5;

pub(crate) fn encode_tcp_control(control: TcpCongestionControl, words: &mut [u64]) {
    words.fill(0);
    match control {
        TcpCongestionControl::Reno(state) | TcpCongestionControl::Dctcp(state, _) => {
            words[0] = 0;
            words[1] = state.mss_bytes;
            words[2] = state.cwnd_bytes;
            words[3] = state.ssthresh_bytes;
            words[4] = state.phase as u64;
            words[5] = state.duplicate_acks;
            words[6] = state.recovery_high_sequence;
            words[7] = state.ca_credit;
            if let TcpCongestionControl::Dctcp(_, window) = control {
                words[CTL_DCTCP_ALPHA] = window.alpha + 1;
                words[CTL_DCTCP_WINDOW_END] = window.window_end;
                words[CTL_DCTCP_BYTES_ACKED] = window.bytes_acked;
                words[CTL_DCTCP_BYTES_MARKED] = window.bytes_marked;
            }
        }
        TcpCongestionControl::Cubic(state) => {
            // Zero identifies the Reno family. The bounded CUBIC estimate plus one
            // retains the 12-word controller and 43-word generator stride.
            words[0] = state.w_est_scaled + 1;
            words[1] = state.mss_bytes;
            words[2] = state.cwnd_scaled;
            words[3] = state.ssthresh_scaled;
            words[4] = state.phase as u64;
            words[5] = state.duplicate_acks;
            words[6] = state.recovery_high_sequence;
            words[7] = state.w_max_scaled;
            words[8] = state.w_last_max_scaled;
            words[9] = state.epoch_start_ns;
            words[10] = state.srtt_ns;
            words[11] = state.k_ns;
        }
    }
}

pub(crate) fn decode_tcp_control(words: &[u64], phase: TcpPhase) -> Option<TcpCongestionControl> {
    match words[0] {
        0 => {
            let state = TcpReno {
                mss_bytes: words[1],
                cwnd_bytes: words[2],
                ssthresh_bytes: words[3],
                phase,
                duplicate_acks: words[5],
                recovery_high_sequence: words[6],
                ca_credit: words[7],
            };
            match words[CTL_DCTCP_ALPHA] {
                0 => Some(TcpCongestionControl::Reno(state)),
                tag if tag - 1 <= crate::DCTCP_SCALE => Some(TcpCongestionControl::Dctcp(
                    state,
                    crate::DctcpWindow {
                        alpha: tag - 1,
                        window_end: words[CTL_DCTCP_WINDOW_END],
                        bytes_acked: words[CTL_DCTCP_BYTES_ACKED],
                        bytes_marked: words[CTL_DCTCP_BYTES_MARKED],
                    },
                )),
                _ => None,
            }
        }
        tag if tag - 1 <= crate::tcp::CUBIC_MAX_WINDOW_SCALED => {
            Some(TcpCongestionControl::Cubic(TcpCubic {
                mss_bytes: words[1],
                cwnd_scaled: words[2],
                ssthresh_scaled: words[3],
                phase,
                duplicate_acks: words[5],
                recovery_high_sequence: words[6],
                w_max_scaled: words[7],
                w_last_max_scaled: words[8],
                w_est_scaled: tag - 1,
                epoch_start_ns: words[9],
                srtt_ns: words[10],
                k_ns: words[11],
            }))
        }
        _ => None,
    }
}

const G_RATE_FIRST: usize = 12;
const G_RATE_INTERVAL: usize = 13;
const G_RATE_PACKET_SIZE: usize = 14;
const G_RATE_TOTAL: usize = 15;
// The Mellanox-form DCQCN controller occupies words 20 through 35 of a RoCE row.
// Words 20 through 28 hold configuration. Word 28 packs the fast-recovery count in its low
// 32 bits and the target clamp in bit 32. Words 29 through 35 hold mutable state. Word 35
// packs the stage in its low 32 bits, then one bit each for `armed`, `alpha_pending`,
// `decrease_pending` and `increase_armed`. The initial rate stays in the host image.
pub(crate) const G_DCQCN_MIN_RATE: usize = 20;
const G_DCQCN_MAX_RATE: usize = 21;
const G_DCQCN_ADDITIVE_RATE: usize = 22;
const G_DCQCN_HYPER_RATE: usize = 23;
const G_DCQCN_G: usize = 24;
const G_DCQCN_ALPHA_INTERVAL: usize = 25;
const G_DCQCN_DECREASE_INTERVAL: usize = 26;
const G_DCQCN_INCREASE_INTERVAL: usize = 27;
const G_DCQCN_STEPS_CLAMP: usize = 28;
const G_DCQCN_ALPHA: usize = 29;
const G_DCQCN_CURRENT_RATE: usize = 30;
const G_DCQCN_TARGET_RATE: usize = 31;
const G_DCQCN_NEXT_ALPHA: usize = 32;
const G_DCQCN_NEXT_DECREASE: usize = 33;
const G_DCQCN_NEXT_INCREASE: usize = 34;
const G_DCQCN_STATE: usize = 35;
const DCQCN_CLAMP_BIT: u64 = 1 << 32;
const DCQCN_ARMED_BIT: u64 = 1 << 32;
const DCQCN_ALPHA_PENDING_BIT: u64 = 1 << 33;
const DCQCN_DECREASE_PENDING_BIT: u64 = 1 << 34;
const DCQCN_INCREASE_ARMED_BIT: u64 = 1 << 35;

fn encode_dcqcn_controller(controller: &crate::DcqcnController, row: &mut [u64]) {
    let config = controller.config;
    row[G_DCQCN_MIN_RATE] = config.minimum_rate_bps;
    row[G_DCQCN_MAX_RATE] = config.maximum_rate_bps;
    row[G_DCQCN_ADDITIVE_RATE] = config.additive_rate_bps;
    row[G_DCQCN_HYPER_RATE] = config.hyper_rate_bps;
    row[G_DCQCN_G] = config.g_q63;
    row[G_DCQCN_ALPHA_INTERVAL] = config.alpha_interval_ns;
    row[G_DCQCN_DECREASE_INTERVAL] = config.decrease_interval_ns;
    row[G_DCQCN_INCREASE_INTERVAL] = config.increase_interval_ns;
    row[G_DCQCN_STEPS_CLAMP] = u64::from(config.fast_recovery_steps)
        | if config.clamp_target_rate {
            DCQCN_CLAMP_BIT
        } else {
            0
        };
    row[G_DCQCN_ALPHA] = controller.alpha_q63;
    row[G_DCQCN_CURRENT_RATE] = controller.current_rate_bps;
    row[G_DCQCN_TARGET_RATE] = controller.target_rate_bps;
    row[G_DCQCN_NEXT_ALPHA] = controller.next_alpha_ns;
    row[G_DCQCN_NEXT_DECREASE] = controller.next_decrease_ns;
    row[G_DCQCN_NEXT_INCREASE] = controller.next_increase_ns;
    let bit = |flag: bool, bit: u64| if flag { bit } else { 0 };
    row[G_DCQCN_STATE] = u64::from(controller.stage)
        | bit(controller.armed, DCQCN_ARMED_BIT)
        | bit(controller.alpha_pending, DCQCN_ALPHA_PENDING_BIT)
        | bit(controller.decrease_pending, DCQCN_DECREASE_PENDING_BIT)
        | bit(controller.increase_armed, DCQCN_INCREASE_ARMED_BIT);
    row[36..40].fill(0);
}

/// The controller words no device transition writes: its configuration.
const CONTROLLER_IMMUTABLE: [usize; 9] = [
    G_DCQCN_MIN_RATE,
    G_DCQCN_MAX_RATE,
    G_DCQCN_ADDITIVE_RATE,
    G_DCQCN_HYPER_RATE,
    G_DCQCN_G,
    G_DCQCN_ALPHA_INTERVAL,
    G_DCQCN_DECREASE_INTERVAL,
    G_DCQCN_INCREASE_INTERVAL,
    G_DCQCN_STEPS_CLAMP,
];

/// Restore the controller state. The caller checks the immutable configuration.
fn decode_dcqcn_controller(
    row: &[u64],
    controller: &mut crate::DcqcnController,
) -> Result<(), &'static str> {
    let state = row[G_DCQCN_STATE];
    if state >> 36 != 0 {
        return Err("RoCE generator row carries unknown controller state bits");
    }
    controller.alpha_q63 = row[G_DCQCN_ALPHA];
    controller.current_rate_bps = row[G_DCQCN_CURRENT_RATE];
    controller.target_rate_bps = row[G_DCQCN_TARGET_RATE];
    controller.next_alpha_ns = row[G_DCQCN_NEXT_ALPHA];
    controller.next_decrease_ns = row[G_DCQCN_NEXT_DECREASE];
    controller.next_increase_ns = row[G_DCQCN_NEXT_INCREASE];
    controller.stage = state as u32;
    controller.armed = state & DCQCN_ARMED_BIT != 0;
    controller.alpha_pending = state & DCQCN_ALPHA_PENDING_BIT != 0;
    controller.decrease_pending = state & DCQCN_DECREASE_PENDING_BIT != 0;
    controller.increase_armed = state & DCQCN_INCREASE_ARMED_BIT != 0;
    controller.validate_state()
}

fn flag_word(word: u64) -> Result<bool, &'static str> {
    match word {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err("generator row carries a non-boolean flag"),
    }
}

// A RoCE generator stores its pacing token in word 6 (`G_PAYLOAD`). Words 12 through 15 hold
// the time of the last frame (or of the start), the interval, MTU and total bytes. Words 16 and 17 hold the sender's PSNs.
// Words 20 through 35 store the DCQCN controller.
// Words 36 and 37 hold the window size and the variable-window flag. Both are immutable.
pub(crate) const G_ROCE_NEXT_PSN: usize = 16;
pub(crate) const G_ROCE_SND_UNA: usize = 17;
pub(crate) const G_ROCE_WINDOW: usize = 36;
pub(crate) const G_ROCE_VARIABLE_WINDOW: usize = 37;
/// Immutable `RoceCongestionControl` mode. DCQCN uses zero. Fixed-rate pairs use one and
/// ignore congestion feedback.
pub(crate) const G_ROCE_CONGESTION_CONTROL: usize = 39;
pub(crate) const G_PACER_ARMED: usize = 40;
pub(crate) const G_ROCE_RTO_DEADLINE: usize = 41;
pub(crate) const G_ROCE_RTO: usize = 42;

/// Writes one RoCE queue pair's kind word and kind-specific words into its 43-word row.
pub(crate) fn encode_roce_generator(roce: &crate::RoceGenerator, row: &mut [u64]) {
    let pacer = roce.pacer;
    row[11] = GENERATOR_KIND_ROCE;
    row[G_RATE_FIRST] = pacer.first_pacing_time_ns;
    row[G_RATE_INTERVAL] = pacer.pacing_interval_ns;
    row[G_RATE_PACKET_SIZE] = pacer.mtu_bytes;
    row[G_RATE_TOTAL] = pacer.total_bytes;
    row[G_ROCE_NEXT_PSN] = roce.next_psn;
    row[G_ROCE_SND_UNA] = roce.snd_una;
    encode_dcqcn_controller(&roce.controller, row);
    row[G_ROCE_WINDOW] = roce.window_bytes;
    row[G_ROCE_VARIABLE_WINDOW] = u64::from(roce.variable_window);
    row[G_ROCE_CONGESTION_CONTROL] = roce.congestion_control as u64;
    row[G_PACER_ARMED] = u64::from(roce.pacer_armed);
    row[G_ROCE_RTO_DEADLINE] = roce.rto_deadline_ns;
    row[G_ROCE_RTO] = roce.rto_ns;
}

/// Restores a RoCE row after checking its kind, pacing token and immutable configuration.
/// `G_RATE_FIRST` moves with every frame, and when a stage is released.
pub(crate) fn decode_roce_generator(
    row: &[u64],
    roce: &mut crate::RoceGenerator,
) -> Result<(), &'static str> {
    let mut expected = [0_u64; 43];
    encode_roce_generator(roce, &mut expected);
    let immutable = [
        G_RATE_INTERVAL,
        G_RATE_PACKET_SIZE,
        G_RATE_TOTAL,
        G_ROCE_RTO,
        G_ROCE_WINDOW,
        G_ROCE_VARIABLE_WINDOW,
        G_ROCE_CONGESTION_CONTROL,
    ];
    if row[11] != GENERATOR_KIND_ROCE
        || row[6] != roce.pacing_timer_payload.0
        || immutable
            .iter()
            .chain(&CONTROLLER_IMMUTABLE)
            .any(|&word| row[word] != expected[word])
    {
        return Err("RoCE generator row changed immutable configuration");
    }
    let mut controller = roce.controller;
    decode_dcqcn_controller(row, &mut controller)?;
    // Fixed-rate and NSCC pairs must retain their initial DCQCN state.
    if roce.congestion_control != crate::RoceCongestionControl::Dcqcn
        && controller != roce.controller
    {
        return Err("RoCE row without DCQCN changed its DCQCN controller");
    }
    roce.controller = controller;
    roce.next_psn = row[G_ROCE_NEXT_PSN];
    roce.snd_una = row[G_ROCE_SND_UNA];
    roce.pacer_armed = flag_word(row[G_PACER_ARMED])?;
    roce.rto_deadline_ns = row[G_ROCE_RTO_DEADLINE];
    roce.pacer.first_pacing_time_ns = row[G_RATE_FIRST];
    Ok(())
}

/// RoCE ACK and NACK metadata word 2 packs the packet size into the low 32 bits and
/// the ECN echo into bit 32.
#[inline(always)]
pub(crate) const fn roce_ack_size_echo_word(header: crate::RoceAckHeader) -> u64 {
    header.acknowledged_bytes as u64 | (header.ce_echo as u64) << 32
}

/// The RoCE ACK or NACK header of packet-metadata words, or `None` when word 2 carries bits a
/// header cannot (a corrupt record).
#[inline(always)]
pub(crate) const fn roce_ack_header_of_words(metadata: &[u64]) -> Option<crate::RoceAckHeader> {
    if metadata[2] >> 33 != 0 {
        return None;
    }
    Some(crate::RoceAckHeader {
        acknowledgment: metadata[0],
        echoed_sent_time_ns: metadata[1],
        acknowledged_bytes: metadata[2] as u32,
        ce_echo: metadata[2] >> 32 != 0,
    })
}

/// Selective RoCE ACK metadata word 2 packs `trigger_offset` (low 32 bits),
/// `sack_offset` (bits 32..48), and `ce_echo` (bit 48).
#[allow(dead_code)]
#[inline(always)]
pub(crate) const fn roce_selective_ack_meta2(header: crate::RoceSelectiveAckHeader) -> u64 {
    (header.trigger_offset as u32 as u64)
        | ((header.sack_offset as u64) << 32)
        | ((header.ce_echo as u64) << 48)
}

/// Decodes selective RoCE ACK metadata words, or `None` when upper bits are corrupt.
#[allow(dead_code)]
#[inline(always)]
pub(crate) const fn roce_selective_ack_header_of_words(
    metadata: &[u64],
) -> Option<crate::RoceSelectiveAckHeader> {
    if metadata[2] >> 49 != 0 {
        return None;
    }
    Some(crate::RoceSelectiveAckHeader {
        acknowledgment: metadata[0],
        sack_bitmap: metadata[1],
        trigger_offset: metadata[2] as u32 as i32,
        sack_offset: (metadata[2] >> 32) as u16,
        ce_echo: (metadata[2] >> 48) & 1 != 0,
    })
}

/// RoCE receiver marker. Word 1 holds the absolute `tcp_state` offset of the receiver record,
/// which contains all mutable fields. Words `2..=6` stay zero, so TCP receive-range compaction
/// can read words `4..=6` of every row without a special case.
pub(crate) const ROCE_RECEIVER_MARKER: u64 = 4;
/// Selective RoCE marker. Word 1 holds the selective receiver record offset, word 2 holds
/// the selective sender record offset; words `3..=6` stay zero for TCP compaction.
pub(crate) const ROCE_SELECTIVE_RECEIVER_MARKER: u64 = 6;
pub(crate) const ROCE_SELECTIVE_RX_HEADER_WORDS: usize =
    crate::device_sizing::ROCE_SELECTIVE_RX_HEADER_WORDS;
pub(crate) const ROCE_SELECTIVE_TX_HEADER_WORDS: usize =
    crate::device_sizing::ROCE_SELECTIVE_TX_HEADER_WORDS;

const SRX_TOTAL: usize = 0;
const SRX_MTU: usize = 1;
const SRX_ACK_SIZE: usize = 2;
const SRX_REORDER: usize = 3;
const SRX_WORDS: usize = 4;
// Matches `RR_EXPECTED = 5` so `stage_after_event` reads selective frontiers uniformly.
const SRX_EXPECTED_PSN: usize = 5;
const SRX_EXPECTED_ORD: usize = 6;
const SRX_HIGH_ORD: usize = 7;

const STX_REORDER: usize = 0;
const STX_RETRY_LIMIT: usize = 1;
const STX_WORDS: usize = 2;
const STX_UNA_ORD: usize = 3;
const STX_HIGH_ORD: usize = 4;
const STX_REPAIR_COUNT: usize = 5;
const STX_REPAIR_CURSOR: usize = 6;
const STX_TIMER_GEN: usize = 7;
const STX_ACTIVE_GEN: usize = 8;
const STX_RETRY_COUNT: usize = 9;
const STX_FLAGS: usize = 10;
const STX_FIRST_SEND_NS: usize = 11;
const STX_FLAG_EXHAUSTED: u64 = 1;
const STX_FLAG_FIRST_SEND: u64 = 2;
/// Words per RoCE receiver record in `tcp_state`, shared with the sizing projection.
pub(crate) const ROCE_RECEIVER_WORDS: usize = crate::device_sizing::ROCE_RECEIVER_WORDS;
const RR_TOTAL: usize = 0;
const RR_ACK_EVERY: usize = 1;
const RR_ACK_SIZE: usize = 2;
const RR_NACK_INTERVAL: usize = 3;
const RR_DUPLICATE_ACK: usize = 4;
const RR_EXPECTED: usize = 5;
const RR_SINCE_ACK: usize = 6;
const RR_NACK_PSN: usize = 7;
const RR_NACK_TIME: usize = 8;
/// Bit 0: `last_nack` is `Some`.
const RR_FLAGS: usize = 9;
const RR_FLAG_LAST_NACK: u64 = 1;

/// The receiver row of a RoCE queue pair whose record starts at `record_offset`.
pub(crate) fn roce_receiver_row(record_offset: usize, row: &mut [u64]) {
    row.fill(0);
    row[0] = ROCE_RECEIVER_MARKER;
    row[1] = record_offset as u64;
}

/// Writes one RoCE receiver into its record.
pub(crate) fn encode_roce_receiver(receiver: &crate::RoceReceiverState, record: &mut [u64]) {
    record[RR_TOTAL] = receiver.total_bytes;
    record[RR_ACK_EVERY] = receiver.ack_every_packets;
    record[RR_ACK_SIZE] = receiver.ack_size_bytes;
    record[RR_NACK_INTERVAL] = receiver.nack_interval_ns;
    record[RR_DUPLICATE_ACK] = u64::from(receiver.duplicate_ack);
    record[RR_EXPECTED] = receiver.expected_psn;
    record[RR_SINCE_ACK] = receiver.packets_since_ack;
    record[RR_NACK_PSN] = receiver.last_nack.map_or(0, |mark| mark.expected_psn);
    record[RR_NACK_TIME] = receiver.last_nack.map_or(0, |mark| mark.time_ns);
    record[RR_FLAGS] = if receiver.last_nack.is_some() {
        RR_FLAG_LAST_NACK
    } else {
        0
    };
}

/// Restores one RoCE receiver's mutable state from its record, checking the configuration.
pub(crate) fn decode_roce_receiver(
    record: &[u64],
    receiver: &mut crate::RoceReceiverState,
) -> Result<(), &'static str> {
    if record[RR_TOTAL] != receiver.total_bytes
        || record[RR_ACK_EVERY] != receiver.ack_every_packets
        || record[RR_ACK_SIZE] != receiver.ack_size_bytes
        || record[RR_NACK_INTERVAL] != receiver.nack_interval_ns
        || record[RR_DUPLICATE_ACK] != u64::from(receiver.duplicate_ack)
    {
        return Err("RoCE receiver record changed immutable configuration");
    }
    let flags = record[RR_FLAGS];
    if flags & !RR_FLAG_LAST_NACK != 0 {
        return Err("RoCE receiver record carries unknown flags");
    }
    receiver.expected_psn = record[RR_EXPECTED];
    receiver.packets_since_ack = record[RR_SINCE_ACK];
    receiver.last_nack = (flags & RR_FLAG_LAST_NACK != 0).then_some(crate::RoceNackMark {
        expected_psn: record[RR_NACK_PSN],
        time_ns: record[RR_NACK_TIME],
    });
    Ok(())
}

/// Words of the RoCE region: one record per GBN receiver plus selective receiver/sender records.
pub(crate) fn roce_region_words(image: &SimulationImage) -> usize {
    crate::device_sizing::roce_region_words(image).expect("RoCE region sized before packing")
}

// SRX_WORDS holds the ring length in the low half. A tagged receiver has one
// additional word after its ring. TCP compaction still sees zeros in row[3..7].
const SRX_NSCC: u64 = 1 << 32;

fn encode_roce_selective_receiver(
    receiver: &crate::RoceSelectiveReceiverState,
    nscc: bool,
    record: &mut [u64],
) {
    let w = receiver.received.len();
    record[SRX_TOTAL] = receiver.total_bytes;
    record[SRX_MTU] = receiver.mtu_bytes;
    record[SRX_ACK_SIZE] = receiver.ack_size_bytes;
    record[SRX_REORDER] = u64::from(receiver.reorder_packets);
    record[SRX_WORDS] = w as u64 | if nscc { SRX_NSCC } else { 0 };
    record[SRX_EXPECTED_PSN] = receiver.expected_psn;
    record[SRX_EXPECTED_ORD] = receiver.expected_ord;
    record[SRX_HIGH_ORD] = receiver.high_ord;
    record[ROCE_SELECTIVE_RX_HEADER_WORDS..ROCE_SELECTIVE_RX_HEADER_WORDS + w]
        .copy_from_slice(&receiver.received);
}

fn decode_roce_selective_receiver(
    record: &[u64],
    receiver: &mut crate::RoceSelectiveReceiverState,
    nscc: bool,
) -> Result<(), &'static str> {
    let w = receiver.received.len();
    if record.len() < ROCE_SELECTIVE_RX_HEADER_WORDS + w {
        return Err("selective RoCE receiver record is truncated");
    }
    if record[SRX_TOTAL] != receiver.total_bytes
        || record[SRX_MTU] != receiver.mtu_bytes
        || record[SRX_ACK_SIZE] != receiver.ack_size_bytes
        || record[SRX_REORDER] != u64::from(receiver.reorder_packets)
        || record[SRX_WORDS] != (w as u64 | if nscc { SRX_NSCC } else { 0 })
    {
        return Err("selective RoCE receiver changed immutable configuration");
    }
    receiver.expected_psn = record[SRX_EXPECTED_PSN];
    receiver.expected_ord = record[SRX_EXPECTED_ORD];
    receiver.high_ord = record[SRX_HIGH_ORD];
    receiver.received.copy_from_slice(
        &record[ROCE_SELECTIVE_RX_HEADER_WORDS..ROCE_SELECTIVE_RX_HEADER_WORDS + w],
    );
    Ok(())
}

fn encode_roce_selective_sender(sender: &crate::RoceSelectiveSenderState, record: &mut [u64]) {
    let w = sender.acked.len();
    record[STX_REORDER] = u64::from(sender.reorder_packets);
    record[STX_RETRY_LIMIT] = u64::from(sender.retry_limit);
    record[STX_WORDS] = w as u64;
    record[STX_UNA_ORD] = sender.una_ord;
    record[STX_HIGH_ORD] = sender.high_ord;
    record[STX_REPAIR_COUNT] = u64::from(sender.pending_repair_count);
    record[STX_REPAIR_CURSOR] = sender.repair_cursor;
    record[STX_TIMER_GEN] = sender.timer_generation;
    record[STX_ACTIVE_GEN] = sender.active_timer_generation;
    record[STX_RETRY_COUNT] = u64::from(sender.retry_count);
    let mut flags = 0_u64;
    if sender.exhausted {
        flags |= STX_FLAG_EXHAUSTED;
    }
    if sender.first_send_time_ns.is_some() {
        flags |= STX_FLAG_FIRST_SEND;
    }
    record[STX_FLAGS] = flags;
    record[STX_FIRST_SEND_NS] = sender.first_send_time_ns.unwrap_or(0);
    record[ROCE_SELECTIVE_TX_HEADER_WORDS..ROCE_SELECTIVE_TX_HEADER_WORDS + w]
        .copy_from_slice(&sender.acked);
    record[ROCE_SELECTIVE_TX_HEADER_WORDS + w..ROCE_SELECTIVE_TX_HEADER_WORDS + 2 * w]
        .copy_from_slice(&sender.pending_repairs);
}

fn decode_roce_selective_sender(
    record: &[u64],
    sender: &mut crate::RoceSelectiveSenderState,
) -> Result<(), &'static str> {
    let w = sender.acked.len();
    if record.len() < ROCE_SELECTIVE_TX_HEADER_WORDS + 2 * w {
        return Err("selective RoCE sender record is truncated");
    }
    if record[STX_REORDER] != u64::from(sender.reorder_packets)
        || record[STX_RETRY_LIMIT] != u64::from(sender.retry_limit)
        || record[STX_WORDS] != w as u64
    {
        return Err("selective RoCE sender changed immutable configuration");
    }
    let flags = record[STX_FLAGS];
    if flags & !(STX_FLAG_EXHAUSTED | STX_FLAG_FIRST_SEND) != 0 {
        return Err("selective RoCE sender carries unknown flags");
    }
    let repair_count = u32::try_from(record[STX_REPAIR_COUNT])
        .map_err(|_| "selective repair_count overflows u32")?;
    let retry_count = u32::try_from(record[STX_RETRY_COUNT])
        .map_err(|_| "selective retry_count overflows u32")?;
    sender.una_ord = record[STX_UNA_ORD];
    sender.high_ord = record[STX_HIGH_ORD];
    sender.pending_repair_count = repair_count;
    sender.repair_cursor = record[STX_REPAIR_CURSOR];
    sender.timer_generation = record[STX_TIMER_GEN];
    sender.active_timer_generation = record[STX_ACTIVE_GEN];
    sender.retry_count = retry_count;
    sender.exhausted = (flags & STX_FLAG_EXHAUSTED) != 0;
    sender.first_send_time_ns =
        ((flags & STX_FLAG_FIRST_SEND) != 0).then_some(record[STX_FIRST_SEND_NS]);
    sender.acked.copy_from_slice(
        &record[ROCE_SELECTIVE_TX_HEADER_WORDS..ROCE_SELECTIVE_TX_HEADER_WORDS + w],
    );
    sender.pending_repairs.copy_from_slice(
        &record[ROCE_SELECTIVE_TX_HEADER_WORDS + w..ROCE_SELECTIVE_TX_HEADER_WORDS + 2 * w],
    );
    Ok(())
}

// An NSCC sender follows the two selective rings. Keep this layout in sync
// with kernels/nscc_state.inc, including the two's-complement inflight word.
fn nscc_config_words(c: crate::nscc::NsccConfig) -> [u64; 9] {
    [
        c.link_bps,
        c.mtu_bytes,
        c.base_rtt_ns,
        c.target_ns,
        c.qa_threshold_ns,
        c.bdp_bytes,
        c.fair_increase,
        c.proportional_q16,
        c.eta_bytes,
    ]
}

fn encode_nscc(tx: &crate::nscc::NsccSender, row: &mut [u64]) {
    row[..9].copy_from_slice(&nscc_config_words(tx.config));
    let s = tx.state;
    row[9..25].copy_from_slice(&[
        s.cwnd,
        s.inflight as u64,
        s.base_rtt_ns,
        s.max_wnd,
        s.achieved_bytes,
        s.received_bytes,
        s.fi_count,
        s.qa_end_ns,
        s.bytes_to_ignore,
        s.bytes_ignored,
        s.inc_bytes,
        s.last_adjust_ns,
        s.last_dec_ns,
        s.avg_delay_q16,
        s.prev_rcvd_units,
        u64::from(s.trigger_qa) | (u64::from(s.increase_mode) << 1),
    ]);
    let (once, often) = row[25..].split_at_mut(tx.resent.len());
    once.copy_from_slice(&tx.resent);
    often.copy_from_slice(&tx.resent_often);
}

fn decode_nscc(tx: &mut crate::nscc::NsccSender, row: &[u64]) -> Result<(), &'static str> {
    if row[..9] != nscc_config_words(tx.config) || row[24] > 3 {
        return Err("NSCC configuration or flags changed unexpectedly");
    }
    let s = &row[9..25];
    tx.state = crate::nscc::NsccState {
        cwnd: s[0],
        inflight: s[1] as i64,
        base_rtt_ns: s[2],
        max_wnd: s[3],
        achieved_bytes: s[4],
        received_bytes: s[5],
        fi_count: s[6],
        qa_end_ns: s[7],
        bytes_to_ignore: s[8],
        bytes_ignored: s[9],
        inc_bytes: s[10],
        last_adjust_ns: s[11],
        last_dec_ns: s[12],
        avg_delay_q16: s[13],
        prev_rcvd_units: s[14],
        trigger_qa: s[15] & 1 != 0,
        increase_mode: s[15] & 2 != 0,
    };
    let (once, often) = row[25..].split_at(tx.resent.len());
    if often.iter().zip(once).any(|(&more, &any)| more & !any != 0) {
        return Err("NSCC resend rings disagree");
    }
    tx.resent.copy_from_slice(once);
    tx.resent_often.copy_from_slice(often);
    Ok(())
}

/// Appends the RoCE region (GBN receivers, then selective receivers, then selective senders) to
/// `tcp_state` and installs each flow's pointers in the receiver plane at `receiver_offset`.
pub(crate) fn append_roce_region(
    image: &SimulationImage,
    receiver_offset: usize,
    tcp_state: &mut Vec<u64>,
) -> Option<usize> {
    let words = roce_region_words(image);
    if words == 0 {
        return None;
    }
    let region = tcp_state.len();
    tcp_state.resize(region + words, 0);
    let mut record = region;
    for receiver in image
        .host_states
        .iter()
        .filter_map(|state| state.roce_receivers.as_deref())
        .flatten()
    {
        encode_roce_receiver(
            receiver,
            &mut tcp_state[record..record + ROCE_RECEIVER_WORDS],
        );
        let row = receiver_offset + (receiver.flow.0 as usize) * PLAN_TCP_RECEIVER_WORDS;
        roce_receiver_row(record, &mut tcp_state[row..row + PLAN_TCP_RECEIVER_WORDS]);
        record += ROCE_RECEIVER_WORDS;
    }
    for (sel, receiver) in image
        .host_states
        .iter()
        .filter_map(|state| state.roce_selective.as_deref())
        .flat_map(|sel| sel.receivers.iter().map(move |row| (sel, row)))
    {
        let len = ROCE_SELECTIVE_RX_HEADER_WORDS + receiver.received.len();
        let received = sel
            .nscc()
            .and_then(|table| table.received.get(&receiver.flow));
        encode_roce_selective_receiver(
            receiver,
            received.is_some(),
            &mut tcp_state[record..record + len],
        );
        let row = receiver_offset + (receiver.flow.0 as usize) * PLAN_TCP_RECEIVER_WORDS;
        tcp_state[row..row + PLAN_TCP_RECEIVER_WORDS].fill(0);
        tcp_state[row] = ROCE_SELECTIVE_RECEIVER_MARKER;
        tcp_state[row + 1] = record as u64;
        record += len;
        if let Some(bytes) = received {
            tcp_state[record] = *bytes;
            record += 1;
        }
    }
    for (sel, sender) in image
        .host_states
        .iter()
        .filter_map(|state| state.roce_selective.as_deref())
        .flat_map(|sel| sel.senders.iter().map(move |row| (sel, row)))
    {
        let len =
            ROCE_SELECTIVE_TX_HEADER_WORDS + sender.acked.len() + sender.pending_repairs.len();
        encode_roce_selective_sender(sender, &mut tcp_state[record..record + len]);
        let row = receiver_offset + (sender.flow.0 as usize) * PLAN_TCP_RECEIVER_WORDS;
        debug_assert_eq!(tcp_state[row], ROCE_SELECTIVE_RECEIVER_MARKER);
        tcp_state[row + 2] = record as u64;
        record += len;
        if let Some(tx) = sel.nscc().and_then(|table| table.senders.get(&sender.flow)) {
            let len = crate::device_sizing::nscc_sender_words(tx);
            encode_nscc(tx, &mut tcp_state[record..record + len]);
            record += len;
        }
    }
    debug_assert_eq!(record, region + words);
    Some(region)
}

/// Append receiver records in host order, installing their pointers in the supplied row slots.
#[allow(dead_code)]
pub(crate) fn append_roce_receiver_rows<'a>(
    receivers: impl Iterator<Item = (&'a crate::RoceReceiverState, usize)>,
    words: usize,
    receiver_offset: usize,
    tcp_state: &mut Vec<u64>,
) -> Option<usize> {
    if words == 0 {
        return None;
    }
    let region = tcp_state.len();
    tcp_state.resize(region + words, 0);
    let mut record = region;
    for (receiver, local) in receivers {
        encode_roce_receiver(
            receiver,
            &mut tcp_state[record..record + ROCE_RECEIVER_WORDS],
        );
        let row = receiver_offset + local * PLAN_TCP_RECEIVER_WORDS;
        roce_receiver_row(record, &mut tcp_state[row..row + PLAN_TCP_RECEIVER_WORDS]);
        record += ROCE_RECEIVER_WORDS;
    }
    Some(region)
}

/// Restores every queue-pair receiver (and selective sender/receiver state) from the RoCE
/// region's words in the order [`append_roce_region`] wrote them.
pub(crate) fn decode_roce_receivers(
    region: &[u64],
    host_states: &mut [crate::HostState],
) -> Result<(), &'static str> {
    let mut record = 0;
    for receiver in host_states
        .iter_mut()
        .filter_map(|state| state.roce_receivers.as_deref_mut())
        .flatten()
    {
        let words = region
            .get(record..record + ROCE_RECEIVER_WORDS)
            .ok_or("RoCE region is shorter than its receivers")?;
        decode_roce_receiver(words, receiver)?;
        record += ROCE_RECEIVER_WORDS;
    }
    for sel in host_states
        .iter_mut()
        .filter_map(|state| state.roce_selective.as_deref_mut())
    {
        let (rows, mut nscc) = sel.parts_mut();
        for receiver in rows.receivers.iter_mut() {
            let len = ROCE_SELECTIVE_RX_HEADER_WORDS + receiver.received.len();
            let words = region
                .get(record..record + len)
                .ok_or("RoCE region is shorter than its selective receivers")?;
            decode_roce_selective_receiver(
                words,
                receiver,
                nscc.as_ref()
                    .is_some_and(|n| n.received.contains_key(&receiver.flow)),
            )?;
            record += len;
            if let Some(bytes) = nscc
                .as_mut()
                .and_then(|table| table.received.get_mut(&receiver.flow))
            {
                *bytes = *region
                    .get(record)
                    .ok_or("missing NSCC received byte count")?;
                record += 1;
            }
        }
    }
    for sel in host_states
        .iter_mut()
        .filter_map(|state| state.roce_selective.as_deref_mut())
    {
        let (rows, mut nscc) = sel.parts_mut();
        for sender in rows.senders.iter_mut() {
            let len =
                ROCE_SELECTIVE_TX_HEADER_WORDS + sender.acked.len() + sender.pending_repairs.len();
            let words = region
                .get(record..record + len)
                .ok_or("RoCE region is shorter than its selective senders")?;
            decode_roce_selective_sender(words, sender)?;
            record += len;
            if let Some(tx) = nscc
                .as_mut()
                .and_then(|table| table.senders.get_mut(&sender.flow))
            {
                let len = crate::device_sizing::nscc_sender_words(tx);
                let words = region
                    .get(record..record + len)
                    .ok_or("truncated NSCC sender")?;
                decode_nscc(tx, words)?;
                record += len;
            }
        }
    }
    Ok(())
}

/// Decode the receiver records in the same host order the plan used to encode them.
#[allow(dead_code)]
pub(crate) fn decode_roce_receiver_rows<'a>(
    region: &[u64],
    receivers: impl Iterator<Item = &'a mut crate::RoceReceiverState>,
) -> Result<(), &'static str> {
    let mut record = 0;
    for receiver in receivers {
        let words = region
            .get(record..record + ROCE_RECEIVER_WORDS)
            .ok_or("RoCE region is shorter than its receivers")?;
        decode_roce_receiver(words, receiver)?;
        record += ROCE_RECEIVER_WORDS;
    }
    Ok(())
}

/// Collects each queue pair's stable pacing, drain and ACK timer tokens for readback. A parked or
/// finished pair may have no live event carrying the token, but Scalar keeps it resident for the
/// pair's lifetime. Both device backends pin these descriptors in the restored packet set.
pub(crate) fn queue_pair_tokens(
    image: &SimulationImage,
    initial_by_payload: &std::collections::BTreeMap<crate::PayloadId, crate::PacketDescriptor>,
) -> Vec<crate::PacketDescriptor> {
    let mut tokens: Vec<crate::PacketDescriptor> = image
        .host_states
        .iter()
        .flat_map(|state| &state.generators)
        .filter_map(|generator| match generator.kind {
            FlowGeneratorKind::Roce(roce) => Some(roce.pacing_timer_payload),
            FlowGeneratorKind::Swift(swift) => Some(swift.pacing_timer_payload),
            FlowGeneratorKind::Hpcc(hpcc) => Some(hpcc.pacing_timer_payload),
            FlowGeneratorKind::Falcon(falcon) => Some(falcon.pacing_timer_payload),
            _ => None,
        })
        .filter_map(|payload| initial_by_payload.get(&payload).copied())
        .collect();
    let bbr = image
        .host_states
        .iter()
        .filter_map(|state| state.tcp_receivers.sack()?.bbr.as_deref())
        .flat_map(|host| host.senders.values());
    tokens.extend(bbr.filter_map(|sender| initial_by_payload.get(&sender.token).copied()));
    tokens.extend(
        image
            .host_states
            .iter()
            .filter_map(|state| state.swift_receivers.as_deref())
            .flat_map(|swift| swift.receivers.iter())
            .filter_map(|receiver| {
                initial_by_payload
                    .get(&receiver.drain_timer_payload)
                    .copied()
            }),
    );
    let falcon = image
        .host_states
        .iter()
        .filter_map(crate::HostState::falcon);
    tokens.extend(
        falcon
            .flat_map(|host| host.receivers.values())
            .filter_map(|receiver| initial_by_payload.get(&receiver.ack_timer_payload).copied()),
    );
    tokens
}

// Swift delay-based RoCE generator row layout (`G_KIND == GENERATOR_KIND_SWIFT`).
// Words `0..=11` follow the common generator prefix (`G_PAYLOAD` holds `pacing_timer_payload`).
// Words `12..=17` and `40..=42` have the meaning that they have in the row of another RoCE sender:
// the last frame, the gap, the MTU, the total, the two sequence numbers, the armed flag, the deadline
// of the timeout and the timeout. The others hold Swift configuration, state and the `tcp_state`
// offset of the 130-word flow-scaling table (`PLAN_NONE` when `flow_scale_ns == 0`).
pub(crate) const G_SWIFT_LAST_SEND: usize = 12;
pub(crate) const G_SWIFT_IPG: usize = 13;
pub(crate) const G_SWIFT_MTU: usize = 14;
pub(crate) const G_SWIFT_TOTAL: usize = 15;
pub(crate) const G_SWIFT_NEXT_PSN: usize = 16;
pub(crate) const G_SWIFT_SND_UNA: usize = 17;
pub(crate) const G_SWIFT_MIN_RTO: usize = 18;
pub(crate) const G_SWIFT_BASE_TARGET: usize = 19;
pub(crate) const G_SWIFT_HOP_NS: usize = 20;
pub(crate) const G_SWIFT_FLOW_SCALE: usize = 21;
pub(crate) const G_SWIFT_SRTT: usize = 22;
pub(crate) const G_SWIFT_SDELAY: usize = 23;
pub(crate) const G_SWIFT_FCWND: usize = 24;
pub(crate) const G_SWIFT_NCWND: usize = 25;
pub(crate) const G_SWIFT_FABRIC_MARKER: usize = 26;
pub(crate) const G_SWIFT_NIC_MARKER: usize = 27;
pub(crate) const G_SWIFT_MIN_CWND: usize = 30;
pub(crate) const G_SWIFT_MAX_CWND: usize = 31;
pub(crate) const G_SWIFT_AI_BETA: usize = 32;
pub(crate) const G_SWIFT_MAXCUT_EMA: usize = 33;
pub(crate) const G_SWIFT_HOPS_TARGET: usize = 34;
pub(crate) const G_SWIFT_STATE: usize = 35;
pub(crate) const G_SWIFT_SCALE_OFFSET: usize = 36;
pub(crate) const G_SWIFT_RTO_DEADLINE: usize = 41;
pub(crate) const G_SWIFT_RTO: usize = 42;

pub(crate) const SWIFT_STATE_NIC_DECREASE_BIT: u64 = 1 << 32;
pub(crate) const SWIFT_STATE_HAS_SAMPLE_BIT: u64 = 1 << 33;
pub(crate) const SWIFT_STATE_HAS_SENT_BIT: u64 = 1 << 34;
pub(crate) const SWIFT_STATE_IN_RETRANSMIT_BIT: u64 = 1 << 35;

/// Swift receiver marker in the 7-word per-flow receiver row. Word 1 holds the absolute
/// `tcp_state` offset of the Swift receiver record. Words `2..=6` stay zero.
pub(crate) const SWIFT_RECEIVER_MARKER: u64 = 7;
/// Fixed header words per Swift receiver record before its `2 * rx_packets` FIFO ring words.
pub(crate) const SWIFT_RECEIVER_HEADER_WORDS: usize =
    crate::device_sizing::SWIFT_RECEIVER_HEADER_WORDS;
pub(crate) const SW_TOTAL: usize = 0;
pub(crate) const SW_MTU: usize = 1;
pub(crate) const SW_ACK_EVERY: usize = 2;
pub(crate) const SW_ACK_SIZE: usize = 3;
pub(crate) const SW_NACK_INTERVAL: usize = 4;
pub(crate) const SW_DRAIN_PAYLOAD: usize = 5;
pub(crate) const SW_RX_PACKETS: usize = 6;
pub(crate) const SW_RX_BYTES: usize = 7;
pub(crate) const SW_RX_SERVICE_BPS: usize = 8;
pub(crate) const SW_CONFIG_PACKED: usize = 9;
pub(crate) const SW_EXPECTED: usize = 10;
pub(crate) const SW_SINCE_ACK: usize = 11;
pub(crate) const SW_NACK_PSN: usize = 12;
pub(crate) const SW_NACK_TIME: usize = 13;
pub(crate) const SW_USED_PACKETS: usize = 14;
pub(crate) const SW_USED_BYTES: usize = 15;
pub(crate) const SW_EMA_PACKETS: usize = 16;
pub(crate) const SW_EMA_BYTES_LO: usize = 17;
pub(crate) const SW_EMA_BYTES_HI: usize = 18;
pub(crate) const SW_LAST_FINISH: usize = 19;
pub(crate) const SW_RING_STATE: usize = 20;
pub(crate) const SW_FLAGS: usize = 21;
pub(crate) const SW_FLAG_LAST_NACK: u64 = 1;
pub(crate) const SW_FLAG_DRAIN_ARMED: u64 = 2;

/// Packs `SwiftDataHeader` flags (`retransmission`, `departed`) into packet metadata word 2.
#[inline(always)]
pub(crate) const fn swift_data_flags_word(header: crate::SwiftDataHeader) -> u64 {
    (header.retransmission as u64) | ((header.departed as u64) << 1)
}

/// Decodes a `SwiftDataHeader` from packet metadata words, rejecting reserved flag bits.
#[inline(always)]
pub(crate) const fn swift_data_header_of_words(metadata: &[u64]) -> Option<crate::SwiftDataHeader> {
    if metadata[2] >> 2 != 0 {
        return None;
    }
    Some(crate::SwiftDataHeader {
        psn: metadata[0],
        t1_ns: metadata[1],
        retransmission: metadata[2] & 1 != 0,
        departed: (metadata[2] >> 1) & 1 != 0,
    })
}

/// Decodes a `SwiftAckHeader` from packet metadata words, rejecting invalid reserved meta bits.
#[inline(always)]
pub(crate) const fn swift_ack_header_of_words(metadata: &[u64]) -> Option<crate::SwiftAckHeader> {
    if !crate::swift::ack_meta_valid(metadata[2]) {
        return None;
    }
    Some(crate::SwiftAckHeader {
        acknowledgment: metadata[0],
        t1_ns: metadata[1],
        meta: metadata[2],
    })
}

/// Whether a packet descriptor carries a wire-stamped header of Swift or Falcon (`departed == true`).
#[inline(always)]
const fn swift_packet_is_stamped(kind: &PacketKind) -> bool {
    match kind {
        PacketKind::SwiftData(header) => header.departed,
        PacketKind::SwiftAck(header)
        | PacketKind::SwiftNack(header)
        | PacketKind::SwiftResourceNack(header)
        | PacketKind::FalconAck(header)
        | PacketKind::FalconExtendedAck(header)
        | PacketKind::FalconNack(header) => crate::swift::ack_meta_departed(header.meta),
        _ => false,
    }
}

/// Merges an incoming Full-mode observed packet into the per-payload entry: ORs ECN marking and
/// promotes an unstamped Swift packet to its wire-stamped `TxReady` descriptor.
#[inline(always)]
pub(crate) fn merge_observed_packet(
    existing: &mut crate::PacketDescriptor,
    mut incoming: crate::PacketDescriptor,
) -> Result<(), crate::ExecutionError> {
    if existing.kind.code() == incoming.kind.code() {
        if swift_packet_is_stamped(&incoming.kind) && !swift_packet_is_stamped(&existing.kind) {
            existing.kind = incoming.kind;
        } else if swift_packet_is_stamped(&existing.kind)
            && !swift_packet_is_stamped(&incoming.kind)
        {
            incoming.kind = existing.kind;
        }
    }
    crate::result::merge_observed(existing, incoming)
}

/// Writes one Swift generator/// Writes one Swift generator's kind word and kind-specific words into its 43-word row.
pub(crate) fn encode_swift_generator(
    swift: &crate::SwiftGenerator,
    scale_table_offset: u64,
    row: &mut [u64],
) {
    let bit = |flag: bool, mask: u64| if flag { mask } else { 0 };
    row[11] = GENERATOR_KIND_SWIFT;
    row[G_SWIFT_MTU] = swift.mtu_bytes;
    row[G_SWIFT_TOTAL] = swift.total_bytes;
    row[G_SWIFT_NEXT_PSN] = swift.next_psn;
    row[G_SWIFT_SND_UNA] = swift.snd_una;
    row[G_SWIFT_RTO] = swift.rto_ns;
    row[G_SWIFT_MIN_RTO] = swift.min_rto_ns;
    row[G_SWIFT_RTO_DEADLINE] = swift.rto_deadline_ns;
    row[G_SWIFT_BASE_TARGET] = swift.base_target_ns;
    row[G_SWIFT_HOP_NS] = swift.hop_ns;
    row[G_SWIFT_FLOW_SCALE] = swift.flow_scale_ns;
    row[G_SWIFT_SRTT] = swift.smoothed_rtt_ns;
    row[G_SWIFT_SDELAY] = swift.smoothed_delay_ns;
    row[G_SWIFT_FCWND] = swift.fcwnd_q16;
    row[G_SWIFT_NCWND] = swift.ncwnd_q16;
    row[G_SWIFT_FABRIC_MARKER] = swift.fabric_marker_ns;
    row[G_SWIFT_NIC_MARKER] = swift.nic_marker_ns;
    row[G_SWIFT_IPG] = swift.inter_packet_gap_ns;
    row[G_SWIFT_LAST_SEND] = swift.last_send_ns;
    row[G_SWIFT_MIN_CWND] = swift.min_cwnd_q16;
    row[G_SWIFT_MAX_CWND] = swift.max_cwnd_packets;
    row[G_SWIFT_AI_BETA] = u64::from(swift.ai_q16) | (u64::from(swift.beta_q16) << 32);
    row[G_SWIFT_MAXCUT_EMA] = u64::from(swift.max_cut_q16) | (u64::from(swift.ema_q16) << 32);
    row[G_SWIFT_HOPS_TARGET] = u64::from(swift.forward_hops) | (u64::from(swift.rx_target) << 32);
    row[G_SWIFT_STATE] = u64::from(swift.retransmit_count)
        | bit(
            swift.ncwnd_direction == crate::swift::SWIFT_NIC_DECREASE,
            SWIFT_STATE_NIC_DECREASE_BIT,
        )
        | bit(swift.has_sample, SWIFT_STATE_HAS_SAMPLE_BIT)
        | bit(swift.has_sent, SWIFT_STATE_HAS_SENT_BIT)
        | bit(swift.in_retransmit, SWIFT_STATE_IN_RETRANSMIT_BIT);
    row[G_SWIFT_SCALE_OFFSET] = scale_table_offset;
    row[37..G_PACER_ARMED].fill(0);
    row[G_PACER_ARMED] = u64::from(swift.pacer_armed);
}

/// Restores the mutable words of one Swift generator row after verifying immutable configuration.
pub(crate) fn decode_swift_generator(
    row: &[u64],
    swift: &mut crate::SwiftGenerator,
) -> Result<(), &'static str> {
    let mut expected = [0_u64; 43];
    encode_swift_generator(swift, row[G_SWIFT_SCALE_OFFSET], &mut expected);
    let immutable = [
        G_SWIFT_MTU,
        G_SWIFT_TOTAL,
        G_SWIFT_MIN_RTO,
        G_SWIFT_BASE_TARGET,
        G_SWIFT_HOP_NS,
        G_SWIFT_FLOW_SCALE,
        G_SWIFT_MIN_CWND,
        G_SWIFT_MAX_CWND,
        G_SWIFT_AI_BETA,
        G_SWIFT_MAXCUT_EMA,
        G_SWIFT_HOPS_TARGET,
    ];
    if row[11] != GENERATOR_KIND_SWIFT
        || row[6] != swift.pacing_timer_payload.0
        || immutable.iter().any(|&word| row[word] != expected[word])
        || row[37..G_PACER_ARMED].iter().any(|&word| word != 0)
        || row[28..30].iter().any(|&word| word != 0)
    {
        return Err("Swift generator row changed immutable configuration");
    }
    let state = row[G_SWIFT_STATE];
    if state >> 36 != 0 {
        return Err("Swift generator row carries unknown state bits");
    }
    swift.next_psn = row[G_SWIFT_NEXT_PSN];
    swift.snd_una = row[G_SWIFT_SND_UNA];
    swift.rto_ns = row[G_SWIFT_RTO];
    swift.rto_deadline_ns = row[G_SWIFT_RTO_DEADLINE];
    swift.smoothed_rtt_ns = row[G_SWIFT_SRTT];
    swift.smoothed_delay_ns = row[G_SWIFT_SDELAY];
    swift.fcwnd_q16 = row[G_SWIFT_FCWND];
    swift.ncwnd_q16 = row[G_SWIFT_NCWND];
    swift.fabric_marker_ns = row[G_SWIFT_FABRIC_MARKER];
    swift.nic_marker_ns = row[G_SWIFT_NIC_MARKER];
    swift.inter_packet_gap_ns = row[G_SWIFT_IPG];
    swift.last_send_ns = row[G_SWIFT_LAST_SEND];
    swift.retransmit_count = state as u32;
    swift.ncwnd_direction = if state & SWIFT_STATE_NIC_DECREASE_BIT != 0 {
        crate::swift::SWIFT_NIC_DECREASE
    } else {
        crate::swift::SWIFT_NIC_INCREASE
    };
    swift.has_sample = state & SWIFT_STATE_HAS_SAMPLE_BIT != 0;
    swift.has_sent = state & SWIFT_STATE_HAS_SENT_BIT != 0;
    swift.in_retransmit = state & SWIFT_STATE_IN_RETRANSMIT_BIT != 0;
    swift.pacer_armed = flag_word(row[G_PACER_ARMED])?;
    Ok(())
}

/// The 7-word receiver row of a Swift receiver whose record starts at `record_offset`.
pub(crate) fn swift_receiver_row(record_offset: usize, row: &mut [u64]) {
    row.fill(0);
    row[0] = SWIFT_RECEIVER_MARKER;
    row[1] = record_offset as u64;
}

/// Exact word length of one Swift receiver record (header plus bounded FIFO ring).
#[inline(always)]
pub(crate) fn swift_receiver_record_words(receiver: &crate::SwiftReceiverState) -> usize {
    SWIFT_RECEIVER_HEADER_WORDS + receiver.ring.len() * 2
}

/// Writes one Swift receiver and its bounded FIFO ring into `record`.
pub(crate) fn encode_swift_receiver(receiver: &crate::SwiftReceiverState, record: &mut [u64]) {
    record[SW_TOTAL] = receiver.total_bytes;
    record[SW_MTU] = receiver.mtu_bytes;
    record[SW_ACK_EVERY] = receiver.ack_every_packets;
    record[SW_ACK_SIZE] = receiver.ack_size_bytes;
    record[SW_NACK_INTERVAL] = receiver.nack_interval_ns;
    record[SW_DRAIN_PAYLOAD] = receiver.drain_timer_payload.0;
    record[SW_RX_PACKETS] = receiver.rx_packets;
    record[SW_RX_BYTES] = receiver.rx_bytes;
    record[SW_RX_SERVICE_BPS] = receiver.rx_service_bps;
    record[SW_CONFIG_PACKED] =
        u64::from(receiver.ema_q16) | (u64::from(receiver.duplicate_ack) << 32);
    record[SW_EXPECTED] = receiver.expected_psn;
    record[SW_SINCE_ACK] = receiver.packets_since_ack;
    record[SW_NACK_PSN] = receiver.last_nack.map_or(0, |mark| mark.expected_psn);
    record[SW_NACK_TIME] = receiver.last_nack.map_or(0, |mark| mark.time_ns);
    record[SW_USED_PACKETS] = receiver.used_packets;
    record[SW_USED_BYTES] = receiver.used_bytes;
    record[SW_EMA_PACKETS] = receiver.ema_packets_q16;
    record[SW_EMA_BYTES_LO] = receiver.ema_bytes_q16 as u64;
    record[SW_EMA_BYTES_HI] = (receiver.ema_bytes_q16 >> 64) as u64;
    record[SW_LAST_FINISH] = receiver.last_finish_ns;
    record[SW_RING_STATE] = u64::from(receiver.ring_head) | (u64::from(receiver.ring_len) << 32);
    record[SW_FLAGS] = if receiver.last_nack.is_some() {
        SW_FLAG_LAST_NACK
    } else {
        0
    } | if receiver.drain_armed {
        SW_FLAG_DRAIN_ARMED
    } else {
        0
    };
    for (index, entry) in receiver.ring.iter().enumerate() {
        let base = SWIFT_RECEIVER_HEADER_WORDS + index * 2;
        record[base] = entry.finish_ns;
        record[base + 1] = entry.bytes;
    }
}

/// Restores one Swift receiver and its FIFO ring from `record`, verifying immutable configuration.
pub(crate) fn decode_swift_receiver(
    record: &[u64],
    receiver: &mut crate::SwiftReceiverState,
) -> Result<(), &'static str> {
    let expected_len = swift_receiver_record_words(receiver);
    if record.len() < expected_len {
        return Err("Swift receiver record is truncated");
    }
    let config_packed = u64::from(receiver.ema_q16) | (u64::from(receiver.duplicate_ack) << 32);
    if record[SW_TOTAL] != receiver.total_bytes
        || record[SW_MTU] != receiver.mtu_bytes
        || record[SW_ACK_EVERY] != receiver.ack_every_packets
        || record[SW_ACK_SIZE] != receiver.ack_size_bytes
        || record[SW_NACK_INTERVAL] != receiver.nack_interval_ns
        || record[SW_DRAIN_PAYLOAD] != receiver.drain_timer_payload.0
        || record[SW_RX_PACKETS] != receiver.rx_packets
        || record[SW_RX_BYTES] != receiver.rx_bytes
        || record[SW_RX_SERVICE_BPS] != receiver.rx_service_bps
        || record[SW_CONFIG_PACKED] != config_packed
    {
        return Err("Swift receiver record changed immutable configuration");
    }
    let flags = record[SW_FLAGS];
    if flags & !(SW_FLAG_LAST_NACK | SW_FLAG_DRAIN_ARMED) != 0 {
        return Err("Swift receiver record carries unknown flags");
    }
    receiver.expected_psn = record[SW_EXPECTED];
    receiver.packets_since_ack = record[SW_SINCE_ACK];
    receiver.last_nack = (flags & SW_FLAG_LAST_NACK != 0).then_some(crate::RoceNackMark {
        expected_psn: record[SW_NACK_PSN],
        time_ns: record[SW_NACK_TIME],
    });
    receiver.used_packets = record[SW_USED_PACKETS];
    receiver.used_bytes = record[SW_USED_BYTES];
    receiver.ema_packets_q16 = record[SW_EMA_PACKETS];
    receiver.ema_bytes_q16 =
        u128::from(record[SW_EMA_BYTES_LO]) | (u128::from(record[SW_EMA_BYTES_HI]) << 64);
    receiver.last_finish_ns = record[SW_LAST_FINISH];
    let ring_state = record[SW_RING_STATE];
    receiver.ring_head = ring_state as u32;
    receiver.ring_len = (ring_state >> 32) as u32;
    receiver.drain_armed = flags & SW_FLAG_DRAIN_ARMED != 0;
    for (index, entry) in receiver.ring.iter_mut().enumerate() {
        let base = SWIFT_RECEIVER_HEADER_WORDS + index * 2;
        entry.finish_ns = record[base];
        entry.bytes = record[base + 1];
    }
    Ok(())
}

/// Layout of the Swift receiver and scaling-table region appended at the tail of `tcp_state`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct SwiftRegionLayout {
    pub(crate) offset: usize,
    pub(crate) receiver_words: usize,
    pub(crate) total_words: usize,
}

/// Appends Swift receiver records and deduplicated 130-word flow-scaling tables to `tcp_state`,
/// updating each receiver's 7-word row at `receiver_offset` and recording each sender's table
/// offset in `scale_offsets` (indexed by flow id, or `PLAN_NONE` when `flow_scale_ns == 0`).
pub(crate) fn append_swift_region_filtered<'a>(
    receivers: impl Iterator<Item = (&'a crate::SwiftReceiverState, usize)>,
    falcon: &[crate::HostState],
    generators: impl Iterator<Item = (usize, &'a crate::SwiftGenerator)>,
    receiver_offset: usize,
    tcp_state: &mut Vec<u64>,
    scale_offsets: &mut std::collections::BTreeMap<usize, u64>,
) -> Option<SwiftRegionLayout> {
    let start = tcp_state.len();
    for (receiver, local_flow_row) in receivers {
        let record_offset = tcp_state.len();
        let len = swift_receiver_record_words(receiver);
        tcp_state.resize(record_offset + len, 0);
        encode_swift_receiver(receiver, &mut tcp_state[record_offset..record_offset + len]);
        let row = receiver_offset + local_flow_row * PLAN_TCP_RECEIVER_WORDS;
        swift_receiver_row(
            record_offset,
            &mut tcp_state[row..row + PLAN_TCP_RECEIVER_WORDS],
        );
    }
    crate::device_falcon::append(falcon, receiver_offset, tcp_state);
    let receiver_words = tcp_state.len() - start;
    let mut dedup = std::collections::BTreeMap::<(u64, u64, u64), u64>::new();
    for (flow_index, swift) in generators {
        if swift.flow_scale_ns == 0 {
            scale_offsets.insert(flow_index, PLAN_NONE);
            continue;
        }
        let key = (
            swift.min_cwnd_q16,
            swift.max_cwnd_packets * crate::swift::SWIFT_Q16,
            swift.flow_scale_ns,
        );
        let offset = *dedup.entry(key).or_insert_with(|| {
            let table_offset = tcp_state.len() as u64;
            let table = crate::swift::build_scale_table(key.0, key.1, key.2);
            tcp_state.extend_from_slice(&table.entries);
            table_offset
        });
        scale_offsets.insert(flow_index, offset);
    }
    let total_words = tcp_state.len() - start;
    if total_words == 0 {
        None
    } else {
        Some(SwiftRegionLayout {
            offset: start,
            receiver_words,
            total_words,
        })
    }
}

/// Appends the full-image Swift region (all receivers and deduplicated scale tables).
pub(crate) fn append_swift_region(
    image: &SimulationImage,
    receiver_offset: usize,
    tcp_state: &mut Vec<u64>,
    scale_offsets: &mut std::collections::BTreeMap<usize, u64>,
) -> Option<SwiftRegionLayout> {
    let receivers = image
        .host_states
        .iter()
        .filter_map(|state| state.swift_receivers.as_deref())
        .flat_map(|swift| swift.receivers.iter())
        .map(|receiver| (receiver, receiver.flow.0 as usize));
    let generators = image
        .host_states
        .iter()
        .flat_map(|state| {
            state
                .generators
                .iter()
                .map(move |generator| (state, generator))
        })
        .filter_map(|(state, generator)| {
            Some((
                generator.flow.0 as usize,
                crate::scalar::swift_control(state, generator)?,
            ))
        });
    append_swift_region_filtered(
        receivers,
        &image.host_states,
        generators,
        receiver_offset,
        tcp_state,
        scale_offsets,
    )
}

/// Restores every Swift receiver and both ends of every Falcon flow from the receiver prefix of the
/// Swift region in host order.
pub(crate) fn decode_swift_receivers(
    region: &[u64],
    host_states: &mut [crate::HostState],
) -> Result<(), &'static str> {
    let swift_words = host_states
        .iter()
        .filter_map(|state| state.swift_receivers.as_deref())
        .flat_map(|swift| &swift.receivers)
        .map(swift_receiver_record_words)
        .sum::<usize>();
    let receivers = host_states
        .iter_mut()
        .filter_map(|state| state.swift_receivers.as_deref_mut())
        .flat_map(|swift| swift.receivers.iter_mut());
    decode_swift_receiver_rows(region, receivers)?;
    crate::device_falcon::decode(&region[swift_words..], host_states)
}

/// Restores Swift receivers in the same host order the plan used to encode them.
pub(crate) fn decode_swift_receiver_rows<'a>(
    region: &[u64],
    receivers: impl Iterator<Item = &'a mut crate::SwiftReceiverState>,
) -> Result<(), &'static str> {
    let mut cursor = 0;
    for receiver in receivers {
        let len = swift_receiver_record_words(receiver);
        let words = region
            .get(cursor..cursor + len)
            .ok_or("Swift region is shorter than its receivers")?;
        decode_swift_receiver(words, receiver)?;
        cursor += len;
    }
    Ok(())
}

pub(crate) const GENERATOR_KIND_FALCON: u64 = 7;

/// The words of a Falcon sender's row from the kind on: those of every sender at a card, and what
/// the card needs of the record. The first step of the sender writes its gap.
pub(crate) fn encode_falcon_generator(
    handle: crate::FalconHandle,
    sender: &crate::falcon::FalconSender,
    row: &mut [u64],
) {
    row[11..43].fill(0);
    row[11] = GENERATOR_KIND_FALCON;
    row[G_SWIFT_LAST_SEND] = sender.control.last_send_ns;
    row[G_SWIFT_MTU] = handle.mtu_bytes;
    row[G_SWIFT_TOTAL] = handle.total_bytes;
    row[G_SWIFT_SND_UNA] = crate::falcon::acknowledged_bytes(sender);
    row[G_PACER_ARMED] = u64::from(handle.pacer_armed);
    row[G_SWIFT_RTO_DEADLINE] = handle.timer_ns.unwrap_or(u64::MAX);
}

pub(crate) fn decode_falcon_generator(
    row: &[u64],
    handle: &mut crate::FalconHandle,
) -> Result<(), &'static str> {
    let timer_ns = row[G_SWIFT_RTO_DEADLINE];
    if row[11] != GENERATOR_KIND_FALCON
        || row[6] != handle.pacing_timer_payload.0
        || (row[G_SWIFT_MTU], row[G_SWIFT_TOTAL]) != (handle.mtu_bytes, handle.total_bytes)
        || row[G_PACER_ARMED] > 1
    {
        return Err("Falcon generator row changed immutable configuration");
    }
    handle.pacer_armed = row[G_PACER_ARMED] == 1;
    handle.timer_ns = (timer_ns != u64::MAX).then_some(timer_ns);
    Ok(())
}

/// Conservative bound on execution transitions for one Swift flow (round and dispatch bounds only).
pub(crate) fn swift_transition_bound(
    image: &SimulationImage,
    generator: &crate::FlowGeneratorState,
    swift: crate::SwiftGenerator,
) -> usize {
    window_transition_bound(
        image,
        generator,
        swift.mtu_bytes,
        swift.total_bytes,
        swift.min_rto_ns,
    )
}

/// The bound of [`swift_transition_bound`] for one Falcon flow. Every timeout that is due lets a
/// packet leave again.
pub(crate) fn falcon_transition_bound(
    image: &SimulationImage,
    generator: &crate::FlowGeneratorState,
    falcon: crate::FalconHandle,
) -> usize {
    window_transition_bound(image, generator, falcon.mtu_bytes, falcon.total_bytes, 0)
        .saturating_mul(2)
}

fn window_transition_bound(
    image: &SimulationImage,
    generator: &crate::FlowGeneratorState,
    mtu_bytes: u64,
    total_bytes: u64,
    min_rto_ns: u64,
) -> usize {
    let stop = image.stop_time_ns;
    let flow = image.flows.get(generator.flow.0 as usize);
    let first_link_ser = flow
        .and_then(|flow| flow.route.first().copied())
        .and_then(|link_id| image.links.get(link_id.0 as usize))
        .and_then(|link| {
            crate::serialization_time_ns(mtu_bytes.min(total_bytes).max(1), link.rate_bps).ok()
        })
        .unwrap_or(1)
        .max(1);
    let span = u128::from(stop.saturating_sub(generator.next_emission.departure_time_ns)) + 1;
    let line_packets = span.div_ceil(u128::from(first_link_ser)).saturating_add(16);
    let total_packets = u128::from(total_bytes.div_ceil(mtu_bytes.max(1)));
    let max_packets = line_packets.min(total_packets.saturating_mul(8).saturating_add(64));
    let timeouts = if min_rto_ns > 0 {
        crate::validate::ticks_from(0, stop, min_rto_ns)
    } else {
        0
    };
    let hops = flow.map_or(0, |flow| {
        flow.route.len().max(flow.reverse_route.len()) as u64
    });
    // Each data packet can elicit 1 feedback packet, 1 pacing tick, 1 drain tick, and 3*hops per leg.
    let per_packet = 4_u128.saturating_add(u128::from(hops).saturating_mul(6));
    usize::try_from(
        max_packets
            .saturating_mul(per_packet)
            .saturating_add(timeouts),
    )
    .unwrap_or(usize::MAX)
}

/// Bounds transitions for one RoCE pair even when retransmissions exceed the packet estimate.
/// The bound affects round and dispatch counts only.
///
/// Two frames are at least the time of a full frame at the maximum rate apart. Each can elicit one ACK
/// or NACK, and each packet costs at most `1 + 3 * hops` transitions. The ticks and timeouts are those
/// of the validator (`sender_ticks`).
pub(crate) fn roce_transition_bound(
    image: &crate::SimulationImage,
    generator: &crate::FlowGeneratorState,
    roce: crate::RoceGenerator,
) -> usize {
    sender_transition_bound(image, generator, &roce.pacer, roce.pacer_armed, roce.rto_ns)
}

/// The bound of [`roce_transition_bound`] for any RoCE sender with this pacer.
pub(crate) fn sender_transition_bound(
    image: &crate::SimulationImage,
    generator: &crate::FlowGeneratorState,
    pacer: &crate::RocePacer,
    armed: bool,
    rto_ns: u64,
) -> usize {
    let stop = image.stop_time_ns;
    let Ok(frames) = u64::try_from(crate::validate::frame_slots(stop, generator, pacer, armed))
    else {
        return usize::MAX;
    };
    let timeouts = crate::validate::ticks_from(0, stop, rto_ns);
    let ticks = crate::validate::sender_ticks(
        frames,
        crate::validate::looks(stop, generator),
        frames.saturating_add(image.initial_packets.len() as u64),
        u64::try_from(timeouts).unwrap_or(u64::MAX),
    );
    let hops = image
        .flows
        .get(generator.flow.0 as usize)
        .map_or(0, |flow| {
            flow.route.len().max(flow.reverse_route.len()) as u64
        });
    let packet_transitions = frames
        .saturating_mul(2)
        .saturating_mul(1_u64.saturating_add(hops.saturating_mul(3)));
    usize::try_from(ticks + timeouts + u128::from(packet_transitions)).unwrap_or(usize::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DcqcnController, DcqcnControllerConfig, FlowId, PayloadId};

    fn constant_source(packet_size_bytes: u64) -> crate::FlowGeneratorState {
        generator_state(FlowGeneratorKind::Constant(crate::ConstantGenerator {
            first_departure_ns: 0,
            interval_ns: 1,
            packet_size_bytes,
            termination: crate::GeneratorTermination::Bytes(packet_size_bytes),
        }))
    }

    fn host(generators: Vec<crate::FlowGeneratorState>) -> crate::HostState {
        crate::HostState {
            egress_link: crate::LinkId(0),
            queue: std::collections::VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
            generators,
            stages: Vec::new(),
            tcp_receivers: crate::TcpReceivers::new(),
            roce_receivers: None,
            roce_selective: None,
            swift_receivers: None,
            pfc: None,
            next_origin_seq: 0,
            next_payload_seq: 0,
            sourced_packets: 0,
            departed_packets: 0,
            received_packets: 0,
        }
    }

    fn generator_state(kind: FlowGeneratorKind) -> crate::FlowGeneratorState {
        crate::FlowGeneratorState {
            flow: FlowId(0),
            packets_emitted: 0,
            bytes_emitted: 0,
            next_emission: crate::ScheduledEmission {
                status: crate::GeneratorStatus::Finished,
                departure_time_ns: 0,
                payload: PayloadId(0),
            },
            rng_state: 0,
            feedback: crate::GeneratorFeedbackState {
                arrivals: 0,
                outstanding_bytes: 0,
                unacknowledged_bytes: 0,
            },
            kind,
        }
    }

    fn image(host_states: Vec<crate::HostState>, packets: Vec<PacketKind>) -> SimulationImage {
        SimulationImage {
            stop_time_ns: 0,
            nodes: Vec::new(),
            host_states,
            switch_states: Vec::new(),
            flows: Vec::new(),
            initial_packets: packets
                .into_iter()
                .enumerate()
                .map(|(index, kind)| crate::PacketDescriptor {
                    id: PayloadId(index as u64),
                    flow: FlowId(0),
                    size_bytes: 0,
                    ecn_marked: false,
                    kind,
                })
                .collect(),
            links: Vec::new(),
            channels: Vec::new(),
            initial_events: Vec::new(),
            seed: 0,
            stage_joins: Vec::new(),
            seeded_all_to_alls: Vec::new(),
            stage_streams: Box::default(),
            spray: None,
        }
    }

    /// A nonempty stage table sets the stage bit regardless of the host's generators.
    #[test]
    fn mechanism_flags_follow_stage_presence() {
        let mut staged = host(vec![constant_source(0)]);
        staged.stages = vec![Some(crate::CollectiveStage {
            role: crate::StageRole::Compute(crate::ComputeStage {
                compute_id: 0,
                group_size: 1,
                rank: 0,
                duration_ns: 1,
            }),
            dependencies: crate::StageDependencies {
                local: crate::StagePredecessors::None,
                inbound: crate::StagePredecessors::None,
                inbound_predecessor_bytes: 0,
                inbound_bytes_received: 0,
                local_completed: 0,
            },
            activated: true,
        })];
        assert_eq!(
            mechanism_flags(&image(vec![host(Vec::new()), staged], Vec::new())),
            MECHANISM_STAGES
        );
    }

    fn pfc_queue() -> crate::SwitchQueueState {
        crate::SwitchQueueState {
            egress_link: Some(crate::LinkId(0)),
            scheduler: crate::SchedulerKind::Fifo,
            queue_capacity_packets: 0,
            drop_mark: crate::DropMarkPolicy::TailDrop,
            pfc: Some(crate::SwitchLinkControl::Pfc(crate::PfcQueueState {
                paused_by_controller: Default::default(),
                ingresses: Vec::new(),
            })),
            queue: std::collections::VecDeque::new(),
            in_service: None,
            tx_ready_pending: false,
        }
    }

    /// One switch LP whose only queue is `queue`.
    fn switch_image(queue: crate::SwitchQueueState) -> SimulationImage {
        let mut image = image(Vec::new(), Vec::new());
        image.nodes.push(crate::NodeDescriptor {
            id: crate::NodeId(0),
            kind: crate::NodeKind::Switch,
            state_slot: 0,
        });
        image.switch_states.push(crate::SwitchState {
            physical_switch: 0,
            queues: vec![queue],
            next_origin_seq: 0,
            arrived_packets: 0,
            dropped_packets: 0,
            departed_packets: 0,
        });
        image
    }

    /// PFC state is exactly the planner's PFC-region condition; a resident PFC frame also counts.
    #[test]
    fn mechanism_flags_follow_the_image_pfc_state() {
        let mut plain = pfc_queue();
        plain.pfc = None;
        assert_eq!(mechanism_flags(&switch_image(plain.clone())), 0);
        assert!(!crate::device_pfc::image_has_pfc(&switch_image(plain)));

        let pfc = switch_image(pfc_queue());
        assert!(crate::device_pfc::image_has_pfc(&pfc));
        assert_eq!(mechanism_flags(&pfc), MECHANISM_PFC);

        let frame = image(
            vec![host(Vec::new())],
            vec![PacketKind::Pfc(crate::PfcHeader {
                controlled_link: crate::LinkId(0),
                priority: 3,
                pause: true,
            })],
        );
        assert_eq!(mechanism_flags(&frame), MECHANISM_PFC);

        // Credit frames, credit switch queues, and credit hosts set MECHANISM_CREDIT (not
        // MECHANISM_PFC) and select the mechanisms round kernel.
        let credit_frame = image(
            vec![host(Vec::new())],
            vec![PacketKind::CreditReturn(crate::CreditReturnHeader {
                controlled_link: crate::LinkId(0),
                credits: 1,
            })],
        );
        assert_eq!(mechanism_flags(&credit_frame), MECHANISM_CREDIT);
        assert_eq!(mechanism_flags(&credit_frame) & MECHANISM_PFC, 0);
        assert_eq!(
            RoundKernel::for_image(&credit_frame),
            RoundKernel::Mechanisms
        );
        assert!(!crate::device_pfc::image_has_pfc(&credit_frame));

        let mut credit_queue = pfc_queue();
        credit_queue.pfc = Some(crate::SwitchLinkControl::Credit(Box::default()));
        let credit_sw = switch_image(credit_queue);
        assert_eq!(mechanism_flags(&credit_sw), MECHANISM_CREDIT);
        assert_eq!(mechanism_flags(&credit_sw) & MECHANISM_PFC, 0);
        assert_eq!(RoundKernel::for_image(&credit_sw), RoundKernel::Mechanisms);
        assert!(!crate::device_pfc::image_has_pfc(&credit_sw));

        let mut credit_host = host(Vec::new());
        credit_host.pfc = Some(Box::new(crate::HostPfcState::with_credit(
            crate::CreditEgressState {
                initial_credits: 4,
                available_credits: 4,
                unit_bytes: 1000,
            },
        )));
        let credit_host_img = image(vec![credit_host], Vec::new());
        assert_eq!(mechanism_flags(&credit_host_img), MECHANISM_CREDIT);
        assert_eq!(mechanism_flags(&credit_host_img) & MECHANISM_PFC, 0);
        assert_eq!(
            RoundKernel::for_image(&credit_host_img),
            RoundKernel::Mechanisms
        );
        assert!(!crate::device_pfc::image_has_pfc(&credit_host_img));
    }

    /// ECN (step or ramp) is a mechanism: a TailDrop queue keeps the plain build.
    #[test]
    fn mechanism_flags_follow_the_ecn_ramp() {
        let mut taildrop = pfc_queue();
        taildrop.pfc = None;
        assert_eq!(mechanism_flags(&switch_image(taildrop.clone())), 0);
        for (kmin_bytes, kmax_bytes, pmax_numerator, pmax_denominator) in
            [(100, 100, 1, 1), (100, 300, 1, 5)]
        {
            let mut ecn = taildrop.clone();
            ecn.drop_mark = crate::DropMarkPolicy::EcnRamp(crate::EcnRampPolicy {
                capacity_bytes: 1_000,
                kmin_bytes,
                kmax_bytes,
                pmax_numerator,
                pmax_denominator,
            });
            let image = switch_image(ecn);
            assert_eq!(mechanism_flags(&image), MECHANISM_ECN);
            assert_eq!(RoundKernel::for_image(&image), RoundKernel::Mechanisms);
        }
    }

    fn class_flow(id: u64, priority: u8) -> crate::FlowDescriptor {
        crate::FlowDescriptor {
            id: FlowId(id),
            source: crate::NodeId(1),
            target: crate::NodeId(0),
            priority,
            feedback_priority: priority,
            dctcp: false,
            route: Vec::new(),
            reverse_route: Vec::new(),
        }
    }

    /// A host with RoCE senders gets a row with its card. Its pause sets, the round and the waiting
    /// senders return as they were. The class word of a sender holds its slot at the card.
    #[test]
    fn a_host_and_its_card_round_trip_through_the_pfc_region() {
        let mut image = switch_image(pfc_queue());
        image.nodes.push(crate::NodeDescriptor {
            id: crate::NodeId(1),
            kind: crate::NodeKind::Host,
            state_slot: 0,
        });
        image.flows = (0..8).map(|id| class_flow(id, 3)).collect();
        let mut pair = generator_state(FlowGeneratorKind::Roce(roce_generator()));
        pair.flow = FlowId(5);
        let mut second = pair;
        second.flow = FlowId(7);
        let mut paused_host = host(vec![constant_source(17), pair, second]);
        let mut pfc = crate::HostPfcState::default();
        pfc.paused_by_controller[3].insert(crate::NodeId(0));
        // The place 2 is that of the second sender, whose slot is 1. The first one was served last.
        pfc.waiting[3].insert(2);
        pfc.next = 2;
        paused_host.pfc = Some(Box::new(pfc));
        image.host_states.push(paused_host);
        assert!(crate::device_pfc::image_has_pfc(&image));
        assert_eq!(mechanism_flags(&image) & MECHANISM_PFC, MECHANISM_PFC);

        let mut words = Vec::new();
        let ports = crate::device_ports::PortRows::new(&image);
        let region = crate::device_pfc::append_pfc_region(&image, &ports, &mut words)
            .expect("host rows are planned")
            .expect("the region exists");
        assert_eq!(
            words.len() - region,
            crate::device_pfc::pfc_region_words(&image, &ports)
        );
        assert_ne!(words[region + 1], u64::MAX, "the host has a row");
        let row = words[region + 1] as usize;
        assert_eq!(words[row + 1], 0, "hosts hold no ingress monitors");
        let card = words[row + 4] as usize;
        assert_eq!(
            &words[card..],
            &[1, 2, 1 << 3, 5, 7, 0, 0, 0, 0b10, 0, 0, 0, 0],
            "the next slot, two senders, their classes and flows, and one word of bits per class"
        );
        let class_words = &words[region + 2..region + 2 + 8];
        assert_eq!(class_words[5], 3, "slot 0, class 3");
        assert_eq!(class_words[7], 3 | (1 << 16), "slot 1, class 3");
        assert!(
            [0, 1, 2, 3, 4, 6]
                .iter()
                .all(|flow| class_words[*flow] == 3),
            "a flow without a sender keeps its class word"
        );

        let mut restored = image.host_states[0].clone();
        restored.pfc = Some(Box::default());
        crate::device_pfc::restore_host_pfc(&words, region, 1, &mut restored)
            .expect("the row restores");
        assert_eq!(restored.pfc, image.host_states[0].pfc);

        let mut changed = words.clone();
        changed[card + 3] = 6;
        assert!(
            crate::device_pfc::restore_host_pfc(&changed, region, 1, &mut restored).is_err(),
            "the flows of a card are checked rather than trusted"
        );

        let mut foreign = image.clone();
        foreign.host_states[0].pfc.as_deref_mut().unwrap().waiting[3].insert(0);
        assert!(
            crate::device_pfc::append_pfc_region(&foreign, &ports, &mut Vec::new()).is_err(),
            "only a RoCE sender waits at the card"
        );
    }

    /// A card has eight words of bits for each 64 senders, and none without a sender.
    #[test]
    fn a_card_without_senders_has_three_words() {
        assert_eq!(crate::device_pfc::card_words(0), 3);
        assert_eq!(crate::device_pfc::card_words(64), 3 + 64 + 8);
        assert_eq!(crate::device_pfc::card_words(65), 3 + 65 + 16);
    }

    /// When the classes agree, `flow_class_word` returns the data class alone. Otherwise it
    /// stores the XOR of the data and feedback classes in bits `8..16`.
    #[test]
    fn flow_class_words_encode_the_feedback_class_as_a_difference() {
        let mut flow = crate::FlowDescriptor {
            id: FlowId(0),
            source: crate::NodeId(0),
            target: crate::NodeId(1),
            priority: 3,
            feedback_priority: 3,
            dctcp: false,
            route: Vec::new(),
            reverse_route: Vec::new(),
        };
        assert_eq!(crate::device_pfc::flow_class_word(&flow), 3);
        flow.feedback_priority = 0;
        let word = crate::device_pfc::flow_class_word(&flow);
        assert_eq!(word & 0xff, 3, "data class");
        assert_eq!((word ^ (word >> 8)) & 0xff, 0, "feedback class");
    }

    /// PFC state in the queue or a packet selects the mechanisms kernel.
    #[test]
    fn pfc_selects_the_mechanisms_round_kernel() {
        let plain = [
            image(vec![host(Vec::new())], Vec::new()),
            image(
                vec![host(vec![constant_source(17)])],
                vec![PacketKind::Data, PacketKind::Feedback],
            ),
            switch_image(crate::SwitchQueueState {
                pfc: None,
                ..pfc_queue()
            }),
        ];
        for image in &plain {
            assert_eq!(RoundKernel::for_image(image), RoundKernel::Plain);
        }

        let sources = [
            ("PFC queue state", switch_image(pfc_queue())),
            (
                "resident PFC frame",
                image(
                    vec![host(Vec::new())],
                    vec![PacketKind::Pfc(crate::PfcHeader {
                        controlled_link: crate::LinkId(0),
                        priority: 0,
                        pause: false,
                    })],
                ),
            ),
        ];
        for (name, image) in &sources {
            assert_eq!(
                RoundKernel::for_image(image),
                RoundKernel::Mechanisms,
                "{name}"
            );
        }
    }

    /// Two LPs and two flows with plain live records. The scan must ignore stale packet kinds
    /// in free or inactive slots.
    struct PlanFixture {
        pfc_offset: u64,
        roce_offset: u64,
        stage_offset: u64,
        hpcc_offset: u64,
        receiver_offset: u64,
        node_state: Vec<u64>,
        generators: Vec<u64>,
        flows: Vec<u64>,
        fel_meta: Vec<u64>,
        fel_records: Vec<u64>,
        queue_meta: Vec<u64>,
        queue_records: Vec<u64>,
        in_service: Vec<u64>,
        stream_state: Vec<u64>,
        stream_records: Vec<u64>,
        tcp_state: Vec<u64>,
    }

    const T_NONE: u64 = u64::MAX;
    const T_EVENT: usize = crate::device_event_record::EVENT_WORDS;
    const T_ECN: u64 = 1 << 63;
    // Stream layout: channel stream 0; service streams 1 and 2; generator streams 3 and 4.
    const T_SERVICE_BASE: usize = 1;
    const T_GENERATOR_BASE: usize = 3;
    const T_STREAMS: usize = 5;
    const T_CHANNEL_WORDS: usize = crate::device_event_record::CHANNEL_EVENT_WORDS;
    const T_GENERATOR_EVENT_WORDS: usize = crate::device_event_record::GENERATOR_EVENT_WORDS;
    const T_GENERATOR_STREAM_OFFSET: usize = 2 * T_CHANNEL_WORDS;

    /// A 14-word event record of `event_kind` carrying packet kind `packet_kind`.
    fn record(event_kind: crate::EventKind, packet_kind: u64) -> [u64; T_EVENT] {
        let mut record = [0_u64; T_EVENT];
        record[5] = event_kind as u64;
        record[10] = packet_kind;
        record
    }

    fn stored(
        event_kind: crate::EventKind,
        packet_kind: u64,
        class: crate::device_event_record::StoredEventClass,
    ) -> Vec<u64> {
        let encoded =
            crate::device_event_record::encode_event_record(record(event_kind, packet_kind), class);
        encoded.words[..encoded.len].to_vec()
    }

    impl PlanFixture {
        fn clean() -> Self {
            use crate::EventKind::{PacketArrival, RemoteArrival, TxReady};
            use crate::device_event_record::StoredEventClass::{Channel, Generator};
            let mut generators = vec![0_u64; 2 * 43];
            // Flow 0: a valid TCP generator at LP 0. Flow 1: an invalid row tagged RoCE.
            generators[0] = 1;
            generators[1] = 0;
            generators[11] = 1;
            generators[43 + 11] = GENERATOR_KIND_ROCE;
            let mut flows = vec![0_u64; 2 * 6];
            flows[1] = 1;
            flows[6] = 1;
            flows[6 + 1] = 0;
            // LP 0's heap: one live record, then a stale ACK past its count.
            let fel_meta = vec![0, 4, 0, 1, 4, 4, 0, 0];
            let mut fel_records = vec![0_u64; 8 * T_EVENT];
            fel_records[..T_EVENT].copy_from_slice(&record(TxReady, 0));
            fel_records[T_EVENT..2 * T_EVENT]
                .copy_from_slice(&record(RemoteArrival, ROCE_ACK_PACKET));
            // LP 1's queue: a 3-slot ring with head 2 and count 2, so slots 2 and 0 are live and
            // slot 1 is free and holds a stale PFC frame.
            let queue_meta = vec![0, 0, 0, 0, 0, 0, 3, 2, 2, 0];
            let mut queue_records = vec![0_u64; 3 * T_EVENT];
            queue_records[T_EVENT + 10] = 4;
            // LP 0 has no valid service, so the scan must skip its in-service row.
            let mut in_service = vec![0_u64; 2 * T_EVENT];
            in_service[10] = ROCE_DATA_PACKET;
            // Channel stream 0: 2 slots, head 1, count 1: slot 1 live (data), slot 0 free (ACK).
            // Generator stream 3 (flow 0): 2 slots, head 0, count 1: slot 0 live, slot 1 free.
            let mut stream_state = vec![0_u64; T_STREAMS * 4];
            stream_state[..4].copy_from_slice(&[0, 2, 1, 1]);
            stream_state[3 * 4..4 * 4].copy_from_slice(&[
                T_GENERATOR_STREAM_OFFSET as u64,
                2,
                0,
                1,
            ]);
            let mut stream_records = Vec::new();
            stream_records.extend(stored(RemoteArrival, ROCE_ACK_PACKET, Channel));
            stream_records.extend(stored(RemoteArrival, 0, Channel));
            stream_records.extend(stored(PacketArrival, 0, Generator));
            stream_records.extend(stored(PacketArrival, ROCE_DATA_PACKET, Generator));
            assert_eq!(
                stream_records.len(),
                T_GENERATOR_STREAM_OFFSET + 2 * T_GENERATOR_EVENT_WORDS
            );
            // Receiver rows at offset 0: flow 0 a TCP receiver (marker 1), flow 1 unused.
            let mut tcp_state = vec![0_u64; 2 * 7];
            tcp_state[0] = 1;
            Self {
                pfc_offset: T_NONE,
                roce_offset: T_NONE,
                stage_offset: T_NONE,
                hpcc_offset: T_NONE,
                receiver_offset: 0,
                node_state: vec![0_u64; 2 * 11],
                generators,
                flows,
                fel_meta,
                fel_records,
                queue_meta,
                queue_records,
                in_service,
                stream_state,
                stream_records,
                tcp_state,
            }
        }

        fn refusal(&self) -> Option<PlainKernelRefusal> {
            plain_round_kernel_refusal(&UploadedPlan {
                pfc_offset: self.pfc_offset,
                roce_offset: self.roce_offset,
                stage_offset: self.stage_offset,
                spray_offset: PLAN_NONE,
                hpcc_offset: self.hpcc_offset,
                receiver_offset: self.receiver_offset,
                node_count: 2,
                flow_count: 2,
                node_state: &self.node_state,
                generators: &self.generators,
                flows: &self.flows,
                fel_meta: &self.fel_meta,
                fel_records: &self.fel_records,
                queue_meta: &self.queue_meta,
                queue_records: &self.queue_records,
                in_service: &self.in_service,
                stream_state: &self.stream_state,
                stream_records: &self.stream_records,
                stream_count: T_STREAMS,
                service_stream_base: T_SERVICE_BASE,
                generator_stream_base: T_GENERATOR_BASE,
                tcp_state: &self.tcp_state,
            })
        }
    }

    /// Dead heap slots, free ring slots, an invalid in-service row, an invalid RoCE-tagged
    /// generator row and a TCP receiver marker are not mechanism state.
    #[test]
    fn a_plain_plan_with_stale_mechanism_words_in_free_slots_is_accepted() {
        assert_eq!(PlanFixture::clean().refusal(), None);
    }

    #[test]
    fn dctcp_uses_the_reno_tail_and_requires_mechanisms_even_without_a_marking_queue() {
        let mut plan = PlanFixture::clean();
        let TcpCongestionControl::Reno(reno) = TcpCongestionControl::reno(512) else {
            unreachable!()
        };
        let mut cubic = TcpCongestionControl::cubic(512);
        if let TcpCongestionControl::Cubic(state) = &mut cubic {
            // The same word as encoded DCTCP alpha, disambiguated by the CUBIC tag.
            state.w_last_max_scaled = crate::CUBIC_WINDOW_SCALE;
        }
        for (control, flags) in [
            (TcpCongestionControl::dctcp(512), MECHANISM_DCTCP),
            (TcpCongestionControl::Reno(reno), 0),
            (cubic, 0),
            (
                TcpCongestionControl::Dctcp(
                    reno,
                    crate::DctcpWindow {
                        alpha: 0,
                        window_end: 1536,
                        bytes_acked: 512,
                        bytes_marked: 128,
                    },
                ),
                MECHANISM_DCTCP,
            ),
        ] {
            let tcp = crate::TcpGenerator::new(2048, 512, 40, control);
            let input = image(
                vec![host(vec![generator_state(FlowGeneratorKind::Tcp(tcp))])],
                Vec::new(),
            );
            assert_eq!(mechanism_flags(&input), flags);
            let words = &mut plan.generators[G_CONTROL..PLAN_GENERATOR_WORDS];
            encode_tcp_control(control, words);
            assert_eq!(decode_tcp_control(words, control.phase()), Some(control));
            assert_eq!(
                plan.refusal(),
                (flags != 0).then_some(PlainKernelRefusal::DctcpGenerator { flow: 0, owner: 0 })
            );
        }
        let words = &mut plan.generators[G_CONTROL..PLAN_GENERATOR_WORDS];
        words[CTL_DCTCP_ALPHA] = crate::DCTCP_SCALE + 2;
        assert_eq!(decode_tcp_control(words, reno.phase), None);
        encode_tcp_control(TcpCongestionControl::Reno(reno), words);
        plan.tcp_state[0] = DCTCP_RECEIVER_MARKER;
        assert_eq!(
            plan.refusal(),
            Some(PlainKernelRefusal::DctcpReceiver { flow: 0, target: 1 })
        );
    }

    #[test]
    fn a_pfc_region_refuses_the_plain_kernel() {
        let mut plan = PlanFixture::clean();
        plan.pfc_offset = 7;
        assert_eq!(plan.refusal(), Some(PlainKernelRefusal::PfcRegion));
        assert_eq!(PlainKernelRefusal::PfcRegion.node(), None);
    }

    /// A stage region takes precedence over all other plain-kernel refusals.
    #[test]
    fn a_stage_region_refuses_the_plain_kernel() {
        let mut plan = PlanFixture::clean();
        plan.stage_offset = 3;
        assert_eq!(plan.refusal(), Some(PlainKernelRefusal::StageRegion));
        assert_eq!(PlainKernelRefusal::StageRegion.node(), None);
        plan.pfc_offset = 7;
        assert_eq!(plan.refusal(), Some(PlainKernelRefusal::StageRegion));
    }

    #[test]
    fn reserved_tags_refuse_the_plain_kernel_in_live_rows() {
        for kind in [2, 3] {
            let mut plan = PlanFixture::clean();
            plan.generators[PLAN_GENERATOR_WORDS + G_VALID] = 1;
            plan.generators[PLAN_GENERATOR_WORDS + G_KIND] = kind;
            assert_eq!(plan.refusal(), Some(PlainKernelRefusal::MalformedPlan));
        }
        for kind in [5, 6] {
            let mut plan = PlanFixture::clean();
            plan.fel_records[PK_KIND] = kind;
            assert_eq!(plan.refusal(), Some(PlainKernelRefusal::MalformedPlan));
        }
        for marker in [2, 3, 8] {
            let mut plan = PlanFixture::clean();
            plan.tcp_state[PLAN_TCP_RECEIVER_WORDS] = marker;
            assert_eq!(plan.refusal(), Some(PlainKernelRefusal::MalformedPlan));
            plan.receiver_offset = T_NONE;
            assert_eq!(plan.refusal(), None, "no receiver region, marker {marker}");
        }
    }

    /// Check each arena with and without the ECN flag on the packet kind.
    #[test]
    fn a_live_mechanism_packet_in_any_arena_refuses_the_plain_kernel() {
        use crate::EventKind::{PacketArrival, RemoteArrival};
        use crate::device_event_record::StoredEventClass::{Channel, Generator};
        // Packet kinds for PFC, RoCE data and feedback, RoCE pacing and credit return.
        for kind in [4_u64, 7, 8, 9, 10, 12, 26] {
            for flag in [0, T_ECN] {
                let packet_kind = kind | flag;
                let expect =
                    |arena, lp| Some(PlainKernelRefusal::MechanismPacket { arena, lp, kind });

                let mut plan = PlanFixture::clean();
                plan.fel_records[10] = packet_kind;
                assert_eq!(plan.refusal(), expect(PlanArena::FallbackHeap, Some(0)));

                let mut plan = PlanFixture::clean();
                plan.queue_records[10] = packet_kind;
                assert_eq!(plan.refusal(), expect(PlanArena::Queue, Some(1)));
                let mut plan = PlanFixture::clean();
                plan.queue_records[2 * T_EVENT + 10] = packet_kind;
                assert_eq!(plan.refusal(), expect(PlanArena::Queue, Some(1)));

                let mut plan = PlanFixture::clean();
                plan.node_state[4] = 1;
                plan.in_service[10] = packet_kind;
                assert_eq!(plan.refusal(), expect(PlanArena::InService, Some(0)));

                let mut plan = PlanFixture::clean();
                plan.stream_records[T_CHANNEL_WORDS..2 * T_CHANNEL_WORDS].copy_from_slice(&stored(
                    RemoteArrival,
                    packet_kind,
                    Channel,
                ));
                assert_eq!(plan.refusal(), expect(PlanArena::ChannelStream, None));

                let mut plan = PlanFixture::clean();
                plan.stream_records[T_GENERATOR_STREAM_OFFSET
                    ..T_GENERATOR_STREAM_OFFSET + T_GENERATOR_EVENT_WORDS]
                    .copy_from_slice(&stored(PacketArrival, packet_kind, Generator));
                // Generator stream 3 is flow 0, whose source is LP 0.
                assert_eq!(plan.refusal(), expect(PlanArena::GeneratorStream, Some(0)));
            }
        }
    }

    /// A meta that points outside its plane refuses, rather than being skipped.
    #[test]
    fn a_plan_whose_metas_point_outside_their_planes_is_refused() {
        // LP 1's heap starts at slot 4 of 8; a count of 9 runs past the plane.
        let mut plan = PlanFixture::clean();
        plan.fel_meta[4 + 3] = 9;
        assert_eq!(plan.refusal(), Some(PlainKernelRefusal::MalformedPlan));
        let mut plan = PlanFixture::clean();
        plan.stream_state[0] = 1_000;
        assert_eq!(plan.refusal(), Some(PlainKernelRefusal::MalformedPlan));
        let mut plan = PlanFixture::clean();
        plan.receiver_offset = 1_000;
        assert_eq!(plan.refusal(), Some(PlainKernelRefusal::MalformedPlan));
    }

    /// A plan without streams (streams disabled) still has its other arenas checked.
    #[test]
    fn a_streamless_plan_is_checked_without_streams() {
        let mut plan = PlanFixture::clean();
        plan.fel_records[PK_KIND] = ROCE_ACK_PACKET;
        let refusal = plain_round_kernel_refusal(&UploadedPlan {
            pfc_offset: plan.pfc_offset,
            roce_offset: plan.roce_offset,
            stage_offset: plan.stage_offset,
            spray_offset: PLAN_NONE,
            hpcc_offset: plan.hpcc_offset,
            receiver_offset: plan.receiver_offset,
            node_count: 2,
            flow_count: 2,
            node_state: &plan.node_state,
            generators: &plan.generators,
            flows: &plan.flows,
            fel_meta: &plan.fel_meta,
            fel_records: &plan.fel_records,
            queue_meta: &plan.queue_meta,
            queue_records: &plan.queue_records,
            in_service: &plan.in_service,
            stream_state: &[0],
            stream_records: &[0],
            stream_count: 0,
            service_stream_base: 0,
            generator_stream_base: 0,
            tcp_state: &plan.tcp_state,
        });
        assert_eq!(
            refusal,
            Some(PlainKernelRefusal::MechanismPacket {
                arena: PlanArena::FallbackHeap,
                lp: Some(0),
                kind: ROCE_ACK_PACKET,
            })
        );
    }

    /// Each round body calls the stage pass once after dispatch in the same loop iteration.
    #[test]
    fn each_round_body_runs_the_stage_pass_once_per_transition() {
        let cuda = format!(
            "{}{}",
            include_str!("cuda_kernels.cu"),
            include_str!("cuda_round_body.inc")
        );
        let metal = include_str!("metal_kernels.metal");
        for (backend, source) in [("CUDA", cuda.as_str()), ("Metal", metal)] {
            assert_eq!(
                source.matches("stage_after_event(").count(),
                2,
                "{backend}: one definition and one call"
            );
            let call = source
                .find("!stage_after_event(")
                .unwrap_or_else(|| panic!("{backend}: the call"));
            let dispatch = source[..call]
                .rfind("dispatch_event")
                .unwrap_or_else(|| panic!("{backend}: dispatch precedes the pass"));
            assert!(
                !source[dispatch..call].contains("while ("),
                "{backend}: the pass follows the transition's dispatch in the same iteration"
            );
        }
    }

    /// The word indices the check uses are the kernels' own.
    #[test]
    fn plan_check_word_indices_match_both_kernels() {
        for (backend, source, declare) in [
            ("CUDA", include_str!("cuda_kernels.cu"), "constexpr"),
            ("Metal", include_str!("metal_kernels.metal"), "constant"),
        ] {
            for (name, value) in [
                ("uint G_VALID", G_VALID),
                ("uint G_OWNER", G_OWNER),
                ("uint G_KIND", G_KIND),
                ("uint G_CONTROL", G_CONTROL),
                ("uint CTL_DCTCP_ALPHA", CTL_DCTCP_ALPHA),
                ("uint CTL_DCTCP_WINDOW_END", CTL_DCTCP_WINDOW_END),
                ("uint CTL_DCTCP_BYTES_ACKED", CTL_DCTCP_BYTES_ACKED),
                ("uint CTL_DCTCP_BYTES_MARKED", CTL_DCTCP_BYTES_MARKED),
                ("ulong DCTCP_SCALE", crate::DCTCP_SCALE as usize),
                (
                    "ulong DCTCP_RECEIVER_MARKER",
                    DCTCP_RECEIVER_MARKER as usize,
                ),
                ("uint GENERATOR_WORDS", PLAN_GENERATOR_WORDS),
                ("uint NODE_WORDS", PLAN_NODE_WORDS),
                ("uint N_SERVICE_VALID", N_SERVICE_VALID),
                ("uint FLOW_WORDS", PLAN_FLOW_WORDS),
                ("uint QUEUE_META_WORDS", PLAN_QUEUE_META_WORDS),
                ("uint META_WORDS", PLAN_ARENA_META_WORDS),
                ("uint TCP_RECEIVER_WORDS", PLAN_TCP_RECEIVER_WORDS),
                ("uint PK_KIND", PK_KIND),
                ("ulong PFC_PACKET", PFC_PACKET as usize),
                // DCQCN controller words and state bits in the generator row.
                ("uint G_DCQCN_MIN_RATE", G_DCQCN_MIN_RATE),
                ("uint G_DCQCN_MAX_RATE", G_DCQCN_MAX_RATE),
                ("uint G_DCQCN_ADDITIVE_RATE", G_DCQCN_ADDITIVE_RATE),
                ("uint G_DCQCN_HYPER_RATE", G_DCQCN_HYPER_RATE),
                ("uint G_DCQCN_G", G_DCQCN_G),
                ("uint G_DCQCN_ALPHA_INTERVAL", G_DCQCN_ALPHA_INTERVAL),
                ("uint G_DCQCN_DECREASE_INTERVAL", G_DCQCN_DECREASE_INTERVAL),
                ("uint G_DCQCN_INCREASE_INTERVAL", G_DCQCN_INCREASE_INTERVAL),
                ("uint G_DCQCN_STEPS_CLAMP", G_DCQCN_STEPS_CLAMP),
                ("uint G_DCQCN_ALPHA", G_DCQCN_ALPHA),
                ("uint G_DCQCN_CURRENT_RATE", G_DCQCN_CURRENT_RATE),
                ("uint G_DCQCN_TARGET_RATE", G_DCQCN_TARGET_RATE),
                ("uint G_DCQCN_NEXT_ALPHA", G_DCQCN_NEXT_ALPHA),
                ("uint G_DCQCN_NEXT_DECREASE", G_DCQCN_NEXT_DECREASE),
                ("uint G_DCQCN_NEXT_INCREASE", G_DCQCN_NEXT_INCREASE),
                ("uint G_DCQCN_STATE", G_DCQCN_STATE),
                ("uint CARD_FLOWS", crate::device_pfc::CARD_HEADER_WORDS),
                ("ulong ROCE_DATA_PACKET", ROCE_DATA_PACKET as usize),
                ("ulong ROCE_ACK_PACKET", ROCE_ACK_PACKET as usize),
                ("ulong ROCE_NACK_PACKET", ROCE_NACK_PACKET as usize),
                (
                    "ulong ROCE_PACING_TIMER_PACKET",
                    ROCE_PACING_TIMER_PACKET as usize,
                ),
                ("ulong STAGE_NOTIFY_PACKET", STAGE_NOTIFY_PACKET as usize),
                ("ulong CREDIT_RETURN_PACKET", CREDIT_RETURN_PACKET as usize),
                (
                    "ulong CREDIT_RETURN_FRAME_BYTES",
                    crate::CREDIT_RETURN_FRAME_BYTES as usize,
                ),
                (
                    "uint CREDIT_ROW_HEADER_WORDS",
                    crate::device_credit::CREDIT_ROW_HEADER_WORDS,
                ),
                ("uint CR_HAS_EGRESS", crate::device_credit::CR_HAS_EGRESS),
                (
                    "uint CR_INITIAL_CREDITS",
                    crate::device_credit::CR_INITIAL_CREDITS,
                ),
                (
                    "uint CR_AVAILABLE_CREDITS",
                    crate::device_credit::CR_AVAILABLE_CREDITS,
                ),
                ("uint CR_UNIT_BYTES", crate::device_credit::CR_UNIT_BYTES),
                ("uint CR_TAIL_COUNT", crate::device_credit::CR_TAIL_COUNT),
                (
                    "uint CREDIT_INGRESS_WORDS",
                    crate::device_credit::CREDIT_INGRESS_WORDS,
                ),
                ("uint CI_LINK", crate::device_credit::CI_LINK),
                ("uint CI_TARGET", crate::device_credit::CI_TARGET),
                ("uint CI_DELAY", crate::device_credit::CI_DELAY),
                ("uint CI_UNIT_BYTES", crate::device_credit::CI_UNIT_BYTES),
                (
                    "uint CI_COALESCE_UNITS",
                    crate::device_credit::CI_COALESCE_UNITS,
                ),
                (
                    "uint CI_OCCUPANCY_UNITS",
                    crate::device_credit::CI_OCCUPANCY_UNITS,
                ),
                (
                    "uint CI_PENDING_RETURN_UNITS",
                    crate::device_credit::CI_PENDING_RETURN_UNITS,
                ),
                ("uint G_NOTIFY_LANE", G_RATE_FIRST),
                ("uint G_NOTIFY_BYTES", G_RATE_PACKET_SIZE),
                ("ulong GENERATOR_KIND_ROCE", GENERATOR_KIND_ROCE as usize),
                ("ulong ROCE_RECEIVER_MARKER", ROCE_RECEIVER_MARKER as usize),
                ("uint G_ROCE_NEXT_PSN", G_ROCE_NEXT_PSN),
                ("uint G_ROCE_SND_UNA", G_ROCE_SND_UNA),
                ("uint G_ROCE_WINDOW", G_ROCE_WINDOW),
                ("uint G_ROCE_VARIABLE_WINDOW", G_ROCE_VARIABLE_WINDOW),
                ("uint G_ROCE_CONGESTION_CONTROL", G_ROCE_CONGESTION_CONTROL),
                ("uint G_PACER_ARMED", G_PACER_ARMED),
                ("uint G_ROCE_RTO_DEADLINE", G_ROCE_RTO_DEADLINE),
                ("uint G_ROCE_RTO", G_ROCE_RTO),
                ("uint RR_TOTAL", RR_TOTAL),
                ("uint RR_ACK_EVERY", RR_ACK_EVERY),
                ("uint RR_ACK_SIZE", RR_ACK_SIZE),
                ("uint RR_NACK_INTERVAL", RR_NACK_INTERVAL),
                ("uint RR_DUPLICATE_ACK", RR_DUPLICATE_ACK),
                ("uint RR_EXPECTED", RR_EXPECTED),
                ("uint RR_SINCE_ACK", RR_SINCE_ACK),
                ("uint RR_NACK_PSN", RR_NACK_PSN),
                ("uint RR_NACK_TIME", RR_NACK_TIME),
                ("uint RR_FLAGS", RR_FLAGS),
                ("ulong RR_FLAG_LAST_NACK", RR_FLAG_LAST_NACK as usize),
                ("ulong SWIFT_DATA_PACKET", SWIFT_DATA_PACKET as usize),
                ("ulong SWIFT_ACK_PACKET", SWIFT_ACK_PACKET as usize),
                ("ulong SWIFT_NACK_PACKET", SWIFT_NACK_PACKET as usize),
                (
                    "ulong SWIFT_RESOURCE_NACK_PACKET",
                    SWIFT_RESOURCE_NACK_PACKET as usize,
                ),
                (
                    "ulong SWIFT_PACING_TIMER_PACKET",
                    SWIFT_PACING_TIMER_PACKET as usize,
                ),
                (
                    "ulong SWIFT_DRAIN_TIMER_PACKET",
                    SWIFT_DRAIN_TIMER_PACKET as usize,
                ),
                ("ulong GENERATOR_KIND_SWIFT", GENERATOR_KIND_SWIFT as usize),
                (
                    "ulong SWIFT_RECEIVER_MARKER",
                    SWIFT_RECEIVER_MARKER as usize,
                ),
                (
                    "uint SWIFT_RECEIVER_HEADER_WORDS",
                    SWIFT_RECEIVER_HEADER_WORDS,
                ),
                ("uint G_SWIFT_MTU", G_SWIFT_MTU),
                ("uint G_SWIFT_TOTAL", G_SWIFT_TOTAL),
                ("uint G_SWIFT_NEXT_PSN", G_SWIFT_NEXT_PSN),
                ("uint G_SWIFT_SND_UNA", G_SWIFT_SND_UNA),
                ("uint G_SWIFT_RTO", G_SWIFT_RTO),
                ("uint G_SWIFT_MIN_RTO", G_SWIFT_MIN_RTO),
                ("uint G_SWIFT_RTO_DEADLINE", G_SWIFT_RTO_DEADLINE),
                ("uint G_SWIFT_BASE_TARGET", G_SWIFT_BASE_TARGET),
                ("uint G_SWIFT_HOP_NS", G_SWIFT_HOP_NS),
                ("uint G_SWIFT_FLOW_SCALE", G_SWIFT_FLOW_SCALE),
                ("uint G_SWIFT_SRTT", G_SWIFT_SRTT),
                ("uint G_SWIFT_SDELAY", G_SWIFT_SDELAY),
                ("uint G_SWIFT_FCWND", G_SWIFT_FCWND),
                ("uint G_SWIFT_NCWND", G_SWIFT_NCWND),
                ("uint G_SWIFT_FABRIC_MARKER", G_SWIFT_FABRIC_MARKER),
                ("uint G_SWIFT_NIC_MARKER", G_SWIFT_NIC_MARKER),
                ("uint G_SWIFT_IPG", G_SWIFT_IPG),
                ("uint G_SWIFT_LAST_SEND", G_SWIFT_LAST_SEND),
                ("uint G_SWIFT_MIN_CWND", G_SWIFT_MIN_CWND),
                ("uint G_SWIFT_MAX_CWND", G_SWIFT_MAX_CWND),
                ("uint G_SWIFT_AI_BETA", G_SWIFT_AI_BETA),
                ("uint G_SWIFT_MAXCUT_EMA", G_SWIFT_MAXCUT_EMA),
                ("uint G_SWIFT_HOPS_TARGET", G_SWIFT_HOPS_TARGET),
                ("uint G_SWIFT_STATE", G_SWIFT_STATE),
                ("uint G_SWIFT_SCALE_OFFSET", G_SWIFT_SCALE_OFFSET),
                ("uint SW_TOTAL", SW_TOTAL),
                ("uint SW_MTU", SW_MTU),
                ("uint SW_ACK_EVERY", SW_ACK_EVERY),
                ("uint SW_ACK_SIZE", SW_ACK_SIZE),
                ("uint SW_NACK_INTERVAL", SW_NACK_INTERVAL),
                ("uint SW_DRAIN_PAYLOAD", SW_DRAIN_PAYLOAD),
                ("uint SW_RX_PACKETS", SW_RX_PACKETS),
                ("uint SW_RX_BYTES", SW_RX_BYTES),
                ("uint SW_RX_SERVICE_BPS", SW_RX_SERVICE_BPS),
                ("uint SW_CONFIG_PACKED", SW_CONFIG_PACKED),
                ("uint SW_EXPECTED", SW_EXPECTED),
                ("uint SW_SINCE_ACK", SW_SINCE_ACK),
                ("uint SW_NACK_PSN", SW_NACK_PSN),
                ("uint SW_NACK_TIME", SW_NACK_TIME),
                ("uint SW_USED_PACKETS", SW_USED_PACKETS),
                ("uint SW_USED_BYTES", SW_USED_BYTES),
                ("uint SW_EMA_PACKETS", SW_EMA_PACKETS),
                ("uint SW_EMA_BYTES_LO", SW_EMA_BYTES_LO),
                ("uint SW_EMA_BYTES_HI", SW_EMA_BYTES_HI),
                ("uint SW_LAST_FINISH", SW_LAST_FINISH),
                ("uint SW_RING_STATE", SW_RING_STATE),
                ("uint SW_FLAGS", SW_FLAGS),
                ("ulong SW_FLAG_LAST_NACK", SW_FLAG_LAST_NACK as usize),
                ("ulong SW_FLAG_DRAIN_ARMED", SW_FLAG_DRAIN_ARMED as usize),
            ] {
                let line = format!("{declare} {name} = {value};");
                assert!(source.contains(&line), "{backend}: `{line}`");
            }
        }
        // The RoCE offset follows the shared PFC or credit offset on both backends.
        // Metal's round-thread word shifts both indices by one.
        assert!(include_str!("cuda_kernels.cu").contains("constexpr uint P_ROCE_OFFSET = 32;"));
        assert!(include_str!("metal_kernels.metal").contains("constant uint P_ROCE_OFFSET = 33;"));
        // The stage pass reads these stage-region words and bits.
        for (backend, source, declare) in [
            ("CUDA", include_str!("cuda_kernels.cu"), "constexpr"),
            ("Metal", include_str!("metal_kernels.metal"), "constant"),
        ] {
            use crate::device_stage as stage;
            for (name, value) in [
                ("uint STAGE_ROW_WORDS", stage::STAGE_ROW_WORDS as u64),
                ("uint SR_FLAGS", stage::SR_FLAGS as u64),
                (
                    "uint SR_INBOUND_RECEIVED",
                    stage::SR_INBOUND_RECEIVED as u64,
                ),
                (
                    "uint SR_INBOUND_REQUIRED",
                    stage::SR_INBOUND_REQUIRED as u64,
                ),
                (
                    "uint SR_LOCAL_SUCCESSORS",
                    stage::SR_LOCAL_SUCCESSORS as u64,
                ),
                (
                    "uint SR_INBOUND_SUCCESSORS",
                    stage::SR_INBOUND_SUCCESSORS as u64,
                ),
                ("ulong SR_LOCAL_COMPLETE", stage::SR_LOCAL_COMPLETE),
                ("ulong SR_INBOUND_COMPLETE", stage::SR_INBOUND_COMPLETE),
                ("ulong SR_HAS_LOCAL", stage::SR_HAS_LOCAL),
                ("ulong SR_HAS_INBOUND", stage::SR_HAS_INBOUND),
                ("ulong SR_IS_STAGE", stage::SR_IS_STAGE),
                ("uint G_COMPUTE_DURATION", G_RATE_INTERVAL as u64),
            ] {
                let line = format!("{declare} {name} = {value};");
                assert!(source.contains(&line), "{backend}: `{line}`");
            }
        }
        // The stage offset follows the RoCE offset on each backend.
        assert!(include_str!("cuda_kernels.cu").contains("constexpr uint P_STAGE_OFFSET = 33;"));
        assert!(include_str!("metal_kernels.metal").contains("constant uint P_STAGE_OFFSET = 34;"));
        // HPCC generator row, packet kinds, and region layout words.
        for (backend, source, declare) in [
            ("CUDA", include_str!("cuda_kernels.cu"), "constexpr"),
            ("Metal", include_str!("metal_kernels.metal"), "constant"),
        ] {
            use crate::device_hpcc as hpcc;
            for (name, value) in [
                ("ulong GENERATOR_KIND_HPCC", hpcc::GENERATOR_KIND_HPCC),
                ("ulong HPCC_DATA_PACKET", hpcc::HPCC_DATA_PACKET),
                ("ulong HPCC_ACK_PACKET", hpcc::HPCC_ACK_PACKET),
                ("ulong HPCC_NACK_PACKET", hpcc::HPCC_NACK_PACKET),
                (
                    "ulong HPCC_PACING_TIMER_PACKET",
                    hpcc::HPCC_PACING_TIMER_PACKET,
                ),
                ("uint G_HPCC_BASE_RTT", hpcc::G_HPCC_BASE_RTT as u64),
                ("uint G_HPCC_AI_BYTES", hpcc::G_HPCC_AI_BYTES as u64),
                ("uint G_HPCC_MIN_RATE", hpcc::G_HPCC_MIN_RATE as u64),
                ("uint G_HPCC_MAX_RATE", hpcc::G_HPCC_MAX_RATE as u64),
                ("uint G_HPCC_INT_PER_HOP", hpcc::G_HPCC_INT_PER_HOP as u64),
                (
                    "uint G_HPCC_TARGET_MAX_STAGE",
                    hpcc::G_HPCC_TARGET_MAX_STAGE as u64,
                ),
                ("uint G_HPCC_INT_WIRE", hpcc::G_HPCC_INT_WIRE as u64),
                ("uint G_HPCC_WINDOW", hpcc::G_HPCC_WINDOW as u64),
                ("uint G_HPCC_REF_WINDOW", hpcc::G_HPCC_REF_WINDOW as u64),
                ("uint G_HPCC_CURRENT_RATE", hpcc::G_HPCC_CURRENT_RATE as u64),
                (
                    "uint G_HPCC_LAST_UPDATE_SEQ",
                    hpcc::G_HPCC_LAST_UPDATE_SEQ as u64,
                ),
                ("uint G_HPCC_SMOOTHED_U", hpcc::G_HPCC_SMOOTHED_U as u64),
                ("uint G_HPCC_INC_STAGE", hpcc::G_HPCC_INC_STAGE as u64),
                ("uint G_HPCC_WINDOW_MIN", hpcc::G_HPCC_WINDOW_MIN as u64),
                ("uint G_HPCC_WINDOW_MAX", hpcc::G_HPCC_WINDOW_MAX as u64),
                ("uint HPCC_HEADER_WORDS", hpcc::HPCC_HEADER_WORDS as u64),
                ("uint HPCC_HDR_MAX_HOPS", hpcc::HPCC_HDR_MAX_HOPS as u64),
                (
                    "uint HPCC_HDR_ENTRY_WORDS",
                    hpcc::HPCC_HDR_ENTRY_WORDS as u64,
                ),
                (
                    "uint HPCC_HDR_OUTBOUND_ENTRY_WORDS",
                    hpcc::HPCC_HDR_OUTBOUND_ENTRY_WORDS as u64,
                ),
                ("uint HPCC_HDR_HIST_DIR", hpcc::HPCC_HDR_HIST_DIR as u64),
                ("uint HPCC_LP_WORDS", hpcc::HPCC_LP_WORDS as u64),
                ("uint HPCC_LP_FLAGS", hpcc::HPCC_LP_FLAGS as u64),
                ("uint HPCC_LP_TX_BYTES", hpcc::HPCC_LP_TX_BYTES as u64),
                ("uint HPCC_LP_LIVE_OFFSET", hpcc::HPCC_LP_LIVE_OFFSET as u64),
                ("uint HPCC_LP_LIVE_CAP", hpcc::HPCC_LP_LIVE_CAP as u64),
                ("uint HPCC_LP_LIVE_COUNT", hpcc::HPCC_LP_LIVE_COUNT as u64),
                ("uint HPCC_LP_OUT_OFFSET", hpcc::HPCC_LP_OUT_OFFSET as u64),
                ("uint HPCC_LP_OUT_CAP", hpcc::HPCC_LP_OUT_CAP as u64),
                ("uint HPCC_LP_OUT_COUNT", hpcc::HPCC_LP_OUT_COUNT as u64),
                ("ulong HPCC_LP_FLAG_HAS_STATE", hpcc::HPCC_LP_FLAG_HAS_STATE),
                ("ulong HPCC_LP_FLAG_STAMPS", hpcc::HPCC_LP_FLAG_STAMPS),
                (
                    "uint HPCC_HIST_HEADER_WORDS",
                    hpcc::HPCC_HIST_HEADER_WORDS as u64,
                ),
                ("uint HPCC_HIST_CAP", hpcc::HPCC_HIST_CAP as u64),
                ("uint HPCC_HIST_LEN", hpcc::HPCC_HIST_LEN as u64),
                (
                    "uint HPCC_HIST_ENTRY_WORDS",
                    hpcc::HPCC_HIST_ENTRY_WORDS as u64,
                ),
            ] {
                let line = format!("{declare} {name} = {value};");
                assert!(source.contains(&line), "{backend}: `{line}`");
            }
        }
    }

    fn roce_generator() -> crate::RoceGenerator {
        let mut controller = DcqcnController::new(DcqcnControllerConfig {
            initial_rate_bps: 10,
            minimum_rate_bps: 3,
            maximum_rate_bps: 20,
            additive_rate_bps: 2,
            hyper_rate_bps: 3,
            g_q63: 4,
            alpha_interval_ns: 5,
            decrease_interval_ns: 6,
            increase_interval_ns: 7,
            fast_recovery_steps: 8,
            clamp_target_rate: true,
        })
        .expect("valid controller");
        controller.alpha_q63 = 11;
        controller.current_rate_bps = 12;
        controller.target_rate_bps = 13;
        controller.next_alpha_ns = u64::MAX;
        controller.next_decrease_ns = 24;
        controller.next_increase_ns = 25;
        controller.stage = 9;
        controller.armed = true;
        controller.alpha_pending = false;
        controller.decrease_pending = true;
        controller.increase_armed = true;
        crate::RoceGenerator {
            pacer: crate::RocePacer {
                first_pacing_time_ns: 15,
                pacing_interval_ns: 16,
                mtu_bytes: 17,
                total_bytes: 180,
            },
            controller,
            pacing_timer_payload: PayloadId(23),
            next_psn: 34,
            snd_una: 17,
            rto_deadline_ns: 99,
            rto_ns: 50,
            pacer_armed: true,
            window_bytes: 8_000,
            variable_window: true,
            congestion_control: crate::RoceCongestionControl::Dcqcn,
        }
    }

    /// Every frame and a stage release move the time from which the next turn counts.
    #[test]
    fn a_roce_row_restores_the_time_of_the_last_frame() {
        let before = roce_generator();
        let mut after = before;
        after.pacer.first_pacing_time_ns += 5;
        let mut row = [0_u64; 43];
        row[6] = after.pacing_timer_payload.0;
        encode_roce_generator(&after, &mut row);
        let mut decoded = before;
        decode_roce_generator(&row, &mut decoded).expect("the row decodes");
        assert_eq!(decoded, after);
    }

    /// Word 39 fixes the congestion mode. A fixed-rate pair must also retain its inert
    /// controller. A DCQCN pair encodes its mode as zero.
    #[test]
    fn nocc_roce_rows_pin_their_mode_and_their_controller() {
        let dcqcn = roce_generator();
        let mut row = [0_u64; 43];
        row[6] = dcqcn.pacing_timer_payload.0;
        encode_roce_generator(&dcqcn, &mut row);
        assert_eq!(row[G_ROCE_CONGESTION_CONTROL], 0);
        let nocc = crate::RoceGenerator {
            controller: crate::DcqcnController::fixed_rate(1_000_000_000),
            variable_window: false,
            congestion_control: crate::RoceCongestionControl::None,
            ..dcqcn
        };
        let mut row = [0_u64; 43];
        row[6] = nocc.pacing_timer_payload.0;
        encode_roce_generator(&nocc, &mut row);
        assert_eq!(row[G_ROCE_CONGESTION_CONTROL], 1);
        let mut decoded = nocc;
        decode_roce_generator(&row, &mut decoded).expect("an untouched row decodes");
        assert_eq!(decoded, nocc);
        let mut flipped = row;
        flipped[G_ROCE_CONGESTION_CONTROL] = 0;
        assert!(decode_roce_generator(&flipped, &mut decoded).is_err());
        // An armed controller is a valid DCQCN state, but not for a pair without congestion
        // control: the device must never have fed it.
        let mut armed = nocc;
        armed.controller.on_feedback(10);
        let mut moved = row;
        encode_roce_generator(&armed, &mut moved);
        let mut decoded = nocc;
        assert_eq!(
            decode_roce_generator(&moved, &mut decoded),
            Err("RoCE row without DCQCN changed its DCQCN controller")
        );
    }

    #[test]
    fn nscc_pacing_and_state_round_trip() {
        use crate::roce_selective::{HostSelectiveRoceState, NsccHost, SelectiveRows};
        let mut pair = crate::RoceGenerator {
            controller: crate::DcqcnController::fixed_rate(100_000_000_000),
            window_bytes: 0,
            variable_window: false,
            congestion_control: crate::RoceCongestionControl::Nscc,
            ..roce_generator()
        };
        let mut row = [0; 43];
        row[6] = pair.pacing_timer_payload.0;
        encode_roce_generator(&pair, &mut row);
        assert_eq!(row[G_ROCE_CONGESTION_CONTROL], 2);
        decode_roce_generator(&row, &mut pair).unwrap();
        let mut changed = pair;
        changed.controller.on_feedback(1);
        encode_roce_generator(&changed, &mut row);
        assert!(decode_roce_generator(&row, &mut pair).is_err());
        let id = FlowId(0);
        let mut tx = host(Vec::new());
        let mut rx = host(Vec::new());
        let cfg =
            crate::nscc::NsccConfig::new(100_000_000_000, 4000, 12000, 9000, u64::MAX).unwrap();
        let mut c = crate::nscc::NsccSender::new(id, cfg, 1000, 128);
        c.state.inflight = -96;
        c.state.increase_mode = true;
        c.state.trigger_qa = true;
        c.resent[1] = 1;
        c.resent_often[1] = 1;
        let mut table = NsccHost::default();
        table.senders.insert(id, c);
        let rows = SelectiveRows {
            senders: Box::new([crate::RoceSelectiveSenderState::new(id, 128, 7)]),
            ..Default::default()
        };
        tx.roce_selective = Some(Box::new(HostSelectiveRoceState::new(rows, Some(table))));
        let mut table = NsccHost::default();
        table.received.insert(id, 4000);
        let rows = SelectiveRows {
            receivers: Box::new([crate::RoceSelectiveReceiverState::new(
                id, 9000, 4000, 128, 64,
            )]),
            ..Default::default()
        };
        rx.roce_selective = Some(Box::new(HostSelectiveRoceState::new(rows, Some(table))));
        for endpoint in [&tx, &rx] {
            assert_eq!(
                mechanism_flags(&image(vec![endpoint.clone()], vec![])),
                MECHANISM_ROCE | MECHANISM_ROCE_SELECTIVE | MECHANISM_NSCC
            );
        }
        let im = image(vec![tx, rx], vec![]);
        let mut words = vec![0; PLAN_TCP_RECEIVER_WORDS];
        let start = append_roce_region(&im, 0, &mut words).unwrap();
        let region = &mut words[start..];
        assert_eq!(region.len(), 8 + 2 + 1 + 12 + 4 + 9 + 16 + 4);
        assert_eq!(
            region.len(),
            crate::device_sizing::roce_region_words(&im).unwrap()
        );
        let mut hosts = im.host_states.clone();
        let table = hosts[0]
            .roce_selective
            .as_mut()
            .unwrap()
            .parts_mut()
            .1
            .unwrap();
        table
            .senders
            .insert(id, crate::nscc::NsccSender::new(id, cfg, 0, 128));
        hosts[1]
            .roce_selective
            .as_mut()
            .unwrap()
            .parts_mut()
            .1
            .unwrap()
            .received
            .insert(id, 0);
        decode_roce_receivers(region, &mut hosts).unwrap();
        assert_eq!(hosts, im.host_states);
        let control = 8 + 2 + 1 + 12 + 4;
        for word in [4, control, control + 9 + 15] {
            region[word] ^= 8;
            assert!(decode_roce_receivers(region, &mut hosts).is_err());
            region[word] ^= 8;
        }
        assert!(decode_roce_receivers(&region[..region.len() - 1], &mut hosts).is_err());
        assert_eq!(&words[3..7], &[0; 4]);
    }

    #[test]
    fn roce_generator_rows_round_trip_every_mutable_word() {
        let original = crate::RoceGenerator {
            pacer_armed: false,
            ..roce_generator()
        };
        let mut row = [0_u64; 43];
        row[6] = original.pacing_timer_payload.0;
        encode_roce_generator(&original, &mut row);
        assert_eq!(row[11], GENERATOR_KIND_ROCE);
        let mut decoded = original;
        decoded.next_psn = 0;
        decoded.snd_una = 0;
        decoded.pacer_armed = true;
        decoded.rto_deadline_ns = 0;
        decoded.controller = crate::DcqcnController::pristine(original.controller.config);
        decode_roce_generator(&row, &mut decoded).expect("row must decode");
        assert_eq!(decoded, original);

        for (word, value) in [
            (G_RATE_TOTAL, 181),
            (G_ROCE_RTO, 51),
            (G_ROCE_WINDOW, 8_001),
            (G_ROCE_VARIABLE_WINDOW, 0),
            (G_DCQCN_G, 5),
            (6, 24),
        ] {
            let mut changed = row;
            changed[word] = value;
            assert!(
                decode_roce_generator(&changed, &mut decoded).is_err(),
                "immutable word {word}"
            );
        }
        let mut changed = row;
        changed[G_PACER_ARMED] = 2;
        assert!(decode_roce_generator(&changed, &mut decoded).is_err());

        // Unknown controller bits and stages beyond fast recovery are corrupt.
        let mut changed = row;
        changed[G_DCQCN_STATE] |= 1 << 36;
        assert!(decode_roce_generator(&changed, &mut decoded).is_err());
        changed[G_DCQCN_STATE] = (row[G_DCQCN_STATE] & !u64::from(u32::MAX)) | 10;
        assert!(decode_roce_generator(&changed, &mut decoded).is_err());
    }

    #[test]
    fn roce_receiver_records_round_trip_and_rows_keep_range_metadata_zero() {
        for last_nack in [None, Some((34, 9)), Some((u64::MAX, u64::MAX))] {
            let original = crate::RoceReceiverState {
                flow: FlowId(2),
                total_bytes: 180,
                expected_psn: 34,
                ack_every_packets: 4,
                packets_since_ack: 2,
                ack_size_bytes: 60,
                nack_interval_ns: 500,
                last_nack: last_nack.map(|(expected_psn, time_ns)| crate::RoceNackMark {
                    expected_psn,
                    time_ns,
                }),
                duplicate_ack: last_nack.is_none(),
            };
            let mut record = [7_u64; ROCE_RECEIVER_WORDS];
            encode_roce_receiver(&original, &mut record);
            let mut decoded = original;
            decoded.last_nack = None;
            decoded.expected_psn = 0;
            decoded.packets_since_ack = 0;
            decode_roce_receiver(&record, &mut decoded).expect("record must decode");
            assert_eq!(decoded, original);
            let mut changed = record;
            changed[RR_ACK_SIZE] += 1;
            assert!(decode_roce_receiver(&changed, &mut decoded).is_err());
            changed = record;
            changed[RR_FLAGS] = 2;
            assert!(decode_roce_receiver(&changed, &mut decoded).is_err());
        }
        let mut row = [9_u64; PLAN_TCP_RECEIVER_WORDS];
        roce_receiver_row(123, &mut row);
        assert_eq!(row, [ROCE_RECEIVER_MARKER, 123, 0, 0, 0, 0, 0]);
    }

    /// ACK metadata word 2 accepts only the packet size and the ECN echo.
    #[test]
    fn roce_ack_word_two_round_trips_the_size_and_the_echo() {
        for (bytes, echo) in [
            (0, false),
            (1_048, true),
            (u32::MAX, true),
            (u32::MAX, false),
        ] {
            let header = crate::RoceAckHeader {
                acknowledgment: 5,
                echoed_sent_time_ns: 6,
                acknowledged_bytes: bytes,
                ce_echo: echo,
            };
            let words = [5, 6, roce_ack_size_echo_word(header)];
            assert_eq!(roce_ack_header_of_words(&words), Some(header));
        }
        assert_eq!(roce_ack_header_of_words(&[0, 0, 1 << 33]), None);
    }

    /// Every source of queue-pair state sets the RoCE bit; host pause state sets the PFC bit.
    #[test]
    fn mechanism_flags_follow_the_image_queue_pair_and_host_pfc_state() {
        assert_eq!(
            mechanism_flags(&image(
                vec![host(vec![generator_state(FlowGeneratorKind::Roce(
                    roce_generator()
                ))])],
                Vec::new(),
            )),
            MECHANISM_ROCE
        );
        let mut receiver_host = host(Vec::new());
        receiver_host.roce_receivers = Some(Box::new([]));
        assert_eq!(
            mechanism_flags(&image(vec![receiver_host], Vec::new())),
            MECHANISM_ROCE
        );
        let header = crate::RoceAckHeader {
            acknowledgment: 0,
            echoed_sent_time_ns: 0,
            acknowledged_bytes: 0,
            ce_echo: false,
        };
        for resident in [
            PacketKind::RoceData(crate::RoceDataHeader {
                psn: 0,
                sent_time_ns: 0,
                retransmission: false,
            }),
            PacketKind::RoceAck(header),
            PacketKind::RoceNack(header),
            PacketKind::RocePacingTimer,
        ] {
            assert_eq!(
                mechanism_flags(&image(vec![host(Vec::new())], vec![resident])),
                MECHANISM_ROCE,
                "{resident:?}"
            );
        }
        let mut paused = image(vec![host(Vec::new())], Vec::new());
        paused.nodes.push(crate::NodeDescriptor {
            id: crate::NodeId(0),
            kind: crate::NodeKind::Host,
            state_slot: 0,
        });
        paused.host_states[0].pfc = Some(Box::default());
        assert_eq!(mechanism_flags(&paused), MECHANISM_PFC);
        assert_eq!(RoundKernel::for_image(&paused), RoundKernel::Mechanisms);
    }

    /// A RoCE region, generator row, receiver marker or live packet rules out the plain kernel.
    #[test]
    fn queue_pair_state_refuses_the_plain_kernel() {
        let mut plan = PlanFixture::clean();
        plan.roce_offset = 0;
        assert_eq!(plan.refusal(), Some(PlainKernelRefusal::RoceRegion));

        let mut plan = PlanFixture::clean();
        plan.generators[PLAN_GENERATOR_WORDS + G_VALID] = 1;
        plan.generators[PLAN_GENERATOR_WORDS + G_OWNER] = 1;
        plan.generators[PLAN_GENERATOR_WORDS + G_KIND] = GENERATOR_KIND_ROCE;
        assert_eq!(
            plan.refusal(),
            Some(PlainKernelRefusal::RoceGenerator { flow: 1, owner: 1 })
        );

        let mut plan = PlanFixture::clean();
        plan.tcp_state[PLAN_TCP_RECEIVER_WORDS] = ROCE_RECEIVER_MARKER;
        assert!(matches!(
            plan.refusal(),
            Some(PlainKernelRefusal::RoceReceiver { flow: 1, .. })
        ));

        for kind in [
            ROCE_DATA_PACKET,
            ROCE_ACK_PACKET,
            ROCE_NACK_PACKET,
            ROCE_PACING_TIMER_PACKET,
        ] {
            let mut plan = PlanFixture::clean();
            plan.fel_records[PK_KIND] = kind;
            assert!(
                matches!(
                    plan.refusal(),
                    Some(PlainKernelRefusal::MechanismPacket { kind: refused, .. }) if refused == kind
                ),
                "kind {kind}"
            );
        }
    }

    /// Readback restores RoCE receivers and retains the token of each sender. Without receivers,
    /// the planner appends no RoCE records.
    #[test]
    fn roce_region_and_tokens_round_trip() {
        let pair = generator_state(FlowGeneratorKind::Roce(roce_generator()));
        let mut sender = host(vec![pair]);
        sender.pfc = Some(Box::default());
        let receiver = crate::RoceReceiverState {
            flow: FlowId(0),
            total_bytes: 180,
            expected_psn: 17,
            ack_every_packets: 1,
            packets_since_ack: 0,
            ack_size_bytes: 64,
            nack_interval_ns: 500,
            last_nack: None,
            duplicate_ack: true,
        };
        let mut receiving = host(Vec::new());
        receiving.roce_receivers = Some(Box::new([receiver]));
        let mut image = image(vec![sender, receiving], Vec::new());
        image.flows.push(crate::FlowDescriptor {
            id: FlowId(0),
            source: crate::NodeId(0),
            target: crate::NodeId(1),
            priority: 3,
            feedback_priority: 0,
            dctcp: false,
            route: Vec::new(),
            reverse_route: Vec::new(),
        });
        image.initial_packets.push(crate::PacketDescriptor {
            id: PayloadId(23),
            flow: FlowId(0),
            size_bytes: 0,
            ecn_marked: false,
            kind: PacketKind::RocePacingTimer,
        });

        let mut words = vec![0_u64; PLAN_TCP_RECEIVER_WORDS];
        let region = append_roce_region(&image, 0, &mut words).expect("a receiver plans a region");
        assert_eq!(region, PLAN_TCP_RECEIVER_WORDS);
        assert_eq!(roce_region_words(&image), ROCE_RECEIVER_WORDS);
        assert_eq!(&words[..2], &[ROCE_RECEIVER_MARKER, region as u64]);
        words[region + RR_EXPECTED] = 34;
        let mut states = image.host_states.clone();
        decode_roce_receivers(&words[region..], &mut states).expect("the region decodes");
        assert_eq!(
            states[1].roce_receivers.as_deref().unwrap()[0].expected_psn,
            34
        );
        let mut empty = image.clone();
        empty.host_states[1].roce_receivers = None;
        let mut untouched = vec![0_u64; 3];
        assert_eq!(append_roce_region(&empty, 0, &mut untouched), None);
        assert_eq!(untouched.len(), 3);

        let by_payload = image
            .initial_packets
            .iter()
            .map(|packet| (packet.id, *packet))
            .collect();
        let tokens = queue_pair_tokens(&image, &by_payload);
        assert_eq!(
            tokens.iter().map(|packet| packet.id.0).collect::<Vec<_>>(),
            vec![23]
        );
    }

    /// Count ticks, timeout firings and up to two packets per frame at `1 + 3 * hops` transitions
    /// each.
    #[test]
    fn roce_transition_bound_covers_ticks_packets_and_timers() {
        let mut image = image(Vec::new(), Vec::new());
        image.stop_time_ns = 160;
        image.flows.push(crate::FlowDescriptor {
            id: FlowId(0),
            source: crate::NodeId(0),
            target: crate::NodeId(1),
            priority: 0,
            feedback_priority: 0,
            dctcp: false,
            route: vec![crate::LinkId(0), crate::LinkId(1)],
            reverse_route: vec![crate::LinkId(2), crate::LinkId(3)],
        });
        let mut roce = roce_generator();
        roce.congestion_control = crate::RoceCongestionControl::None;
        let mut generator = generator_state(FlowGeneratorKind::Roce(roce));
        generator.next_emission.departure_time_ns = 0;
        // 11 frames (0, 16, ..., 160) with 11 replies and 4 timeout firings (`rto_ns` 50 up to 160):
        // a tick per frame and timeout and two per reply; 2 packets per frame (data and its ACK or
        // NACK) at 1 + 3 * 2 transitions each.
        assert_eq!(
            roce_transition_bound(&image, &generator, roce),
            (11 + 2 * 11 + 4) + 4 + 11 * 2 * 7
        );
        roce.rto_ns = 0;
        assert_eq!(
            roce_transition_bound(&image, &generator, roce),
            (11 + 2 * 11) + 11 * 2 * 7
        );
        // DCQCN lowers the rate at the instants of its decrease timer: 0, 40, ..., 160.
        roce.congestion_control = crate::RoceCongestionControl::Dcqcn;
        roce.controller.config.decrease_interval_ns = 40;
        generator.kind = FlowGeneratorKind::Roce(roce);
        assert_eq!(
            roce_transition_bound(&image, &generator, roce),
            (11 + 5 + 2 * 11) + 11 * 2 * 7
        );
    }

    fn swift_generator() -> crate::SwiftGenerator {
        crate::SwiftGenerator {
            mtu_bytes: 1000,
            total_bytes: 10_000,
            pacing_timer_payload: PayloadId(41),
            next_psn: 2,
            snd_una: 1,
            min_rto_ns: 50_000,
            rto_ns: 60_000,
            rto_deadline_ns: 95_000,
            base_target_ns: 20_000,
            hop_ns: 1_000,
            flow_scale_ns: 4_000,
            min_cwnd_q16: 16_384,
            max_cwnd_packets: 64,
            ai_q16: 65_536,
            beta_q16: 52_429,
            max_cut_q16: 32_768,
            ema_q16: 8_192,
            forward_hops: 2,
            rx_target: 12,
            smoothed_rtt_ns: 24_000,
            smoothed_delay_ns: 19_500,
            fcwnd_q16: 131_072,
            ncwnd_q16: 98_304,
            fabric_marker_ns: 10_000,
            nic_marker_ns: 12_000,
            inter_packet_gap_ns: 500,
            last_send_ns: 15_000,
            retransmit_count: 1,
            ncwnd_direction: crate::swift::SWIFT_NIC_DECREASE,
            has_sample: true,
            has_sent: true,
            in_retransmit: true,
            pacer_armed: true,
        }
    }

    #[test]
    fn swift_mechanism_flags_and_plain_kernel_refusal() {
        assert_eq!(
            mechanism_flags(&image(
                vec![host(vec![generator_state(FlowGeneratorKind::Swift(
                    swift_generator()
                ))])],
                Vec::new(),
            )),
            MECHANISM_SWIFT
        );
        let mut receiver_host = host(Vec::new());
        receiver_host.swift_receivers = Some(Box::new(crate::SwiftHostReceivers {
            falcon: None,
            receivers: Vec::new().into(),
        }));
        assert_eq!(
            mechanism_flags(&image(vec![receiver_host], Vec::new())),
            MECHANISM_SWIFT
        );
        for resident in [
            PacketKind::SwiftData(crate::SwiftDataHeader {
                psn: 0,
                t1_ns: 0,
                departed: false,
                retransmission: false,
            }),
            PacketKind::SwiftAck(crate::SwiftAckHeader {
                acknowledgment: 0,
                t1_ns: 0,
                meta: 0,
            }),
            PacketKind::SwiftNack(crate::SwiftAckHeader {
                acknowledgment: 0,
                t1_ns: 0,
                meta: 0,
            }),
            PacketKind::SwiftResourceNack(crate::SwiftAckHeader {
                acknowledgment: 0,
                t1_ns: 0,
                meta: 0,
            }),
            PacketKind::SwiftPacingTimer,
            PacketKind::SwiftDrainTimer,
        ] {
            assert_eq!(
                mechanism_flags(&image(vec![host(Vec::new())], vec![resident])),
                MECHANISM_SWIFT,
                "{resident:?}"
            );
        }

        let mut plan = PlanFixture::clean();
        plan.generators[PLAN_GENERATOR_WORDS + G_VALID] = 1;
        plan.generators[PLAN_GENERATOR_WORDS + G_OWNER] = 1;
        plan.generators[PLAN_GENERATOR_WORDS + G_KIND] = GENERATOR_KIND_SWIFT;
        assert_eq!(
            plan.refusal(),
            Some(PlainKernelRefusal::SwiftGenerator { flow: 1, owner: 1 })
        );

        let mut plan = PlanFixture::clean();
        plan.tcp_state[PLAN_TCP_RECEIVER_WORDS] = SWIFT_RECEIVER_MARKER;
        assert!(matches!(
            plan.refusal(),
            Some(PlainKernelRefusal::SwiftReceiver { flow: 1, .. })
        ));

        for kind in [
            SWIFT_DATA_PACKET,
            SWIFT_ACK_PACKET,
            SWIFT_NACK_PACKET,
            SWIFT_RESOURCE_NACK_PACKET,
            SWIFT_PACING_TIMER_PACKET,
            SWIFT_DRAIN_TIMER_PACKET,
        ] {
            let mut plan = PlanFixture::clean();
            plan.fel_records[PK_KIND] = kind;
            assert!(
                matches!(
                    plan.refusal(),
                    Some(PlainKernelRefusal::MechanismPacket { kind: refused, .. }) if refused == kind
                ),
                "kind {kind}"
            );
        }
    }

    #[test]
    fn a_falcon_row_keeps_the_state_of_the_card() {
        let config = crate::falcon::FalconConfig::default_for(1000);
        let mut sender = crate::falcon::new_sender(swift_generator(), config);
        sender.control.last_send_ns = 15_000;
        let original = crate::FalconHandle {
            mtu_bytes: 1000,
            total_bytes: 10_000,
            pacing_timer_payload: PayloadId(41),
            timer_ns: Some(95_000),
            pacer_armed: true,
        };
        for (timer_ns, pacer_armed) in [(Some(95_000), true), (None, false)] {
            let expected = crate::FalconHandle {
                timer_ns,
                pacer_armed,
                ..original
            };
            let mut row = [7_u64; 43];
            row[6] = 41;
            encode_falcon_generator(expected, &sender, &mut row);
            assert_eq!(row[G_SWIFT_SND_UNA], 0);
            assert_eq!(row[G_SWIFT_LAST_SEND], 15_000);
            let mut handle = original;
            decode_falcon_generator(&row, &mut handle).unwrap();
            assert_eq!(handle, expected);
            for (word, value) in [(6, 40), (11, 5), (G_SWIFT_TOTAL, 9_999), (G_PACER_ARMED, 2)] {
                let mut wrong = row;
                wrong[word] = value;
                assert!(decode_falcon_generator(&wrong, &mut handle).is_err());
            }
        }

        // The device may take twice the steps of Swift's bound without its own timer's part.
        let generator = generator_state(FlowGeneratorKind::Falcon(original));
        let img = image(vec![host(vec![generator])], Vec::new());
        let swift = crate::SwiftGenerator {
            min_rto_ns: 0,
            ..swift_generator()
        };
        assert_eq!(
            falcon_transition_bound(&img, &generator, original),
            2 * swift_transition_bound(&img, &generator, swift)
        );
    }

    #[test]
    fn swift_generator_and_receiver_region_round_trip() {
        let original = swift_generator();
        let mut row = [0_u64; 43];
        row[6] = original.pacing_timer_payload.0;
        encode_swift_generator(&original, 777, &mut row);
        let mut decoded = original;
        decoded.next_psn = 0;
        decoded.snd_una = 0;
        decoded.fcwnd_q16 = 0;
        decoded.ncwnd_q16 = 0;
        decoded.retransmit_count = 0;
        decoded.ncwnd_direction = crate::swift::SWIFT_NIC_INCREASE;
        decoded.has_sample = false;
        decoded.has_sent = false;
        decoded.in_retransmit = false;
        decoded.pacer_armed = false;
        decode_swift_generator(&row, &mut decoded).expect("Swift generator row decodes");
        assert_eq!(decoded, original);

        let receiver = crate::SwiftReceiverState {
            flow: FlowId(0),
            total_bytes: 10_000,
            mtu_bytes: 1000,
            ack_every_packets: 1,
            packets_since_ack: 0,
            ack_size_bytes: 64,
            nack_interval_ns: 1000,
            last_nack: Some(crate::RoceNackMark {
                expected_psn: 2,
                time_ns: 9_000,
            }),
            duplicate_ack: true,
            drain_timer_payload: PayloadId(42),
            rx_packets: 4,
            rx_bytes: 4000,
            rx_service_bps: 10_000_000_000,
            ema_q16: 8192,
            expected_psn: 2,
            used_packets: 2,
            used_bytes: 1800,
            ema_packets_q16: 131_072,
            ema_bytes_q16: (1_u128 << 70) + 99,
            last_finish_ns: 20_000,
            drain_armed: true,
            ring_head: 1,
            ring_len: 2,
            ring: vec![
                crate::SwiftRxReservation {
                    finish_ns: 10_000,
                    bytes: 800,
                },
                crate::SwiftRxReservation {
                    finish_ns: 12_000,
                    bytes: 1000,
                },
                crate::SwiftRxReservation {
                    finish_ns: 15_000,
                    bytes: 800,
                },
                crate::SwiftRxReservation::default(),
            ],
        };
        let mut receiving = host(Vec::new());
        receiving.swift_receivers = Some(Box::new(crate::SwiftHostReceivers {
            falcon: None,
            receivers: vec![receiver.clone()].into(),
        }));
        let mut sender = host(vec![generator_state(FlowGeneratorKind::Swift(original))]);
        let mut pfc = crate::HostPfcState::default();
        pfc.paused_by_controller[2].insert(crate::NodeId(9));
        sender.pfc = Some(Box::new(pfc));
        let mut img = image(vec![sender, receiving], Vec::new());
        img.flows.push(crate::FlowDescriptor {
            id: FlowId(0),
            source: crate::NodeId(0),
            target: crate::NodeId(1),
            priority: 2,
            feedback_priority: 0,
            dctcp: false,
            route: Vec::new(),
            reverse_route: Vec::new(),
        });
        img.initial_packets.push(crate::PacketDescriptor {
            id: PayloadId(41),
            flow: FlowId(0),
            size_bytes: 0,
            ecn_marked: false,
            kind: PacketKind::SwiftPacingTimer,
        });
        img.initial_packets.push(crate::PacketDescriptor {
            id: PayloadId(42),
            flow: FlowId(0),
            size_bytes: 0,
            ecn_marked: false,
            kind: PacketKind::SwiftDrainTimer,
        });

        let mut words = vec![0_u64; PLAN_TCP_RECEIVER_WORDS];
        let mut scale_offsets = std::collections::BTreeMap::new();
        let region = append_swift_region(&img, 0, &mut words, &mut scale_offsets)
            .expect("a receiver plans a Swift region");
        assert_eq!(words[0], SWIFT_RECEIVER_MARKER);
        assert_eq!(words[1] as usize, region.offset);
        assert!(scale_offsets.contains_key(&0));

        let mut states = img.host_states.clone();
        let dst = &mut states[1].swift_receivers.as_deref_mut().unwrap().receivers[0];
        dst.expected_psn = 0;
        dst.used_packets = 0;
        dst.ema_bytes_q16 = 0;
        dst.drain_armed = false;
        dst.ring_len = 0;
        decode_swift_receivers(&words[region.offset..], &mut states)
            .expect("Swift receivers decode");
        assert_eq!(
            states[1].swift_receivers.as_deref().unwrap().receivers[0],
            receiver
        );

        let by_payload = img
            .initial_packets
            .iter()
            .map(|packet| (packet.id, *packet))
            .collect();
        let tokens = queue_pair_tokens(&img, &by_payload);
        assert_eq!(
            tokens.iter().map(|packet| packet.id.0).collect::<Vec<_>>(),
            vec![41, 42]
        );

        let data_hdr = crate::SwiftDataHeader {
            psn: 2048,
            t1_ns: 9_000,
            retransmission: true,
            departed: true,
        };
        let data_words = [
            data_hdr.psn,
            data_hdr.t1_ns,
            swift_data_flags_word(data_hdr),
        ];
        assert_eq!(swift_data_header_of_words(&data_words), Some(data_hdr));
        assert_eq!(swift_data_header_of_words(&[0, 0, 4]), None);

        let ack_meta = crate::swift::pack_ack_meta(1024, 55, true);
        let ack_words = [4096, 9_000, ack_meta];
        let ack_hdr = swift_ack_header_of_words(&ack_words).expect("valid ack meta");
        assert_eq!(ack_hdr.acknowledgment, 4096);
        assert_eq!(ack_hdr.meta, ack_meta);
        assert_eq!(swift_ack_header_of_words(&[0, 0, u64::MAX]), None);

        let mut observed = crate::PacketDescriptor {
            id: PayloadId(50),
            flow: FlowId(0),
            size_bytes: 1024,
            ecn_marked: false,
            kind: PacketKind::SwiftData(crate::SwiftDataHeader {
                departed: false,
                ..data_hdr
            }),
        };
        let stamped = crate::PacketDescriptor {
            ecn_marked: true,
            kind: PacketKind::SwiftData(data_hdr),
            ..observed
        };
        merge_observed_packet(&mut observed, stamped).unwrap();
        assert!(observed.ecn_marked);
        assert_eq!(observed.kind, PacketKind::SwiftData(data_hdr));

        let bound = swift_transition_bound(&img, &img.host_states[0].generators[0], original);
        assert!(bound > 0);
    }
}
