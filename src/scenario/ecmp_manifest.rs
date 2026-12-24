//! INPUT-only routing manifest exported for LeanGuard.
//!
//! The manifest carries only scenario inputs and physical-fabric LP ownership: policy, seed,
//! topology parameters, host attachments, directed physical packet links (excluding virtual
//! notify lanes), empty random flow sets, and canonical per-flow semantic key inputs. It NEVER
//! carries Rust-computed hashes, chosen routes, or precomputed valid-next-hop lists.

use std::fmt::Write;

use days_executor::{LinkId, NodeId};

use crate::topos::build::PairingPolicy;

/// Which routing policy a scenario selects.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EcmpManifestPolicy {
    FatTreeEcmp,
    SimAiEcmp,
    ShortestPath,
}

/// Topology parameters needed by Lean to reconstruct and verify the physical fabric.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EcmpTopologyParams {
    FatTree {
        k: u64,
    },
    SpectrumX {
        gpus: u32,
        gpus_per_server: u32,
        nics_per_asw: u32,
        asws: u32,
        psws: u32,
    },
    /// Shortest-path graph. The canonical directed links supply the edges,
    /// including each torus port (low 32 bits identify the graph vertex).
    Graph {
        switches: u64,
    },
}

/// One physical host attachment and its host LP.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpHostAttachment {
    pub host_id: u64,
    pub host_lp: NodeId,
    pub switch_id: u64,
}

/// Physical endpoint of a directed packet link.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EcmpPhysicalEndpoint {
    Host(u64),
    Switch(u64),
}

impl EcmpPhysicalEndpoint {
    fn write_token(self, out: &mut String) {
        match self {
            Self::Host(id) => write!(out, "H:{id}").expect("writing to String cannot fail"),
            Self::Switch(id) => write!(out, "S:{id}").expect("writing to String cannot fail"),
        }
    }
}

/// One directed physical packet link and its sending LP (excludes virtual host-to-host lanes).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpPhysicalLink {
    pub link_id: LinkId,
    pub source: EcmpPhysicalEndpoint,
    pub target: EcmpPhysicalEndpoint,
    pub sending_lp: NodeId,
}

/// Pre-hash semantic key fields for one canonical flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EcmpFlowKeyInputs {
    NonRouted,
    Explicit {
        priority: u8,
        duplicate_ordinal: u64,
    },
    SetMember {
        flow_count: u64,
        priority: u8,
        pairing: PairingPolicy,
        duplicate_ordinal: u64,
        member_ordinal: u64,
    },
    CollectiveStage {
        flow_count: u64,
        duplicate_ordinal: u64,
        phase: u8,
        channel: u32,
        rank: u32,
        step: u32,
    },
}

/// Pre-hash termination input for one routed flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EcmpTerminationInputs {
    Bytes(u64),
    DurationNs(u64),
}

/// Named DCQCN controller inputs exported directly from scenario configuration without calling
/// `DcqcnTrafficKey::seed_words`, so Lean assembles the SplitMix64 fold independently.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpDcqcnInputs {
    pub initial_rate_bps: u64,
    pub minimum_rate_bps: u64,
    pub maximum_rate_bps: u64,
    pub additive_rate_bps: u64,
    pub hyper_rate_bps: u64,
    pub g_q63: u64,
    pub alpha_interval_ns: u64,
    pub decrease_interval_ns: u64,
    pub increase_interval_ns: u64,
    pub fast_recovery_steps: u32,
    pub clamp_target_rate: bool,
    pub cnp_interval_ns: u64,
    /// The tick of an unreliable flow, or the time of a full packet of a queue pair at the maximum
    /// rate.
    pub pacing_interval_ns: u64,
    pub cnp_priority: u8,
}

/// Pre-hash Swift delay-based congestion-control parameters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpSwiftInputs {
    pub base_target_ns: u64,
    pub hop_ns: u64,
    pub flow_scale_ns: u64,
    pub min_cwnd_q16: u64,
    pub max_cwnd_packets: u64,
    pub initial_cwnd_q16: u64,
    pub ai_q16: u32,
    pub beta_q16: u32,
    pub max_cut_q16: u32,
    pub ema_q16: u32,
    pub rx_packets: u64,
    pub rx_bytes: u64,
    pub rx_service_bps: u64,
    pub rx_target: u8,
    pub feedback_priority: u8,
}

/// Pre-hash transport/controller parameters for one routed flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EcmpTrafficKindInputs {
    Constant,
    TcpReno,
    TcpCubic,
    TcpDctcp,
    Dcqcn {
        dcqcn: EcmpDcqcnInputs,
    },
    RoceDcqcn {
        dcqcn: EcmpDcqcnInputs,
        retransmit_timeout_ns: u64,
        ack_every_packets: u64,
        nack_interval_ns: u64,
        duplicate_ack: bool,
        ack_size_bytes: u64,
        window_bytes: u64,
        variable_window: bool,
    },
    RoceLineRate {
        feedback_priority: u8,
        retransmit_timeout_ns: u64,
        ack_every_packets: u64,
        nack_interval_ns: u64,
        duplicate_ack: bool,
        ack_size_bytes: u64,
        window_bytes: u64,
        variable_window: bool,
    },
    RoceSwift {
        swift: EcmpSwiftInputs,
        retransmit_timeout_ns: u64,
        ack_every_packets: u64,
        nack_interval_ns: u64,
        duplicate_ack: bool,
        ack_size_bytes: u64,
    },
    RoceHpcc {
        base_rtt_ns: u64,
        target_ppm: u32,
        ai_bytes: u64,
        max_stage: u32,
        min_rate_bps: Option<u64>,
        max_rate_bps: Option<u64>,
        int_bytes_per_hop: u64,
        feedback_priority: u8,
        retransmit_timeout_ns: u64,
        ack_every_packets: u64,
        nack_interval_ns: u64,
        duplicate_ack: bool,
        ack_size_bytes: u64,
    },
}

/// Pre-hash semantic traffic key fields for one routed flow.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpTrafficInputs {
    pub initial_delay_ns: u64,
    pub interval_ns: u64,
    pub packet_size_bytes: u64,
    pub termination: EcmpTerminationInputs,
    pub kind: EcmpTrafficKindInputs,
}

/// One canonical flow entry (in ascending `flow_id` order).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EcmpFlowInputs {
    pub flow_id: u64,
    pub routed: bool,
    pub source_host: u64,
    pub target_host: u64,
    pub key: EcmpFlowKeyInputs,
    pub traffic: Option<EcmpTrafficInputs>,
}

/// Complete INPUT-only routing manifest for one scenario.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EcmpInputManifest {
    pub policy: EcmpManifestPolicy,
    pub seed: u64,
    pub topology: EcmpTopologyParams,
    pub hosts: Vec<EcmpHostAttachment>,
    pub links: Vec<EcmpPhysicalLink>,
    /// Zero-member random declarations, including duplicates, in the count-zero prefix.
    pub empty_random_sets: usize,
    pub flows: Vec<EcmpFlowInputs>,
}

const MANIFEST_HEADER: &str = "kind,policy,seed,topology_params,host_id,host_lp,switch_id,link_id,src_endpoint,dst_endpoint,sending_lp,flow_id,routed,flow_key_kind,flow_src,flow_dst,key_fields,traffic_fields\n";

impl EcmpInputManifest {
    /// Serializes this INPUT-only manifest in canonical deterministic CSV order.
    pub fn to_csv(&self) -> String {
        let mut csv = String::from(MANIFEST_HEADER);

        let policy_name = match self.policy {
            EcmpManifestPolicy::ShortestPath => "shortest_path",
            EcmpManifestPolicy::FatTreeEcmp => "fat_tree_ecmp",
            EcmpManifestPolicy::SimAiEcmp => "simai_ecmp",
        };
        let topo_str = match self.topology {
            EcmpTopologyParams::Graph { switches } => switches.to_string(),
            EcmpTopologyParams::FatTree { k } => format!("{k}"),
            EcmpTopologyParams::SpectrumX {
                gpus,
                gpus_per_server,
                nics_per_asw,
                asws,
                psws,
            } => format!("{gpus};{gpus_per_server};{nics_per_asw};{asws};{psws}"),
        };
        writeln!(
            csv,
            "config,{policy_name},{},{topo_str},,,,,,,,,,,,,,",
            self.seed
        )
        .expect("writing to String cannot fail");

        let mut hosts = self.hosts.clone();
        hosts.sort_by_key(|host| host.host_id);
        for host in &hosts {
            writeln!(
                csv,
                "host,,,,{},{},{},,,,,,,,,,,",
                host.host_id, host.host_lp.0, host.switch_id
            )
            .expect("writing to String cannot fail");
        }

        let mut links = self.links.clone();
        links.sort_by_key(|link| link.link_id);
        for link in &links {
            let mut src = String::new();
            let mut dst = String::new();
            link.source.write_token(&mut src);
            link.target.write_token(&mut dst);
            writeln!(
                csv,
                "link,,,,,,,{},{src},{dst},{},,,,,,,",
                link.link_id.0, link.sending_lp.0
            )
            .expect("writing to String cannot fail");
        }

        for _ in 0..self.empty_random_sets {
            csv.push_str("empty_random_set,,,,,,,,,,,,,,,,,\n");
        }

        for flow in &self.flows {
            let routed = u8::from(flow.routed);
            let (key_kind, key_fields) = match flow.key {
                EcmpFlowKeyInputs::NonRouted => ("non_routed", String::new()),
                EcmpFlowKeyInputs::Explicit {
                    priority,
                    duplicate_ordinal,
                } => ("explicit", format!("{priority};{duplicate_ordinal}")),
                EcmpFlowKeyInputs::SetMember {
                    flow_count,
                    priority,
                    pairing,
                    duplicate_ordinal,
                    member_ordinal,
                } => {
                    let pairing_name = match pairing {
                        PairingPolicy::Random => "random",
                        PairingPolicy::SwitchOffsetHalf => "switch_offset_half",
                        PairingPolicy::SameSwitchNext => "same_switch_next",
                    };
                    (
                        "set_member",
                        format!(
                            "{flow_count};{priority};{pairing_name};{duplicate_ordinal};{member_ordinal}"
                        ),
                    )
                }
                EcmpFlowKeyInputs::CollectiveStage {
                    flow_count,
                    duplicate_ordinal,
                    phase,
                    channel,
                    rank,
                    step,
                } => (
                    "collective_stage",
                    format!("{flow_count};{duplicate_ordinal};{phase};{channel};{rank};{step}"),
                ),
            };
            let traffic_fields = match flow.traffic {
                None => String::new(),
                Some(traffic) => format_traffic_inputs(traffic),
            };
            writeln!(
                csv,
                "flow,,,,,,,,,,,{},{routed},{key_kind},{},{},{key_fields},{traffic_fields}",
                flow.flow_id, flow.source_host, flow.target_host
            )
            .expect("writing to String cannot fail");
        }

        csv
    }
}

fn format_traffic_inputs(traffic: EcmpTrafficInputs) -> String {
    let mut out = String::new();
    let (term_kind, term_val) = match traffic.termination {
        EcmpTerminationInputs::Bytes(bytes) => ("bytes", bytes),
        EcmpTerminationInputs::DurationNs(ns) => ("duration_ns", ns),
    };
    write!(
        out,
        "{};{};{};{term_kind};{term_val};",
        traffic.initial_delay_ns, traffic.interval_ns, traffic.packet_size_bytes
    )
    .expect("writing to String cannot fail");
    match traffic.kind {
        EcmpTrafficKindInputs::Constant => out.push_str("constant"),
        EcmpTrafficKindInputs::TcpReno => out.push_str("tcp_reno"),
        EcmpTrafficKindInputs::TcpCubic => out.push_str("tcp_cubic"),
        EcmpTrafficKindInputs::TcpDctcp => out.push_str("tcp_dctcp"),
        EcmpTrafficKindInputs::Dcqcn { dcqcn } => {
            out.push_str("dcqcn");
            write_dcqcn_named_fields(dcqcn, &mut out);
        }
        EcmpTrafficKindInputs::RoceDcqcn {
            dcqcn,
            retransmit_timeout_ns,
            ack_every_packets,
            nack_interval_ns,
            duplicate_ack,
            ack_size_bytes,
            window_bytes,
            variable_window,
        } => {
            out.push_str("roce_dcqcn");
            write_dcqcn_named_fields(dcqcn, &mut out);
            write!(
                out,
                ";{retransmit_timeout_ns};{ack_every_packets};{nack_interval_ns};{};{ack_size_bytes};{window_bytes};{}",
                u8::from(duplicate_ack),
                u8::from(variable_window)
            )
            .expect("writing to String cannot fail");
        }
        EcmpTrafficKindInputs::RoceLineRate {
            feedback_priority,
            retransmit_timeout_ns,
            ack_every_packets,
            nack_interval_ns,
            duplicate_ack,
            ack_size_bytes,
            window_bytes,
            variable_window,
        } => {
            write!(
                out,
                "roce_line_rate;{feedback_priority};{retransmit_timeout_ns};{ack_every_packets};{nack_interval_ns};{};{ack_size_bytes};{window_bytes};{}",
                u8::from(duplicate_ack),
                u8::from(variable_window)
            )
            .expect("writing to String cannot fail");
        }
        EcmpTrafficKindInputs::RoceSwift {
            swift,
            retransmit_timeout_ns,
            ack_every_packets,
            nack_interval_ns,
            duplicate_ack,
            ack_size_bytes,
        } => {
            write!(
                out,
                "roce_swift;{};{};{};{};{};{};{};{};{};{};{};{};{};{};{};{retransmit_timeout_ns};{ack_every_packets};{nack_interval_ns};{};{ack_size_bytes}",
                swift.base_target_ns,
                swift.hop_ns,
                swift.flow_scale_ns,
                swift.min_cwnd_q16,
                swift.max_cwnd_packets,
                swift.initial_cwnd_q16,
                swift.ai_q16,
                swift.beta_q16,
                swift.max_cut_q16,
                swift.ema_q16,
                swift.rx_packets,
                swift.rx_bytes,
                swift.rx_service_bps,
                swift.rx_target,
                swift.feedback_priority,
                u8::from(duplicate_ack),
            )
            .expect("writing to String cannot fail");
        }
        EcmpTrafficKindInputs::RoceHpcc {
            base_rtt_ns,
            target_ppm,
            ai_bytes,
            max_stage,
            min_rate_bps,
            max_rate_bps,
            int_bytes_per_hop,
            feedback_priority,
            retransmit_timeout_ns,
            ack_every_packets,
            nack_interval_ns,
            duplicate_ack,
            ack_size_bytes,
        } => {
            write!(
                out,
                "roce_hpcc;{base_rtt_ns};{target_ppm};{ai_bytes};{max_stage};{};{};{int_bytes_per_hop};{feedback_priority};{retransmit_timeout_ns};{ack_every_packets};{nack_interval_ns};{};{ack_size_bytes}",
                min_rate_bps.unwrap_or(0),
                max_rate_bps.unwrap_or(0),
                u8::from(duplicate_ack),
            )
            .expect("writing to String cannot fail");
        }
    }
    out
}

fn write_dcqcn_named_fields(dcqcn: EcmpDcqcnInputs, out: &mut String) {
    write!(
        out,
        ";initial_rate_bps={};minimum_rate_bps={};maximum_rate_bps={};additive_rate_bps={};hyper_rate_bps={};g_q63={};alpha_interval_ns={};decrease_interval_ns={};increase_interval_ns={};fast_recovery_steps={};clamp_target_rate={};cnp_interval_ns={};pacing_interval_ns={};cnp_priority={}",
        dcqcn.initial_rate_bps,
        dcqcn.minimum_rate_bps,
        dcqcn.maximum_rate_bps,
        dcqcn.additive_rate_bps,
        dcqcn.hyper_rate_bps,
        dcqcn.g_q63,
        dcqcn.alpha_interval_ns,
        dcqcn.decrease_interval_ns,
        dcqcn.increase_interval_ns,
        dcqcn.fast_recovery_steps,
        u8::from(dcqcn.clamp_target_rate),
        dcqcn.cnp_interval_ns,
        dcqcn.pacing_interval_ns,
        dcqcn.cnp_priority,
    )
    .expect("writing to String cannot fail");
}
