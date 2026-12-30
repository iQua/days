//! Immutable route inputs and the two queue inventories delimiting a trace.
use std::collections::BTreeMap;
use std::fmt::Write;

use super::bit;
use super::transport::TransportWitnesses;
use super::witnesses::{ProducerWitnesses, event_kind, hop, list};
use crate::mechanism_trace::{flow_phase, naturals, optional_u64, rational, rationals};
use crate::{
    DropMarkPolicy, HostState, NodeKind, PacketDescriptor, PayloadId, SchedulerKind,
    SimulationImage, StageRole, SwitchState,
};

impl ProducerWitnesses {
    pub(super) fn new(image: &SimulationImage) -> Self {
        let mut out = Self {
            run: "seed,stop_time_ns,exclusive_horizon_ns,dispatches\n".into(),
            flows: "flow_id,source,target,priority,feedback_priority,route,reverse_route\n".into(),
            links: "link_id,source,target,rate_bps,propagation_ns\n".into(),
            channels: "channel_id,source,target,link_id,kind,min_delay_ns\n".into(),
            nodes: "at,node_id,role,physical_switch,next_origin_seq,next_payload_seq,sourced,received,arrived,dropped,departed\n".into(),
            queues: "at,node_id,queue_id,link_id,waiting,in_service,ready,pfc,capacity_packets,policy,capacity_bytes,kmin,kmax,pmax_num,pmax_den,scheduler,weights,cursor,counters,virtual_time,last_updated_ns,finish_times,tags\n".into(),
            monitors: "at,node_id,queue_id,controlled_link,control_channel,priority,capacity,max_frame,xoff,xon,occupancy,asserted\n".into(),
            pauses: "at,node_id,queue_id,priority,controllers,waiting_flows\n".into(),
            stages: "at,node_id,flow_id,group_kind,group_id,rank,phase,channel,step,offset_bytes,chunk_bytes,local,inbound,inbound_required,local_completed,inbound_bytes,activated\n".into(),
            events: "at,action,time_ns,event_phase,event_origin_node,event_origin_sequence,kind,target,payload,hop,disposition,ce,enqueued\n".into(),
            packets: "at,payload,flow_id,kind,size_bytes,ce,sequence,sent_time_ns,retransmission,ack,acked_bytes,echo_ns,ce_echo,controlled_link,priority,pause\n".into(),
            progress: "at,ordinal,node_id,flow_id,cause,cause_flow_id,cause_kind,segment_sequence,segment_bytes,arrival_bytes,ack_number,cause_origin_ns,cause_delay_ns,before_local_completed,after_local_completed,before_inbound_bytes,after_inbound_bytes,activated,after_packets_emitted,after_bytes_emitted,after_status,after_next_time_ns,after_local_complete,after_inbound_complete\n".into(),
            transport: TransportWitnesses::new(),
        };
        for flow in &image.flows {
            writeln!(
                out.flows,
                "{},{},{},{},{},{},{}",
                flow.id.0,
                flow.source.0,
                flow.target.0,
                flow.priority,
                flow.feedback_priority,
                list(flow.route.iter().map(|id| id.0)),
                list(flow.reverse_route.iter().map(|id| id.0))
            )
            .unwrap();
        }
        for link in &image.links {
            writeln!(
                out.links,
                "{},{},{},{},{}",
                link.id.0, link.source.0, link.target.0, link.rate_bps, link.propagation_ns
            )
            .unwrap();
        }
        for (i, c) in image.channels.iter().enumerate() {
            writeln!(
                out.channels,
                "{i},{},{},{},{},{}",
                c.source.0,
                c.target.0,
                c.link.0,
                event_kind(c.event_kind),
                c.min_delay_ns
            )
            .unwrap();
        }
        out
    }

    pub(super) fn boundary(
        &mut self,
        at: &str,
        image: &SimulationImage,
        hosts: &[HostState],
        switches: &[SwitchState],
        packets: &BTreeMap<PayloadId, PacketDescriptor>,
    ) {
        for node in &image.nodes {
            let id = node.id.0;
            let slot = node.state_slot as usize;
            // The next physical hop at a waiting or busy sender. The pending event
            // names the same hop at a busy sender, even after the packet has departed.
            let position = |payload: &PayloadId| {
                let index = hop(image, &packets[payload], node.id);
                format!("{}:{}", payload.0, optional_u64(index.map(|i| i as u64)))
            };
            match node.kind {
                NodeKind::Host => {
                    let h = &hosts[slot];
                    writeln!(
                        self.nodes,
                        "{at},{id},host,,{},{},{},{},,,{}",
                        h.next_origin_seq,
                        h.next_payload_seq,
                        h.sourced_packets,
                        h.received_packets,
                        h.departed_packets
                    )
                    .unwrap();
                    // `pfc` says that the host has rows in `pauses`, as a host with only a card does.
                    writeln!(
                        self.queues,
                        "{at},{id},0,{},{},{},{},{},,,,,,,,host_fifo,,,,,,,",
                        h.egress_link.0,
                        h.queue.iter().map(position).collect::<Vec<_>>().join(";"),
                        h.in_service.as_ref().map(position).unwrap_or_default(),
                        bit(h.tx_ready_pending),
                        bit(h.pfc.is_some())
                    )
                    .unwrap();
                    if let Some(pfc) = &h.pfc {
                        for (priority, controllers) in pfc.paused_by_controller.iter().enumerate() {
                            writeln!(
                                self.pauses,
                                "{at},{id},0,{priority},{},{}",
                                list(controllers.iter().map(|n| n.0)),
                                list(
                                    pfc.waiting[priority]
                                        .iter()
                                        .map(|p| h.generators[*p].flow.0)
                                )
                            )
                            .unwrap();
                        }
                    }
                    for (generator, stage) in h.generators_with_stages() {
                        let Some(stage) = stage else { continue };
                        write!(self.stages, "{at},{id},{},", generator.flow.0).unwrap();
                        match stage.role {
                            StageRole::Collective(c) => {
                                let (phase, channel, rank, step) = c.flow_position();
                                write!(
                                    self.stages,
                                    "collective,{},{},{},{},{},{},{},",
                                    c.collective_id,
                                    rank,
                                    flow_phase(phase),
                                    channel,
                                    step,
                                    c.chunk_offset_bytes,
                                    c.chunk_bytes
                                )
                            }
                            StageRole::Compute(c) => {
                                write!(self.stages, "compute,{},{},,0,0,0,0,", c.compute_id, c.rank)
                            }
                        }
                        .unwrap();
                        let d = stage.dependencies;
                        writeln!(
                            self.stages,
                            "{},{},{},{},{},{}",
                            list(d.local.iter(&image.stage_joins).map(|f| f.0)),
                            list(d.inbound.iter(&image.stage_joins).map(|f| f.0)),
                            d.inbound_predecessor_bytes,
                            d.local_completed,
                            d.inbound_bytes_received,
                            bit(stage.activated)
                        )
                        .unwrap();
                    }
                }
                NodeKind::Switch => {
                    let s = &switches[slot];
                    writeln!(
                        self.nodes,
                        "{at},{id},switch,{},{},,,,{},{},{}",
                        s.physical_switch,
                        s.next_origin_seq,
                        s.arrived_packets,
                        s.dropped_packets,
                        s.departed_packets
                    )
                    .unwrap();
                    for (i, q) in s.queues.iter().enumerate() {
                        if let Some(crate::SwitchLinkControl::Sack(port)) = &q.pfc {
                            for (&payload, row) in &port.live {
                                self.transport.sack_ack(at, id, payload, row);
                            }
                        }
                        write!(
                            self.queues,
                            "{at},{id},{i},{},{},{},{},{},{},",
                            optional_u64(q.egress_link.map(|l| l.0)),
                            q.queue.iter().map(position).collect::<Vec<_>>().join(";"),
                            q.in_service.as_ref().map(position).unwrap_or_default(),
                            bit(q.tx_ready_pending),
                            bit(q.pfc_state().is_some()),
                            q.queue_capacity_packets
                        )
                        .unwrap();
                        match q.drop_mark {
                            DropMarkPolicy::TailDrop => self.queues.push_str("taildrop,,,,,,"),
                            DropMarkPolicy::EcnRamp(p) | DropMarkPolicy::EcnRampAtDeparture(p) => {
                                write!(
                                    self.queues,
                                    "ecn_ramp,{},{},{},{},{},",
                                    p.capacity_bytes,
                                    p.kmin_bytes,
                                    p.kmax_bytes,
                                    p.pmax_numerator,
                                    p.pmax_denominator
                                )
                                .unwrap()
                            }
                        }
                        scheduler(&mut self.queues, &q.scheduler);
                        if let Some(pfc) = q.pfc_state() {
                            for (p, controllers) in pfc.paused_by_controller.iter().enumerate() {
                                writeln!(
                                    self.pauses,
                                    "{at},{id},{i},{p},{},",
                                    list(controllers.iter().map(|n| n.0))
                                )
                                .unwrap();
                            }
                            for m in &pfc.ingresses {
                                for p in 0..8 {
                                    writeln!(
                                        self.monitors,
                                        "{at},{id},{i},{},{},{p},{},{},{},{},{},{}",
                                        m.controlled_link.0,
                                        m.control_channel_index,
                                        m.buffer_capacity_bytes[p],
                                        m.max_frame_bytes[p],
                                        m.xoff_threshold_bytes[p],
                                        m.xon_threshold_bytes[p],
                                        m.occupancy_bytes[p],
                                        bit(m.pause_asserted[p])
                                    )
                                    .unwrap();
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fn scheduler(csv: &mut String, scheduler: &SchedulerKind) {
    write!(csv, "{},", scheduler.label()).unwrap();
    match scheduler {
        SchedulerKind::Fifo => writeln!(csv, ",,,,,,"),
        SchedulerKind::StaticPriority { priorities } => {
            writeln!(csv, "{},,,,,,", naturals(priorities))
        }
        SchedulerKind::DeficitRoundRobin(d) => writeln!(
            csv,
            "{},{},{},,,,",
            naturals(&d.quanta_bytes),
            d.current_class,
            naturals(&d.deficits_bytes)
        ),
        SchedulerKind::WeightedRoundRobin(w) => writeln!(
            csv,
            "{},{},{},,,,",
            naturals(&w.weights),
            w.current_class,
            naturals(&w.packets_sent_in_round)
        ),
        SchedulerKind::WeightedFairQueue(w) => writeln!(
            csv,
            "{},,{},{},{},{},{}",
            naturals(&w.weights),
            naturals(&w.active_packets),
            rational(&w.virtual_time),
            w.last_updated_ns,
            rationals(&w.finish_times),
            w.packet_finish_times
                .iter()
                .map(|(id, t)| format!("{}:{}", id.0, rational(t)))
                .collect::<Vec<_>>()
                .join(";")
        ),
    }
    .unwrap();
}
