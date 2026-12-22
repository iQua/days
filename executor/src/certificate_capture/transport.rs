//! Sender and receiver evidence for the opt-in Scalar dispatch stream.

use std::fmt::{Display, Write};

use crate::{
    CollectiveStage, DcqcnReceiverState, FlowGeneratorKind, FlowGeneratorState, FlowId,
    GeneratorTermination, HostState, NodeDescriptor, NodeId, NodeKind, PacketKind,
    RoceCongestionControl, RoceReceiverState, StageRole, TcpGenerator, TcpReceiverState,
    mechanism_trace::{status, write_dcqcn_controller},
    tcp_ledger::TcpSegmentLedger,
    tcp_trace::write_state,
};

/// CSV tables keyed by flow and owner. `at` is `initial`, `final`, or a one-based dispatch
/// number naming the post-state. Event rows carry the changed flow's state, never a host scan.
/// The packet log supplies attempts and arrivals between the two complete ledger snapshots.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransportWitnesses {
    pub sources: String,
    pub senders: String,
    pub tcp: String,
    pub ledger: String,
    pub tcp_receivers: String,
    pub dcqcn_receivers: String,
    pub roce_receivers: String,
    pub controllers: String,
    pub roce: String,
}

pub(super) fn source_kind(
    generator: &FlowGeneratorState,
    stage: Option<CollectiveStage>,
) -> &'static str {
    match &generator.kind {
        FlowGeneratorKind::Constant(_) => match stage.map(|s| s.role) {
            None => "constant",
            Some(StageRole::Collective(_)) => "notify",
            Some(StageRole::Compute(_)) => "compute",
        },
        FlowGeneratorKind::Tcp(_) => "tcp",
        FlowGeneratorKind::Rate(_) => "rate",
        FlowGeneratorKind::Dcqcn(_) => "dcqcn",
        FlowGeneratorKind::Roce(_) => "roce",
        FlowGeneratorKind::Swift(_) => "swift",
        FlowGeneratorKind::Hpcc(_) => "hpcc",
    }
}

impl TransportWitnesses {
    pub(super) fn new() -> Self {
        Self {
            sources: "node_id,flow_id,kind,first_ns,interval_ns,packet_size_bytes,termination,limit,rate_numerator_bps,rate_denominator,feedback_size_bytes,algorithm\n".into(),
            senders: "at,node_id,flow_id,packets_emitted,bytes_emitted,status,next_time_ns,next_payload,feedback_arrivals,outstanding_bytes,unacknowledged_bytes,credit_quanta,rate_numerator_bps\n".into(),
            tcp: "at,node_id,flow_id,next_sequence,highest_ack,bytes_in_flight,duplicate_acks,recovery_high_sequence,last_attempt,timer_generation,srtt_ns,rtt_var_ns,rto_ns,timer_attempt,timer_sequence,timer_deadline_ns,active_generation,timer_rto_ns,phase,cwnd_bytes,ssthresh_bytes,dupacks,recovery_high,ca_credit,cwnd_scaled,ssthresh_scaled,w_max_scaled,w_last_max_scaled,epoch_ns,control_srtt_ns,k_ns\n".into(),
            ledger: "at,flow_id,sequence,payload,size_bytes,sent_time_ns,retransmission\n".into(),
            tcp_receivers: "at,node_id,flow_id,ack_size_bytes,next_expected_sequence,range_count,ranges\n".into(),
            dcqcn_receivers: "at,node_id,flow_id,cnp_size_bytes,cnp_interval_ns,last_cnp_time_ns\n".into(),
            roce_receivers: "at,node_id,flow_id,total_bytes,expected_psn,ack_every_packets,packets_since_ack,ack_size_bytes,nack_interval_ns,last_nack_psn,last_nack_ns,duplicate_ack\n".into(),
            controllers: "at,node_id,flow_id,initial_rate_bps,minimum_rate_bps,maximum_rate_bps,additive_rate_bps,hyper_rate_bps,g_q63,alpha_interval_ns,decrease_interval_ns,increase_interval_ns,fast_recovery_steps,clamp_target_rate,alpha_q63,current_rate_bps,target_rate_bps,next_alpha_ns,next_decrease_ns,next_increase_ns,stage,armed,alpha_pending,decrease_pending,increase_armed\n".into(),
            roce: "at,node_id,flow_id,grid_anchor_ns,pacing_timer_payload,next_psn,snd_una,rto_deadline_ns,rto_ns,window_bytes,pacer_armed,variable_window,window_parked\n".into(),
        }
    }

    pub(super) fn boundary(
        &mut self,
        label: &str,
        hosts: &[HostState],
        nodes: &[NodeDescriptor],
        ledger: &TcpSegmentLedger,
    ) {
        for node in nodes.iter().filter(|node| node.kind == NodeKind::Host) {
            let host = &hosts[node.state_slot as usize];
            let id = node.id.0;
            for (generator, stage) in host.generators_with_stages() {
                if label == "initial" {
                    self.source(id, generator, stage);
                }
                self.sender(label, id, generator);
                let controller = match &generator.kind {
                    FlowGeneratorKind::Dcqcn(d) => &d.controller,
                    FlowGeneratorKind::Roce(q) => &q.controller,
                    _ => continue,
                };
                let out = &mut self.controllers;
                write!(out, "{label},{id},{}", generator.flow.0).unwrap();
                write_dcqcn_controller(out, controller);
                out.push('\n');
            }
            for r in &host.tcp_receivers {
                self.tcp_receiver(label, id, r, true);
            }
            for r in host.dcqcn_receivers_slice() {
                self.dcqcn_receiver(label, id, r);
            }
            for r in host.roce_receivers.as_deref().unwrap_or_default() {
                self.roce_receiver(label, id, r);
            }
        }
        for (flow, segments) in ledger {
            for (sequence, packet) in segments {
                let PacketKind::TcpData(header) = packet.kind else {
                    unreachable!("TCP sender ledger contains only TCP data")
                };
                writeln!(
                    self.ledger,
                    "{label},{},{sequence},{},{},{},{}",
                    flow.0,
                    packet.id.0,
                    packet.size_bytes,
                    header.sent_time_ns,
                    u8::from(header.retransmission)
                )
                .unwrap();
            }
        }
    }

    pub(super) fn step(&mut self, step: u64, host: &HostState, node: NodeId, flow: FlowId) {
        if let Ok(i) = host.generators.binary_search_by_key(&flow, |g| g.flow) {
            self.sender(step, node.0, &host.generators[i]);
        }
        let roce = host.roce_receivers.as_deref().unwrap_or_default();
        let dcqcn = host.dcqcn_receivers_slice();
        if let Ok(i) = host.tcp_receivers.binary_search_by_key(&flow, |r| r.flow) {
            self.tcp_receiver(step, node.0, &host.tcp_receivers[i], false);
        } else if let Ok(i) = dcqcn.binary_search_by_key(&flow, |r| r.flow) {
            self.dcqcn_receiver(step, node.0, &dcqcn[i]);
        } else if let Ok(i) = roce.binary_search_by_key(&flow, |r| r.flow) {
            self.roce_receiver(step, node.0, &roce[i]);
        }
    }

    // first_ns and interval_ns project the input generator. For a notify these hold lane
    // latency and sender lead. For TCP, first_ns holds the declared start (0 for a gated stage).
    fn source(&mut self, node: u64, g: &FlowGeneratorState, stage: Option<CollectiveStage>) {
        let out = &mut self.sources;
        write!(out, "{node},{},{},", g.flow.0, source_kind(g, stage)).unwrap();
        match &g.kind {
            FlowGeneratorKind::Constant(c) => {
                let (termination, limit) = match c.termination {
                    GeneratorTermination::Bytes(bytes) => ("bytes", bytes),
                    GeneratorTermination::DurationNs(ns) => ("duration_ns", ns),
                };
                writeln!(
                    out,
                    "{},{},{},{termination},{limit},,,,",
                    c.first_departure_ns, c.interval_ns, c.packet_size_bytes
                )
                .unwrap();
            }
            FlowGeneratorKind::Tcp(t) => {
                writeln!(
                    out,
                    "{},,{},bytes,{},,,{},{}",
                    g.next_emission.departure_time_ns,
                    t.mss_bytes,
                    t.total_bytes,
                    t.ack_size_bytes,
                    t.control.label()
                )
                .unwrap();
            }
            FlowGeneratorKind::Rate(r) => {
                writeln!(
                    out,
                    "{},{},{},bytes,{},{},{},,",
                    r.first_pacing_time_ns,
                    r.pacing_interval_ns,
                    r.packet_size_bytes,
                    r.total_bytes,
                    r.rate_numerator_bits_per_second,
                    r.rate_denominator
                )
                .unwrap();
            }
            FlowGeneratorKind::Dcqcn(d) => {
                let r = &d.rate;
                writeln!(
                    out,
                    "{},{},{},bytes,{},{},{},{},",
                    r.first_pacing_time_ns,
                    r.pacing_interval_ns,
                    r.packet_size_bytes,
                    r.total_bytes,
                    d.controller.config.initial_rate_bps,
                    r.rate_denominator,
                    d.cnp_size_bytes
                )
                .unwrap();
            }
            FlowGeneratorKind::Roce(q) => {
                let algorithm = match q.congestion_control {
                    RoceCongestionControl::Dcqcn => "dcqcn",
                    RoceCongestionControl::None => "none",
                };
                let p = &q.pacer;
                writeln!(
                    out,
                    "{},{},{},bytes,{},{},1,,{algorithm}",
                    p.first_pacing_time_ns,
                    p.pacing_interval_ns,
                    p.mtu_bytes,
                    p.total_bytes,
                    q.controller.config.initial_rate_bps
                )
                .unwrap();
            }
            FlowGeneratorKind::Swift(s) => {
                writeln!(
                    out,
                    "{},0,{},bytes,{},0,1,,swift",
                    g.next_emission.departure_time_ns, s.mtu_bytes, s.total_bytes
                )
                .unwrap();
            }
            FlowGeneratorKind::Hpcc(h) => {
                let p = &h.pacer;
                writeln!(
                    out,
                    "{},{},{},bytes,{},{},1,,hpcc",
                    p.first_pacing_time_ns,
                    p.pacing_interval_ns,
                    p.mtu_bytes,
                    p.total_bytes,
                    h.config.max_rate_bps
                )
                .unwrap();
            }
        }
    }

    fn sender(&mut self, at: impl Display + Copy, node: u64, g: &FlowGeneratorState) {
        let flow = g.flow.0;
        let next = g.next_emission;
        let feedback = g.feedback;
        write!(
            self.senders,
            "{at},{node},{flow},{},{},{},{},{},{},{},{},",
            g.packets_emitted,
            g.bytes_emitted,
            status(next.status),
            next.departure_time_ns,
            next.payload.0,
            feedback.arrivals,
            feedback.outstanding_bytes,
            feedback.unacknowledged_bytes
        )
        .unwrap();
        match &g.kind {
            FlowGeneratorKind::Constant(_) | FlowGeneratorKind::Swift(_) => {
                self.senders.push_str(",\n");
            }
            FlowGeneratorKind::Tcp(t) => {
                self.senders.push_str(",\n");
                self.tcp_sender(at, node, flow, t);
            }
            FlowGeneratorKind::Rate(r)
            | FlowGeneratorKind::Dcqcn(crate::DcqcnGenerator { rate: r, .. }) => {
                writeln!(
                    self.senders,
                    "{},{}",
                    r.credit_quanta, r.rate_numerator_bits_per_second
                )
                .unwrap();
            }
            FlowGeneratorKind::Roce(q) => {
                writeln!(
                    self.senders,
                    "{},{}",
                    q.pacer.credit_quanta, q.controller.current_rate_bps
                )
                .unwrap();
                writeln!(
                    self.roce,
                    "{at},{node},{flow},{},{},{},{},{},{},{},{},{},{}",
                    q.pacer.first_pacing_time_ns,
                    q.pacing_timer_payload.0,
                    q.next_psn,
                    q.snd_una,
                    q.rto_deadline_ns,
                    q.rto_ns,
                    q.window_bytes,
                    u8::from(q.pacer_armed),
                    u8::from(q.variable_window),
                    u8::from(q.window_parked)
                )
                .unwrap();
            }
            FlowGeneratorKind::Hpcc(h) => {
                writeln!(
                    self.senders,
                    "{},{}",
                    h.pacer.credit_quanta, h.current_rate_bps
                )
                .unwrap();
            }
        }
    }

    fn tcp_sender(&mut self, at: impl Display, node: u64, flow: u64, t: &TcpGenerator) {
        let out = &mut self.tcp;
        write!(
            out,
            "{at},{node},{flow},{},{},{},{},{},{},{},{},{},{},",
            t.next_sequence,
            t.highest_ack,
            t.bytes_in_flight,
            t.duplicate_acks,
            t.recovery_high_sequence,
            t.last_attempt.0,
            t.timer_generation,
            t.srtt_ns,
            t.rtt_var_ns,
            t.rto_ns
        )
        .unwrap();
        if let Some(timer) = t.active_timer {
            write!(
                out,
                "{},{},{},{},{},",
                timer.attempt.0, timer.sequence, timer.deadline_ns, timer.generation, timer.rto_ns
            )
            .unwrap();
        } else {
            out.push_str(",,,,,");
        }
        write_state(out, t.control, t.mss_bytes);
        out.push('\n');
    }

    // Only the boundaries need the whole interval set. The intervening packet arrivals
    // determine every insert and merge, even when they leave the frontier unchanged.
    fn tcp_receiver(&mut self, at: impl Display, node: u64, r: &TcpReceiverState, boundary: bool) {
        let out = &mut self.tcp_receivers;
        write!(
            out,
            "{at},{node},{},{},{},{},",
            r.flow.0,
            r.ack_size_bytes,
            r.next_expected_sequence,
            r.out_of_order.len()
        )
        .unwrap();
        if boundary {
            for (i, range) in r.out_of_order.iter().enumerate() {
                if i != 0 {
                    out.push(';');
                }
                write!(out, "{}:{}", range.start, range.end).unwrap();
            }
        }
        out.push('\n');
    }

    fn dcqcn_receiver(&mut self, at: impl Display, node: u64, r: &DcqcnReceiverState) {
        let out = &mut self.dcqcn_receivers;
        write!(
            out,
            "{at},{node},{},{},{},",
            r.flow.0, r.cnp_size_bytes, r.cnp_interval_ns
        )
        .unwrap();
        if let Some(last) = r.last_cnp_time_ns {
            write!(out, "{last}").unwrap();
        }
        out.push('\n');
    }

    fn roce_receiver(&mut self, at: impl Display, node: u64, r: &RoceReceiverState) {
        let out = &mut self.roce_receivers;
        write!(
            out,
            "{at},{node},{},{},{},{},{},{},{},",
            r.flow.0,
            r.total_bytes,
            r.expected_psn,
            r.ack_every_packets,
            r.packets_since_ack,
            r.ack_size_bytes,
            r.nack_interval_ns
        )
        .unwrap();
        if let Some(last) = r.last_nack {
            write!(out, "{},{}", last.expected_psn, last.time_ns).unwrap();
        } else {
            out.push(',');
        }
        writeln!(out, ",{}", u8::from(r.duplicate_ack)).unwrap();
    }
}
