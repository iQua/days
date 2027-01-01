//! Project the observations retained by a Full run after execution has stopped.
use std::io::{self, Write};

use days_executor::{
    self as engine, ArrivalDisposition, FlowDescriptor, LinkDescriptor, NodeId, PacketDescriptor,
    PayloadId, RunResult, SimulationImage, SprayImage,
};

use super::Output;

pub(super) fn host(
    output: &mut Output,
    image: &SimulationImage,
    result: &mut RunResult,
) -> Result<(), String> {
    if output.first_result() {
        let spray = image.spray.as_deref().map(|spray| (image.seed, spray));
        packets(output, &image.flows, &image.links, spray, result)?;
        transitions(output, image, result)
            .map_err(|e| format!("failed to export transitions: {e}"))?;
    }
    // As in the cross-engine oracle, keep reference-only diagnostics separate
    // from the complete state and observation planes shared with the devices.
    result.diagnostics = None;
    Ok(())
}

fn terminal(flows: &[FlowDescriptor], packet: &PacketDescriptor) -> NodeId {
    let flow = &flows[packet.flow.0 as usize];
    if packet.kind.is_feedback() {
        flow.source
    } else {
        flow.target
    }
}

pub(super) fn packets(
    output: &mut Output,
    flows: &[FlowDescriptor],
    links: &[LinkDescriptor],
    spray: Option<(u64, &SprayImage)>,
    result: &RunResult,
) -> Result<(), String> {
    let route = |packet| engine::observed_route(flows, spray, result, packet);
    let adaptive = spray.is_some_and(|(_, plan)| plan.adaptive());
    // Each plane is in event order. Every payload starts on its first link
    // and follows its own route, possibly stopping at a drop or a cutoff.
    let packets = &result.observed_packets;
    let mut hops = vec![0_usize; packets.len()];
    let next = |hops: &mut [usize], payload: PayloadId| {
        let i = packets
            .binary_search_by_key(&payload, |p| p.id)
            .map_err(|_| io::Error::other(format!("missing descriptor for {payload:?}")))?;
        let route = route(&packets[i]);
        let index = hops[i];
        let id = route
            .get(index)
            .ok_or_else(|| io::Error::other(format!("no hop {index} for {payload:?}")))?;
        let link = &links[id.0 as usize];
        // The next egress LP, not the receiving switch's representative LP.
        let target = route.get(index + 1).map_or_else(
            || terminal(flows, &packets[i]),
            |id| links[id.0 as usize].source,
        );
        hops[i] += 1;
        Ok::<_, io::Error>((link, target))
    };

    output.csv("departures.csv", result.departures.len(), |file| {
        let mut writer = csv::Writer::from_writer(file);
        writer.write_record(["payload", "time_ns", "link", "source", "target"])?;
        for d in &result.departures {
            let (link, target) = next(&mut hops, d.payload)?;
            writer.serialize((d.payload.0, d.time_ns, link.id.0, link.source.0, target.0))?;
        }
        writer.flush()
    })?;

    hops.fill(0);
    output.csv("arrivals.csv", result.arrivals.len(), |file| {
        let mut writer = csv::Writer::from_writer(file);
        writer.write_record(["payload", "time_ns", "disposition", "node", "link"])?;
        for a in &result.arrivals {
            let (link, target) = next(&mut hops, a.payload)?;
            let action = match a.disposition {
                ArrivalDisposition::Admitted => "admitted",
                ArrivalDisposition::Dropped => "dropped",
                ArrivalDisposition::Delivered => "delivered",
                ArrivalDisposition::Feedback => "feedback",
                ArrivalDisposition::Trimmed => "trimmed",
            };
            writer.serialize((a.payload.0, a.time_ns, action, target.0, link.id.0))?;
        }
        writer.flush()
    })?;

    output.csv("packets.csv", packets.len(), |file| {
        let mut writer = csv::Writer::from_writer(file);
        writer.write_record([
            "payload",
            "flow",
            "kind",
            "size_bytes",
            "route",
            "hop",
            "ecn_marked",
        ])?;
        for (packet, hop) in packets.iter().zip(hops) {
            // The switches that the packet has not reached have not chosen its links yet.
            let known = if adaptive { hop + 1 } else { usize::MAX };
            let path = route(packet)
                .iter()
                .take(known)
                .map(|link| link.0.to_string())
                .collect::<Vec<_>>()
                .join(";");
            writer.serialize((
                packet.id.0,
                packet.flow.0,
                engine::packet_kind_name(packet.kind),
                packet.size_bytes,
                path,
                hop,
                u8::from(packet.ecn_marked),
            ))?;
        }
        writer.flush()
    })
}

// Existing renderers include a header and exactly one line per record.
// Write each rendering before asking for the next one.
fn rendered(output: &mut Output, name: &'static str, text: String) -> Result<(), String> {
    let rows = text.lines().skip(1).count();
    if rows > 0 {
        output.csv(name, rows, |file| file.write_all(text.as_bytes()))?;
    }
    Ok(())
}

fn transitions(
    output: &mut Output,
    image: &SimulationImage,
    result: &RunResult,
) -> Result<(), Box<dyn std::error::Error>> {
    let d = result.diagnostics.as_ref().expect("Full host diagnostics");
    let records = &d.mechanism_transitions;
    rendered(
        output,
        "tcp.csv",
        engine::tcp_transitions_csv(&d.tcp_transitions)?,
    )?;
    rendered(
        output,
        "aqm.csv",
        engine::aqm_transitions_csv(&d.aqm_transitions, &result.observed_packets, image.seed)?,
    )?;
    rendered(output, "pfc.csv", engine::pfc_transitions_csv(records)?)?;
    rendered(output, "dcqcn.csv", engine::dcqcn_transitions_csv(records)?)?;
    rendered(
        output,
        "roce_sender.csv",
        engine::roce_sender_transitions_csv(records)?,
    )?;
    rendered(
        output,
        "roce_receiver.csv",
        engine::roce_receiver_transitions_csv(records)?,
    )?;
    rendered(output, "drr.csv", engine::drr_transitions_csv(records)?)?;
    rendered(output, "wrr.csv", engine::wrr_transitions_csv(records)?)?;
    rendered(
        output,
        "sp.csv",
        engine::sp_transitions_csv(records, image)?,
    )?;
    rendered(
        output,
        "wfq.csv",
        engine::wfq_transitions_csv(records, image)?,
    )?;
    // This also renders the TailDrop companion for non-FIFO queues. The
    // separate certificate capture is not part of ordinary Full observation.
    rendered(
        output,
        "fifo.csv",
        engine::fifo_transitions_csv(result, image)?,
    )?;
    match engine::collective_transitions_csv(records, image) {
        Ok(text) => rendered(output, "collective.csv", text)?,
        Err(e @ engine::CollectiveTraceError::MixedInboundTransports { .. }) => {
            output.omit("collective.csv", e.to_string());
        }
        Err(e) => return Err(e.into()),
    }
    Ok(())
}
