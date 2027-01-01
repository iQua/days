//! Compare the Lean image terms with the compiler output of their source configurations.
//! `ACCEPT_IMAGES=write` writes the Lean terms again.
use days::scenario::compile_config;
use days_executor::{
    ArrivalDisposition, Backend, BbrHost, CollectiveStage, FlowId, HostPfcState, HostState,
    ObservationMode, PacketKind, RendezvousTask, RoceNackReason, RunResult, SimulationImage,
    SprayImage, StageRole, SwitchQueueState, SwitchState, TcpReceivers,
    run_scalar_with_observations,
    sack::{SackReceiver, SackSender},
    validate,
};
use std::collections::BTreeMap;
use std::fmt::Write;

/// The `Debug` text of a value as a Lean term. Lean finds the type of `#5`, `list![..]` and `#none` itself
/// (`proofs/Proof/Accept/Literal.lean`), so no type is named here.
fn lean(value: &impl std::fmt::Debug) -> String {
    let text = format!("{value:?}");
    let mut out = String::new();
    // What each open bracket closes with. The number of an id has no constructor in Lean.
    let mut open = Vec::new();
    let mut rest = text.as_str();
    while let Some(c) = rest.chars().next() {
        let word = rest.find(|c: char| !c.is_alphanumeric() && c != '_');
        let (token, after) = rest.split_at(word.unwrap_or(rest.len()).max(1));
        rest = after;
        match token {
            // Aeneas represents the two named fields as positional constructor arguments.
            "Join" if rest.starts_with(" { first: ") => {
                let (fields, after) = rest
                    .strip_prefix(" { first: ")
                    .unwrap()
                    .split_once(" }")
                    .unwrap();
                let (first, count) = fields.split_once(", count: ").unwrap();
                write!(out, ".Join (#{first}) (#{count})").unwrap();
                rest = after;
            }
            "Some" => out += "some ",
            "None" => out += "#none",
            // CollectiveStageIdentity prints the task without the Option wrapper.
            "rendezvous" => {
                rest = rest.strip_prefix(": ").unwrap();
                out += "rendezvous := some ";
            }
            "local" => out += "«local»",
            "open" => out += "«open»",
            ":" => out += " :=",
            "(" => {
                open.push(")");
                out += "(";
            }
            "[" => {
                open.push("]");
                out += "list![";
            }
            // An empty map or set. The brace of a structure is read with its name.
            "{" => {
                assert!(rest.starts_with('}'));
                rest = &rest[1..];
                out += "list![]";
            }
            ")" | "]" | "}" => out += open.pop().unwrap(),
            // Lean takes the fields of a constructor one by one.
            "," if open.last() == Some(&")") => out += ") (",
            _ if c.is_ascii_digit() => write!(out, "#{token}").unwrap(),
            _ if c.is_ascii_uppercase() => {
                if token.ends_with("Id") {
                    assert!(rest.starts_with('('));
                    rest = &rest[1..];
                    open.push("");
                } else if rest.starts_with(" {") {
                    rest = &rest[2..];
                    open.push("}");
                    out += "{";
                    // An ordinary stage omits the field to keep its fingerprint stable.
                    if token == "CollectiveStageIdentity"
                        && !rest.split_once('}').unwrap().0.contains("rendezvous:")
                    {
                        out += " rendezvous := #none,";
                    }
                    // `Debug` shows the congestion control of a pair only if it is not DCQCN. It is the last field.
                    if token == "RoceGenerator" {
                        let end = &rest[rest.find("variable_window").unwrap()..];
                        if !end[..end.find('}').unwrap()].contains("congestion_control") {
                            out += " congestion_control := .Dcqcn,";
                        }
                    }
                } else {
                    write!(out, ".{token} ").unwrap();
                }
            }
            _ => out += token,
        }
    }
    out
}

/// The named fields of a value. Some types hide empty fields in their `Debug` text, so they are listed here;
/// Lean reports a field that is missing. `field = term` gives a field that is itself such a value.
macro_rules! fields {
    ($x:expr; $($name:ident $(= $term:expr)?),*) => {{
        let fields = [$((stringify!($name), fields!(@ $x, $name $(, $term)?))),*];
        let fields: Vec<_> = fields.iter().map(|(name, term)| format!("{name} := {term}")).collect();
        format!("{{ {} }}", fields.join(", "))
    }};
    (@ $x:expr, $name:ident) => { lean(&$x.$name) };
    (@ $x:expr, $name:ident, $term:expr) => { $term };
}

fn link_extra(p: &HostPfcState) -> String {
    let extra = p.extra.as_deref();
    fields!(p; paused_by_controller, waiting, extra = lean(&extra), next)
}

// An initial SACK table contains the two fresh constructors. Ring Debug shows
// logical ranges only, so check freshness before rendering the empty rings.
fn fresh_rows<T: PartialEq + std::fmt::Debug>(
    table: &BTreeMap<FlowId, T>,
    empty: T,
    constructor: &str,
) -> String {
    let rows: Vec<_> = table
        .iter()
        .map(|(id, row)| {
            assert_eq!(row, &empty);
            format!("(#{}, {constructor})", id.0)
        })
        .collect();
    format!("list![{}]", rows.join(", "))
}

// The records of a flow that has not started are in an empty store.
fn paced(host: Option<&BbrHost>) -> String {
    let Some(host) = host else {
        return "#none".into();
    };
    let rows: Vec<_> = host
        .senders
        .iter()
        .map(|(id, row)| {
            assert!(row.records().is_empty());
            // `end` is a keyword of Lean.
            let row = fields!(row; seed, key, initial_rtt_ns, token, armed_ns, state, first, end, packets = "freshPackets".into())
                .replace(", end :=", ", «end» :=");
            format!("(#{}, {row})", id.0)
        })
        .collect();
    format!("some {{ senders := list![{}] }}", rows.join(", "))
}

fn receivers(table: &TcpReceivers) -> String {
    match table {
        TcpReceivers::Plain(rows) => lean(rows),
        TcpReceivers::WithSack(host) => {
            assert!(host.live.is_empty());
            let senders = fresh_rows(&host.senders, SackSender::new(), "freshSender");
            let receivers = fresh_rows(&host.receivers, SackReceiver::new(), "freshReceiver");
            let bbr = paced(host.bbr.as_deref());
            let state =
                fields!(host; rows, senders = senders, receivers = receivers, live, bbr = bbr);
            format!(".WithSack ({state})")
        }
    }
}

fn table<T: std::fmt::Debug>(rows: &BTreeMap<FlowId, T>) -> String {
    let entries: Vec<_> = rows
        .iter()
        .map(|(flow, value)| format!("(#{}, {})", flow.0, lean(value)))
        .collect();
    format!("list![{}]", entries.join(", "))
}

fn selective(h: &HostState) -> String {
    let Some(rows) = &h.roce_selective else {
        return "#none".into();
    };
    let state = fields!(rows; senders, receivers);
    match rows.nscc() {
        None => format!("some (.Plain {state})"),
        Some(control) => {
            let host = fields!(control; senders = table(&control.senders), received = table(&control.received));
            format!("some (.WithNscc ({state}, {host}))")
        }
    }
}

fn swift(h: &HostState) -> String {
    let Some(receivers) = &h.swift_receivers else {
        return "#none".into();
    };
    let Some(ends) = &receivers.falcon else {
        return lean(&h.swift_receivers);
    };
    let row =
        fields!(ends; senders = table(&ends.senders), receivers = table(&ends.receivers), live);
    let state = fields!(receivers; receivers, falcon = format!("some {row}"));
    format!("some {state}")
}

fn host(h: &HostState) -> String {
    let pfc = h
        .pfc
        .as_ref()
        .map_or("none".into(), |p| format!("some {}", link_extra(p)));
    fields!(h; egress_link, queue, in_service, tx_ready_pending, generators, stages,
        tcp_receivers = receivers(&h.tcp_receivers),
        roce_receivers, roce_selective = selective(h), swift_receivers = swift(h), pfc = pfc, next_origin_seq,
        next_payload_seq, sourced_packets, departed_packets, received_packets)
}

fn switch(s: &SwitchState) -> String {
    let queues: Vec<_> = s
        .queues
        .iter()
        .map(|q| {
            fields!(q; egress_link, scheduler, queue_capacity_packets, drop_mark, pfc, queue, in_service,
                tx_ready_pending)
        })
        .collect();
    fields!(s; physical_switch, queues = format!("list![{}]", queues.join(", ")), next_origin_seq,
        arrived_packets, dropped_packets, departed_packets)
}

// SprayFlowState's Debug shows the derived routed() flag and omits an absent PLB row.
fn spray(plan: &SprayImage) -> String {
    let rows: Vec<_> = plan
        .flows
        .iter()
        .map(|row| fields!(row; flow_key, src_slot, dst_slot, send_ordinal, feedback, plb))
        .collect();
    fields!(plan; config, fabric, flows = format!("list![{}]", rows.join(", ")), packet_choices,
        switches)
}

fn part<T>(name: &str, ty: &str, rows: &[T], show: impl Fn(&T) -> String) -> String {
    let rows: Vec<_> = rows.iter().map(|row| format!("  {}", show(row))).collect();
    format!("def {name} : List {ty} := [\n{}]\n\n", rows.join(",\n"))
}

fn term(im: &SimulationImage) -> String {
    let mut out = part("nodes", "image.NodeDescriptor", &im.nodes, lean);
    out += &part("hosts", "image.HostState", &im.host_states, host);
    out += &part("switches", "image.SwitchState", &im.switch_states, switch);
    out += &part(
        "flows",
        "image.FlowDescriptor",
        &im.flows,
        |f| fields!(f; id, source, target, priority, feedback_priority, dctcp, route, reverse_route),
    );
    out += &part(
        "packets",
        "image.PacketDescriptor",
        &im.initial_packets,
        |p| fields!(p; id, flow, size_bytes, ecn_marked, kind),
    );
    out += &part("links", "image.LinkDescriptor", &im.links, lean);
    out += &part("channels", "image.RemoteChannel", &im.channels, lean);
    out += &part("events", "event.Event", &im.initial_events, lean);
    out + &format!(
        "def compiled : image.SimulationImage := {{
  stop_time_ns := {}, nodes := vec nodes, host_states := vec hosts, switch_states := vec switches,
  flows := vec flows, initial_packets := vec packets, links := vec links, channels := vec channels,
  initial_events := vec events, seed := {}, stage_joins := {}, seeded_all_to_alls := {},
  stage_streams := {}, spray := {} }}\n",
        lean(&im.stop_time_ns),
        lean(&im.seed),
        lean(&im.stage_joins),
        lean(&im.seeded_all_to_alls),
        lean(&im.stage_streams),
        im.spray
            .as_ref()
            .map_or_else(|| "#none".into(), |p| format!("some ({})", spray(p)))
    )
}

#[test]
fn rendezvous_roles_keep_their_task() {
    let image = compile_config("configs/collective_rendezvous.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let mut tagged = 0;
    for host in &image.host_states {
        for stage in host.stages.iter().flatten() {
            if let StageRole::Collective(id) = stage.role {
                let task = id.rendezvous.unwrap();
                let rendered = lean(&id);
                assert!(rendered.contains(&format!("rendezvous := some {}", lean(&task))));
                assert_eq!(rendered.matches("rendezvous :=").count(), 1);
                tagged += 1;
            }
        }
    }
    assert_eq!(tagged, 72);
}

#[test]
fn spray_rows_keep_the_plb_option_and_derive_routing() {
    for (config, labelled) in [
        ("tests/accept/Spray.toml", false),
        ("configs/roce/plb.toml", true),
    ] {
        let image = compile_config(config).unwrap();
        validate(&image, Backend::Scalar).unwrap();
        let plan = image.spray.as_ref().unwrap();
        assert_eq!(plan.flows.iter().any(|row| row.plb.is_some()), labelled);
        let rendered = term(&image);
        assert!(!rendered.contains("routed :="));
        assert_eq!(rendered.matches("plb :=").count(), plan.flows.len());
        for row in &plan.flows {
            assert!(rendered.contains(&format!("plb := {}", lean(&row.plb))));
        }
    }
}

#[test]
fn selective_images_keep_the_controller_only_on_its_own_flow() {
    let image = compile_config("tests/accept/Nscc.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let mut controllers = 0;
    let mut counts = 0;
    for state in &image.host_states {
        let rows = state.roce_selective.as_ref().unwrap();
        let rendered = host(state);
        assert!(rendered.contains(&format!("senders := {}", lean(&rows.senders))));
        assert!(rendered.contains(&format!("receivers := {}", lean(&rows.receivers))));
        if let Some(table) = rows.nscc() {
            assert!(rendered.contains("roce_selective := some (.WithNscc"));
            for (flow, sender) in &table.senders {
                assert_eq!(*flow, FlowId(1));
                assert!(rendered.contains(&format!("senders := list![(#1, {})]", lean(sender))));
                controllers += 1;
            }
            for (flow, bytes) in &table.received {
                assert_eq!((*flow, *bytes), (FlowId(1), 0));
                assert!(rendered.contains("received := list![(#1, #0)]"));
                counts += 1;
            }
        } else {
            assert!(rendered.contains("roce_selective := some (.Plain"));
        }
    }
    assert_eq!((controllers, counts), (1, 1));
}

#[test]
fn falcon_hears_an_ack_and_an_extended_ack_across_a_loss() {
    let image = compile_config("tests/accept/Falcon.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let mut ack = None;
    let mut loss = None;
    let mut gap = None;
    let mut extended = None;
    let mut repaired = None;
    let mut done = None;
    for packet in result
        .observed_packets
        .iter()
        .filter(|p| p.flow == FlowId(1))
    {
        for a in result.arrivals.iter().filter(|a| a.payload == packet.id) {
            match (&packet.kind, a.disposition) {
                (PacketKind::FalconData(h), ArrivalDisposition::Dropped) => {
                    loss = Some((h.psn, a.time_ns));
                }
                (PacketKind::FalconData(h), ArrivalDisposition::Delivered) if h.psn == 2 => {
                    gap = Some(a.time_ns);
                }
                (PacketKind::FalconData(h), ArrivalDisposition::Delivered) if h.psn == 1 => {
                    repaired = Some(a.time_ns);
                }
                (PacketKind::FalconAck(h), ArrivalDisposition::Feedback)
                    if h.acknowledgment == 1 =>
                {
                    ack = Some(a.time_ns);
                }
                (PacketKind::FalconAck(h), ArrivalDisposition::Feedback)
                    if h.acknowledgment == 3 =>
                {
                    done = Some(a.time_ns);
                }
                (PacketKind::FalconExtendedAck(h), ArrivalDisposition::Feedback) => {
                    extended = Some((h.acknowledgment, a.time_ns));
                }
                _ => {}
            }
        }
    }
    let heard = ack.expect("first ACK");
    let (missing, dropped) = loss.expect("drop");
    let out_of_order = gap.expect("packet beyond the gap");
    let (base, second) = extended.expect("extended ACK");
    let delivered = repaired.expect("repair");
    let confirmed = done.expect("final ACK");
    assert_eq!((missing, base), (1, 1));
    assert!(heard < dropped && dropped < out_of_order && out_of_order < second);
    assert!(second < delivered && delivered < confirmed);
    println!(
        "Falcon ACK {heard}, PSN {missing} dropped {dropped}, gap {out_of_order}, EACK {second}, repair {delivered}, ACK {confirmed} ns"
    );
}

#[test]
fn bbr_paces_hears_blocks_and_repairs_a_loss() {
    let image = compile_config("tests/accept/Bbr.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    let mut sent = Vec::new();
    let mut lost = None;
    let mut blocks = None;
    let mut repaired = None;
    let mut done = None;
    for packet in result
        .observed_packets
        .iter()
        .filter(|p| p.flow == FlowId(1))
    {
        for a in result.arrivals.iter().filter(|a| a.payload == packet.id) {
            match (&packet.kind, a.disposition) {
                (PacketKind::TcpData(h), ArrivalDisposition::Dropped) => {
                    lost = Some((h.sequence, a.time_ns));
                }
                (PacketKind::TcpData(h), ArrivalDisposition::Delivered) if h.retransmission => {
                    repaired = Some((h.sequence, h.sent_time_ns, a.time_ns));
                }
                (PacketKind::TcpSackAck(h), ArrivalDisposition::Feedback) if h.block_count > 0 => {
                    blocks = Some((h.acknowledgment, a.time_ns));
                }
                (PacketKind::TcpAck(h), ArrivalDisposition::Feedback)
                    if h.acknowledgment == 4000 =>
                {
                    done = Some(a.time_ns);
                }
                _ => {}
            }
        }
        if let PacketKind::TcpData(h) = &packet.kind {
            sent.push(h.sent_time_ns);
        }
    }
    sent.sort_unstable();
    println!(
        "BBR sends at {sent:?}, lost {lost:?}, blocks {blocks:?}, repaired {repaired:?}, done {done:?}"
    );
    let (missing, dropped) = lost.expect("a dropped segment");
    let (edge, heard) = blocks.expect("an ACK with SACK blocks");
    let (sequence, again, delivered) = repaired.expect("the segment, sent again");
    assert_eq!((missing, edge, sequence), (0, 0, 0));
    // The path takes 1 us for a segment, so a gap of more is the pace.
    assert!(sent.windows(2).any(|pair| pair[1] - pair[0] > 1000));
    assert!(dropped < heard && heard <= again && again < delivered);
    assert!(delivered < done.expect("the last ACK"));
    assert!(result.pending_events.is_empty());
}

#[test]
fn nscc_repairs_a_trim_and_hears_both_replies() {
    let image = compile_config("tests/accept/Nscc.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let result = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    assert!(
        result
            .switch_states
            .iter()
            .flat_map(|s| &s.queues)
            .any(|q| q.trim_state().is_some_and(|port| port.trimmed_packets > 0))
    );
    let mut nack = None;
    let mut repair = None;
    let mut repair_ack = None;
    let mut acks = 0;
    for packet in result
        .observed_packets
        .iter()
        .filter(|p| p.flow == FlowId(1))
    {
        let arrival = |disposition| {
            result
                .arrivals
                .iter()
                .find(|a| a.payload == packet.id && a.disposition == disposition)
                .map(|a| a.time_ns)
                .expect("packet arrived at its endpoint")
        };
        match packet.kind {
            PacketKind::RoceNsccAck(ack) => {
                let at = arrival(ArrivalDisposition::Feedback);
                assert!(ack.valid() && ack.departed());
                if ack.retransmission() {
                    repair_ack = Some((ack.trigger_ord(), at));
                }
                acks += 1;
            }
            PacketKind::RoceSelectiveNack(h) => {
                assert_ne!(h.reason, RoceNackReason::Missing);
                assert!(!h.retransmission);
                nack = Some((h.acknowledgment, arrival(ArrivalDisposition::Feedback)));
            }
            PacketKind::RoceData(h) if h.retransmission => {
                repair = Some((
                    h.psn,
                    h.sent_time_ns,
                    arrival(ArrivalDisposition::Delivered),
                ));
            }
            _ => {}
        }
    }
    let (missing, heard) = nack.expect("NACK for a trimmed packet");
    let (psn, sent, delivered) = repair.expect("delivered repair");
    let (ordinal, confirmed) = repair_ack.expect("NSCC ACK for the repair");
    assert_eq!(acks, 2);
    assert_eq!(missing, psn);
    assert_eq!(ordinal * 4000, psn);
    assert!(heard <= sent && sent < delivered && delivered < confirmed);
    println!(
        "NSCC ACKs {acks}, PSN {psn}, NACK {heard}, sent {sent}, delivered {delivered}, confirmed {confirmed} ns"
    );
    assert_eq!(result.summary.received_bytes, 12_000);
}

#[test]
fn sack_images_keep_the_endpoint_maps_and_option_ports() {
    let image = compile_config("configs/tcp_sack.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let mut senders = 0;
    let mut receivers = 0;
    for state in &image.host_states {
        let row = host(state);
        if let Some(sack) = state.tcp_receivers.sack() {
            assert!(row.contains("tcp_receivers := .WithSack"));
            for id in sack.senders.keys() {
                assert!(row.contains(&format!("(#{}, freshSender)", id.0)));
                senders += 1;
            }
            for id in sack.receivers.keys() {
                assert!(row.contains(&format!("(#{}, freshReceiver)", id.0)));
                receivers += 1;
            }
        }
    }
    assert_eq!((senders, receivers), (3, 3));
    let ports = image
        .switch_states
        .iter()
        .flat_map(|s| &s.queues)
        .filter(|q| matches!(q.pfc, Some(days_executor::SwitchLinkControl::Sack(_))))
        .count();
    assert!(ports > 0);
    assert_eq!(term(&image).matches(".Sack ").count(), ports);
}

/// The proofs accept these images. Each run uses the mechanism of its image, so a theorem about an accepted
/// image with a mechanism is also about its use.
#[test]
fn the_runs_of_the_accepted_images_use_their_mechanisms() {
    let run = |config: &str| {
        let image = compile_config(config).unwrap();
        run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap()
    };
    let queues = |run: &RunResult| -> Vec<_> {
        run.switch_states
            .iter()
            .flat_map(|s| s.queues.clone())
            .collect()
    };

    let trim = run("configs/roce/trim.toml");
    let cut = |q: &SwitchQueueState| q.trim_state().map_or(0, |port| port.trimmed_packets);
    assert!(queues(&trim).iter().map(cut).sum::<u64>() > 0);

    let departure = run("tests/accept/Departure.toml");
    assert!(departure.observed_packets.iter().any(|p| p.ecn_marked));

    let sack = run("configs/tcp_sack.toml");
    assert!(
        sack.observed_packets
            .iter()
            .any(|p| matches!(&p.kind, PacketKind::TcpSackAck(header) if header.block_count > 0))
    );

    let plb = run("tests/accept/PlbRail.toml");
    let row = plb.spray.as_ref().unwrap().flows[0].plb.as_ref().unwrap();
    assert!(row.state.acked > 0 || row.state.congested_rounds > 0 || row.state.moves > 0);

    let sent = run("tests/accept/CtsSend.toml");
    let stages = || {
        sent.host_states
            .iter()
            .flat_map(|h| h.stages.iter().flatten())
    };
    assert_eq!(stages().count(), 6);
    assert!(stages().all(|stage| stage.activated));
    // The one slot is in use until the first chunk has arrived, so the second grant leaves after that.
    let packets = |task, chunk| -> Vec<_> {
        let of_task = |stage: &CollectiveStage| match &stage.role {
            StageRole::Collective(c) => c
                .rendezvous
                .is_some_and(|r| r.task == task && r.chunk == chunk),
            StageRole::Compute(_) => false,
        };
        let flows: Vec<_> = sent
            .host_states
            .iter()
            .flat_map(|h| h.generators.iter().zip(&h.stages))
            .filter(|(_, stage)| stage.as_ref().is_some_and(of_task))
            .map(|(generator, _)| generator.flow)
            .collect();
        assert_eq!(flows.len(), 1);
        sent.observed_packets
            .iter()
            .filter(|p| p.flow == flows[0] && matches!(p.kind, PacketKind::TcpData(_)))
            .map(|p| p.id)
            .collect()
    };
    let (chunk, grant) = (
        packets(RendezvousTask::Data, 0),
        packets(RendezvousTask::Cts, 1),
    );
    let arrived = sent
        .arrivals
        .iter()
        .filter(|a| chunk.contains(&a.payload))
        .map(|a| a.time_ns)
        .max();
    let granted = sent
        .departures
        .iter()
        .filter(|d| grant.contains(&d.payload))
        .map(|d| d.time_ns)
        .min();
    assert!(arrived.unwrap() < granted.unwrap());
}

#[test]
fn the_images_of_the_proofs_are_the_compiled_ones() {
    let write = std::env::var("ACCEPT_IMAGES").is_ok_and(|v| v == "write");
    let mut configs: Vec<_> = std::fs::read_dir("tests/accept")
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    configs.sort();
    let named = configs.iter().map(|path| {
        (
            path.file_stem().unwrap().to_str().unwrap(),
            path.to_str().unwrap(),
        )
    });
    for (name, config) in named.chain([
        ("Trim", "configs/roce/trim.toml"),
        ("Plb", "configs/roce/plb.toml"),
        ("Cts", "configs/collective_rendezvous.toml"),
        ("Sack", "configs/tcp_sack.toml"),
    ]) {
        let image = compile_config(config).unwrap_or_else(|e| panic!("{name}: {e}"));
        validate(&image, Backend::Scalar).unwrap_or_else(|e| panic!("{name}: {e}"));
        let path = format!("proofs/Proof/Accept/Images/{name}.lean");
        let new = format!(
            "import Proof.Accept.Literal\n\n/-! `tests/accept_images.rs` makes this file from `{config}`. -/\n\n\
             namespace DispatchProof.Accept.{name}\n\nopen Aeneas Aeneas.Std RustTime\nopen DispatchProof.Small (vec)\n\n{}\n\
             end DispatchProof.Accept.{name}\n",
            term(&image)
        );
        println!(
            "{name}: {} LPs, {} flows, {} packets, {} bytes",
            image.nodes.len(),
            image.flows.len(),
            image.initial_packets.len(),
            new.len()
        );
        if write {
            std::fs::write(path, new).unwrap();
        } else {
            let old = std::fs::read_to_string(&path).unwrap();
            assert!(old == new, "{path}: run this test with ACCEPT_IMAGES=write");
        }
    }
}
