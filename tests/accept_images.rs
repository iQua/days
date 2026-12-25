//! The images of `proofs/Proof/Accept/Images/` are what the compiler makes of `tests/accept/*.toml`.
//! `ACCEPT_IMAGES=write` writes the Lean terms again.
use days::scenario::compile_config;
use days_executor::{Backend, HostPfcState, HostState, SimulationImage, SwitchState, validate};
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
            "Some" => out += "some ",
            "None" => out += "#none",
            "local" => out += "«local»",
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

fn host(h: &HostState) -> String {
    let pfc = h
        .pfc
        .as_ref()
        .map_or("none".into(), |p| format!("some {}", link_extra(p)));
    fields!(h; egress_link, queue, in_service, tx_ready_pending, generators, stages, tcp_receivers,
        dcqcn_receivers, roce_receivers, roce_selective, swift_receivers, pfc = pfc, next_origin_seq,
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
        lean(&im.spray)
    )
}

#[test]
fn the_images_of_the_proofs_are_the_compiled_ones() {
    let write = std::env::var("ACCEPT_IMAGES").is_ok_and(|v| v == "write");
    let mut configs: Vec<_> = std::fs::read_dir("tests/accept")
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    configs.sort();
    for config in configs {
        let name = config.file_stem().unwrap().to_str().unwrap();
        let image = compile_config(&config).unwrap_or_else(|e| panic!("{name}: {e}"));
        validate(&image, Backend::Scalar).unwrap_or_else(|e| panic!("{name}: {e}"));
        let path = format!("proofs/Proof/Accept/Images/{name}.lean");
        let new = format!(
            "import Proof.Accept.Literal\n\n/-! `tests/accept_images.rs` makes this file from `tests/accept/{name}.toml`. -/\n\n\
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
