//! The small image of `proofs/Proof/Dispatch/SmallImage.lean` is what the compiler makes from
//! `tests/image_witness.toml`. `IMAGE_WITNESS=write` writes the Lean term again.
use std::fmt::Display;

use days::scenario::compile_config;
use days_executor::{
    Backend, DropMarkPolicy, FlowGeneratorKind, FlowGeneratorState, HostPfcState, HostState,
    PacketKind, SchedulerKind, SimulationImage, SwitchLinkControl, SwitchState,
    TcpCongestionControl, validate,
};

const TERM: &str = "proofs/Proof/Dispatch/SmallImage.lean";

fn list<T>(items: impl IntoIterator<Item = T>, show: impl Fn(T) -> String) -> String {
    format!(
        "[{}]",
        items.into_iter().map(show).collect::<Vec<_>>().join(", ")
    )
}

fn row(fields: &[&dyn Display]) -> String {
    let fields: Vec<_> = fields.iter().map(|f| f.to_string()).collect();
    format!("⟨{}⟩", fields.join(", "))
}

fn u64s<'a>(items: impl IntoIterator<Item = &'a u64>) -> String {
    list(items, |n| format!("{n}#u64"))
}

/// A word with its type, for `row`.
fn w(n: u64) -> String {
    format!("{n}#u64")
}

fn generator(g: &FlowGeneratorState) -> String {
    let e = &g.next_emission;
    let f = &g.feedback;
    let kind = match g.kind {
        FlowGeneratorKind::Tcp(t) => {
            assert!(t.active_timer.is_none());
            let TcpCongestionControl::Reno(r) = t.control else {
                panic!("only Reno")
            };
            let reno = row(&[
                &w(r.mss_bytes),
                &w(r.cwnd_bytes),
                &w(r.ssthresh_bytes),
                &format!(".{:?}", r.phase),
                &w(r.duplicate_acks),
                &w(r.recovery_high_sequence),
                &w(r.ca_credit),
            ]);
            format!(
                ".Tcp {}",
                row(&[
                    &w(t.total_bytes),
                    &w(t.mss_bytes),
                    &w(t.ack_size_bytes),
                    &w(t.next_sequence),
                    &w(t.highest_ack),
                    &w(t.bytes_in_flight),
                    &w(t.duplicate_acks),
                    &w(t.recovery_high_sequence),
                    &w(t.last_attempt.0),
                    &w(t.timer_generation),
                    &"none",
                    &w(t.srtt_ns),
                    &w(t.rtt_var_ns),
                    &w(t.rto_ns),
                    &format!(".Reno {reno}")
                ])
            )
        }
        FlowGeneratorKind::Roce(r) => {
            let (p, c) = (r.pacer, r.controller);
            let k = c.config;
            let pacer = row(&[
                &w(p.first_pacing_time_ns),
                &w(p.pacing_interval_ns),
                &w(p.mtu_bytes),
                &w(p.total_bytes),
                &format!("{}#u128", p.credit_quanta),
            ]);
            let config = row(&[
                &w(k.initial_rate_bps),
                &w(k.minimum_rate_bps),
                &w(k.maximum_rate_bps),
                &w(k.additive_rate_bps),
                &w(k.hyper_rate_bps),
                &w(k.g_q63),
                &w(k.alpha_interval_ns),
                &w(k.decrease_interval_ns),
                &w(k.increase_interval_ns),
                &format!("{}#u32", k.fast_recovery_steps),
                &k.clamp_target_rate,
            ]);
            let controller = row(&[
                &config,
                &w(c.alpha_q63),
                &w(c.current_rate_bps),
                &w(c.target_rate_bps),
                &w(c.next_alpha_ns),
                &w(c.next_decrease_ns),
                &w(c.next_increase_ns),
                &format!("{}#u32", c.stage),
                &c.armed,
                &c.alpha_pending,
                &c.decrease_pending,
                &c.increase_armed,
            ]);
            format!(
                ".Roce {}",
                row(&[
                    &pacer,
                    &controller,
                    &w(r.pacing_timer_payload.0),
                    &w(r.next_psn),
                    &w(r.snd_una),
                    &w(r.rto_deadline_ns),
                    &w(r.rto_ns),
                    &w(r.window_bytes),
                    &r.pacer_armed,
                    &r.variable_window,
                    &r.window_parked,
                    &format!(".{:?}", r.congestion_control)
                ])
            )
        }
        _ => panic!("only TCP and RoCE"),
    };
    row(&[
        &w(g.flow.0),
        &w(g.packets_emitted),
        &w(g.bytes_emitted),
        &row(&[
            &format!(".{:?}", e.status),
            &w(e.departure_time_ns),
            &w(e.payload.0),
        ]),
        &w(g.rng_state),
        &row(&[
            &w(f.arrivals),
            &w(f.outstanding_bytes),
            &w(f.unacknowledged_bytes),
        ]),
        &kind,
    ])
}

fn no_pause(p: &HostPfcState) -> String {
    assert!(
        p.extra.is_none()
            && p.paused_by_controller.iter().all(|s| s.is_empty())
            && p.pause_parked.iter().all(|s| s.is_empty())
    );
    "some ⟨none', none', none⟩".into()
}

fn host(h: &HostState) -> String {
    assert!(h.queue.is_empty() && h.in_service.is_none() && h.stages.is_empty());
    assert!(
        h.dcqcn_receivers.is_none() && h.roce_selective.is_none() && h.swift_receivers.is_none()
    );
    let tcp = list(h.tcp_receivers.iter(), |r| {
        assert!(r.out_of_order.is_empty());
        row(&[
            &w(r.flow.0),
            &w(r.ack_size_bytes),
            &w(r.next_expected_sequence),
            &"vec []",
        ])
    });
    let roce = h.roce_receivers.as_ref().map_or("none".into(), |all| {
        format!(
            "some (slice {})",
            list(all.iter(), |r| {
                assert!(r.last_nack.is_none());
                row(&[
                    &w(r.flow.0),
                    &w(r.total_bytes),
                    &w(r.expected_psn),
                    &w(r.ack_every_packets),
                    &w(r.packets_since_ack),
                    &w(r.ack_size_bytes),
                    &w(r.nack_interval_ns),
                    &"none",
                    &r.duplicate_ack,
                ])
            })
        )
    });
    format!(
        "  {{ egress_link := {}, queue := ⟨[], 0⟩, in_service := none, tx_ready_pending := {},\n    generators := vec {},\n    stages := vec [], tcp_receivers := slice {}, dcqcn_receivers := none,\n    roce_receivers := {},\n    roce_selective := none, swift_receivers := none, pfc := {},\n    next_origin_seq := {}, next_payload_seq := {},\n    sourced_packets := {}, departed_packets := {}, received_packets := {} }}",
        w(h.egress_link.0),
        h.tx_ready_pending,
        list(&h.generators, generator),
        tcp,
        roce,
        h.pfc.as_ref().map_or("none".into(), |p| no_pause(p)),
        w(h.next_origin_seq),
        w(h.next_payload_seq),
        w(h.sourced_packets),
        w(h.departed_packets),
        w(h.received_packets)
    )
}

fn switch(s: &SwitchState) -> String {
    let [q] = &s.queues[..] else {
        panic!("one queue")
    };
    assert!(
        q.queue.is_empty()
            && q.in_service.is_none()
            && !q.tx_ready_pending
            && q.drop_mark == DropMarkPolicy::TailDrop
    );
    let SchedulerKind::WeightedFairQueue(f) = &q.scheduler else {
        panic!("only WFQ")
    };
    let ratio = |r: &days_executor::ExactRational| format!("⟨{}, {}⟩", r.numer(), r.denom());
    assert!(f.packet_finish_times.is_empty());
    let fair = row(&[
        &format!("vec {}", u64s(&f.weights)),
        &ratio(&f.virtual_time),
        &w(f.last_updated_ns),
        &format!("vec {}", list(&f.finish_times, ratio)),
        &format!("vec {}", u64s(&f.active_packets)),
        &"⟨[]⟩",
    ]);
    let Some(SwitchLinkControl::Pfc(p)) = &q.pfc else {
        panic!("only PFC")
    };
    assert!(p.paused_by_controller.iter().all(|s| s.is_empty()));
    let monitors = list(&p.ingresses, |m| {
        let words = |a: &[u64; 8]| format!("eight {}", u64s(a));
        row(&[
            &w(m.controlled_link.0),
            &format!("{}#u32", m.control_channel_index),
            &words(&m.buffer_capacity_bytes),
            &words(&m.max_frame_bytes),
            &words(&m.xoff_threshold_bytes),
            &words(&m.xon_threshold_bytes),
            &words(&m.occupancy_bytes),
            &format!("eight {}", list(m.pause_asserted, |b| b.to_string())),
        ])
    });
    format!(
        "  {{ physical_switch := {}, next_origin_seq := {}, arrived_packets := {}, dropped_packets := {}, departed_packets := {},\n    queues := vec [{{\n      egress_link := {}, queue_capacity_packets := {}, drop_mark := .TailDrop, queue := ⟨[], 0⟩,\n      in_service := none, tx_ready_pending := false,\n      scheduler := .WeightedFairQueue {fair},\n      pfc := some (.Pfc ⟨none', vec {monitors}⟩) }}] }}",
        w(s.physical_switch),
        w(s.next_origin_seq),
        w(s.arrived_packets),
        w(s.dropped_packets),
        w(s.departed_packets),
        q.egress_link
            .map_or("none".into(), |l| format!("some {}", w(l.0))),
        w(q.queue_capacity_packets)
    )
}

fn term(image: &SimulationImage) -> String {
    assert!(
        image.spray.is_none()
            && image.stage_joins.is_empty()
            && image.seeded_all_to_alls.is_empty()
            && image.stage_streams.is_empty()
    );
    let lines = |rows: Vec<String>| format!("[\n{}]", rows.join(",\n"));
    let part = |name: &str, ty: &str, rows: Vec<String>| {
        format!("def {name} : List image.{ty} := {}\n\n", lines(rows))
    };
    let mut out = String::new();
    out += &part(
        "nodes",
        "NodeDescriptor",
        image
            .nodes
            .iter()
            .map(|n| format!("  ⟨{}, .{:?}, {}#u32⟩", w(n.id.0), n.kind, n.state_slot))
            .collect(),
    );
    out += &part(
        "hosts",
        "HostState",
        image.host_states.iter().map(host).collect(),
    );
    out += &part(
        "switches",
        "SwitchState",
        image.switch_states.iter().map(switch).collect(),
    );
    out += &part(
        "flows",
        "FlowDescriptor",
        image
            .flows
            .iter()
            .map(|f| {
                let ids = |r: &[days_executor::LinkId]| format!("vec {}", list(r, |l| w(l.0)));
                format!(
                    "  {}",
                    row(&[
                        &w(f.id.0),
                        &w(f.source.0),
                        &w(f.target.0),
                        &format!("{}#u8", f.priority),
                        &format!("{}#u8", f.feedback_priority),
                        &f.dctcp,
                        &ids(&f.route),
                        &ids(&f.reverse_route)
                    ])
                )
            })
            .collect(),
    );
    out += &part(
        "packets",
        "PacketDescriptor",
        image
            .initial_packets
            .iter()
            .map(|p| {
                let kind = match p.kind {
                    PacketKind::TcpData(h) => format!(
                        ".TcpData {}",
                        row(&[&w(h.sequence), &w(h.sent_time_ns), &h.retransmission])
                    ),
                    PacketKind::RocePacingTimer => ".RocePacingTimer".into(),
                    _ => panic!("only TCP data and RoCE tokens"),
                };
                format!(
                    "  {}",
                    row(&[
                        &w(p.id.0),
                        &w(p.flow.0),
                        &w(p.size_bytes),
                        &p.ecn_marked,
                        &kind
                    ])
                )
            })
            .collect(),
    );
    out += &part(
        "links",
        "LinkDescriptor",
        image
            .links
            .iter()
            .map(|l| {
                format!(
                    "  {}",
                    row(&[
                        &w(l.id.0),
                        &w(l.source.0),
                        &w(l.target.0),
                        &w(l.rate_bps),
                        &w(l.propagation_ns)
                    ])
                )
            })
            .collect(),
    );
    out += &part(
        "channels",
        "RemoteChannel",
        image
            .channels
            .iter()
            .map(|c| {
                format!(
                    "  {}",
                    row(&[
                        &w(c.source.0),
                        &w(c.target.0),
                        &w(c.link.0),
                        &format!(".{:?}", c.event_kind),
                        &w(c.min_delay_ns)
                    ])
                )
            })
            .collect(),
    );
    out += &format!(
        "def events : List event.Event := {}\n\n",
        lines(
            image
                .initial_events
                .iter()
                .map(|e| format!(
                    "  {}",
                    row(&[
                        &row(&[
                            &w(e.key.time_ns),
                            &format!("{}#u16", e.key.phase),
                            &w(e.key.origin_node.0),
                            &w(e.key.origin_seq)
                        ]),
                        &w(e.target.0),
                        &format!(".{:?}", e.kind),
                        &w(e.payload.0)
                    ])
                ))
                .collect()
        )
    );
    out + &format!(
        "def compiled : image.SimulationImage :=\n  ⟨{}, vec nodes, vec hosts, vec switches, vec flows, vec packets, vec links, vec channels, vec events,\n    {}, vec [], vec [], slice [], none⟩\n",
        w(image.stop_time_ns),
        w(image.seed)
    )
}

#[test]
fn the_small_image_of_the_proofs_is_the_compiled_one() {
    let image = compile_config("tests/image_witness.toml").unwrap();
    validate(&image, Backend::Scalar).unwrap();
    let file = std::fs::read_to_string(TERM).unwrap();
    let (start, end) = (
        "-- The compiled image.\n",
        "-- End of the compiled image.\n",
    );
    let (before, rest) = file.split_once(start).unwrap();
    let (old, after) = rest.split_once(end).unwrap();
    let new = format!("\n{}\n", term(&image));
    if std::env::var("IMAGE_WITNESS").is_ok_and(|v| v == "write") {
        std::fs::write(TERM, format!("{before}{start}{new}{end}{after}")).unwrap();
    } else {
        assert_eq!(old, new, "run this test with IMAGE_WITNESS=write");
    }
}
