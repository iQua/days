//! Edited images that validation refuses because a whole run cannot have them.
//!
//! The theorems about a whole run (`proofs/Proof/Accept`) take each of these facts from validation.
//! No image of the compiler and no checkpoint of a run breaks one.
//!
//! Run: `cargo test -p days --test validate_facts` (default matrix, any profile).

use std::path::Path;

use days::scenario::compile_config;
use days_executor::{
    Backend, EventKind, FlowGeneratorKind, GeneratorStatus, HostState, HpccPacketInt, LinkId,
    NodeKind, PacketKind, RoceNackMark, SimulationImage, run_scalar, validate,
};

fn image(config: &str) -> SimulationImage {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(config);
    let image = compile_config(path).expect("the fixture lowers");
    validate(&image, Backend::Scalar).expect("the fixture validates");
    image
}

/// The state of a run before `horizon_ns`, as an image that continues it.
fn checkpoint(image: &SimulationImage, horizon_ns: u64) -> SimulationImage {
    let state = run_scalar(image, Some(horizon_ns)).expect("the fixture runs");
    let mut image = image.clone();
    image.host_states = state.host_states;
    image.switch_states = state.switch_states;
    image.initial_packets = state.resident_packets;
    image.initial_events = state.pending_events;
    validate(&image, Backend::Scalar).expect("the checkpoint validates");
    image
}

fn error(image: &SimulationImage) -> String {
    validate(image, Backend::Scalar)
        .expect_err("the edited image is rejected")
        .to_string()
}

/// `edited` is refused without the channel of `link`, and only then.
fn lacks_a_channel(mut edited: SimulationImage, link: LinkId) {
    validate(&edited, Backend::Scalar).expect("the image validates with all channels");
    edited.channels.retain(|channel| channel.link != link);
    let error = error(&edited);
    assert!(error.contains("no channel is declared"), "{error}");
}

#[test]
fn a_switch_lp_owns_one_queue() {
    let mut image = image("tests/accept/Constant.toml");
    image.switch_states[1].queues.clear();
    let node = (image.nodes.iter())
        .find(|node| node.kind == NodeKind::Switch && node.state_slot == 1)
        .expect("a node owns the state")
        .id;
    assert_eq!(
        error(&image),
        format!("switch node {node:?} owns 0 egress queues; a switch LP must own exactly one")
    );
}

#[test]
fn a_monitor_watches_another_lp() {
    let mut pause = image("tests/accept/PfcClasses.toml");
    let port = (pause.switch_states.iter())
        .position(|state| {
            (state.queues[0].pfc_state()).is_some_and(|pfc| !pfc.ingresses.is_empty())
        })
        .expect("a port with a PFC monitor");
    let queue = &mut pause.switch_states[port].queues[0];
    let own = queue.egress_link.expect("the port has a link");
    queue.pfc_state_mut().expect("PFC").ingresses[0].controlled_link = own;
    let text = error(&pause);
    assert!(
        text.ends_with(&format!("PFC ingress controls its own link {own:?}")),
        "{text}"
    );

    let mut credit = image("tests/accept/Credits.toml");
    let port = (credit.switch_states.iter())
        .position(|state| {
            (state.queues[0].credit_state()).is_some_and(|credit| !credit.ingresses.is_empty())
        })
        .expect("a port with a credit monitor");
    let queue = &mut credit.switch_states[port].queues[0];
    let own = queue.egress_link.expect("the port has a link");
    queue.credit_state_mut().expect("credits").ingresses[0].controlled_link = own;
    let text = error(&credit);
    assert!(
        text.ends_with(&format!("credit ingress controls its own link {own:?}")),
        "{text}"
    );
}

#[test]
fn a_packet_that_nothing_holds_has_its_channels() {
    let mut image = image("tests/accept/Constant.toml");
    // Only the packet is left: no event, no queue and no sender names it.
    image.initial_events.clear();
    image.host_states[0].generators.clear();
    let last = *image.flows[0].route.last().expect("the flow has a route");
    lacks_a_channel(image, last);
}

#[test]
fn a_sprayed_packet_without_a_sender_has_the_channels_of_all_paths() {
    let mut image = image("tests/accept/SprayTcp.toml");
    let sender = (image.host_states.iter())
        .position(|host| !host.generators.is_empty())
        .expect("a sender");
    let flow = image.host_states[sender].generators[0].flow;
    image.host_states[sender].generators.clear();
    for host in &mut image.host_states {
        host.tcp_receivers.clear();
    }
    let token = (image.initial_events.iter())
        .find(|event| event.kind == EventKind::PacketArrival)
        .expect("the first segment waits at its source")
        .payload;
    for packet in &mut image.initial_packets {
        if packet.id == token {
            packet.kind = PacketKind::Data;
        }
    }
    image.initial_packets.retain(|packet| packet.id == token);
    image.initial_events.retain(|event| event.payload == token);
    let fixed = &image.flows[flow.0 as usize].route;
    // The first hop from a leaf that is not on the fixed route.
    let plan = image.spray.as_deref().expect("a spray plan");
    let other = (plan.fabric.link_a.iter())
        .copied()
        .find(|link| !fixed.contains(link))
        .expect("a second path");
    lacks_a_channel(image, other);
}

#[test]
fn a_dcqcn_source_that_ended_has_its_counts() {
    let base = image("tests/dcqcn_image_witness.toml");
    let host = (base.host_states.iter())
        .position(|host| !host.generators.is_empty())
        .expect("a sender");
    let edited = |status, bytes, packets| {
        let mut image = base.clone();
        image
            .initial_events
            .retain(|event| event.kind != EventKind::PacingTimer);
        let sender = &mut image.host_states[host].generators[0];
        sender.next_emission.status = status;
        sender.next_emission.departure_time_ns = image.stop_time_ns + 1_000;
        sender.bytes_emitted = bytes;
        sender.packets_emitted = packets;
        error(&image)
    };
    use GeneratorStatus::{Finished, Stopped};
    assert_eq!(
        edited(Stopped, 4_000, 4),
        "flow FlowId(0) DCQCN status Stopped is inconsistent with 0 remaining bytes"
    );
    assert_eq!(
        edited(Stopped, 1_000, 2),
        "flow FlowId(0) DCQCN records 1000 emitted bytes, expected 2000"
    );
    assert_eq!(
        edited(Finished, 4_000, 3),
        "flow FlowId(0) DCQCN records 4000 emitted bytes, expected 3000"
    );
}

/// A pending tick counts, also after the stop: its credit must fit.
#[test]
fn a_dcqcn_source_has_room_for_a_tick_after_the_stop() {
    let mut image = image("tests/dcqcn_image_witness.toml");
    let after = image.stop_time_ns + 1_000;
    for event in &mut image.initial_events {
        if event.kind == EventKind::PacingTimer {
            event.key.time_ns = after;
        }
    }
    let sender = (image.host_states.iter_mut())
        .find(|host| !host.generators.is_empty())
        .map(|host| &mut host.generators[0])
        .expect("a sender");
    sender.next_emission.departure_time_ns = after;
    let FlowGeneratorKind::Dcqcn(dcqcn) = &mut sender.kind else {
        panic!("the fixture has a DCQCN sender");
    };
    dcqcn.rate.credit_quanta = u128::MAX;
    assert_eq!(
        error(&image),
        "flow FlowId(0) DCQCN pacing credit can exceed u128 before stop"
    );
}

#[test]
fn a_data_packet_has_the_size_of_its_constant_source() {
    let base = image("tests/accept/Constant.toml");
    let mut image = checkpoint(&base, 2_500);
    let sender = &(image.host_states.iter())
        .find(|host| !host.generators.is_empty())
        .expect("a sender")
        .generators[0];
    let next = sender.next_emission.payload;
    let packet = (image.initial_packets.iter_mut())
        .find(|packet| packet.id != next)
        .expect("a packet on its way");
    packet.size_bytes += 1;
    let id = packet.id;
    assert_eq!(
        error(&image),
        format!("packet {id:?} has 1001 bytes, but its constant source sends packets of 1000")
    );
}

/// A checkpoint of an HPCC run, at the first of some ends where `stands` holds.
fn hpcc_checkpoint(stands: impl Fn(&SimulationImage) -> bool) -> SimulationImage {
    let image = image("configs/roce/hpcc_int.toml");
    (1..200)
        .map(|step| checkpoint(&image, step * 1_000))
        .find(stands)
        .expect("a checkpoint shows the state")
}

#[test]
fn an_hpcc_sender_with_a_closed_window_is_blocked() {
    let parked = |image: &SimulationImage| {
        (image.host_states.iter().enumerate()).find_map(|(slot, host)| {
            let closed = |kind: &FlowGeneratorKind| {
                matches!(kind, FlowGeneratorKind::Hpcc(sender) if !sender.pacer_armed
                    && sender.next_psn < sender.pacer.total_bytes
                    && sender.next_psn - sender.snd_una >= sender.window_bytes)
            };
            let index = (host.generators.iter()).position(|sender| closed(&sender.kind))?;
            Some((slot, index))
        })
    };
    let mut image = hpcc_checkpoint(|image| parked(image).is_some());
    let (slot, index) = parked(&image).expect("the window is closed");
    let sender = &mut image.host_states[slot].generators[index];
    assert_eq!(sender.next_emission.status, GeneratorStatus::Blocked);
    sender.next_emission.status = GeneratorStatus::Stopped;
    let error = error(&image);
    assert!(
        error.contains("is Stopped at or before the stop time"),
        "{error}"
    );
}

/// Nothing would start such a pair again.
#[test]
fn an_hpcc_pair_with_data_left_waits_for_its_link_or_has_a_tick() {
    let armed = |image: &SimulationImage| {
        (image.host_states.iter().enumerate()).find_map(|(slot, host)| {
            let index = (host.generators.iter()).position(|sender| {
                matches!(&sender.kind, FlowGeneratorKind::Hpcc(pair)
                    if pair.pacer_armed && pair.next_psn < pair.pacer.total_bytes)
            })?;
            Some((slot, index))
        })
    };
    let mut image = hpcc_checkpoint(|image| armed(image).is_some());
    let (slot, index) = armed(&image).expect("a pair has a tick");
    let sender = &mut image.host_states[slot].generators[index];
    let FlowGeneratorKind::Hpcc(pair) = &mut sender.kind else {
        unreachable!()
    };
    pair.pacer_armed = false;
    let token = pair.pacing_timer_payload;
    sender.next_emission.status = GeneratorStatus::Blocked;
    (image.initial_events)
        .retain(|event| event.kind != EventKind::PacingTimer || event.payload != token);
    let error = error(&image);
    assert!(
        error.contains("status disagrees with what the sender can do next"),
        "{error}"
    );
}

#[test]
fn a_sender_that_does_not_wait_is_not_in_a_set() {
    let rests = |image: &SimulationImage| {
        (image.host_states.iter()).position(|host| {
            (host.pfc.as_ref()).is_some_and(|link| !link.is_pfc() && !link.waiting[0].contains(&0))
        })
    };
    let mut image = hpcc_checkpoint(|image| rests(image).is_some());
    let host = rests(&image).expect("the first sender of a host does not wait");
    let link = image.host_states[host].pfc.as_deref_mut();
    link.expect("the host has a link").waiting[0].insert(0);
    let error = error(&image);
    assert!(error.contains("has waiting senders"), "{error}");
}

#[test]
fn an_hpcc_receiver_is_in_a_state_of_its_specification() {
    let waits = |image: &SimulationImage| {
        (image.host_states.iter())
            .position(|host| (host.roce_receivers.iter().flatten()).any(|row| row.expected_psn > 0))
    };
    let image = hpcc_checkpoint(|image| waits(image).is_some());
    let slot = waits(&image).expect("a receiver has data");
    for what in 0..2 {
        let mut edited = image.clone();
        let rows = edited.host_states[slot].roce_receivers.as_deref_mut();
        let row = &mut rows.expect("the host has receivers")[0];
        if what == 0 {
            row.packets_since_ack = row.ack_every_packets;
        } else {
            row.last_nack = Some(RoceNackMark {
                expected_psn: row.expected_psn + 1,
                time_ns: 0,
            });
        }
        let flow = row.flow;
        assert_eq!(
            error(&edited),
            format!(
                "flow {flow:?} HPCC receiver has reached ack_every_packets without an ACK, or its last NACK names data beyond expected_psn"
            )
        );
    }
}

/// The table twice, so that its flows do not ascend.
fn doubled<T: Clone>(rows: &[T]) -> Box<[T]> {
    assert!(!rows.is_empty());
    rows.iter().chain(rows).cloned().collect()
}

#[test]
fn a_host_has_one_receiver_of_a_flow() {
    let refused = |config: &str, edit: &dyn Fn(&mut HostState)| {
        let mut image = image(config);
        (image.host_states.iter_mut()).for_each(edit);
        error(&image)
    };
    assert_eq!(
        [
            refused("tests/accept/Reno.toml", &|host| {
                if let Some(row) = host.tcp_receivers.first().cloned() {
                    host.tcp_receivers.push(row);
                }
            }),
            refused("tests/dcqcn_image_witness.toml", &|host| {
                host.dcqcn_receivers = host.dcqcn_receivers.as_deref().map(doubled);
            }),
            refused("tests/accept/GoBackN.toml", &|host| {
                host.roce_receivers = host.roce_receivers.as_deref().map(doubled);
            }),
            refused("tests/accept/Selective.toml", &|host| {
                if let Some(state) = host.roce_selective.as_mut() {
                    if !state.receivers.is_empty() {
                        state.receivers = doubled(&state.receivers);
                    }
                }
            }),
            refused("tests/accept/StagesSwift.toml", &|host| {
                if let Some(state) = host.swift_receivers.as_mut() {
                    state.receivers = doubled(&state.receivers);
                }
            }),
        ],
        [
            "host node NodeId(1) has duplicate receiver state or non-increasing TCP receiver flow FlowId(0)",
            "host node NodeId(1) has duplicate or non-increasing DCQCN receiver flow FlowId(0)",
            "host node NodeId(1) has duplicate or non-increasing RoCE receiver flow FlowId(0)",
            "host node NodeId(1) has duplicate or non-increasing selective RoCE receiver flow FlowId(0)",
            "host node NodeId(2) has duplicate or non-increasing Swift receiver flow FlowId(0)",
        ]
    );
}

#[test]
fn a_reply_has_the_size_that_its_sender_expects() {
    let mut acks = image("tests/accept/Reno.toml");
    (acks.host_states.iter_mut())
        .flat_map(|host| &mut host.tcp_receivers)
        .for_each(|row| row.ack_size_bytes += 1);
    let base = image("tests/dcqcn_image_witness.toml");
    let mut received = base.clone();
    (received.host_states.iter_mut())
        .flat_map(|host| host.dcqcn_receivers.iter_mut().flatten())
        .for_each(|row| row.cnp_size_bytes = 65);
    let mut sent = base;
    for generator in (sent.host_states.iter_mut()).flat_map(|host| &mut host.generators) {
        if let FlowGeneratorKind::Dcqcn(dcqcn) = &mut generator.kind {
            dcqcn.cnp_size_bytes = 65;
        }
    }
    assert_eq!(
        [error(&acks), error(&received), error(&sent)],
        [
            "flow FlowId(0) TCP receiver ACK size 41 does not match generator ACK size 40",
            "flow FlowId(0) DCQCN receiver requires a 64-byte CNP",
            "flow FlowId(0) DCQCN sender requires a 64-byte CNP",
        ]
    );
}

#[test]
fn a_pending_stage_timer_has_one_event() {
    let refused = |config: &str| {
        let mut image = image(config);
        let before = image.initial_events.len();
        (image.initial_events).retain(|event| event.kind != EventKind::PacingTimer);
        assert!(image.initial_events.len() < before);
        error(&image)
    };
    assert_eq!(
        [
            refused("tests/accept/Compute.toml"),
            refused("tests/accept/Notice.toml"),
        ],
        [
            "flow FlowId(2) compute timer state Scheduled is inconsistent with its release",
            "flow FlowId(0) stage notify state Scheduled is inconsistent with its release",
        ]
    );
}

#[test]
fn a_telemetry_table_has_the_packets_of_its_place() {
    type Table = fn(&mut SimulationImage) -> Option<&mut Vec<HpccPacketInt>>;
    const HOST: &str = "host NodeId(1) HPCC live_int does not match live packets at this host";
    const PORT: &str =
        "switch NodeId(15) queue 0 HPCC live_int does not match live packets at this queue";
    fn host(image: &mut SimulationImage) -> Option<&mut Vec<HpccPacketInt>> {
        (image.host_states.iter_mut())
            .filter_map(|host| host.hpcc_state_mut())
            .map(|state| &mut state.live_int)
            .find(|table| !table.is_empty())
    }
    fn port(image: &mut SimulationImage) -> Option<&mut Vec<HpccPacketInt>> {
        (image.switch_states.iter_mut())
            .flat_map(|switch| &mut switch.queues)
            .filter_map(|queue| queue.int_state_mut())
            .map(|state| &mut state.live_int)
            .find(|table| !table.is_empty())
    }
    for (table, what) in [(host as Table, HOST), (port, PORT)] {
        let image = hpcc_checkpoint(|image| table(&mut image.clone()).is_some());
        let refused = |edit: &dyn Fn(&mut Vec<HpccPacketInt>)| {
            let mut edited = image.clone();
            edit(table(&mut edited).expect("the table has a record"));
            error(&edited)
        };
        let missing = refused(&|rows| rows.truncate(rows.len() - 1));
        let extra = refused(&|rows| {
            let mut row = rows.last().unwrap().clone();
            row.payload.0 += 1_000_000;
            rows.push(row);
        });
        let hops = refused(&|rows| rows[0].hops.clear());
        assert_eq!([missing, extra, hops], [what; 3]);
    }
}

#[test]
fn a_receiver_has_a_sender_of_its_transport() {
    let refused = |config: &str, records: bool| {
        let mut image = image(config);
        for host in &mut image.host_states {
            host.generators.clear();
            if let Some(state) = host.roce_selective.as_mut().filter(|_| !records) {
                state.senders = Box::new([]);
            }
        }
        (image.host_states.iter_mut())
            .filter(|host| {
                (host.roce_selective.as_ref())
                    .is_some_and(|state| state.receivers.is_empty() && state.senders.is_empty())
            })
            .for_each(|host| host.roce_selective = None);
        image.initial_events.clear();
        image.initial_packets.clear();
        error(&image)
    };
    assert_eq!(
        [
            refused("tests/dcqcn_image_witness.toml", false),
            refused("tests/accept/GoBackN.toml", false),
            refused("tests/accept/Selective.toml", true),
            refused("tests/accept/Selective.toml", false),
            refused("tests/swift_image_witness.toml", false),
        ],
        [
            "host node NodeId(1) owns DCQCN receiver state for flow FlowId(0), but the flow generator is not DCQCN",
            "host node NodeId(1) owns RoCE receiver state for flow FlowId(0), but the flow generator is not a Go-Back-N RoCE queue pair",
            "host node NodeId(0) owns selective RoCE sender state for flow FlowId(0), but the flow generator is not a RoCE queue pair",
            "host node NodeId(1) owns selective RoCE receiver state for flow FlowId(0), but the flow generator is not a selective RoCE queue pair",
            "host node NodeId(1) owns Swift receiver state for flow FlowId(0), but the flow generator is not a Swift queue pair",
        ]
    );
}

/// The flow keeps its valid sender, and its hosts also get the tables of another transport.
#[test]
fn a_receiver_has_no_sender_of_another_transport() {
    const TCP: &str = "tests/accept/Reno.toml";
    const ROCE: &str = "tests/accept/GoBackN.toml";
    let refused = |tables: &str, config: &str, copy: &dyn Fn(HostState, &mut HostState)| {
        let mut edited = image(config);
        (image(tables).host_states.into_iter())
            .zip(&mut edited.host_states)
            .for_each(|(tables, host)| copy(tables, host));
        error(&edited)
    };
    assert_eq!(
        [
            refused(TCP, ROCE, &|tables, host| {
                host.tcp_receivers = tables.tcp_receivers;
            }),
            refused("tests/dcqcn_image_witness.toml", TCP, &|tables, host| {
                host.dcqcn_receivers = tables.dcqcn_receivers;
            }),
            refused(ROCE, TCP, &|tables, host| {
                host.roce_receivers = tables.roce_receivers;
            }),
            refused("tests/accept/Selective.toml", TCP, &|tables, host| {
                host.roce_selective = tables.roce_selective;
            }),
            refused("tests/swift_image_witness.toml", TCP, &|tables, host| {
                host.swift_receivers = tables.swift_receivers;
            }),
        ],
        [
            "host node NodeId(1) owns TCP receiver state for flow FlowId(0), but the flow generator is not TCP",
            "host node NodeId(1) owns DCQCN receiver state for flow FlowId(0), but the flow generator is not DCQCN",
            "host node NodeId(1) owns RoCE receiver state for flow FlowId(0), but the flow generator is not a Go-Back-N RoCE queue pair",
            "host node NodeId(0) owns selective RoCE sender state for flow FlowId(0), but the flow generator is not a RoCE queue pair",
            "host node NodeId(1) owns Swift receiver state for flow FlowId(0), but the flow generator is not a Swift queue pair",
        ]
    );
}
