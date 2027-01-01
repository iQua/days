//! What only the kernels have: a heap and queues of limited size, and a limit of the steps of a
//! process in one dispatch.
use super::cut::resume;
use super::*;

/// The settings of a run that differ from the defaults.
#[derive(Clone, Copy, Debug, Default)]
struct Limits {
    caps: DeviceCapacityCaps,
    steps: Option<usize>,
    /// One heap for all events, without a stream for each channel.
    heap_only: bool,
}

/// What a run counted.
#[derive(Clone, Copy, Debug, Default)]
struct Counted {
    fuller_heap: usize,
    fuller_queue: usize,
    fuller_stream: usize,
    dispatches_again: u64,
}

/// The run on each GPU of this build under `limits`. It is that of Scalar.
#[track_caller]
fn limited(image: &SimulationImage, cut: Option<u64>, limits: Limits) -> Vec<Counted> {
    let full = ObservationMode::Full;
    let mut expected = run_scalar_with_observations(image, cut, full).unwrap();
    expected.diagnostics = None;
    let mut counted = Vec::new();
    macro_rules! device {
        ($run:ident, $config:ident, $arena:ident) => {
            let defaults = $config::default();
            // A one-record cap can make each incoming stream retry separately.
            let extra = if limits.caps.channel_events_per_stream == Some(1) {
                image.channels.len()
            } else {
                0
            };
            let config = $config {
                capacity_caps: limits.caps,
                max_capacity_retries: defaults.max_capacity_retries + extra,
                max_transitions_per_lp_per_round: limits
                    .steps
                    .unwrap_or(defaults.max_transitions_per_lp_per_round),
                streams_enabled: !limits.heap_only,
                ..defaults
            };
            let run =
                $run(image, cut, config, full).unwrap_or_else(|e| panic!("{e} {limits:?} {cut:?}"));
            same(&expected, &run.result, &format!("{limits:?}"));
            let retries = |arena| {
                let trace = run.capacity_retry_trace.iter();
                trace.filter(|retry| retry.arena == arena).count()
            };
            counted.push(Counted {
                fuller_heap: retries($arena::Fel),
                fuller_queue: retries($arena::Queue),
                fuller_stream: retries($arena::ChannelInbox),
                dispatches_again: run.continuation_relaunches,
            });
        };
    }
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        device!(run_metal_with_observations, MetalConfig, MetalArena);
    }
    #[cfg(feature = "cuda")]
    {
        device!(run_cuda_with_observations, CudaConfig, CudaArena);
    }
    counted
}

/// The first heap of a process holds one event, or as many as stand in it at the start.
fn one_event() -> DeviceCapacityCaps {
    DeviceCapacityCaps {
        fallback_fel_events_per_lp: Some(1),
        ..Default::default()
    }
}

/// Two ports of a leaf serve at once. The later start ends first, or both end in one nanosecond.
/// A ring in the order of the starts, as a process with one port has, would give the wrong end.
#[test]
fn two_ports_of_one_switch() {
    let topology = rail(4, 2, 8_000_000_000, 100);
    let at = 5000;
    for (bytes, end) in [(100, at + 110), (990, at + 1000)] {
        let image = Net {
            seed: 1,
            topology: &topology,
            delay_ns: 100,
            switch: FIFO,
        }
        .image(&[
            packet((0, 4), 1000, at, 100),
            packet((1, 5), bytes, at + 10, 100),
            packet((2, 6), 300, at + 20, 100),
            packet((3, 7), 300, at + 1000, 100),
        ]);
        let whole = check(&image, None);
        let left_leaf = |packet: usize| {
            let id = whole.observed_packets[packet].id;
            let mut times = whole.departures.iter().filter(|d| d.payload == id);
            times.nth(1).unwrap().time_ns
        };
        assert_eq!((left_leaf(0), left_leaf(1)), (at + 1000, end));
        for cut in [
            None,
            Some(at + 50),
            Some(end),
            Some(end + 1),
            Some(at + 1000),
        ] {
            for heap_only in [false, true] {
                let limits = Limits {
                    heap_only,
                    ..Default::default()
                };
                let small = Limits {
                    caps: one_event(),
                    ..limits
                };
                limited(&image, cut, limits);
                for run in limited(&image, cut, small) {
                    assert!(run.fuller_heap > 0, "{run:?}");
                }
                if cut.is_none() {
                    continue;
                }
                let first = everywhere(&image, cut, ObservationMode::Full);
                let busy = first.switch_states[0].queues.iter();
                let busy = busy.filter(|q| q.in_service.is_some()).count();
                assert_eq!(busy, if cut < Some(end + 1) { 2 } else { busy });
                let next = resume(&image, &first);
                limited(&next, None, limits);
                limited(&next, None, small);
                let last = everywhere(&next, None, ObservationMode::Full);
                assert_eq!(last.switch_states, whole.switch_states);
            }
        }
    }
}

/// A switch takes more steps in one round than a dispatch allows, starts with a heap for one
/// event, or with queues for one packet.
#[test]
fn a_busy_switch_reaches_every_limit() {
    let switch = format!(
        "{}[switch.trim]\ntrimmed_capacity_bytes = 1000\n",
        FIFO.replace("64", "4")
    );
    // Two hosts of the last pod receive from eight, so packets wait at every tier.
    let flows: Vec<_> = (0..8)
        .map(|h| roce((h, 14 + h % 2), 20_000, u64::from(h) * 10, "nscc"))
        .collect();
    let image = Net {
        seed: 5,
        topology: TREE,
        delay_ns: 4000,
        switch: &switch,
    }
    .image(&flows);
    let one_packet = DeviceCapacityCaps {
        queue_packets_per_lp: Some(1),
        ..Default::default()
    };
    for heap_only in [false, true] {
        let with = |caps, steps| Limits {
            caps,
            steps,
            heap_only,
        };
        let none = DeviceCapacityCaps::default();
        let whole = limited(&image, None, with(none, None));
        for (run, whole) in limited(&image, None, with(none, Some(3))).iter().zip(whole) {
            assert!(run.dispatches_again > whole.dispatches_again, "{run:?}");
        }
        for run in limited(&image, None, with(one_event(), Some(5))) {
            assert!(run.fuller_heap > 0, "{run:?}");
        }
        for run in limited(&image, None, with(one_packet, None)) {
            assert!(run.fuller_queue > 0, "{run:?}");
        }
    }
}

/// At zero delay the port queues of one switch hold more SACK replies than fit in 64 slots.
#[test]
fn sack_replies_at_all_ports() {
    let text = format!(
        r#"seed = 7
duration = 5
[topology]
{TREE}
[routing]
policy = "Adaptive"
[switch]
port_rate = 10000000000
{}
[[collective]]
collective_type = "AllToAll"
flow_type = "TCP"
flow_count = 16
[collective.traffic]
size = 400784
arr_dist = {{ type = "Uniform", low = 0.000001, high = 0.000001 }}
pkt_size_dist = {{ type = "DiscreteUniform", low = 1460, high = 1460 }}
[collective.traffic.tcp]
cc_algorithm = "TCPCubic"
sack = true
"#,
        FIFO.replace("64", "200")
    );
    limited(&lower(&text).unwrap(), None, Limits::default());
}

/// Upload and restore a mix of held ports, active monitors and control frames
/// in transit. Exercise both delivery paths and force retries on a busy LP.
#[test]
fn adaptive_pfc_restarts_and_retries() {
    let host = pfc::host_incast();
    let pair = pfc::bidirectional();
    let switch = pfc::switch_incast("DRR");
    let whole = run_scalar_with_observations(&switch, None, ObservationMode::Full).unwrap();
    let hold = whole
        .diagnostics
        .unwrap()
        .mechanism_transitions
        .iter()
        .find_map(|r| match r {
            MechanismTransitionRecord::PfcControl(c)
                if c.action == PfcControlAction::Pause
                    && switch.nodes[c.node.0 as usize].kind == NodeKind::Switch =>
            {
                Some(c.key.time_ns + 1)
            }
            _ => None,
        })
        .unwrap();
    for (image, cuts) in [
        (&host, &[1221, 1301, 1661, 1727, 1741][..]),
        (&pair, &[3581][..]),
        (&switch, &[hold - 1, hold][..]),
    ] {
        let whole = run_scalar(image, None).unwrap();
        for &at in cuts {
            let first = everywhere(image, Some(at), ObservationMode::Full);
            let next = resume(image, &first);
            let last = everywhere(&next, None, ObservationMode::Full);
            assert_eq!(last.host_states, whole.host_states);
            assert_eq!(last.switch_states, whole.switch_states);
            assert_eq!(
                last.spray.unwrap().switches,
                whole.spray.as_ref().unwrap().switches
            );
            limited(
                &next,
                None,
                Limits {
                    heap_only: true,
                    ..Default::default()
                },
            );
        }
        for heap_only in [false, true] {
            let limits = Limits {
                heap_only,
                steps: Some(1),
                caps: DeviceCapacityCaps {
                    queue_packets_per_lp: Some(1),
                    channel_events_per_stream: Some(1),
                    ..one_event()
                },
            };
            for counts in limited(image, None, limits) {
                assert!(counts.fuller_heap + counts.fuller_queue > 0, "{counts:?}");
                if !heap_only {
                    assert!(counts.fuller_stream > 0, "{counts:?}");
                }
            }
        }
    }
}
