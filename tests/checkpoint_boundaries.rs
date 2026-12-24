//! Check timing, event ordering and resource bounds in initial images and resumed checkpoints.
use days::scenario::compile_config;
use days_executor::{
    Backend, CpuConfig, Event, EventKey, EventKind, ExecutionError, FlowGeneratorKind,
    GeneratorStatus, MechanismTransitionRecord, ObservationMode, PacketKind, SimulationImage,
    ValidatedImage, event_phase, run_cpu, run_scalar, run_scalar_with_observations, validate,
};

fn checkpoint(mut image: SimulationImage, end: u64) -> SimulationImage {
    let result = run_scalar(&image, Some(end)).unwrap();
    image.host_states = result.host_states;
    image.switch_states = result.switch_states;
    image.initial_packets = result.resident_packets;
    image.initial_events = result.pending_events;
    validate(&image, Backend::Scalar).expect("Scalar's checkpoint must be resumable");
    image
}

#[test]
fn compute_timer_cannot_finish_before_its_duration() {
    let mut image = compile_config("configs/roce/roce_compute_dag.toml").unwrap();
    let timer = &mut image.initial_events[0];
    assert_eq!(timer.key.time_ns, 5000);
    timer.key.time_ns = 4999;
    let generator = image
        .host_states
        .iter_mut()
        .flat_map(|state| &mut state.generators)
        .find(|g| {
            g.next_emission.status == GeneratorStatus::Scheduled
                && g.next_emission.payload == timer.payload
        })
        .unwrap();
    generator.next_emission.departure_time_ns = 4999;
    if validate(&image, Backend::Scalar).is_ok() {
        let result =
            run_scalar_with_observations(&image, Some(5000), ObservationMode::Full).unwrap();
        let origin = result
            .diagnostics
            .unwrap()
            .mechanism_transitions
            .into_iter()
            .find_map(|record| match record {
                MechanismTransitionRecord::Collective(row) => Some(row.cause_origin_ns),
                _ => None,
            });
        panic!("5000 ns of compute cannot complete at 4999 ns, recorded origin {origin:?}");
    }
}

#[test]
fn notify_cannot_arrive_before_crossing_its_lane() {
    let mut image = checkpoint(
        compile_config("configs/rail/rail_mini_roce.toml").unwrap(),
        100,
    );
    let notify = image
        .initial_events
        .iter_mut()
        .find(|e| {
            e.kind == EventKind::RemoteArrival
                && image
                    .initial_packets
                    .iter()
                    .any(|p| p.id == e.payload && p.kind == PacketKind::StageNotify)
        })
        .unwrap();
    assert_eq!(notify.key.time_ns, 347);
    notify.key.time_ns = 100;
    let key = notify.key;
    image.initial_events.sort_by_key(|event| event.key);
    if validate(&image, Backend::Scalar).is_ok() {
        let run = run_scalar_with_observations(&image, Some(101), ObservationMode::Full).unwrap();
        let progress = run
            .diagnostics
            .unwrap()
            .mechanism_transitions
            .into_iter()
            .filter_map(|record| match record {
                MechanismTransitionRecord::Collective(row) if row.key == key => {
                    Some((row.flow, row.arrival_bytes, row.activated))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        panic!(
            "notify due at 347 ns made progress at 100 ns (flow, bytes, activated) {progress:?}"
        );
    }
}

#[test]
fn the_largest_time_is_refused_as_stop_time_on_every_backend() {
    let mut image = compile_config("configs/host_priority/roce_ack_first.toml").unwrap();
    image.stop_time_ns = u64::MAX;
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        let error = validate(&image, backend).unwrap_err().to_string();
        assert!(
            error.contains("must be less than the largest 64-bit time"),
            "{backend:?}: {error}"
        );
    }
    let error = run_cpu(&image, None, CpuConfig::default()).unwrap_err();
    assert!(matches!(error, ExecutionError::InvalidCpuConfig(_)));
}

#[test]
fn all_backends_reject_roce_timeouts_without_service_headroom() {
    let mut image = compile_config("configs/host_priority/roce_ack_first.toml").unwrap();
    image.stop_time_ns = 0;
    for host in &mut image.host_states {
        for generator in &mut host.generators {
            let FlowGeneratorKind::Roce(qp) = &mut generator.kind else {
                unreachable!()
            };
            qp.rto_ns = u64::MAX;
        }
        for receiver in host.roce_receivers.iter_mut().flatten() {
            receiver.duplicate_ack = true;
        }
    }
    // Scalar can represent the deadlines, but no service fits beyond them.
    let scalar = run_scalar(&image, None).unwrap();
    let timeouts = scalar.pending_events.iter().filter(|event| {
        event.kind == EventKind::RetransmissionTimeout && event.key.time_ns == u64::MAX
    });
    assert_eq!(timeouts.count(), 2);
    let backends = [
        Backend::Scalar,
        Backend::Cpu { workers: 1 },
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ];
    for backend in backends {
        let error = validate(&image, backend).unwrap_err();
        assert!(
            error.to_string().contains("service and timer horizon"),
            "{backend:?}: {error}"
        );
        assert_eq!(
            ValidatedImage::new(image.clone(), backend).unwrap_err(),
            error
        );
    }

    let deadline = u64::MAX - 1_000_000;
    for generator in image.host_states.iter_mut().flat_map(|s| &mut s.generators) {
        let FlowGeneratorKind::Roce(qp) = &mut generator.kind else {
            unreachable!()
        };
        qp.rto_ns = deadline;
    }
    for backend in backends {
        validate(&image, backend).unwrap();
        ValidatedImage::new(image.clone(), backend).unwrap();
    }
    let scalar = run_scalar(&image, None).unwrap();
    let timeouts = scalar.pending_events.iter().filter(|event| {
        event.kind == EventKind::RetransmissionTimeout && event.key.time_ns == deadline
    });
    assert_eq!(timeouts.count(), 2);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    {
        let metal = days_executor::run_metal(&image, None, Default::default())
            .unwrap()
            .result;
        assert_eq!(metal.pending_events, scalar.pending_events);
        assert_eq!(metal, scalar);
    }
}

#[test]
fn late_duplicate_requires_reverse_channels_after_roce_completion() {
    let mut image = compile_config("configs/host_priority/roce_ack_first.toml").unwrap();
    let run = run_scalar_with_observations(&image, None, ObservationMode::Full).unwrap();
    assert!(run.pending_events.is_empty());
    // Keep one completed pair and a late duplicate of its first data segment.
    image.flows.truncate(1);
    let flow = &image.flows[0];
    image.host_states = run.host_states;
    image.switch_states = run.switch_states;
    for host in &mut image.host_states {
        host.generators.retain(|g| g.flow == flow.id);
        if let Some(receivers) = host.roce_receivers.as_deref_mut() {
            if receivers[0].flow == flow.id {
                receivers[0].duplicate_ack = true;
            } else {
                host.roce_receivers = None;
            }
        }
    }
    let duplicate = run
        .observed_packets
        .iter()
        .copied()
        .find(|packet| packet.flow == flow.id && matches!(packet.kind, PacketKind::RoceData(_)))
        .unwrap();
    image.initial_packets = run.resident_packets;
    image.initial_packets.retain(|p| p.flow == flow.id);
    image.initial_packets.push(duplicate);
    image.initial_packets.sort_by_key(|p| p.id);
    let last = flow.route.last().unwrap();
    let origin = image.links[last.0 as usize].source;
    image.initial_events = vec![Event {
        key: EventKey {
            time_ns: 9_000_000,
            phase: event_phase(EventKind::RemoteArrival),
            origin_node: origin,
            origin_seq: 0,
        },
        target: flow.target,
        kind: EventKind::RemoteArrival,
        payload: duplicate.id,
    }];
    image
        .channels
        .retain(|channel| flow.route.contains(&channel.link));
    for channel in &mut image.channels {
        channel.min_delay_ns = image.links[channel.link.0 as usize]
            .delay_ns(duplicate.size_bytes)
            .unwrap();
    }
    if validate(&image, Backend::Cpu { workers: 2 }).is_ok() {
        let scalar = run_scalar(&image, None).unwrap();
        assert_eq!(scalar.summary.feedback_packets, 1);
        let cpu = run_cpu(
            &image,
            None,
            CpuConfig {
                workers: 2,
                ..CpuConfig::default()
            },
        );
        panic!(
            "reverse channels required for the duplicate ACK, CPU outcome {:?}",
            cpu.map(|r| r.result.summary)
        );
    }
}

#[test]
fn tcp_and_roce_cannot_claim_the_same_timeout() {
    let mut image = checkpoint(
        compile_config("configs/host_pfc/host_pfc_multi_qp_tcp.toml").unwrap(),
        7500,
    );
    let host = image
        .host_states
        .iter_mut()
        .find(|host| {
            host.generators
                .iter()
                .any(|g| matches!(g.kind, FlowGeneratorKind::Tcp(_)))
        })
        .unwrap();
    // The first RoCE send was at 7000. Its timeout and the TCP timer
    // claim one (host, payload, deadline) identity.
    let token = host
        .generators
        .iter_mut()
        .find_map(|g| {
            if let FlowGeneratorKind::Roce(qp) = &mut g.kind {
                assert!(g.bytes_emitted > 0);
                qp.rto_ns = 500;
                qp.rto_deadline_ns = 7500;
                Some(qp.pacing_timer_payload)
            } else {
                None
            }
        })
        .unwrap();
    let timer = host
        .generators
        .iter_mut()
        .find_map(|g| {
            if let FlowGeneratorKind::Tcp(tcp) = &mut g.kind {
                tcp.active_timer.as_mut()
            } else {
                None
            }
        })
        .unwrap();
    let event = image
        .initial_events
        .iter_mut()
        .find(|event| {
            event.kind == EventKind::RetransmissionTimeout && event.payload == timer.attempt
        })
        .unwrap();
    timer.attempt = token;
    timer.deadline_ns = 7500;
    event.payload = token;
    event.key.time_ns = 7500;
    image.initial_events.sort_by_key(|event| event.key);
    for host in &mut image.host_states {
        for receiver in host.roce_receivers.iter_mut().flatten() {
            receiver.duplicate_ack = true;
        }
    }
    if validate(&image, Backend::Scalar).is_ok() {
        let _ = checkpoint(image, 7501);
        panic!("one timeout event cannot serve both TCP and RoCE");
    }
}

#[test]
fn drr_refill_must_account_for_an_empty_class_rejoining() {
    let image = compile_config("tests/fixtures/drr_refill.toml").unwrap();
    let run = run_scalar(&image, None)
        .expect("an accepted DRR queue must be able to refill without overflow");
    assert_eq!(run.summary.received_packets, 3);
}

#[test]
fn scalar_event_count_excludes_cancelled_tcp_timers() {
    let config = "configs/leanguard/tcp_reno.toml";
    let image = compile_config(config).unwrap();
    let rounds = days_executor::run_scalar_rounds(&image, None).unwrap();
    let dispatched: u64 = rounds
        .rounds
        .iter()
        .map(|round| round.events_processed)
        .sum();
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_days"))
        .args([config, "--engine", "scalar"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output.stderr);
    let stdout = String::from_utf8(output.stdout).unwrap();
    let reported: u64 = stdout
        .split_whitespace()
        .find_map(|field| field.strip_prefix("events="))
        .unwrap()
        .parse()
        .unwrap();
    assert_eq!(
        reported, dispatched,
        "events must count dispatches, excluding cancelled timers"
    );
}

#[test]
fn controller_rows_at_one_host_resume_have_a_total_order() {
    use days_executor::run_cpu_with_observations;
    // Just before the first RESUME for host 1, give each parked pair a
    // controller cut due 1 ns before that RESUME.
    let resume = 479_512;
    let mut image = checkpoint(
        compile_config("configs/host_pfc/host_pfc_multi_qp_tcp.toml").unwrap(),
        resume,
    );
    for generator in &mut image.host_states[1].generators {
        if let FlowGeneratorKind::Roce(qp) = &mut generator.kind {
            let controller = &mut qp.controller;
            controller.on_feedback(resume - controller.config.decrease_interval_ns - 2);
        }
    }
    validate(&image, Backend::Scalar).unwrap();
    validate(&image, Backend::Cpu { workers: 2 }).unwrap();
    let end = Some(resume + 10_000);
    let mut scalar = run_scalar_with_observations(&image, end, ObservationMode::Full).unwrap();
    let config = CpuConfig {
        workers: 2,
        ..CpuConfig::default()
    };
    let mut cpu = run_cpu_with_observations(&image, end, config, ObservationMode::Full)
        .unwrap()
        .result;
    let rows = |result: &mut days_executor::RunResult| {
        result
            .diagnostics
            .take()
            .unwrap()
            .mechanism_transitions
            .into_iter()
            .filter_map(|record| match &record {
                MechanismTransitionRecord::Dcqcn(row) if row.key.time_ns == resume => {
                    Some((record.canonical_order_key(), row.flow))
                }
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let expected = rows(&mut scalar);
    let actual = rows(&mut cpu);
    assert_eq!(expected.len(), 3);
    assert!(
        cpu == scalar,
        "canonical state and packet observations should agree"
    );
    assert_eq!(
        actual, expected,
        "one RESUME must order its controller rows identically"
    );
    // Even when this worker completion order happened to give the same
    // permutation, the sort key must distinguish the three transitions.
    assert!(
        expected.windows(2).all(|pair| pair[0].0 < pair[1].0),
        "distinct controller rows need distinct canonical keys, got {expected:?}"
    );
}
