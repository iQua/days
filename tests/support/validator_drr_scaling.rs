use days::scenario::compile_config;
use days_executor::{
    DrrSchedulerState, ObservationMode, SchedulerKind, SimulationImage,
    run_scalar_with_observations,
};

pub(super) fn images() -> (SimulationImage, SimulationImage) {
    let base = compile_config("tests/fixtures/p18_validator_backlog.toml").expect("PFC backlog");
    let with_classes = |horizon_ns, classes, residents| {
        let run = run_scalar_with_observations(&base, Some(horizon_ns), ObservationMode::Summary)
            .expect("Scalar checkpoint");
        let mut image = base.clone();
        image.initial_packets = run.resident_packets;
        image.initial_events = run.pending_events;
        image.host_states = run.host_states;
        image.switch_states = run.switch_states;
        image.switch_states[0].queues[0].scheduler =
            SchedulerKind::DeficitRoundRobin(DrrSchedulerState::new(vec![1; classes]));
        assert_eq!(image.initial_packets.len(), residents);
        assert_eq!(image.initial_events.len(), 11);
        image
    };
    (
        with_classes(5_000, 512, 501),
        with_classes(20_000, 2_048, 1_986),
    )
}

/// The backlog fixture on a single shared route with `switches` intermediate switches.
pub(super) fn chain_checkpoint(switches: usize, horizon_ns: u64) -> SimulationImage {
    let template = include_str!("../fixtures/p18_validator_backlog.toml");
    let (fabric, traffic) = template.split_once("[link]").unwrap();
    let (_, flow) = traffic.split_once("[[flow]]").unwrap();
    let path: Vec<_> = std::iter::once(0)
        .chain(2..2 + switches)
        .chain([1])
        .collect();
    let edges: Vec<_> = path.windows(2).map(|pair| [pair[0], pair[1]]).collect();
    let old_edges = fabric
        .lines()
        .find(|line| line.starts_with("edges ="))
        .unwrap();
    // Leave out the [link] and [link.pfc] sections to isolate scheduler cost on a fabric without PFC.
    let fabric = fabric.replace(old_edges, &format!("edges = {edges:?}"));
    let dir = tempfile::tempdir().unwrap();
    let config = dir.path().join("chain.toml");
    std::fs::write(&config, format!("{fabric}[[flow]]{flow}")).unwrap();
    let base = compile_config(config).expect("shared route backlog");
    let image = super::checkpoint(&base, horizon_ns);
    let flow = &image.flows[0];
    assert_eq!(flow.route.len(), switches + 3);
    let source = &image.nodes[flow.source.0 as usize];
    assert_eq!(
        image.host_states[source.state_slot as usize].queue.len(),
        (horizon_ns / 10 - horizon_ns / 1000) as usize
    );
    image
}
