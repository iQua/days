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
