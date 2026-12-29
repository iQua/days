use days_executor::DrrSchedulerState;

#[test]
fn normalized_drr_grants_use_the_minimum_weight_and_start_empty() {
    let kind = DrrSchedulerState::from_weights(vec![17, 7, 14]);
    assert_eq!(
        kind,
        Some(DrrSchedulerState {
            quanta_bytes: vec![3642, 1500, 3000],
            deficits_bytes: vec![0; 3],
            current_class: 2,
        })
    );
}

#[test]
fn normalization_checks_the_product_before_dividing() {
    let limit = u64::MAX / 1500;
    assert_eq!(
        DrrSchedulerState::from_weights(vec![limit]),
        Some(DrrSchedulerState::new(vec![1500]))
    );
    for weights in [vec![limit + 1], vec![1, 0], vec![]] {
        assert_eq!(DrrSchedulerState::from_weights(weights), None);
    }
}

#[test]
fn wrr_starts_on_zero() {
    let state = days_executor::WrrSchedulerState::new(vec![8, 1]);
    assert_eq!(state.current_class, 0);
    assert_eq!(state.packets_sent_in_round, [0, 0]);
}

#[test]
fn empty_quanta_leave_validation_to_reject_the_state() {
    assert_eq!(DrrSchedulerState::new(vec![]).current_class, 0);
}
