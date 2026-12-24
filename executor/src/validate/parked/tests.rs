use std::cell::Cell;

use super::*;
use crate::{
    CollectiveAlgorithm, CollectiveChannelPolicy, CollectiveChunkPolicy, CollectivePhase,
    CollectiveStageIdentity, ConstantGenerator, DcqcnController, GeneratorFeedbackState,
    GeneratorTermination, PayloadId, RoceCongestionControl, RoceGenerator, RocePacer,
    ScheduledEmission, StageDependencies, StagePredecessors, StageRole,
};

impl Visit for Vec<(usize, usize)> {
    fn visit(&mut self, class: usize, position: usize) {
        self.push((class, position));
    }
}

fn pair(id: usize) -> FlowGeneratorState {
    let token = PayloadId(100 + id as u64);
    FlowGeneratorState {
        flow: FlowId(id as u64),
        packets_emitted: 0,
        bytes_emitted: 0,
        next_emission: ScheduledEmission {
            status: GeneratorStatus::Blocked,
            departure_time_ns: 0,
            payload: token,
        },
        rng_state: 0,
        feedback: GeneratorFeedbackState {
            arrivals: 0,
            outstanding_bytes: 0,
            unacknowledged_bytes: 0,
        },
        kind: FlowGeneratorKind::Roce(RoceGenerator {
            pacer: RocePacer {
                first_pacing_time_ns: 0,
                pacing_interval_ns: 10,
                mtu_bytes: 1000,
                total_bytes: 1200,
                credit_quanta: 0,
            },
            controller: DcqcnController::fixed_rate(1_000_000_000),
            pacing_timer_payload: token,
            next_psn: 0,
            snd_una: 0,
            rto_deadline_ns: 0,
            rto_ns: 0,
            window_bytes: 0,
            pacer_armed: false,
            variable_window: false,
            window_parked: false,
            congestion_control: RoceCongestionControl::None,
        }),
    }
}

fn sender(generator: &mut FlowGeneratorState) -> &mut RoceGenerator {
    let FlowGeneratorKind::Roce(sender) = &mut generator.kind else {
        unreachable!()
    };
    sender
}

fn stage(activated: bool) -> CollectiveStage {
    CollectiveStage {
        role: StageRole::Collective(CollectiveStageIdentity {
            collective_id: 1,
            algorithm: CollectiveAlgorithm::SendRecv,
            channel: 0,
            group_size: 2,
            declared_total_bytes: 1200,
            rank: 0,
            phase: CollectivePhase::SendRecv,
            step: 1,
            chunk_policy: CollectiveChunkPolicy::EqualRemainderLast,
            channel_policy: CollectiveChannelPolicy::Pair,
            chunk_offset_bytes: 0,
            chunk_bytes: 1200,
        }),
        dependencies: StageDependencies {
            local: StagePredecessors::One(FlowId(0)),
            inbound: StagePredecessors::None,
            inbound_predecessor_bytes: 0,
            inbound_bytes_received: 0,
            local_completed: u32::from(activated),
        },
        activated,
    }
}

#[test]
fn inventory_visits_only_active_parked_pairs_in_generator_order() {
    let mut generators = std::array::from_fn::<_, 12, _>(pair);
    let mut stages = [None; 12];
    stages[1] = Some(stage(false));
    stages[2] = Some(stage(true));
    generators[3].kind = FlowGeneratorKind::Constant(ConstantGenerator {
        first_departure_ns: 0,
        interval_ns: 1,
        packet_size_bytes: 100,
        termination: GeneratorTermination::Bytes(100),
    });
    sender(&mut generators[6]).pacer_armed = true;
    generators[7].next_emission.status = GeneratorStatus::Stopped;
    sender(&mut generators[8]).window_parked = true;
    sender(&mut generators[9]).next_psn = 1200;
    sender(&mut generators[10]).snd_una = 1200;

    let lookups = Cell::new(0);
    let mut visits: Vec<(usize, usize)> = Vec::new();
    inventory(
        &generators,
        &stages,
        &None,
        None,
        |id| {
            lookups.set(lookups.get() + 1);
            match id.0 {
                1 | 3 => panic!("read priority for dormant or non-RoCE generator"),
                2 => Some(0),
                4 => None,
                5 => Some(1),
                _ => Some(7),
            }
        },
        |class| class != 1,
        &mut visits,
    );
    assert_eq!(lookups.get(), 5);
    assert_eq!(visits, [(7, 0), (0, 2), (7, 11)]);
}

#[test]
fn credit_uses_next_packet_size_on_a_host_without_stages() {
    let mut generators = [pair(0), pair(1), pair(2)];
    sender(&mut generators[1]).next_psn = 1000;
    sender(&mut generators[2]).next_psn = 1200;
    let credit = CreditEgressState {
        available_credits: 1,
        initial_credits: 2,
        unit_bytes: 512,
    };
    let mut visits: Vec<(usize, usize)> = Vec::new();
    inventory(
        &generators,
        &[],
        &None,
        Some(credit),
        |_| Some(6),
        |_| panic!("read pause state on credit link"),
        &mut visits,
    );
    assert_eq!(visits, [(6, 0)]);
}

#[test]
fn lists_agree_only_with_the_same_pairs_in_the_same_classes() {
    let lists = |pairs: &[(usize, usize)]| {
        let mut sets: [BTreeSet<usize>; 8] = Default::default();
        for &(class, position) in pairs {
            sets[class].insert(position);
        }
        sets
    };
    let found = lists(&[(0, 2), (7, 1), (7, 4)]);
    assert!(agrees(&found, &found.clone()));
    for stored in [
        lists(&[(0, 2), (7, 1)]),
        lists(&[(0, 2), (7, 4)]),
        lists(&[(0, 2), (7, 1), (7, 4), (7, 5)]),
        lists(&[(0, 2), (6, 1), (7, 4)]),
        lists(&[(0, 3), (7, 1), (7, 4)]),
        lists(&[]),
    ] {
        assert!(!agrees(&stored, &found) && !agrees(&found, &stored));
    }
}
