//! Exercise both return paths with the reader suspended inside publication.

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::mpsc;
use std::time::Duration;

use super::{Record, Snapshot, State, VizObserver, feed};
use crate::{CpuConfig, LinkDescriptor, LinkId, NodeId, run_scalar, viz};

// Hooks are private to the participating threads, even under parallel tests.
type Checkpoint = Box<dyn Fn(u64)>;
thread_local! {
    static PUBLISH: RefCell<Option<Checkpoint>> = const { RefCell::new(None) };
    static RELEASE: Cell<Option<Box<dyn FnOnce()>>> = const { Cell::new(None) };
}

pub(super) fn before_publish(round: u64) {
    PUBLISH.with_borrow(|hook| {
        if let Some(checkpoint) = hook {
            checkpoint(round);
        }
    });
}

pub(super) fn before_release() {
    if let Some(hold) = RELEASE.take() {
        hold();
    }
}

fn assert_gap(record: Option<&Record>, start: u64, resume: u64, events: u128, digest: u64) {
    let Some(Record::Gap {
        attempt: 0,
        first,
        snapshot,
    }) = record
    else {
        panic!("expected recovery at {resume}, got {record:?}")
    };
    let packets = u128::from(resume.min(100));
    assert_eq!(*first, start);
    assert_eq!(
        *snapshot,
        Snapshot {
            resume,
            prev_h: u128::from(resume),
            events_total: events,
            messages_total: packets,
            digest,
            rows: vec![
                State {
                    busy_total: packets,
                    ..State::default()
                },
                State::default()
            ],
        }
    );
}

fn stall_return(recovery: bool) {
    // direct_packets(1, 100) with a sink-owned egress. Each tick has a new
    // one-byte transmission, until just the two completions at tick 100.
    let mut image = crate::safe_horizon::tests::idle_cost_image(0, 100);
    image.stop_time_ns = 1_000;
    for event in &mut image.initial_events {
        event.key.time_ns = event.key.origin_seq;
    }
    image.host_states[1].egress_link = LinkId(1);
    image.links.push(LinkDescriptor {
        id: LinkId(1),
        source: NodeId(1),
        target: NodeId(0),
        ..image.links[0]
    });
    let scalar = run_scalar(&image, None).unwrap();
    let (tap, mut rx) = VizObserver::with_slots(vec![], if recovery { 2 } else { 1 });
    let mut tap = tap.with_host_headroom(1 << 20);
    let (ready, at_checkpoint) = mpsc::channel();
    let (resume, advance) = mpsc::channel();
    let (done, finished) = mpsc::channel();
    // Synchronization fixes the interleaving. The timeout just bounds a
    // regression that would otherwise hang the test while the reader waits.
    let timeout = Duration::from_secs(5);
    let run = std::thread::scope(|scope| {
        let producer = scope.spawn(move || {
            PUBLISH.set(Some(Box::new(move |round| {
                if matches!((recovery, round), (false, 1) | (true, 3 | 5)) {
                    ready.send(()).unwrap();
                    advance.recv_timeout(timeout).unwrap();
                }
            })));
            let cpu = viz::run_cpu(&image, None, CpuConfig::default(), Some(&mut tap)).unwrap();
            tap.confirm(&cpu.result);
            let _ = done.send(()); // A timeout has already failed the test.
            cpu
        });

        at_checkpoint.recv_timeout(timeout).unwrap();
        assert!(matches!(rx.try_recv(), Some(Record::Start { attempt: 0 })));
        assert!(matches!(rx.try_recv(), Some(Record::Round(r))
            if (r.attempt, r.round, r.digest) == (0, 0, 0x603b257c714f0aaa)));
        if recovery {
            // Round 2 was lost. Return page 0 so round 3 can publish its
            // recovery and fill the two slots again with rounds 1 and 3.
            assert!(matches!(rx.try_recv(), Some(Record::Round(r))
                if (r.attempt, r.round, r.digest) == (0, 1, 0x3c441d2231bc01cc)));
            resume.send(()).unwrap();
            at_checkpoint.recv_timeout(timeout).unwrap();
            // Round 4 was lost. Returning page 1 gives the producer round
            // credit, so only the suspended recovery return can prevent reuse.
            assert_gap(rx.try_recv(), 2, 3, 10, 0x607f8ab07bed53c3);
        }

        let returned = Rc::new(Cell::new(false));
        let observed = returned.clone();
        RELEASE.set(Some(Box::new(move || {
            // Inside the return of Round 0 or Gap [2,3), after writing the
            // slot and before making it visible to the coordinator.
            resume.send(()).unwrap();
            observed.set(finished.recv_timeout(timeout).is_ok());
        })));
        let next = rx.try_recv();
        // Always release the suspended operation before reporting a failure.
        assert!(
            returned.get(),
            "CPU waited for the reader's return publication"
        );
        let terminal = if recovery {
            assert!(matches!(next, Some(Record::Round(r))
                if (r.attempt, r.round, r.digest) == (0, 3, 0x298d6fcb6199519b)));
            rx.try_recv()
        } else {
            next
        };
        assert_gap(
            terminal,
            if recovery { 4 } else { 1 },
            101,
            400,
            0x2422679e7bebd53c,
        );
        producer.join().unwrap()
    });
    assert_eq!(run.totals.rounds, 101);
    assert_eq!(run.result, scalar);
    let bytes = format!("{scalar:#?}");
    assert!(matches!(rx.try_recv(), Some(Record::End {
        attempt: 0, rounds: 101, events_total: 400, messages_total: 100,
        digest: 0x2422679e7bebd53c, result_bytes, result_fnv,
    }) if *result_bytes == bytes.len() as u64 && *result_fnv == feed(0xcbf29ce484222325, bytes.as_bytes())));
    assert!(rx.try_recv().is_none() && rx.is_closed());
}

#[test]
fn suspended_round_return_does_not_block_cpu() {
    stall_return(false);
}

#[test]
fn suspended_recovery_return_does_not_block_cpu() {
    stall_return(true);
}
