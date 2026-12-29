//! Worked cases of Proof/Selective/Examples.lean. All times are in ns.
use days_executor::roce_selective::{RoceSelectiveSenderState, live_selective_timeout};

use super::*;

fn pair(limit: u32) -> SimulationImage {
    let text = two_host_selective_toml(
        40_000,
        4_000,
        &format!("recovery = \"selective\"\nreorder_packets = 4\nretry_limit = {limit}\nretransmit_timeout_ns = 30000"),
        100,
        "1000000000.0",
    )
    .replace("port_rate = 1000000000", "port_rate = 100000000000");
    let file = tempfile::Builder::new().suffix(".toml").tempfile().unwrap();
    fs::write(file.path(), text).unwrap();
    compile_config_with_route_workers(file.path(), RouteWorkers::serial()).unwrap()
}

#[derive(Clone)]
struct Sender(RoceGenerator, RoceSelectiveSenderState);

fn sender(limit: u32) -> Sender {
    let image = pair(limit);
    let host = &image.host_states[0];
    let FlowGeneratorKind::Roce(mut qp) = host.generators[0].kind else {
        panic!("expected a queue pair");
    };
    let mut state = host.selective_sender(image.flows[0].id).unwrap().clone();
    state.high_ord = 4;
    state.first_send_time_ns = Some(0);
    state.timer_generation = 1;
    state.active_timer_generation = 1;
    qp.next_psn = 16_000;
    qp.rto_deadline_ns = 30_000;
    qp.pacer.first_pacing_time_ns = 960;
    Sender(qp, state)
}

impl Sender {
    fn shows(&self) -> (u32, Option<u64>, bool) {
        let deadline = (self.1.active_timer_generation != 0).then_some(self.0.rto_deadline_ns);
        (self.1.retry_count, deadline, self.1.exhausted)
    }

    fn expire(&mut self) {
        let now = self.shows().1.unwrap();
        let update = apply_selective_timeout(&mut self.0, &mut self.1, now).unwrap();
        assert_eq!(update.armed_deadline_ns, self.shows().1);
    }

    fn repaired(&mut self) {
        self.1.pending_repairs.fill(0);
        self.1.pending_repair_count = 0;
        self.1.repair_cursor = self.1.una_ord;
    }

    fn nack_at(&mut self, now: u64, target: u64) {
        let previous = self.shows().1;
        let update = apply_selective_nack(&mut self.0, &mut self.1, 4000 * target, now)
            .unwrap()
            .unwrap();
        assert!(update.scheduled_repair);
        assert_eq!(update.superseded_deadline_ns, previous);
        assert_eq!(update.armed_deadline_ns, self.shows().1);
    }

    fn ack_of(&mut self, first: u64, trigger: u64) {
        let ack = RoceSelectiveAckHeader {
            acknowledgment: 4000 * first,
            trigger_offset: trigger as i32 - first as i32,
            sack_offset: 0,
            sack_bitmap: 0,
            ce_echo: false,
        };
        apply_selective_ack(&mut self.0, &mut self.1, ack, 100_000)
            .unwrap()
            .unwrap();
    }
}

fn twice() -> Sender {
    let mut pair = sender(8);
    pair.expire();
    pair.expire();
    pair.repaired();
    pair
}

#[test]
fn expiries() {
    let mut pair = sender(8);
    assert_eq!(pair.shows(), (0, Some(30_000), false));
    for n in 1..=8 {
        pair.expire();
        assert_eq!(
            pair.shows(),
            (n, Some(((1 << (n + 1)) - 1) * 30_000), false)
        );
        assert_eq!(pair.1.pending_repairs.as_ref(), &[0b1111]);
    }
    assert_eq!(pair.shows(), (8, Some(15_330_000), false));
    pair.expire();
    assert_eq!(pair.shows(), (8, None, true));
    assert_eq!(pair.1.pending_repair_count, 0);

    for limit in [100_000, u32::MAX] {
        let mut pair = sender(limit);
        for _ in 0..40 {
            pair.expire();
        }
        assert_eq!(pair.shows(), (40, Some(65_970_697_666_530_000), false));
    }
}

#[test]
fn acks() {
    let mut pair = twice();
    pair.ack_of(1, 0);
    assert_eq!(pair.shows(), (0, Some(130_000), false));
    pair.expire();
    assert_eq!(pair.shows(), (1, Some(190_000), false));

    let mut pair = twice();
    pair.ack_of(0, 2);
    assert_eq!(pair.shows(), (2, Some(210_000), false));
    assert!(ring_test(&pair.1.acked, 2));

    let mut pair = twice();
    pair.ack_of(4, 3);
    assert_eq!(pair.shows(), (0, None, false));
    assert_eq!(next_ordinal(&pair.0, &pair.1), Some(4));

    // The next card turn after the ACK sends packet 4 with the base timeout.
    let mut image = self::pair(8);
    let host = &mut image.host_states[0];
    host.roce_selective.as_mut().unwrap().senders[0] = pair.1;
    let g = &mut host.generators[0];
    g.kind = FlowGeneratorKind::Roce(pair.0);
    g.bytes_emitted = 16_000;
    g.packets_emitted = 4;
    g.next_emission.departure_time_ns = 101_000;
    image.initial_events[0].key.time_ns = 101_000;
    let sent = run_scalar_with_observations(&image, Some(101_001), ObservationMode::Full).unwrap();
    assert!(
        sent.resident_packets
            .iter()
            .any(|p| matches!(p.kind, PacketKind::RoceData(h) if h.psn == 16_000))
    );
    assert!(
        sent.pending_events
            .iter()
            .any(|e| e.kind == EventKind::RetransmissionTimeout && e.key.time_ns == 131_000)
    );
}

#[test]
fn nack_at() {
    for target in [0, 2] {
        let mut pair = twice();
        pair.nack_at(100_000, target);
        assert_eq!(pair.shows(), (2, Some(220_000), false));
        assert_eq!(pair.1.pending_repairs.as_ref(), &[1 << target]);
        assert_eq!(pair.1.active_timer_generation, 4);
        assert!(!live_selective_timeout(
            &pair.0,
            &pair.1,
            pair.0.pacing_timer_payload,
            210_000
        ));
        pair.expire();
        assert_eq!(pair.shows(), (3, Some(460_000), false));
    }

    let mut pair = sender(1);
    for now in [10_000, 11_000, 12_000, 13_000, 14_000] {
        pair.repaired();
        pair.nack_at(now, 0);
    }
    assert_eq!(pair.shows(), (0, Some(44_000), false));
    pair.expire();
    assert_eq!(pair.shows(), (1, Some(104_000), false));
    pair.expire();
    assert_eq!(pair.shows(), (1, None, true));
}

#[test]
fn deadlines_match_wide_arithmetic_even_when_they_do_not_fit() {
    let mut sample = 7_u64;
    let mut draw = || {
        sample = sample.wrapping_mul(6364136223846793005).wrapping_add(1);
        sample
    };
    let original = sender(u32::MAX);
    #[cfg(any(feature = "cuda", feature = "metal"))]
    let mut cases = String::new();
    for n in (0..=70).chain([u32::MAX - 1]) {
        for _ in 0..128 {
            let mut pair = original.clone();
            let now = draw();
            let rto = (draw() >> (draw() % 64)).max(1);
            pair.0.rto_ns = rto;
            pair.0.rto_deadline_ns = now;
            pair.1.retry_count = n;
            let deadline = |retries| {
                let scale = 1_u128.checked_shl(retries).unwrap_or(u128::MAX);
                let d = u128::from(now).saturating_add(u128::from(rto).saturating_mul(scale));
                Some(u64::try_from(d).unwrap_or(u64::MAX))
            };
            let mut nack = pair.clone();
            nack.nack_at(now, draw() % 4);
            assert_eq!(nack.shows(), (n, deadline(n), false));
            pair.expire();
            assert_eq!(pair.shows(), (n + 1, deadline(n + 1), false));
            #[cfg(any(feature = "cuda", feature = "metal"))]
            {
                use std::fmt::Write;
                writeln!(
                    cases,
                    "{now} {rto} {n} {} {}",
                    nack.0.rto_deadline_ns, pair.0.rto_deadline_ns
                )
                .unwrap();
            }
        }
    }
    #[cfg(any(feature = "cuda", feature = "metal"))]
    check_kernel(&cases);
}

#[cfg(any(feature = "cuda", feature = "metal"))]
fn check_kernel(cases: &str) {
    use std::process::Command;
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("cases");
    fs::write(&input, cases).unwrap();
    let source = dir.path().join("main.cpp");
    fs::write(
        &source,
        r#"
#include <iostream>
using ulong = unsigned long;
static_assert(sizeof(ulong) == 8, "need 64-bit unsigned long");
constexpr ulong NONE = ~0ul;
#include "selective.inc"
int main() {
    ulong now, base, retries, nack, timeout;
    while (std::cin >> now >> base >> retries >> nack >> timeout) {
        if (selective_deadline(now, base, retries) != nack ||
            selective_deadline(now, base, retries + 1) != timeout) return 1;
    }
    return !std::cin.eof();
}
"#,
    )
    .unwrap();
    let binary = dir.path().join("deadlines");
    let built = Command::new("c++")
        .args(["-std=c++17", "-Iexecutor/src/kernels"])
        .arg(source)
        .arg("-o")
        .arg(&binary)
        .status()
        .unwrap();
    assert!(built.success());
    assert!(
        Command::new(binary)
            .stdin(fs::File::open(input).unwrap())
            .status()
            .unwrap()
            .success()
    );
}

pub(super) fn check_cut(image: &SimulationImage, cut: Option<u64>) -> days_executor::RunResult {
    for backend in [
        Backend::Scalar,
        Backend::Cpu { workers: 2 },
        Backend::Metal,
        Backend::Cuda,
    ] {
        validate(image, backend).unwrap();
    }
    let mode = ObservationMode::Summary;
    let expected = run_scalar_with_observations(image, cut, mode).unwrap();
    let cpu = run_cpu_with_observations(
        image,
        cut,
        CpuConfig {
            workers: 2,
            ..CpuConfig::default()
        },
        mode,
    )
    .unwrap();
    assert_eq!(cpu.result, expected);
    #[cfg(all(feature = "metal", target_vendor = "apple"))]
    assert_eq!(
        days_executor::run_metal_with_observations(
            image,
            cut,
            days_executor::MetalConfig::default(),
            mode
        )
        .unwrap()
        .result,
        expected
    );
    #[cfg(feature = "cuda")]
    assert_eq!(
        days_executor::run_cuda_with_observations(
            image,
            cut,
            days_executor::CudaConfig::default(),
            mode
        )
        .unwrap()
        .result,
        expected
    );
    expected
}

#[test]
fn an_overflowing_timer_survives_a_cut_and_the_next_ack_cancels_it() {
    let mut image = pair(64);
    image.stop_time_ns = 200_000;
    // Keep the first packet on the wire after serialization.
    for link in &mut image.links {
        link.propagation_ns += 2_000;
    }
    for channel in &mut image.channels {
        channel.min_delay_ns += 2_000;
    }
    let first =
        run_scalar_with_observations(&image, Some(1_281), ObservationMode::Summary).unwrap();
    image.host_states = first.host_states;
    image.switch_states = first.switch_states;
    image.initial_packets = first.resident_packets;
    image.initial_events = first.pending_events;
    // The first packet is lost. Force the next backoff to exceed the clock.
    image
        .initial_packets
        .retain(|p| !matches!(p.kind, PacketKind::RoceData(_)));
    image
        .initial_events
        .retain(|e| image.initial_packets.iter().any(|p| p.id == e.payload));
    image.host_states[0]
        .roce_selective
        .as_mut()
        .unwrap()
        .senders[0]
        .retry_count = 63;
    let prefix = check_cut(&image, Some(30_001));
    assert!(
        prefix
            .pending_events
            .iter()
            .any(|e| e.kind == EventKind::RetransmissionTimeout && e.key.time_ns == u64::MAX)
    );
    let expected = check_cut(&image, None);
    image.host_states = prefix.host_states;
    image.switch_states = prefix.switch_states;
    image.initial_packets = prefix.resident_packets;
    image.initial_events = prefix.pending_events;
    let resumed = check_cut(&image, None);
    assert_eq!(resumed.host_states, expected.host_states);
    assert_eq!(
        resumed.host_states[0].generators[0].next_emission.status,
        GeneratorStatus::Finished
    );
    assert!(
        !resumed
            .pending_events
            .iter()
            .any(|e| e.kind == EventKind::RetransmissionTimeout)
    );
}
