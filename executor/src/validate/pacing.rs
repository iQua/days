//! Exact remaining work for a rate source or the pacer of a DCQCN sender.
//! Keep the unbounded integer operations separate from the pacing decisions.

use super::source::{SourceRefusal, rate_remaining};
use crate::{DcqcnGenerator, FlowGeneratorState, GeneratorStatus, RateGenerator};
use num_bigint::BigUint;

pub(super) trait Natural: Sized {
    fn word(x: u64) -> Self;
    fn wide(x: u128) -> Self;
    fn narrow(self) -> Option<u64>;
    fn less(&self, y: &Self) -> bool;
    fn equal(&self, y: &Self) -> bool;
    fn smaller(self, y: &Self) -> Self;
    fn larger(self, y: Self) -> Self;
    fn plus(self, y: &Self) -> Self;
    fn minus(&self, y: &Self) -> Self;
    fn times(&self, y: &Self) -> Self;
    fn over(self, y: &Self) -> Self;
}

impl Natural for BigUint {
    fn word(x: u64) -> Self {
        x.into()
    }
    fn wide(x: u128) -> Self {
        x.into()
    }
    fn narrow(self) -> Option<u64> {
        self.try_into().ok()
    }
    fn less(&self, y: &Self) -> bool {
        self < y
    }
    fn equal(&self, y: &Self) -> bool {
        self == y
    }
    fn smaller(self, y: &Self) -> Self {
        if self > *y { y.clone() } else { self }
    }
    fn larger(self, y: Self) -> Self {
        self.max(y)
    }
    fn plus(self, y: &Self) -> Self {
        self + y
    }
    fn minus(&self, y: &Self) -> Self {
        self - y
    }
    fn times(&self, y: &Self) -> Self {
        self * y
    }
    fn over(self, y: &Self) -> Self {
        self / y
    }
}

pub(super) fn fastest(sender: &DcqcnGenerator) -> RateGenerator {
    RateGenerator {
        rate_numerator_bits_per_second: sender.controller.config.maximum_rate_bps,
        ..sender.rate
    }
}

fn tick_credit<N: Natural>(rate: RateGenerator) -> N {
    N::word(rate.rate_numerator_bits_per_second).times(&N::word(rate.pacing_interval_ns))
}

fn cost<N: Natural>(bytes: u64, rate: RateGenerator) -> N {
    let scale = N::word(rate.rate_denominator).times(&N::word(1_000_000_000));
    N::word(bytes).times(&N::word(8)).times(&scale)
}

/// Round the missing credit up to whole deposits.
fn wait<N: Natural>(price: &N, credit: &N, tick: &N) -> N {
    if credit.less(price) {
        price.minus(credit).plus(tick).minus(&N::word(1)).over(tick)
    } else {
        N::word(0)
    }
}

fn remaining_rate_pacing_ticks<N: Natural>(
    generator: &FlowGeneratorState,
    rate: RateGenerator,
) -> N {
    let bytes = rate.total_bytes - generator.bytes_emitted;
    let full = bytes / rate.packet_size_bytes;
    let tail = bytes % rate.packet_size_bytes;
    let tick = tick_credit::<N>(rate);
    let mut credit = N::wide(rate.credit_quanta);
    let mut ticks = N::word(0);
    if full != 0 {
        let required = N::word(full).times(&cost(rate.packet_size_bytes, rate));
        ticks = N::word(full).larger(wait(&required, &credit, &tick));
        credit = credit.plus(&ticks.times(&tick)).minus(&required);
    }
    if tail != 0 {
        let extra = wait(&cost(tail, rate), &credit, &tick);
        ticks = ticks.plus(&extra.larger(N::word(1)));
    }
    ticks
}

pub(super) fn executable_rate_pacing_ticks<N: Natural>(
    generator: &FlowGeneratorState,
    rate: RateGenerator,
    stop: u64,
    compute: bool,
) -> Result<N, SourceRefusal> {
    let next = generator.next_emission;
    if !matches!(
        next.status,
        GeneratorStatus::Scheduled | GeneratorStatus::Blocked
    ) || next.departure_time_ns > stop
    {
        return Ok(N::word(0));
    }
    if !compute {
        rate_remaining(generator, rate)?;
    }
    let available = super::ticks_from(next.departure_time_ns, stop, rate.pacing_interval_ns);
    Ok(remaining_rate_pacing_ticks::<N>(generator, rate).smaller(&N::wide(available)))
}

/// None denotes a count outside the u64 domain. Bookkeeping errors retain
/// their original diagnostic, even for an empty tick window.
fn rate_packets_within_ticks<N: Natural>(
    generator: &FlowGeneratorState,
    rate: RateGenerator,
    compute: bool,
    ticks: &N,
) -> Result<Option<u64>, SourceRefusal> {
    if compute || rate_remaining(generator, rate)? == 0 || ticks.equal(&N::word(0)) {
        return Ok(Some(0));
    }
    let bytes = rate.total_bytes - generator.bytes_emitted;
    let full = N::word(bytes / rate.packet_size_bytes);
    let tail = bytes % rate.packet_size_bytes;
    let credit = N::wide(rate.credit_quanta).plus(&ticks.times(&tick_credit(rate)));
    let limit = credit.over(&cost(rate.packet_size_bytes, rate));
    let packets = limit.smaller(ticks).smaller(&full);
    let all = packets.equal(&full);
    let Some(count) = packets.narrow() else {
        return Ok(None);
    };
    if tail != 0 && all && !ticks.less(&remaining_rate_pacing_ticks(generator, rate)) {
        return Ok(count.checked_add(1));
    }
    Ok(Some(count))
}

pub(super) fn executable_rate_packets<N: Natural>(
    generator: &FlowGeneratorState,
    rate: RateGenerator,
    stop: u64,
    compute: bool,
) -> Result<Option<u64>, SourceRefusal> {
    let ticks = executable_rate_pacing_ticks::<N>(generator, rate, stop, compute)?;
    rate_packets_within_ticks(generator, rate, compute, &ticks)
}

pub(super) fn rate_payload_allocations<N: Natural>(
    generator: &FlowGeneratorState,
    rate: RateGenerator,
    stop: u64,
    compute: bool,
) -> Result<Option<u64>, SourceRefusal> {
    let ticks = executable_rate_pacing_ticks::<N>(generator, rate, stop, compute)?;
    if ticks.equal(&N::word(0)) {
        return Ok(Some(0));
    }
    rate_packets_within_ticks(generator, rate, compute, &ticks.minus(&N::word(1)))
}
