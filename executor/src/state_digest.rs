//! A digest of the complete state, computed on all cores.
//!
//! The FNV-1a-64 fingerprint of a result's text form is one sequential hash, so its time does not
//! fall with the number of cores. This digest hashes the text form of every host, switch, packet
//! and event by itself, on any number of threads, and then hashes those hashes in canonical order.
//! Equal digests mean equal states in the same sense as equal fingerprints; the two functions give
//! different values. It borrows the result and copies nothing of it.

use std::fmt::{self, Debug, Write};
use std::num::NonZeroUsize;

use crate::RunResult;

const FNV1A64_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A64_PRIME: u64 = 0x0000_0100_0000_01b3;

struct Fnv(u64);

impl Fnv {
    fn bytes(&mut self, bytes: &[u8]) {
        self.0 = bytes.iter().fold(self.0, |hash, &byte| {
            (hash ^ u64::from(byte)).wrapping_mul(FNV1A64_PRIME)
        });
    }
}

impl Write for Fnv {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.bytes(text.as_bytes());
        Ok(())
    }
}

/// The FNV-1a-64 of one item's compact `Debug` text.
fn item_hash(item: &impl Debug) -> u64 {
    let mut hash = Fnv(FNV1A64_OFFSET_BASIS);
    write!(hash, "{item:?}").expect("a hash accepts every text");
    hash.0
}

/// Appends a table to `digest`: its length, then the hash of each item in order. Thread `t` hashes
/// items `t`, `t + threads`, ... and returns its hashes, so the thread count changes no value.
fn table(digest: &mut Fnv, threads: NonZeroUsize, items: &[impl Debug + Sync]) {
    let threads = threads.get().min(items.len());
    let lanes: Vec<Vec<u64>> = std::thread::scope(|scope| {
        let lanes: Vec<_> = (0..threads)
            .map(|lane| {
                scope.spawn(move || {
                    items[lane..]
                        .iter()
                        .step_by(threads)
                        .map(item_hash)
                        .collect()
                })
            })
            .collect();
        lanes
            .into_iter()
            .map(|lane| lane.join().expect("a digest thread hashes its items"))
            .collect()
    });
    digest.bytes(&(items.len() as u64).to_le_bytes());
    for index in 0..items.len() {
        digest.bytes(&lanes[index % threads][index / threads].to_le_bytes());
    }
}

/// The digest of every field of `result`, computed by `threads` threads.
pub fn state_digest(result: &RunResult, threads: NonZeroUsize) -> u64 {
    // Name every field, so a new one does not compile until it is hashed.
    let RunResult {
        host_states,
        switch_states,
        summary,
        resident_packets,
        observed_packets,
        departures,
        arrivals,
        diagnostics,
        pending_events,
        spray,
    } = result;
    let mut digest = Fnv(FNV1A64_OFFSET_BASIS);
    table(&mut digest, threads, host_states);
    table(&mut digest, threads, switch_states);
    table(&mut digest, threads, std::slice::from_ref(summary));
    table(&mut digest, threads, resident_packets);
    table(&mut digest, threads, observed_packets);
    table(&mut digest, threads, departures);
    table(&mut digest, threads, arrivals);
    table(&mut digest, threads, std::slice::from_ref(diagnostics));
    table(&mut digest, threads, pending_events);
    table(&mut digest, threads, std::slice::from_ref(spray));
    digest.0
}
