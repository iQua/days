# Building a CPU or Metal application with an optional live feed

Use the split release build for a Days binary or example that implements
both modes and the verification contract below. The stock `days` CLI
does not implement this contract. From the workspace root, run one of these
commands with the name of the adapted consumer in the days package.

```sh
python3 -B executor/build-viz.py --bin NAME
python3 -B executor/build-viz.py --example NAME
python3 -B executor/build-viz.py --metal --example NAME
```

Use `--metal` with either target kind for a direct Metal application on
arm64 macOS. Both Cargo calls then enable the ordinary `metal` feature.

The helper uses a fresh private Cargo target and intermediate directory for
both calls. It saves an ordinary executable and read-only copies of both
ordinary libraries named by SHA-256. The second call enables
`days-executor/viz` and passes the frozen archives under distinct names
to **only the final application**. The tradeoff is a clean build, a second
compilation of those libraries and a larger binary. Default builds need no
helper or extra tools.

Choose the mode once **before lowering**. The two libraries have distinct
Rust types, including images, configs and results. Keep each run, including
its result processing, in its own module. For example, an application can
use the following structure with its usual CPU driver and its live driver.

```rust
mod ordinary {
    #[cfg(days_viz_split)]
    use {ordinary_days as days, ordinary_executor as days_executor};
    // Use days::scenario and days_executor::run_cpu here.
    include!("cpu/ordinary.rs");
}

#[cfg(days_viz_split)]
mod observed {
    // Use days::scenario and days_executor::viz::run_cpu here.
    include!("cpu/observed.rs");
}

fn main() {
    #[cfg(days_viz_split)]
    if std::env::args().any(|arg| arg == "--live") {
        return observed::run();
    }
    ordinary::run();
}
```

Declare `cfg(days_viz_split)` as an expected cfg in consumers that check
custom cfg names during ordinary builds. The script supplies it for the
split invocation. It does not add a flag to any CLI. Reuse the module-local
imports throughout the ordinary path, including config loading and Scalar
verification. Absolute imports such as `::days_executor` would bypass them.

The single-library `viz::run_cpu(..., None)` and `viz::run_partitioned(...,
None)` APIs remain available for callers with an already-lowered image.
They select the ordinary algorithm once. A feature-enabled library can
change optimizer decisions even in unobserved functions. Only the split
build reuses the original machine code.

For Metal follow the same split before lowering **and before any executor
or pipeline initialization**. In the ordinary module call
`ordinary_metal::run_metal(&image, cut, config)`. The helper compiles this
small entry with the ordinary executor once and supplies it under that name
in both builds. A direct call to the generic `days_executor::run_metal`
would let each application optimize its own copy of the retry loop.
Call `days_executor::viz::run_metal` in the observed module.
Keep the selected module for the entire run, including capacity retries.

## Verification contract

Use an unstripped native release build on arm64 macOS with Xcode tools or
x86-64 Linux with `c++filt` (GNU binutils). Clear Rust flag overrides and compiler wrappers. The helper
checks the libraries' effective cfg arguments as well as Cargo's feature
list. It checks the ordinary archive digest and verifies the linked hot
routines in both executables against the ordinary object code. It resolves
relocated branch and data operands before comparing instruction bytes.
Unsupported relocations and missing graphs fail the build.

The helper runs the **actual split executable** twice with
`DAYS_VIZ_BUILD_CHECK=1`, `DAYS_VIZ_WORKERS=1` and arguments
`configs/leanguard/tcp_reno.toml MODE`. It also writes the mode to stdin.
Route through the same mode selection used for normal runs. Check the
selected image type against the ordinary crate, execute the selected backend, compare
its result with Scalar and check the observed feed through End. Print exactly
`viz-graph=ordinary` for `Off` or `viz-graph=observed` for `Detail` on
stdout and exit successfully. Send diagnostics to stderr.
Each verification run has a 90-second timeout on CPU. Metal gets two hours
per mode to accommodate cold compilation of the native GPU pipelines.

Only a verified executable is atomically installed under
`$CARGO_TARGET_DIR/release` (default `target/release`). Add
`--evidence NEW_DIRECTORY` to retain the frozen archives and Out inputs.
The [test consumer](tests/viz-build/consumer.rs) and cache, routing, flag and
machine-code regression tests can be exercised in CI from the workspace root.

```sh
CARGO_BUILD_JOBS=3 python3 -B executor/tests/viz-build/check.py
CARGO_BUILD_JOBS=3 python3 -B executor/tests/viz-build/metal.py
```

The second test requires a supported Mac GPU. The Metal guard checks
the ordinary run entry, planner, shader compilation and pipeline creation,
wave submission, gather and result construction against the frozen archives.
It follows the compilation routine's reference to the embedded MSL and
checks every source byte. The mutation tests also change that source
and a Metal wait selector in memory and require rejection.

## Live driver

**Reserve the ordinary run first.** CPU event queues and result storage
grow during execution. The executor has no reliable peak estimate for the
ordinary run. Both channel constructors therefore give the feed zero bytes
until the caller supplies a verified residual budget. Include every colocated
rank, worker, exchange, final gather and other concurrent work in the ordinary
reservation. Recompute the residual for each run.

```rust
let (tap, mut rx) = VizObserver::channel(groups, 4);
// Both quantities refer to the same host capacity and exclude bytes
// already accounted for. An unknown reservation grants no feed memory.
let residual = ordinary_peak_and_other_work
    .map(|bytes| available_host_bytes.saturating_sub(bytes))
    .unwrap_or(0);
let mut tap = tap.with_host_headroom(residual);
```

Omit the grant when the residual is unknown. A missing, zero or insufficient
grant closes the feed before Start. The simulation still runs normally.
The executor checks the complete feed, including projection, all ranks
and worker reply storage, against both the grant and a host memory
snapshot. The snapshot cannot reserve pages against concurrent workloads.
Failed setup releases staging before ordinary execution.

For a direct CPU or Metal run, `tap.with_windows()` requests samples at the first
safe round or wave boundary, roughly every 33 ms and at Finish. A Window carries completed-byte
deltas and queue, service and pause gauges at its right edge. A full ring
extends the pending window and counts missed cuts. Finish has a reserved
slot. Exact per-round observation remains the library default and is the
only mode for partitions. The recorder CLI defaults to sampled windows
with `--live` and offers `--live --exact` for the per-round stream.

Give the receiver to a separate thread. Drain with `try_recv()`. After an empty poll,
exit if `is_closed()` or call `idle()` once before polling again. The reader
adjusts its sleep request between 50 and 500 microseconds. OS scheduling may
delay wakeup. The producer never waits. In exact mode, use the snapshot in a Gap record to
resume from the exact cumulative prefix.

Each record borrows a ring slot until the next poll. The reader returns
its contents before publishing credit. A producer with no available credit
continues accumulating the missing prefix without waiting for the reader.

Pass `Some(&mut tap)` to the observed run. After a successful return, call
`tap.confirm(&run.result)` once, or `confirm_partitioned` for a partitioned
result. Only End confirms the attempt. Discard tentative data on Invalidate
or on closure without End.

## Direct Metal Summary

In the observed module, construct one channel per run. Use four 64-round
pages for live display. Empty groups select individual packet directions.
For grouped output, supply a disjoint cover of the sorted packet egresses
using their zero-based dictionary positions. Give the receiver to an
independent writer before entering the executor.

```rust
let (tap, receiver) = days_executor::viz::VizObserver::channel(groups, 4);
let mut tap = tap.with_host_headroom(residual_bytes);
let writer = std::thread::spawn(move || consume(receiver));
let run = days_executor::viz::run_metal(&image, cut, config, Some(&mut tap));
if let Ok(run) = &run {
    tap.confirm(&run.result);
}
drop(tap);
writer.join().unwrap();
```

Reserve the ordinary run, writer, transport and other colocated usage first.
Grant only the remaining host headroom. The default grant is zero. Metal
also checks the configured device cap and recommended working set on every
attempt. The shared observer allocation counts against both limits. Treat a
feed that closes before Start as refused and one that closes before End as
incomplete. The simulation can still succeed.

Start opens a tentative attempt. Send its dictionary before the first Round.
A wave releases all its completed rounds at the existing wait. For a device
round, `last_drain` is a lower bound from the last productive wave and
`completed` an upper bound after the finalizing wait. An empty continuation
can place these in different waves. Neither timestamp enters the digest.
On Invalidate discard the entire attempt, including any pending recovery
state. A new Start resets the prefix. On Gap send both the missing range and
its snapshot before resuming. Only End confirms the winner.
