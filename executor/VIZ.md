# Building a CPU application with an optional live feed

Use the split release build for a Days binary or example that offers both
modes. From the workspace root, run one of these commands with the name of
the consumer target in the days package.

```sh
python3 executor/build-viz.py --bin NAME
python3 executor/build-viz.py --example NAME
```

The first Cargo invocation builds that target normally. The second enables
`days-executor/viz` and passes the ordinary `days` and `days_executor`
archives under distinct names to **only the final application**. Cargo
provides the dependency paths and linker settings. No sources are generated.
The tradeoff is a second compilation of those libraries and a larger binary.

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

## Live driver

Create a channel with `VizObserver::channel(groups, 4)` and give its
receiver to a separate thread. Drain with `try_recv()`. After an empty poll,
exit if `is_closed()` or call `idle()` once before polling again. The reader
adjusts its sleep request between 50 and 500 microseconds. OS scheduling may
delay wakeup. The producer never waits. Use the snapshot in a Gap record to
resume from the exact cumulative prefix.

Pass `Some(&mut tap)` to the observed run. After a successful return, call
`tap.confirm(&run.result)` once, or `confirm_partitioned` for a partitioned
result. Only End confirms the attempt. Discard tentative data on Invalidate
or on closure without End.
