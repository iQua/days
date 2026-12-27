# Days: A Fast and Exact Discrete-Event Network Simulator on CPUs and GPUs

Days simulates packet networks exactly and in parallel. It compiles a TOML
scenario into a simulation image, splits the network into logical processes,
and advances them concurrently in rounds bounded by a safe
horizon. Lean proofs (`lean/DaysExecutor/`) show, for a model of this design, that
round execution reaches the same result as serial execution. Every backend that runs a
scenario must produce byte-identical complete state, and tests check this.

The proofs in [`proofs/`](proofs/README.md) are about the Rust code. In a serial
run that returns without an error, every protocol step is the step that the
specification of its protocol defines. If a serial run and a multicore run of the
same scenario both return without an error,
[their results are equal](proofs/README.md#the-result-of-the-multicore-engine).
This second theorem covers the default Summary mode, runs to the stop time of the
scenario, and no partitions. The Metal and CUDA engines are tested against the
serial engine, not proved.

Four backends run the same image:

| Backend | Where it runs |
|---|---|
| Scalar | one CPU thread; the reference oracle |
| CPU | a multicore worker pool |
| Metal | Apple GPUs (not the M1 family) |
| CUDA | NVIDIA GPUs (built for sm_86, sm_89, sm_90 and sm_121) |

Modeled mechanisms: closed-loop TCP Reno, CUBIC and DCTCP, Mellanox-form DCQCN, RoCE
queue pairs with Go-back-N, PFC, ECN marking on a Kmin/Kmax/Pmax ramp,
and strict-priority, DRR, WRR and exact-rational WFQ scheduling.
Collectives include ring, double-tree, hierarchical, recursive and single-server NVLS all-reduce,
all-gather, reduce-scatter, ring broadcast, all-to-all and send/receive over TCP or RoCE
queue pairs, with delay-only compute stages. Days supports fat-tree, torus,
dragonfly and Spectrum-X rail topologies and AICB/SimAI training traces.
WFQ runs only on Scalar and CPU. Metal and CUDA reject WFQ at validation.
Days rejects scenarios outside its model at lowering with a message
naming the field. It never falls back silently.

## Quick start

Run from the repository root.

```bash
# Scalar reference run
cargo run --release --bin days -- \
  configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml --engine scalar

# Multicore CPU run
cargo run --release --bin days -- \
  configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml \
  --engine cpu --workers 2 --repetitions 1

# GPU run on Apple Metal
cargo run --release --features metal --bin days -- \
  configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml --engine metal

# GPU run on NVIDIA
cargo run --release --features cuda --bin days -- \
  configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml --engine cuda
```

Every engine ends with a `record=days_result` line carrying the complete-state
byte length and its FNV-1a fingerprint; equal fingerprints mean byte-identical
results. `--engine metal` or `--engine cuda` without its feature is an error.

## Documentation

The documentation site is at [days.sh/docs](https://days.sh/docs/). To build it
locally:

```bash
cd docs/
bun install
bun dev
```

## Tests

The default test matrix for the Days packages:

```bash
cargo test -p days-executor -- --show-output
cargo test -p days --features test -- --show-output
cargo test -p days-validation --features test -- --show-output
```

GPU surfaces add `--features test,metal` (Apple) or `--features test,cuda`
(NVIDIA, CUDA 13 toolkit). See the testing page in the documentation for the
long-running gates.

## Feature flags

- `serving`: Ply’s library API for grafting typed workloads onto fixed-grid packet checkpoints (`days::serving::graft`)
- `cuda`: the CUDA backend (requires a CUDA 13 `nvcc`)
- `metal`: the Metal backend
- `test`: extra assertions and test helpers
- `cuda-planner-test`: host-only CUDA plan-equality tests; builds without `nvcc` (no kernels)
- `metal-test-hooks`, `cuda-test-hooks`: device conformance hooks

## Repository layout

- `src/`: scenario compiler, topologies, and runners
- `executor/`: the Days executor and its four backends
- `lean/`: executor theorems and LeanGuard protocol checkers
- [`proofs/`](proofs/README.md) covers extraction and Lean proofs for the Rust protocol code, the event queue, whole runs of the Scalar engine and the result of the multicore engine
- `legacy/`: the retired engine, unsupported; it is documented in the Legacy Days section of the docs
- `validation/`: cross-backend validation tests
- `configs/`: scenarios, benchmarks, and fixtures
- `docs/`: the documentation site

## License

AGPL-3.0-only.
