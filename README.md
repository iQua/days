# Days: A Fast and Exact Discrete-Event Network Simulator on CPUs and GPUs

Days simulates packet networks, from two hosts to a cluster with thousands of GPUs. You describe the network and its traffic in a TOML file, and Days follows every packet through every queue and link. It runs on one CPU core, on many, or on a GPU, and always returns the same result.

The fastest open-source packet-level network simulator, and the only provably correct one. ([Comparisons](https://days.sh/docs/speed/results))

- **Fast.** Many hosts and switch ports have something to do at the same time, and Days handles them in parallel. In 49 comparisons with 10 other simulators, each on one machine, the fastest engine of Days always needed less time.
- **Exact.** Every engine that accepts a scenario returns the same final state, byte for byte, with any number of threads. Tests compare the engines. A scenario that Days or the chosen engine does not support is refused with a message that says why. Days never changes to another engine or leaves something out.
- **Proved.** [Proofs in Lean](proofs/README.md) are about the Rust code, for scenarios that Days accepts and runs that end without an error. In a serial run, every protocol step is the step that the specification of the protocol defines. A multicore run [returns the same result](proofs/README.md#the-result-of-the-multicore-engine) as the serial run, if it goes to the stop time, without `--observe full` and not divided into partitions. The Metal and CUDA engines are tested against the serial engine and not proved. [What is proved, tested and checked](https://days.sh/docs/trust/overview) has the limits.

## A first run

You need Git and a current stable [Rust](https://rustup.rs/). This scenario is a small fat tree with 16 hosts and 16 TCP flows:

```bash
git clone https://github.com/iQua/days && cd days
cargo run --release --bin days -- \
  configs/benchmarks/tcp/fattree_k4_tcp_cubic_f16_smoke.toml \
  --engine serial
```

The output ends like this, with other times on your machine:

```text
Completed 8464 events, 0 pending
  Sourced   512 packets, 384000 bytes
  Received  256 packets, 373760 bytes
  Dropped   0 packets, 0 bytes
Compiled in 840.917µs, ran in 854.541µs (1.348092 simulated s/wall s)
Complete state 102538 bytes, FNV-1a 0xb39c4c693ba3e330
add --output DIR to save the complete state and a summary
```

The number after `FNV-1a` is the fingerprint, a hash of the complete final state. Run the command again with `--engine multicore`: the fingerprint is the same. For scripts, it also stands in the line that starts with `record=days_result`. [A first run](https://days.sh/docs/quickstart) in the book about Days explains such an output line by line.

## The four engines

| Option | Engine | What it needs |
| --- | --- | --- |
| `--engine serial` | One CPU thread. The others are compared with it. | |
| `--engine multicore` | Several CPU threads. `--workers N` sets their number. | |
| `--engine metal` | The GPU of a Mac | An Apple GPU, not of the M1 family. Build with `--features metal`. |
| `--engine cuda` | One or several NVIDIA GPUs | An NVIDIA GPU of architecture sm_86, sm_89, sm_90 or sm_121, and `nvcc` of CUDA 13. Build with `--features cuda`. |

Without its feature, `--engine metal` or `--engine cuda` is an error. [Installation](https://days.sh/docs/install) has the details and the features for tests. As a [library](https://days.sh/docs/run/library), Days can also stop a run, save its state and continue it, and with the feature `serving` add new traffic to a stopped run. [Choose an engine](https://days.sh/docs/run/engine) compares their times.

How does Days run in parallel and still return one result? It divides the network into processes, one for each host and each switch port, and runs them in rounds. A round ends before a packet of one process can reach another. [The design at a glance](https://days.sh/docs/design/overview) explains this.

## What you can simulate

Days has 41 protocols, and the [table in the book about Days](https://days.sh/docs#what-you-can-simulate) leads from each one to its settings:

- **TCP:** Reno, CUBIC and DCTCP, with or without selective acknowledgments, and BBR version 3.
- **RDMA:** RoCE with Go-back-N or selective recovery, DCQCN, HPCC, Swift, NSCC and Falcon.
- **Switches and links:** FIFO, static priority, DRR, WRR and WFQ, ECN marking, packet trimming, priority flow control and link credits.
- **Routing:** shortest paths, ECMP, per-packet spraying, adaptive routing and Protective Load Balancing.
- **Collectives:** five kinds of all-reduce (ring, double tree, recursive, hierarchical, NVLS in one server), all-gather, reduce-scatter, broadcast, all-to-all, and send and receive, over TCP or RoCE, with compute times between them.
- **Networks and workloads:** fat tree, torus, dragonfly, the Spectrum-X rail fabric or your own graph; AICB traces, as SimAI reads them, Chakra traces, and training or inference steps from the sizes of a model.

Not every engine has every protocol. For example, WFQ runs on the serial and the multicore engine only. See [what each engine supports](https://days.sh/docs/run/support).

## Test it and check the proofs

```bash
cargo test -p days-executor   # the engines and the protocols
./proofs/check.sh             # all proofs about the Rust code
```

[Test a change](https://days.sh/docs/develop/tests) has the commands for the other packages, the GPU engines and the long tests. Some tests of the main package call the LeanGuard checkers, which `bash lean/scripts/build-all-executables.sh` builds. The proofs need Lean and some tools first: see [Check the proofs yourself](https://days.sh/docs/trust/check-proofs).

## What is in which folder

| Folder | Content |
| --- | --- |
| [`src/`](src) | The scenario compiler, the topologies and the programs |
| [`executor/`](executor) | The four engines and the protocols |
| [`proofs/`](proofs/README.md) | The proofs about the Rust code: the protocols, the event queue, whole runs of the serial engine, and the result of the multicore engine |
| [`lean/`](lean) | A model of the engines, with proofs that rounds return the result of a serial run, and the checkers of [LeanGuard](https://days.sh/docs/trust/leanguard), which check one recorded run |
| [`configs/`](configs) | Scenarios, benchmarks and test inputs ([examples](https://days.sh/docs/examples)) |
| [`tests/`](tests), [`validation/`](validation) | Tests of the main package, and tests that compare the engines |
| [`viz/`](viz/README.md) | The 3D viewer and its recorder |
| [`docs/`](docs/README.md) | The book about Days and its website |
| [`legacy/`](legacy/README.md) | The first engine: retired, without support ([description](https://days.sh/docs/legacy)) |

## Book and papers

The book about Days is at [days.sh/docs](https://days.sh/docs/). Two papers describe Days and LeanGuard:

- [Days: Discrete-Event Network Simulation on Steroids](https://days.sh/papers/days.pdf), IEEE INFOCOM 2026. It describes the first engine, which is retired.
- [LeanGuard: Trace-Driven Conformance Guardrails for Protocol Simulation](https://iqua.ece.toronto.edu/papers/leanguard-infocom27.pdf), IEEE INFOCOM 2027.

## License

AGPL-3.0-only. See [LICENSE](LICENSE).
