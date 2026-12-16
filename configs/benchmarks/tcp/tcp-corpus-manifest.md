# TCP conformance corpora

Use these fixtures to check correctness before measuring lookahead scaling. Each canonical
fat tree uses `k^3 / 4` hosts, `k / 2` hosts per edge switch, and one deterministic flow per host.
Reno and CUBIC have separate images so every algorithm is exercised at the full canonical scale.
The deliberately short 16-MSS transfers emphasize topology-scale closed-loop state and remain in
slow start; exact CUBIC congestion-avoidance arithmetic is exercised by the shared 160-MSS
four-backend adversarial matrix.

| Fixture | k | Hosts | Flows | Congestion control |
| --- | ---: | ---: | ---: | --- |
| `fattree_k16_tcp_reno_f1024.toml` | 16 | 1,024 | 1,024 | Reno |
| `fattree_k16_tcp_cubic_f1024.toml` | 16 | 1,024 | 1,024 | CUBIC |
| `fattree_k32_tcp_reno_f8192.toml` | 32 | 8,192 | 8,192 | Reno |
| `fattree_k32_tcp_cubic_f8192.toml` | 32 | 8,192 | 8,192 | CUBIC |

All fixtures use 100 Gbit/s links, 1 us propagation, 1,460-byte MSS, 23,360-byte transfers, a
1.152 ms horizon, exact loss-only TCP, and a fixed CUBIC profile (`beta=0.7`, `c=0.4`, fast
convergence enabled). The smaller `fattree_k4_tcp_cubic_f16_smoke.toml` checks that the
harness works. The scaling measurements exclude it. The lowering and four-backend
byte-identity tests in `validation/tests/tcp_corpora.rs` include it alongside the four
fixtures above. To run the byte-identity test on a single fixture, set
`DAYS_TCP_CORPUS` to its file name. The test rejects an empty or unknown name.
The lowering test always checks all five fixtures.

Pass a corpus path as the first argument to the sustained benchmark. The Metal and CUDA
harnesses retain four comparison samples, two per order. For the fixtures above, the
protocol, initialization, sample and summary records include `workload=tcp rq=lookahead`.

Both backends use the same workload classification, including the CUDA worker sweep.

| Generators | `workload` | `rq` |
| --- | --- | --- |
| TCP or RoCE only | `tcp` | `lookahead` |
| TCP or RoCE with open-loop generators | `mixed_tcp` | `lookahead` |
| Constant, rate or DCQCN only | `open_loop` | `legacy` |
| None | `empty` | `na` |

Metal reports `scalar_provenance=measured` by default. For the audited sustained-load
runs, `--skip-scalar` reports `scalar_provenance=reused_audited_sustained_load` and
identifies the original commit and evidence files.

Run the k=16 Reno corpus on either backend with the corresponding command below.

```text
cargo run --release --features metal --bin sustained-benchmark -- configs/benchmarks/tcp/fattree_k16_tcp_reno_f1024.toml
cargo run --release --features cuda --bin sustained-benchmark -- configs/benchmarks/tcp/fattree_k16_tcp_reno_f1024.toml
```
