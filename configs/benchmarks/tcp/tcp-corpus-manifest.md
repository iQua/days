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

Run a corpus through the sustained harness by passing its path as the first argument. The harness
retains four balanced-order samples and prints `workload=tcp rq=RQ9` on protocol, per-sample, and
summary records. Example:

```text
cargo run --release --features metal --bin sustained-benchmark -- configs/benchmarks/tcp/fattree_k16_tcp_reno_f1024.toml
cargo run --release --features cuda --bin sustained-benchmark -- configs/benchmarks/tcp/fattree_k16_tcp_reno_f1024.toml
```
