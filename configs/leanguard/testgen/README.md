# Curated Days Seed Suite for `leanguard-testgen`

Small, fast Days scenario configs covering every LeanGuard test-generation
protocol. Every seed lowers on Days (`compile_config`), runs well under 1 s on
the serial engine, and accepts under `leanguard-run --engine days simulate-and-check`.

Legacy seeds (`configs/dcqcn_*.toml`, `configs/simple.toml`, `configs/pfc.toml`)
do not lower on Days and are excluded. Non-PFC seeds omit inert all-zero
`[link] mode = "Pfc"` sections so seed indexing tags only genuine PFC seeds.

## Provenance

| Seed | Protocol(s) | Starting Point | Derivation |
| --- | --- | --- | --- |
| `dcqcn_single_flow.toml` | DCQCN, RoCE, AQM | Single queue pair | A 20,000 B transfer with a 1,000 B ECN threshold and a 2,000 B cap for packet-size mutations. |
| `aqm_ecn_ramp.toml` | AQM ECN ramp, DCQCN | `configs/leanguard/aqm_roce_acks_ramp.toml` | Removed inert all-zero PFC; scaled `duration` `0.02 -> 0.003` and `size` `2000000 -> 150000`. |
| `aqm_ecn_step.toml` | AQM ECN ramp (step), DCQCN | `configs/leanguard/aqm_roce_acks.toml` | Removed inert all-zero PFC; all other parameters unchanged. |
| `aqm_ecn_bytecap.toml` | AQM ECN ramp (byte cap), DCQCN | `configs/leanguard/taildrop_ecn_bytecap.toml` | Verbatim parameters. |
| `pfc_switch.toml` | PFC | `configs/leanguard/pfc_switch.toml` | Verbatim parameters. |
| `pfc_endpoint.toml` | PFC | `configs/pfc/leanguard_pfc_executable.toml` | Removed legacy `threading` and `log_path` keys. |
| `sched_drr.toml` | DRR | `configs/leanguard/sched_drr.toml` | Verbatim parameters. |
| `sched_drr_multi_wrap.toml` | DRR | `configs/leanguard/sched_drr.toml` | Raised flow 0 `pkt_size_dist` `1000 -> 2000` B to exercise `scan_wraps_multiple_times`. |
| `sched_wfq.toml` | WFQ | `configs/leanguard/sched_wfq.toml` | Verbatim parameters. |
| `wfq_pfc.toml` | WFQ, PFC | `configs/leanguard/wfq_pfc.toml` | Verbatim parameters. |
| `wfq_pfc_incast.toml` | WFQ, PFC | `configs/leanguard/wfq_incast.toml` | Scaled `duration` `0.001 -> 0.0005` and flow sizes (`100000 -> 40000`, `60000 -> 25000`). |
| `sched_wrr.toml` | WRR | `configs/leanguard/sched_wrr.toml` | Verbatim parameters. |
| `tcp_reno.toml` | TCP Reno | `configs/leanguard/tcp_reno.toml` | Verbatim parameters. |
| `tcp_cubic.toml` | TCP CUBIC | `configs/leanguard/tcp_cubic.toml` | Raised flow `size` `20000 -> 22000` to reach `cubic_ca_exact`. |
| `sched_sp.toml` | SP | `configs/leanguard/sched_sp.toml` | Verbatim parameters. |
| `sp_pfc.toml` | SP, PFC | `configs/leanguard/wfq_pfc.toml` | Switched `discipline` from `"WFQ"` to `"SP"` with `priorities = [1, 2]` to reach `pfc_control`. |
