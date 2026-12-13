# TLA+/TLC trace-validation baseline for Days

This directory holds TLA+/TLC trace-replay specifications mirroring the Days single-log Lean checkers under `lean/LeanGuard/Days/` with equal information and exact arithmetic.

## Specifications

| Spec | Config | Days Lean checker | Exact arithmetic / scope |
|---|---|---|---|
| `tla/TcpTrace.tla` | `tla/TcpTrace.cfg` | `days_tcp_check` (`Days/TcpEventLog.lean`) | Exact RFC 6582 NewReno + RFC 9438 CUBIC, u64 saturation, nanosegment projections, exact 95-bit cube-root bounds `k^3 <= radicand < (k + 1)^3`. |
| `tla/DcqcnTrace.tla` | `tla/DcqcnTrace.cfg` | `days_dcqcn_check` (`Days/DcqcnEventLog.lean`, `Days/Dcqcn/Semantics.lean`) | Exact Mellanox-form 3-timer controller (`onFeedback`, `materialize`, `settle`), exact Q63 `alpha`/`g` (`2^63 = 1`), exact 64-bit rates and `u64::MAX` sentinels, regular tick grid. |
| `tla/AqmTrace.tla` | `tla/AqmTrace.cfg` | `days_aqm_check` (`Days/AqmEventLog.lean`, `Days/Semantics.lean`, `Days/SplitMix.lean`) | Exact ECN byte-ramp decision, exact `gcd(pmax_numerator, pmax_denominator) = 1`, exact 64-bit SplitMix64 stateless draws, per-queue config and run-seed continuity, per-payload hop consistency. |
| `tla/PfcTrace.tla` | `tla/PfcTrace.cfg` | `days_mechanisms_check pfc` (`Days/MechanismEventLog.lean` `PfcLog`) | Exact threshold hysteresis (`admit`/`drain`), controller-set maintenance (`pause`/`resume`), monitor/queue continuity, complete-run pending delivery balance. |
| `tla/DrrTrace.tla` | `tla/DrrTrace.cfg` | `days_mechanisms_check drr` (`Days/MechanismEventLog.lean` `DrrLog`, `Drr.schedule`) | Exact Shreedhar-Varghese DRR service scheduling, u64 deficit overflow check, retired-payload and duplicate-candidate checks, per-queue continuity. |
| `tla/WfqTrace.tla` | `tla/WfqTrace.cfg` | `days_mechanisms_check wfq` (`Days/MechanismEventLog.lean` `WfqLog`, `Wfq`) | Exact reduced rationals `num/den`, exact piecewise Parekh-Gallager fluid GPS clock (`WfqAdvance`), exact serialization deadline `ceil(8 * size_bytes * 10^9 / rate_bps)`. One-to-one Lean/TLC comparisons cover standalone WFQ only (see Scope). |

Shared arithmetic module: `tla/DaysArith.tla`.

## Scope and known boundaries

- **Standalone WFQ only for one-to-one comparison:** `utils/days_tlc_check.py` and `utils/days_tlc_agreement.py` restrict WFQ comparisons to standalone WFQ traces (`pfc_monitor=0`, no PFC companion). In joined mode (`HasPfcCompanion = TRUE`), `tla/WfqTrace.tla` consumes only the companion's `control` rows and final timestamp and does **not** validate the PFC companion certificate (such as `threshold` transitions), whereas Lean's `days_mechanisms_check wfq <wfq.csv> <pfc.csv>` validates the entire PFC companion with `PfcLog.checkRows` before joining controls.
- **Standalone PFC complete delivery:** `tla/PfcTrace.tla` enforces complete delivery at end of trace (`EndOfTraceOk`: zero pending controls, matching standalone `days_mechanisms_check pfc` / `PfcLog.checkComplete`). Lean deliberately does **not** demand complete delivery when validating a PFC companion (`PfcLog.checkRows` with `complete := false`), so running standalone `PfcTrace.tla` on a companion PFC trace is not equivalent to Lean's companion check.

## Exact decomposition in 32-bit TLC

Released TLC (`tla2tools.jar`, TLA+ v1.7.4 / TLC v2.19) evaluates integers using 32-bit signed arithmetic (`[-2^31, 2^31 - 1]`). Rather than rescaling timestamps, rates, fixed-point fractions, or rationals, `utils/days_tlc_export.py` decomposes every 64-bit (or arbitrary-width) unsigned integer into a canonical little-endian sequence of base-2^14 (`16384`) limbs (`BigNat`), with `0` represented as `<<>>` and no trailing zeros.

Because every intermediate product stays below `2^31 - 1`, `tla/DaysArith.tla` evaluates all six protocols' arithmetic bit-for-bit identically to Lean's arbitrary-precision `Nat` and `Rat`, with zero rescaling and zero comparison tolerances.

## Tooling

Export a single-log CSV to `TraceData.tla` (and optional canonical lossless NDJSON):

```bash
python3 utils/days_tlc_export.py \
  --input lean/fixtures/days/tcp/cubic-compiled-tcp-events.csv \
  --output /tmp/TraceData.tla \
  --ndjson /tmp/trace.ndjson
```

Run TLC directly on a single-log CSV (standalone WFQ only for WFQ traces):

```bash
python3 utils/days_tlc_check.py \
  --csv lean/fixtures/days/p10c/dcqcn_executor_trace_accept.csv \
  --tlc-jar /path/to/tla2tools.jar
```

Run the six-family Lean vs. TLC acceptance and single-field mutation agreement suite:

```bash
python3 utils/days_tlc_agreement.py --tlc-jar /path/to/tla2tools.jar
```
