# TLA+/TLC trace-validation baseline for Days

This directory holds TLA+/TLC trace-replay specifications mirroring the Days single-log Lean checkers under `lean/LeanGuard/Days/` with equal information and exact arithmetic.

## Specifications

| Spec | Config | Days Lean checker | Exact arithmetic / scope |
|---|---|---|---|
| `tla/TcpTrace.tla` | `tla/TcpTrace.cfg` | `days_tcp_check` (`Days/TcpEventLog.lean`) | NewReno and CUBIC loss bounds on effective flight, repeated timeouts, u64 saturation, nanosegment projections, exact 95-bit cube-root bounds `k^3 <= radicand < (k + 1)^3`. |
| `tla/DcqcnTrace.tla` | `tla/DcqcnTrace.cfg` | `days_dcqcn_check` (`Days/DcqcnEventLog.lean`, `Days/Dcqcn/Semantics.lean`) | Exact Mellanox-form 3-timer controller (`onFeedback`, `materialize`, `settle`), exact Q63 `alpha`/`g` (`2^63 = 1`), exact 64-bit rates and `u64::MAX` sentinels, RoCE queue-pair feedback and advance only. |
| `tla/AqmTrace.tla` | `tla/AqmTrace.cfg` | `days_aqm_check` (`Days/AqmEventLog.lean`, `Days/Semantics.lean`, `Days/SplitMix.lean`) | Exact ECN byte-ramp decision, exact `gcd(pmax_numerator, pmax_denominator) = 1`, exact 64-bit SplitMix64 stateless draws, per-queue config and run-seed continuity, per-payload hop consistency. |
| `tla/PfcTrace.tla` | `tla/PfcTrace.cfg` | `days_mechanisms_check pfc` (`Days/MechanismEventLog.lean` `PfcLog`) | Exact threshold hysteresis (`admit`/`drain`), controller-set maintenance (`pause`/`resume`), monitor/queue continuity, complete-run pending delivery balance. |
| `tla/DrrTrace.tla` | `tla/DrrTrace.cfg` | `days_mechanisms_check drr` (`Days/MechanismEventLog.lean` `DrrLog`, `Drr.schedule`) | DRR quantum on arrival, u64 deficit overflow check, retired-payload and duplicate-candidate checks, per-queue continuity. |
| `tla/WfqTrace.tla` | `tla/WfqTrace.cfg` | `days_mechanisms_check wfq` (`Days/MechanismEventLog.lean` `WfqLog`, `Wfq`) | Exact reduced rationals `num/den`, exact piecewise Parekh-Gallager fluid GPS clock (`WfqAdvance`), exact serialization deadline `ceil(8 * size_bytes * 10^9 / rate_bps)`. One-to-one Lean/TLC comparisons cover standalone WFQ only (see Scope). |

Shared arithmetic module: `tla/DaysArith.tla`.

## Scope and known boundaries

- **Standalone WFQ only for one-to-one comparison:** `utils/days_tlc_check.py` and `utils/days_tlc_agreement.py` restrict WFQ comparisons to standalone WFQ traces (`pfc_monitor=0`, no PFC companion). In joined mode (`HasPfcCompanion = TRUE`), `tla/WfqTrace.tla` consumes only the companion's `control` rows and final timestamp and does **not** validate the PFC companion certificate (such as `threshold` transitions), whereas Lean's `days_mechanisms_check wfq <wfq.csv> <pfc.csv>` validates the entire PFC companion with `PfcLog.checkRows` before joining controls.
- **Standalone PFC complete delivery:** `tla/PfcTrace.tla` enforces complete delivery at end of trace (`EndOfTraceOk`: zero pending controls, matching standalone `days_mechanisms_check pfc` / `PfcLog.checkComplete`). Lean deliberately does **not** demand complete delivery when validating a PFC companion (`PfcLog.checkRows` with `complete := false`), so running standalone `PfcTrace.tla` on a companion PFC trace is not equivalent to Lean's companion check.

## Exact decomposition in 32-bit TLC

Released TLC (`tla2tools.jar`, TLA+ v1.7.4 / TLC v2.19) evaluates integers using 32-bit signed arithmetic (`[-2^31, 2^31 - 1]`). Rather than rescaling timestamps, rates, fixed-point fractions, or rationals, `utils/days_tlc_export.py` decomposes every 64-bit (or arbitrary-width) unsigned integer into a canonical little-endian sequence of base-2^14 (`16384`) limbs (`BigNat`), with `0` represented as `<<>>` and no trailing zeros.

Because every intermediate product stays below `2^31 - 1`, `tla/DaysArith.tla` evaluates all six protocols' arithmetic bit-for-bit identically to Lean's arbitrary-precision `Nat` and `Rat`, with zero rescaling and zero comparison tolerances.

## Regression traces

Use the current Days checkout for Lean executables and fixtures. The historical
baseline is commit `2c0304b46` in this checkout. In `tla/tests/` each `-old.csv`
passes that baseline alone and each `-new.csv` passes the revised model and
the current Lean checker. The pairs isolate these changes.

| Pair | Difference |
|---|---|
| `reno`, `cubic` | Loss cuts use the smaller of outstanding flight and the uninflated window. A fast-recovery timeout uses the old threshold as the uninflated window. Below the previous recovery point a cut cannot raise the threshold. Another expiry at one segment in slow start preserves it and CUBIC's prior maximum. |
| `drr` | Count moves to each class and grant its quantum when reached with insufficient credit. A cursor that already has credit can serve immediately. |
| `dcqcn` | A queue pair logs feedback or an advance. Arrival phase 0 uses an exclusive bound of `t`, while timer phase 1 and frame phase 2 use `t + 1`. `alpha_ticks` still counts internal updates. |
| `aqm` | The old `dcqcn_cnp` kind disappears. The new example passes a `roce_selective_ack` through the non-data rule. |

## Tooling

Set `DAYS` to a Days checkout with current checkers already built. Use Java 21
and the official TLA+ v1.7.4 `tla2tools.jar` (SHA-256
`936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88`).
Set `JAVA_BIN` and `TLC_JAR` to their absolute paths.

Export a single-log CSV to `TraceData.tla` (and optional canonical lossless NDJSON):

```bash
python3 utils/days_tlc_export.py \
  --input "$DAYS/lean/fixtures/days/tcp/cubic-compiled-tcp-events.csv" \
  --output /tmp/TraceData.tla \
  --ndjson /tmp/trace.ndjson
```

Run TLC directly on a single-log CSV (standalone WFQ only for WFQ traces):

```bash
python3 utils/days_tlc_check.py \
  --csv "$DAYS/lean/fixtures/days/protocols/dcqcn_qp_timeout_accept.csv" \
  --no-timing --jvm-heap 8g
```

The six-family suite checks nine accepted traces, 36 single-field corruptions
and one missing PFC delivery. It stops at the first disagreement in verdict,
source line or event key. The missing delivery is detected at end of trace.
For freshly emitted traces, add `--traces-dir DIR` with the nine CSV names
listed in `build_default_suite`.

```bash
python3 utils/days_tlc_agreement.py --days-root "$DAYS" --jvm-heap 8g
```
