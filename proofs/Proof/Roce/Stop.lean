import Proof.Roce.Schedule

/-! A stopped queue pair, or one whose next window floor is after the
stop, cannot turn a rewind into a grid event before the stop. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState status restart_time_refines limit)

theorem stopped_refines (g : FlowGeneratorState) (r : RoceGenerator) (stop : U64)
    (first : Option U64) (period : 0 < r.pacer.pacing_interval_ns.val) :
    qp.stopped g r stop first = ok (.Ok ()) ↔
      RoceSpec.stopSafe (senderConfig r) (senderState g r) g.next_emission.departure_time_ns.val
        stop.val (first.map UScalar.val) r.window_parked = true := by
  simp only [qp.stopped, status_eq, show status .Stopped = .stopped by rfl, bind_ok,
    decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv, UScalar.le_equiv, RoceSpec.stopSafe, senderState,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ne_eq]
  cases first with
  | none =>
    simp
    grind
  | some t =>
    obtain ⟨next, run, result⟩ := restart_time_refines r t (fun _ => period)
    simp only [run, bind_ok, Option.map_some, Option.all_some]
    unfold limit at result
    rw [show PfcControl.maxWord = maxU64 by rfl] at result
    cases next <;> split at result <;>
      simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at result
    · simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]
      simp
      grind
    · simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok]
      grind

end RoceProof
