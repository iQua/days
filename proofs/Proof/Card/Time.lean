import Proof.Hpcc.Arith
import Proof.Card.Turn
import Proof.Card.Call

/-!
# The time of a sender's turn

The Rust functions compute it with checks for overflow. If they return a time, it is the time of `LeanGuard.Days.Turn`.
-/

namespace CardProof

open Aeneas Aeneas.Std Result RustTime
open LeanGuard.Days.Turn

/-- The time of a frame, rounded up. There is none at the rate zero. -/
theorem frame_ns_spec {bytes rate : U64} {o : U64} (run : hpcc.pacing_interval_ns bytes rate = ok (some o)) :
    o.val = frameNs bytes.val rate.val ∧ 0 < rate.val ∧ 0 < bytes.val := by
  obtain ⟨p, same, value⟩ := HpccProof.pacing_interval_ns_refines bytes rate
  obtain rfl : p = some o := by simpa [same] using run
  simp only [Option.map_some, HpccSpec.pacingIntervalNs] at value
  split at value
  · cases value
  · rename_i some
    split at value
    · simp only [Option.some.injEq] at value
      refine ⟨value.trans ?_, by omega, by omega⟩
      simp [frameNs, HpccSpec.bitsPerByteNs]
    · cases value

theorem saturating_add_spec (x y : U64) : (core.num.U64.saturating_add x y).val = min (2 ^ 64 - 1) (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq,
    UScalar.max_UScalarTy_U64_eq, U64.max_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- `roce::turn_ns`, for Go-back-N, selective recovery and HPCC. -/
theorem turn_ns_spec {p : image.RocePacer} {sent : Bool} {bytes rate o : U64}
    (run : roce.turn_ns p sent bytes rate = ok (some o)) :
    o.val = turnNs sent p.first_pacing_time_ns.val (frameNs bytes.val rate.val) := by
  unfold roce.turn_ns at run
  cases sent
  · simp only [Bool.false_eq_true, ite_false, ok.injEq, Option.some.injEq] at run
    simp [turnNs, run]
  · simp only [ite_true] at run
    obtain ⟨f, time, run⟩ := ran run
    cases f with
    | none => simp at run
    | some f =>
      simp only [ok.injEq] at run
      rw [checked_add_spec run, (frame_ns_spec time).1]
      rfl

end CardProof
