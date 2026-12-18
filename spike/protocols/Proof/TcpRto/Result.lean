import Proof.TcpRto.Arithmetic
import LeanGuard.Days.TcpWitness
import Batteries.Tactic.OpenPrivate

namespace TcpRtoProof

open Aeneas Aeneas.Std Result
open RustTcpRto.tcp LeanGuard.Days.TcpEventLog
open private State State.mk State.control State.next State.ack State.last State.generation
  State.srtt State.variation State.rto State.timer sample from LeanGuard.Days.TcpWitness

/-- Apply the return value and both writes through the two Rust mutable
    arguments. All other witness state is preserved. -/
def writeEstimate (s : State) (rto srtt variation : U64) : State :=
  State.mk (State.control s) (State.next s) (State.ack s) (State.last s) (State.generation s)
    srtt.val variation.val rto.val (State.timer s)

theorem update_rto_refines (s : State) (x v raw : U64)
    (hx : State.srtt s = x.val) (hv : State.variation s = v.val) :
    ∃ rto srtt variation, update_rto_ns x v raw = ok (rto, srtt, variation) ∧
      writeEstimate s rto srtt variation = sample s (max raw.val 1) := by
  let rtt := core.cmp.impls.OrdU64.max raw 1#u64
  have vrtt : rtt.val = max raw.val 1 := core.cmp.impls.OrdU64.max_val _ _
  have hpos : 1 ≤ rtt.val := by omega
  rw [← vrtt]
  by_cases hzero : x.val = 0
  · obtain ⟨variation, ed, vd⟩ := UScalar.div_spec rtt (y := 2#u64) (by decide)
    obtain ⟨product, rto, ep, et, vt⟩ := timeout rtt variation
    refine ⟨rto, rtt, variation, ?_, ?_⟩
    · dsimp [rtt] at ed et
      simp only [update_rto_ns, lift, bind_ok, UScalar.eq_equiv,
        show (0#u64).val = 0 from rfl, hzero, ite_true, ed]
      change Aeneas.Std.bind (RustTcpRto.core.num.U64.saturating_mul variation 4#u64) _ = _
      simp only [ep, bind_ok, et]
      rfl
    · simp only [writeEstimate, sample, hx, vt, hzero, updatedSrtt, beq_self_eq_true, ite_true,
        max_eq_left hpos, vd, show (2#u64).val = 2 from rfl]
  · obtain ⟨diff, ed, vd⟩ := deviation x rtt
    obtain ⟨m₁, n₁, q₁, em₁, en₁, eq₁, v₁⟩ := average v diff 3#u128 4#u128 (by decide) rfl
    obtain ⟨m₂, n₂, q₂, em₂, en₂, eq₂, v₂⟩ := average x rtt 7#u128 8#u128 (by decide) rfl
    let narrow := fun q : U128 => UScalar.cast .U64 (core.cmp.impls.OrdU128.min q
      (core.convert.num.FromU128U64.from core.num.U64.MAX))
    obtain ⟨product, rto, ep, et, vt⟩ := timeout (narrow q₂) (narrow q₁)
    refine ⟨rto, narrow q₂, narrow q₁, ?_, ?_⟩
    · dsimp [rtt] at ed en₂
      dsimp [narrow] at ep et
      simp only [update_rto_ns, lift, bind_ok, UScalar.eq_equiv,
        show (0#u64).val = 0 from rfl, hzero, ite_false, ed,
        em₁, en₁, eq₁, em₂, en₂, eq₂]
      change Aeneas.Std.bind (RustTcpRto.core.num.U64.saturating_mul (narrow q₁) 4#u64) _ = _
      simp only [narrow, ep, bind_ok, et]
    · have hsrtt : (narrow q₂).val = updatedSrtt x.val rtt.val := by
        simp only [updatedSrtt, hzero, ite_false, max_eq_left hpos, saturatingU64]
        change (narrow q₂).val = min ((x.val * (7#u128).val + rtt.val) / (8#u128).val) maxU64
        rw [← v₂]
        exact (min_eq_left (U64.le_max (narrow q₂))).symm
      have hvar : (narrow q₁).val =
          (3 * v.val + (max x.val rtt.val - min x.val rtt.val)) / 4 := by
        rw [← vd, Nat.mul_comm 3]
        exact v₁
      simp only [writeEstimate, sample, hx, hv, vt, hvar, hsrtt, beq_iff_eq, hzero, ite_false]

/-- The caller at scalar.rs:4585–4591 enforces this positivity condition
    before invoking update_rto_ns. -/
theorem positive_sample_refines (s : State) (x v rtt : U64)
    (hx : State.srtt s = x.val) (hv : State.variation s = v.val) (hr : 0 < rtt.val) :
    ∃ rto srtt variation, update_rto_ns x v rtt = ok (rto, srtt, variation) ∧
      writeEstimate s rto srtt variation = sample s rtt.val := by
  simpa only [max_eq_left (show 1 ≤ rtt.val from hr)] using update_rto_refines s x v rtt hx hv

end TcpRtoProof
