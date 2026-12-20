import Proof.Source.Constant

/-! The shared pacing arithmetic: the scale and a tick's credit always fit
in `u128`; a packet's cost may not. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

theorem wide (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val :=
  core.convert.num.FromU128U64.from_val_eq _

theorem scale_spec (d : U64) :
    ∃ s : U128, pacing_credit_scale d = ok (some s) ∧ s.val = d.val * 1000000000 := by
  have hd := U64.le_max d
  have h := U128.checked_mul_bv_spec (core.convert.num.FromU128U64.from d) 1000000000#u128
  rw [wide, show (1000000000#u128).val = 1000000000 from rfl] at h
  simp only [pacing_credit_scale, lift, bind_ok]
  cases e : U128.checked_mul (core.convert.num.FromU128U64.from d) 1000000000#u128 <;>
    rw [e] at h
  · simp [U128.max, U128.numBits, UScalarTy.U128_numBits_eq] at h hd; omega
  · exact ⟨_, rfl, h.2.1⟩

theorem tick_spec (n i : U64) :
    ∃ t : U128, pacing_tick_credit n i = ok (some t) ∧ t.val = n.val * i.val := by
  have hn := U64.le_max n
  have hi := U64.le_max i
  have h := U128.checked_mul_bv_spec (core.convert.num.FromU128U64.from n)
    (core.convert.num.FromU128U64.from i)
  rw [wide, wide] at h
  simp only [pacing_tick_credit, lift, bind_ok]
  cases e : U128.checked_mul (core.convert.num.FromU128U64.from n)
      (core.convert.num.FromU128U64.from i) <;> rw [e] at h
  · simp [U128.max, U128.numBits, UScalarTy.U128_numBits_eq] at h hn hi
    have := Nat.mul_le_mul hn hi; omega
  · exact ⟨_, rfl, h.2.1⟩

/-- A packet's cost in quanta, or `none` when it exceeds `u128`. -/
theorem cost_spec (size : U64) (scale : U128) :
    ∃ o, paced_packet_cost size scale = ok o ∧
      match o with
      | some c => c.val = size.val * 8 * scale.val
      | none => U128.max < size.val * 8 * scale.val := by
  have hs := U64.le_max size
  have h := U128.checked_mul_bv_spec (core.convert.num.FromU128U64.from size) 8#u128
  rw [wide, show (8#u128).val = 8 from rfl] at h
  simp only [paced_packet_cost, lift, bind_ok]
  cases e : U128.checked_mul (core.convert.num.FromU128U64.from size) 8#u128 <;> rw [e] at h
  · simp [U128.max, U128.numBits, UScalarTy.U128_numBits_eq] at h hs; omega
  rename_i bits
  have h2 := U128.checked_mul_bv_spec bits scale
  simp only [core.option.Option.and_then,
    paced_packet_cost.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128,
    paced_packet_cost.closure.Insts.CoreOpsFunctionFnOnceTupleU128OptionU128.call_once]
  refine ⟨_, rfl, ?_⟩
  cases e2 : U128.checked_mul bits scale <;> rw [e2] at h2 <;> simp only <;> rw [← h.2.1] <;>
    first | exact h2 | exact h2.2.1

end SourceProof
