import Proof.Hierarchy.Admission

/-! The completion flag can be read from a predecessor before checking
its partition. Even then the arithmetic is total, including a zero lane count. -/

namespace HierarchyProof

open Aeneas Aeneas.Std Result Protocols

theorem final_step (step n channel : U32) :
    (do
      let g ← channel % 65536#u32
      if g > 0#u32 then
        let a ← UScalar.cast .U64 step + 2#u64
        let s ← n / g
        let b ← UScalar.cast .U64 g + UScalar.cast .U64 s
        ok (decide (a = b))
      else ok false) =
      ok (decide (0 < channel.val % 65536 ∧
        step.val + 2 = channel.val % 65536 + n.val / (channel.val % 65536))) := by
  obtain ⟨g,rem,gv⟩ := success (U32.rem_spec channel (y := 65536#u32) (by decide))
  change g.val = channel.val % 65536 at gv
  have test : g > 0#u32 ↔ 0 < g.val := by scalar_tac
  rw [← gv]
  simp only [rem,bind_ok,test]
  split
  · next h =>
    obtain ⟨a,add,av⟩ := success (U64.add_spec (x := UScalar.cast .U64 step) (y := 2#u64)
      (by rw [widen];scalar_tac))
    obtain ⟨s,div,sv⟩ := success (U32.div_spec n (y := g) (by omega))
    obtain ⟨b,sum,bv⟩ := success (U64.add_spec (x := UScalar.cast .U64 g)
      (y := UScalar.cast .U64 s) (by rw [widen,widen];scalar_tac))
    simp only [add,div,sum,bind_ok,UScalar.eq_equiv,av,bv,widen,sv,h,true_and]
    rfl
  · next h => simp [h]

end HierarchyProof
