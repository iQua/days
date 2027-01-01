import Proof.Round.Adaptive.First
import Proof.Adaptive.Decision

/-! # The two draws at the first leaf

The same candidate is sampled first both times. Only the second time is
there a packet of 1000 bytes in service on its port. -/

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small

namespace DispatchProof.Accept.Adaptive.Whole

private theorem draw (n : U64) (values : AdaptiveSpec.samples 26 0 n.val 2 = (1, 0)) :
    adaptive.samples compiled.seed 0#u32 n 2#u32 = ok (some (1#u32, 0#u32)) := by
  obtain ⟨i, j, run, is⟩ := AdaptiveProof.samples_refines compiled.seed 0#u32 n 2#u32 (by decide)
  obtain ⟨a, b⟩ := Prod.mk.inj (is.trans values)
  rw [run, show i = 1#u32 from UScalar.eq_of_val_eq a, show j = 0#u32 from UScalar.eq_of_val_eq b]

theorem first_draw : adaptive.samples compiled.seed 0#u32 0#u64 2#u32 = ok (some (1#u32, 0#u32)) :=
  draw _ (by decide +kernel)

theorem second_draw : adaptive.samples compiled.seed 0#u32 1#u64 2#u32 = ok (some (1#u32, 0#u32)) :=
  draw _ (by decide +kernel)

open Lean Meta Simp in
/-- Where a step draws one of these choices, its arguments are evaluated first. A call whose arguments are not known yet stays as it is. -/
simproc_decl samplesAtLeaf (adaptive.samples _ _ _ _) := fun e => do
  let r ← congrDefault e
  if r.expr.hasFVar then return .done r
  for rule in [``first_draw, ``second_draw] do
    let some (_, l, rhs) := (← inferType (mkConst rule)).eq? | continue
    if ← withTransparency .all (isDefEq r.expr l) then return .done (← r.mkEqTrans { expr := rhs, proof? := mkConst rule })
  return .done r
attribute [scoped simproc ↓] samplesAtLeaf

/-- The route of path 1. -/
theorem second_route (h) : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨4#usize⟩ (Array.make 6#usize [0#u64, 4#u64, 11#u64, 5#u64, 0#u64, 0#u64] h).to_slice =
    ok (lit [0#u64, 4#u64, 11#u64, 5#u64]) := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, Array.to_slice, Array.make]
  exact Slice.ext _ _ (by rw [lit_val _ rfl]; simp [Slice.from_val])

open Lean Meta Simp in
simproc_decl otherRoute (core.slice.index.SliceIndexRangeToUsizeSlice.index _ _) := fun e => do
  let rule ← mkConstWithFreshMVarLevels ``second_route
  let (vars, _, type) ← forallMetaTelescope (← inferType rule)
  let some (_, l, rhs) := type.eq? | return .continue
  unless ← withReducibleAndInstances (isDefEq e l) do return .continue
  return .done { expr := ← instantiateMVars rhs, proof? := ← instantiateMVars (mkAppN rule vars) }
attribute [scoped simproc] otherRoute

end DispatchProof.Accept.Adaptive.Whole
