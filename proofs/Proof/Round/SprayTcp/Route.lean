import Proof.Round.SprayTcp.Names

/-! # The route of the first packet

The code writes the links of a path into an array of six places and reads its first four. The evaluation has no rule for this range. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The route of path 0. -/
theorem first_route (h) : core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨4#usize⟩ (Array.make 6#usize [0#u64, 3#u64, 9#u64, 5#u64, 0#u64, 0#u64] h).to_slice =
    ok (lit [0#u64, 3#u64, 9#u64, 5#u64]) := by
  have long : (Array.make 6#usize [0#u64, 3#u64, 9#u64, 5#u64, 0#u64, 0#u64] h).to_slice.val = [0#u64, 3#u64, 9#u64, 5#u64, 0#u64, 0#u64] := rfl
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp only [Slice.length, long]
  simp
  exact Slice.ext _ _ (by rw [lit_val _ rfl]; simp [Slice.from_val])

open Lean Meta Simp in
simproc_decl routeRead (core.slice.index.SliceIndexRangeToUsizeSlice.index _ _) := fun e => do
  let rule ← mkConstWithFreshMVarLevels ``first_route
  let (vars, _, type) ← forallMetaTelescope (← inferType rule)
  let some (_, l, rhs) := type.eq? | return .continue
  unless ← withReducibleAndInstances (isDefEq e l) do return .continue
  return .done { expr := ← instantiateMVars rhs, proof? := ← instantiateMVars (mkAppN rule vars) }
attribute [scoped simproc] routeRead

end DispatchProof.Accept.SprayTcp.Whole
