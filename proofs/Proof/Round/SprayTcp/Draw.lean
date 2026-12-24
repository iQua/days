import Proof.Round.SprayTcp.Names

/-! # The path choices that the sprayed run draws

The host draws a choice for each packet that it admits. The shipped function hashes the seed of the image and the key of the flow. Here its two results are computed, and each step of the run uses them. -/

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live FelProof.Live.Lists
open DispatchProof Model Completion SwitchArm Assembly Start
open HostArm (kindOf pathsOf)
open DispatchProof.Small DispatchProof.Accept

namespace DispatchProof.Accept.SprayTcp.Whole

attribute [local congr] lazy
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

evaluation epochs := spray.cached_epoch_params 26#u64 8877935141253032688#u64 2#u32 0#u64 ⟨0#u64, 0#u32, false, false⟩ using []

/-- The first choice of the sender: the first packet takes path 0. The evaluation of `select_permute` in one go does not end, so it goes part by part. -/
theorem permuted_eq : spray.cached_permute 26#u64 8877935141253032688#u64 2#u32 0#u64 ⟨0#u64, 0#u32, false, false⟩ = ok (0#u32, ⟨0#u64, 0#u32, true, true⟩) := by
  have none' : ¬(2#u32 ≤ 1#u32) := by decide
  have d : UScalar.cast .U64 2#u32 = 2#u64 := by decide
  have quotient : (0#u64 / 2#u64 : Result U64) = ok 0#u64 := by evaluate
  have rest : (0#u64 % 2#u64 : Result U64) = ok 0#u64 := by evaluate
  have word : UScalar.cast .U32 0#u64 = 0#u32 := by decide
  have at' : spray.permute_in_epoch 2#u32 0#u32 true 0#u32 = ok 0#u32 := by evaluate
  have e : spray.cached_epoch_params 26#u64 8877935141253032688#u64 2#u32 0#u64 ⟨0#u64, 0#u32, false, false⟩ = ok ((0#u32, true), ⟨0#u64, 0#u32, true, true⟩) := epochs_eq
  simp only [spray.cached_permute, none', ite_false, lift, bind_ok, d, quotient, rest, word, e, at', Std.uncurry_apply_pair]

theorem drawn_eq : spray.select_permute compiled.seed 8877935141253032688#u64 2#u32 0#u64 ⟨0#u64, 0#u32, false, false⟩ = ok (some (0#u32, 1#u64), ⟨0#u64, 0#u32, true, true⟩) := by
  have seed : compiled.seed = 26#u64 := rfl
  have some' : ¬(2#u32 = 0#u32) := by decide
  have next : U64.checked_add 0#u64 1#u64 = some 1#u64 := by decide
  simp only [seed, spray.select_permute, some', ite_false, lift, bind_ok, next, permuted_eq, Std.uncurry_apply_pair]

/-- The second packet takes path 1. The parameters of the epoch are in the cache now. -/
theorem drawn_next : spray.select_permute compiled.seed 8877935141253032688#u64 2#u32 1#u64 ⟨0#u64, 0#u32, true, true⟩ = ok (some (1#u32, 2#u64), ⟨0#u64, 0#u32, true, true⟩) := by
  have some' : ¬(2#u32 = 0#u32) := by decide
  have next : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  have none' : ¬(2#u32 ≤ 1#u32) := by decide
  have d : UScalar.cast .U64 2#u32 = 2#u64 := by decide
  have quotient : (1#u64 / 2#u64 : Result U64) = ok 0#u64 := by evaluate
  have rest : (1#u64 % 2#u64 : Result U64) = ok 1#u64 := by evaluate
  have word : UScalar.cast .U32 1#u64 = 1#u32 := by decide
  have at' : spray.permute_in_epoch 2#u32 0#u32 true 1#u32 = ok 1#u32 := by evaluate
  simp only [spray.select_permute, spray.cached_permute, spray.cached_epoch_params, none', some', ite_false, ite_true, lift, bind_ok, next, d, quotient, rest, word, at', Std.uncurry_apply_pair]

open Lean Meta Simp in
/-- Where a step draws one of these choices, its arguments are evaluated first. A call whose arguments are not known yet stays as it is. -/
simproc_decl drawnChoice (spray.select_permute _ _ _ _ _) := fun e => do
  let r ← congrDefault e
  if r.expr.hasFVar then return .done r
  for rule in [``drawn_eq, ``drawn_next] do
    let some (_, l, rhs) := (← inferType (mkConst rule)).eq? | continue
    if ← withReducibleAndInstances (isDefEq r.expr l) then return .done (← r.mkEqTrans { expr := rhs, proof? := mkConst rule })
  return .done r
attribute [scoped simproc ↓] drawnChoice

end DispatchProof.Accept.SprayTcp.Whole
