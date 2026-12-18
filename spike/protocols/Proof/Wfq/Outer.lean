import Proof.Wfq.Frontier

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar

private theorem begin_scan (ws : Weights) (fs : Finishes) :
    core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Rat)
      (SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter U64 alloc.alloc.Global)
      ⟨alloc.vec.Vec.deref fs, 0⟩ ws = ok (start ws fs) := by
  simp [core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default, SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
    core.slice.Slice.iter, start]

theorem idle (ws : Weights) (fs : Finishes) (v service : Rat)
    (empty : active v (records ws fs) = []) :
    wfq_advance_virtual_time_loop0 ws v fs service = ok v := by
  have done := scan_start ws fs v
  rw [empty] at done
  rw [wfq_advance_virtual_time_loop0]
  simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU8.from,
    show (0#u8).val = 0 from rfl, core.slice.Slice.iter, bind_ok, begin_scan, done]
  rfl

/-- A step with the active minimum. The checked subtraction is only
    reached for an active tag, and the division only at nonzero weight. -/
theorem busy (ws : Weights) (fs : Finishes) (v service finish : Rat) (weight : Nat)
    (live : v < finish) (positive : service < (finish - v) * (weight : Rat) → 0 < weight)
    (scan : wfq_advance_virtual_time_loop0_loop0 (start ws fs) v 0 none = ok (weight, some finish)) :
    wfq_advance_virtual_time_loop0 ws v fs service =
      let cost := (finish - v) * (weight : Rat)
      if service < cost then ok (v + service / (weight : Rat))
      else if service = cost then ok finish
      else wfq_advance_virtual_time_loop0 ws finish fs (service - cost) := by
  rw [wfq_advance_virtual_time_loop0]
  simp only [num_bigint.biguint.BigUint.Insts.CoreConvertFromU8.from,
    show (0#u8).val = 0 from rfl, core.slice.Slice.iter, bind_ok, begin_scan, scan,
    SharedARatio.Insts.CoreOpsArithSubSharedBRatioRatio.sub,
    num_rational.Ratio.Insts.CoreOpsArithMulSharedATRatio.mul, ratio_lt, decide_eq_true_eq,
    num_rational.Ratio.Insts.CoreOpsArithDivTRatio.div,
    num_rational.Ratio.Insts.CoreOpsArithAddAssignRatio.add_assign,
    core.clone.Clone.clone_from.default, num_rational.Ratio.Insts.CoreCloneClone.clone,
    num_rational.Ratio.Insts.CoreCmpPartialEqRatio.eq,
    num_rational.Ratio.Insts.CoreOpsArithSubAssignRatio.sub_assign]
  by_cases low : service < (finish - v) * (weight : Rat)
  · simp [live.le, low, (positive low).ne']
  · simp [live.le, low, le_of_not_gt low]

/-- At exact exhaustion an equivalent division lands on the finish tag. -/
theorem busy_le (ws : Weights) (fs : Finishes) (v service finish : Rat) (weight : Nat)
    (live : v < finish) (positive : 0 < weight)
    (scan : wfq_advance_virtual_time_loop0_loop0 (start ws fs) v 0 none = ok (weight, some finish)) :
    wfq_advance_virtual_time_loop0 ws v fs service =
      let cost := (finish - v) * (weight : Rat)
      if service ≤ cost then ok (v + service / (weight : Rat))
      else wfq_advance_virtual_time_loop0 ws finish fs (service - cost) := by
  rw [busy ws fs v service finish weight live (fun _ => positive) scan]
  rcases lt_trichotomy service ((finish - v) * (weight : Rat)) with less | eq | more
  · simp [less, less.le]
  · have nz : (weight : Rat) ≠ 0 := by exact_mod_cast positive.ne'
    simp [eq, mul_div_cancel_right₀ _ nz]
  · simp [not_lt.mpr more.le, ne_of_gt more, not_le.mpr more]

end WfqProof
