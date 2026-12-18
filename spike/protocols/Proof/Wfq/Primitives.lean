import Proof.Wfq.Funs

namespace WfqProof
open Aeneas.Std Result RustWfq
open RustWfq.num_bigint.biguint.BigUint.Insts
open RustWfq.num_rational.Ratio.Insts

abbrev ratioOrder :=
  CoreCmpPartialOrdRatio CoreCloneClone Num_integerIntegerParseBigIntError

abbrev minimum :=
  scalar.wfq_advance_virtual_time.closure.Insts.CoreOpsFunctionFnOnceTupleShared1RatioBigUintShared2RatioBigUint

/-- The excluded two-input min closure returns the earlier argument on
    ties. This theorem checks only the interface model. -/
theorem min_interface (f g : Rat) :
    minimum.call_once f g = ok (if g ≤ f then g else f) := by
  change ok (min g f) = _
  rw [min_def]

theorem ratio_lt (a b : Rat) :
    core.cmp.PartialOrd.lt.trait_default ratioOrder a b = ok (decide (a < b)) := by
  change (do
    let o ← ok (some (compare a b))
    ok (decide (o = some Ordering.lt))) = _
  simp [compare_lt_iff_lt]

theorem ratio_gt (a b : Rat) :
    core.cmp.impls.PartialOrdShared.gt ratioOrder a b = ok (decide (b < a)) := by
  change (do
    let o ← ok (some (compare a b))
    ok (decide (o = some Ordering.gt))) = _
  simp [compare_gt_iff_gt]

theorem earlier (f : Rat) (g : Option Rat) :
    RustWfq.core.option.Option.map_or minimum g f f = ok (g.elim f (min f)) := by
  cases g with
  | none => rfl
  | some x =>
    change ok (min x f) = ok (min f x)
    rw [min_comm]

theorem zero_value : scalar.zero_rational = ok 0 := by
  simp [scalar.zero_rational, CoreConvertFromU8.from, num_rational.Ratio.from_integer]

end WfqProof
