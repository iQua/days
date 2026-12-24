import Proof.Roce.Window
import Proof.Words
import Proof.Roce.Spec

namespace RoceProof

open Aeneas Aeneas.Std Result Protocols RustTime.validate RustTime.image
open LeanGuard.Days.Roce

def tickCount (start stop interval : Nat) : Nat :=
  if stop < start ∨ interval = 0 then 0 else (stop - start) / interval + 1

theorem count_slots (start stop period : Nat) :
    tickCount start stop period = RoceSpec.slots start stop period := by
  unfold tickCount RoceSpec.slots
  split_ifs <;> omega

/-- Both endpoints are included. Widening before addition is essential
    when the unit grid spans all 2^64 possible timestamps. -/
theorem ticks_from_refines (start stop interval : U64) :
    ∃ n, ticks_from start stop interval = ok n ∧
      n.val = tickCount start.val stop.val interval.val := by
  simp only [ticks_from, tickCount, gt_iff_lt, UScalar.lt_equiv,
    UScalar.eq_equiv, show (0#u64).val = 0 by rfl]
  by_cases empty : stop.val < start.val
  · simp [empty]
  by_cases hz : interval.val = 0
  · simp [hz, empty]
  obtain ⟨diff, hd, vd, _⟩ := success (U64.sub_spec (x := stop) (y := start)
    (Nat.le_of_not_lt empty))
  obtain ⟨q, hq, vq⟩ := success (U64.div_spec diff hz)
  obtain ⟨n, hn, vn⟩ := success (U128.add_spec
    (x := core.convert.num.FromU128U64.from q) (y := 1#u128) (by
      rw [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
      change q.val + 1 ≤ _
      have := U64.le_max q
      omega))
  simp [empty, hz, hd, hq, hn, lift, vn, vq, vd]

end RoceProof
