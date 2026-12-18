import Proof.Wfq.Advance

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model

/-- The mathematical values of Ratio<BigUint>, independently of common factors. -/
def Representable (q : Rat) : Prop := ∃ n d : Nat, 0 < d ∧ q = (n : Rat) / d

def Unsigned (s : WfqSchedulerState) : Prop :=
  Representable s.virtual_time ∧
  (∀ f ∈ s.finish_times.val, Representable f) ∧
  (∀ p ∈ s.packet_finish_times, Representable p.2)

theorem representable_iff (q : Rat) : Representable q ↔ 0 ≤ q := by
  constructor
  · rintro ⟨n, d, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro q0
    refine ⟨q.num.toNat, q.den, q.den_pos, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr q0), Rat.num_div_den]

theorem drain_mono (xs : List Class) (v service : Rat)
    (sorted : xs.Pairwise (fun x y => x.1 ≤ y.1))
    (future : ∀ x ∈ xs, v ≤ x.1) (nonneg : 0 ≤ service) :
    v ≤ drain xs v service := by
  induction xs generalizing v service with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨f, w⟩ := x
    rw [drain]
    split
    · exact le_add_of_nonneg_right (div_nonneg nonneg (Nat.cast_nonneg _))
    · rename_i gt
      obtain ⟨next, rest⟩ := List.pairwise_cons.mp sorted
      exact le_trans (future _ List.mem_cons_self)
        (ih f _ rest next (sub_nonneg.mpr (le_of_not_ge gt)))

theorem advance_mono (s : WfqSchedulerState) (time rate : U64) :
    s.virtual_time ≤ advanceTime s time rate := by
  rw [advance_sorted]
  refine drain_mono _ _ _ (sorted_pairwise _) ?_ (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  intro x hx
  exact (active_strict _ _ _ ((sorted_perm (classes s)).mem_iff.mp hx)).le

theorem advance_unsigned (s : WfqSchedulerState) (time rate : U64) (valid : Unsigned s) :
    Unsigned {s with virtual_time := advanceTime s time rate} := by
  exact ⟨(representable_iff _).mpr
    (((representable_iff _).mp valid.1).trans (advance_mono s time rate)), valid.2⟩

theorem positive_weights_progress (s : WfqSchedulerState) (time rate : U64)
    (pos : ∀ w ∈ s.weights.val, 0 < w.val) : Progress s time rate := by
  right; right
  intro nonempty
  cases h : classes s with
  | nil => exact (nonempty h).elim
  | cons x xs =>
    obtain ⟨f, w⟩ := x
    have mem : (f, w) ∈ classes s := by rw [h]; exact List.mem_cons_self
    have zipped : (f, w) ∈ s.finish_times.val.zip (s.weights.val.map UScalar.val) :=
      (List.mem_filter.mp mem).1
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.of_mem_zip zipped).2
    rw [total_cons]
    exact Nat.add_pos_left (pos k hk) _

theorem positive_advance_refines (s : WfqSchedulerState) (time rate node : U64)
    (monotone : s.last_updated_ns.val ≤ time.val) (ratePos : 0 < rate.val) (valid : Unsigned s) :
    let next := {s with virtual_time := advanceTime s time rate}
    wfq_advance_virtual_time s time rate node = ok (.Ok (), next) ∧ Unsigned next := by
  exact ⟨advance_refines s time rate node monotone (.inr (.inl ratePos)),
    advance_unsigned s time rate valid⟩

end WfqProof
