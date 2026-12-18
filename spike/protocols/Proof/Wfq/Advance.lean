import Proof.Wfq.Integrate

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model
open LeanGuard.Days.Semantics

def clockState (s : WfqSchedulerState) : Wfq.State :=
  ⟨s.virtual_time, s.last_updated_ns.val, s.finish_times.val, s.active_packets.val.map UScalar.val⟩

def classes (s : WfqSchedulerState) :=
  active s.virtual_time (records s.weights s.finish_times)

def advanceTime (s : WfqSchedulerState) (time rate : U64) :=
  Wfq.advance rate.val (s.weights.val.map UScalar.val) (clockState s) time.val

/-- Only a positive elapsed interval with zero rate and some live classes
    needs a weight premise. Valid configurations have positive link rates. -/
def Progress (s : WfqSchedulerState) (time rate : U64) : Prop :=
  time.val = s.last_updated_ns.val ∨ 0 < rate.val ∨ (classes s ≠ [] → 0 < total (classes s))

theorem advance_sorted (s : WfqSchedulerState) (time rate : U64) :
    advanceTime s time rate = drain (sorted (classes s)) s.virtual_time
      (work rate.val (time.val - s.last_updated_ns.val)) := by
  exact reference_advance rate.val _ (clockState s) time.val

private theorem active_sorted (s : WfqSchedulerState) :
    ∀ x ∈ sorted (classes s), s.virtual_time < x.1 := by
  intro x hx
  exact active_strict _ _ x ((sorted_perm (classes s)).mem_iff.mp hx)

theorem now (s : WfqSchedulerState) (time rate : U64) (same : time.val = s.last_updated_ns.val) :
    advanceTime s time rate = s.virtual_time := by
  rw [advance_sorted]
  have zero : work rate.val (time.val - s.last_updated_ns.val) = 0 := by simp [work, same]
  rw [zero]
  exact drain_zero _ _ fun x hx => (active_sorted s x hx).le

theorem advance_loop (s : WfqSchedulerState) (time rate : U64)
    (later : s.last_updated_ns.val < time.val) (progress : Progress s time rate) :
    wfq_advance_virtual_time_loop0 s.weights s.virtual_time s.finish_times
      (work rate.val (time.val - s.last_updated_ns.val)) = ok (advanceTime s time rate) := by
  rw [advance_sorted]
  refine integrate _ _ _ _ _ (sorted_pairwise _) (future_sorted _ _ _)
    (fun x hx => (active_sorted s x hx).le) ?_
  intro nonempty
  rcases progress with same | ratePos | positive
  · exact (later.ne' same).elim
  · left
    have elapsed : 0 < time.val - s.last_updated_ns.val := Nat.sub_pos_of_lt later
    unfold work
    exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos elapsed ratePos)) (by norm_num)
  · right
    refine ⟨?_, active_sorted s⟩
    rw [total_perm (sorted_perm _)]
    exact positive fun empty => nonempty (List.Perm.eq_nil (by rw [← empty]; exact sorted_perm _))

/-- The translated advance changes the virtual value only. It leaves
    timestamp commitment to the enqueue or completion caller. -/
theorem advance_refines (s : WfqSchedulerState) (time rate node : U64)
    (monotone : s.last_updated_ns.val ≤ time.val) (progress : Progress s time rate) :
    wfq_advance_virtual_time s time rate node =
      ok (.Ok (), {s with virtual_time := advanceTime s time rate}) := by
  have h := U64.checked_sub_bv_spec time s.last_updated_ns
  rw [wfq_advance_virtual_time]
  cases result : U64.checked_sub time s.last_updated_ns with
  | none => rw [result] at h; exact (not_lt_of_ge monotone h).elim
  | some delta =>
    rw [result] at h
    have val := h.2.1
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    rcases monotone.eq_or_lt with eq | later
    · have zero : delta = 0#u64 := by rw [UScalar.eq_equiv, val, eq]; simp
      simp [zero, now s time rate eq.symm]
    · have nonzero : delta ≠ 0#u64 := by
        rw [ne_eq, UScalar.eq_equiv, val, show (0#u64).val = 0 from rfl]
        exact (Nat.sub_pos_of_lt later).ne'
      have run := advance_loop s time rate later progress
      simp only [work, Nat.cast_mul] at run
      simp [nonzero, num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from,
        num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul,
        num_rational.Ratio.new, val, run]

theorem advance_backwards (s : WfqSchedulerState) (time rate node : U64)
    (early : time.val < s.last_updated_ns.val) :
    wfq_advance_virtual_time s time rate node =
      ok (.Err (.NonMonotoneWfqTime node s.last_updated_ns time), s) := by
  have h := U64.checked_sub_bv_spec time s.last_updated_ns
  rw [wfq_advance_virtual_time]
  cases result : U64.checked_sub time s.last_updated_ns with
  | none =>
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp [core.convert.FromSame.from]
  | some delta =>
    rw [result] at h
    exact (not_lt_of_ge h.1 early).elim

end WfqProof
