import Proof.Wfq.Representation

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model

/-- Excluded by validate.rs:1149 and 6762–6765. With no work and
    zero total live weight, exact equality selects the next finish. -/
theorem zero_weight_boundary (s : WfqSchedulerState)
    (live : classes s ≠ []) (weightless : total (classes s) = 0) :
    ∃ f, s.virtual_time < f ∧ first (classes s) = some f ∧
      wfq_advance_virtual_time_loop0 s.weights s.virtual_time s.finish_times 0 = ok f := by
  have perm := sorted_perm (classes s)
  have ordered := sorted_pairwise (classes s)
  cases h : sorted (classes s) with
  | nil =>
    rw [h] at perm
    exact (live (List.Perm.eq_nil perm.symm)).elim
  | cons x xs =>
    rw [h] at perm ordered
    have least := (List.pairwise_cons.mp ordered).1
    have next := first_of_perm perm.symm least
    have nearer : s.virtual_time < x.1 := active_strict _ _ _ (perm.mem_iff.mp List.mem_cons_self)
    refine ⟨x.1, nearer, next, ?_⟩
    have scanned := scan_start s.weights s.finish_times s.virtual_time
    unfold classes at weightless next
    rw [weightless, next] at scanned
    rw [busy _ _ _ 0 _ 0 nearer (by simp) scanned]
    simp

theorem zero_rate_boundary (s : WfqSchedulerState) (time rate node : U64)
    (later : s.last_updated_ns.val < time.val) (zero : rate.val = 0)
    (live : classes s ≠ []) (weightless : total (classes s) = 0) :
    advanceTime s time rate = s.virtual_time ∧
    ∃ f, s.virtual_time < f ∧ first (classes s) = some f ∧
      wfq_advance_virtual_time s time rate node = ok (.Ok (), {s with virtual_time := f}) := by
  constructor
  · rw [advance_sorted]
    have empty : work rate.val (time.val - s.last_updated_ns.val) = 0 := by simp [work, zero]
    rw [empty]
    exact drain_zero _ _ fun x hx =>
      (active_strict _ _ x ((sorted_perm (classes s)).mem_iff.mp hx)).le
  · obtain ⟨f, liveTag, firstTag, run⟩ := zero_weight_boundary s live weightless
    refine ⟨f, liveTag, firstTag, ?_⟩
    have h := U64.checked_sub_bv_spec time s.last_updated_ns
    rw [wfq_advance_virtual_time]
    cases result : U64.checked_sub time s.last_updated_ns with
    | none => rw [result] at h; exact (not_lt_of_ge later.le h).elim
    | some delta =>
      rw [result] at h
      have nonzero : delta ≠ 0#u64 := by
        rw [ne_eq, UScalar.eq_equiv, h.2.1, show (0#u64).val = 0 from rfl]
        exact (Nat.sub_pos_of_lt later).ne'
      simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
      simp [nonzero, num_bigint.biguint.BigUint.Insts.CoreConvertFromU64.from,
        num_bigint.biguint.BigUint.Insts.CoreOpsArithMulBigUintBigUint.mul,
        num_rational.Ratio.new, zero, run]

/-- Exact domain of successful equality, including malformed weights and
    rates. Either positivity constraint from validation suffices for progress. -/
theorem advance_iff (s : WfqSchedulerState) (time rate node : U64) :
    wfq_advance_virtual_time s time rate node =
      ok (.Ok (), {s with virtual_time := advanceTime s time rate}) ↔
      s.last_updated_ns.val ≤ time.val ∧ Progress s time rate := by
  constructor
  · intro run
    have monotone : s.last_updated_ns.val ≤ time.val := by
      by_contra h
      rw [advance_backwards s time rate node (lt_of_not_ge h)] at run
      simp at run
    refine ⟨monotone, ?_⟩
    by_cases same : time.val = s.last_updated_ns.val
    · exact .inl same
    right
    by_cases pos : 0 < rate.val
    · exact .inl pos
    right
    intro live
    by_contra noWeight
    obtain ⟨plain, f, above, _, actual⟩ := zero_rate_boundary s time rate node
      (by omega) (by omega) live (by omega)
    rw [actual, plain] at run
    have bad : f = s.virtual_time := by simpa using run
    exact above.ne bad.symm
  · rintro ⟨monotone, progress⟩
    exact advance_refines s time rate node monotone progress

end WfqProof
