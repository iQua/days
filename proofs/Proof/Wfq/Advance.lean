import Proof.Wfq.Frontier

/-! The implementation rescans the full class array at each fluid event.
The reference consumes sorted departures one by one. Classes tied at a
departure all become inactive in the same scan. -/

namespace WfqProof

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics

variable {A T : Type} {a : wfq.Arithmetic A} {s : State T}

abbrev rates (s : State T) := alloc.vec.Vec.deref s.weights
abbrev ends (s : State T) := alloc.vec.Vec.deref s.finish_times

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

private def Future (s : State T) (v : Rat) (xs : List Class) : Prop :=
  (active v (records (rates s) (ends s))).Perm (active v xs)

private theorem future_tail (s : State T) (v f : Rat) (w : Nat) (xs : List Class)
    (le : v ≤ f) (p : Future s v ((f,w) :: xs)) : Future s f xs := by
  have result : (active f (active v (records (rates s) (ends s)))).Perm
      (active f (active v ((f,w) :: xs))) := List.Perm.filter _ p
  rw [active_after le, active_after le] at result
  simpa [Future, active] using result

private theorem first (ex : Exact a) (valid : Valid s) {v : Q} (time : Good v)
    (x : Class) (xs : List Class) (live : rat v < x.1)
    (least : ∀ y ∈ xs, x.1 ≤ y.1) (future : Future s (rat v) (x :: xs)) :
    ∃ n i f, wfq.frontier a (rates s) (ends s) v = ok (n, some i) ∧
      nat n = total (x :: xs) ∧ 0 < nat n ∧ (ends s).val[i.val]? = some f ∧
      Good f ∧ rat f = x.1 := by
  have lower : ∀ y ∈ x :: xs, x.1 ≤ y.1 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact le_rfl
    · exact least y mem
  have allLive : active (rat v) (x :: xs) = x :: xs :=
    List.filter_eq_self.mpr fun y hy => decide_eq_true (live.trans_le (lower y hy))
  unfold Future at future
  rw [allLive] at future
  have member := future.mem_iff.mpr List.mem_cons_self
  have positive : 0 < x.2 := by
    have raw := (List.mem_filter.mp member).1
    have found := List.of_mem_zip raw
    obtain ⟨w, hw, eq⟩ := List.mem_map.mp found.2
    rw [← eq]
    exact valid.positive w (by simpa only [rates, deref_val] using hw)
  obtain ⟨n, k, run, sum, minK⟩ :=
    frontier_refines ex (rates s) (ends s)
      (by simpa only [ends, rates, deref_val] using valid.finishes)
      (by simpa only [ends, deref_val] using valid.good) time
  cases k with
  | none =>
    change active _ _ = [] at minK
    rw [minK] at member
    contradiction
  | some i =>
    obtain ⟨f, bound, good, ⟨w, mem⟩, first⟩ := minK
    rw [total_perm future] at sum
    refine ⟨n, i, f, run, sum, ?_, bound, good,
      le_antisymm (first x member) (lower _ (future.mem_iff.mp mem))⟩
    rw [sum, total_cons]
    omega

/-- Each division uses the sum of a nonempty set of positive weights.
Both subtractions are reached only after establishing their bounds. -/
private theorem integrate (ex : Exact a) (valid : Valid s) (v service : Q)
    (tv : Good v) (workOk : Good service) (xs : List Class)
    (order : xs.Pairwise (fun x y => x.1 ≤ y.1)) (future : Future s (rat v) xs)
    (lower : ∀ x ∈ xs, rat v ≤ x.1)
    (progress : 0 < rat service ∨ ∀ x ∈ xs, rat v < x.1) :
    Represents (wfq.advance_loop a (rates s) (ends s) v service)
      (drain xs (rat v) (rat service)) := by
  induction xs generalizing v service with
  | nil =>
    have empty : active (rat v) (records (rates s) (ends s)) = [] :=
      List.Perm.eq_nil future
    obtain ⟨n, k, scan, _, minK⟩ :=
      frontier_refines ex (rates s) (ends s)
        (by simpa only [ends, rates, deref_val] using valid.finishes)
        (by simpa only [ends, deref_val] using valid.good) tv
    rw [empty] at minK
    have eq : k = none := by
      cases k with
      | none => rfl
      | some i => simp [Minimum] at minK
    rw [wfq.advance_loop.eq_def, scan, eq]
    exact ⟨v, by simp [uncurry], tv, rfl⟩
  | cons x xs ih =>
    obtain ⟨f,w⟩ := x
    obtain ⟨least, ordered⟩ := List.pairwise_cons.mp order
    have le : rat v ≤ f := lower _ List.mem_cons_self
    have rest := future_tail s _ f w xs le future
    rw [drain]
    rcases le.eq_or_lt with eq | live
    · have pos := progress.resolve_right fun h => eq.not_lt (h _ List.mem_cons_self)
      have again := ih v service tv workOk ordered (by rw [eq]; exact rest)
        (fun y hy => eq.le.trans (least y hy)) (.inl pos)
      simpa [eq, not_le.mpr pos] using again
    obtain ⟨n, i, r, scan, sum, positive, bound, gr, value⟩ :=
      first ex valid tv (f,w) xs live least future
    change rat r = f at value
    obtain ⟨d, sub, gd, dv⟩ := ex.sub gr tv (by rw [value]; exact live.le)
    obtain ⟨cost, mul, gc, cv⟩ := ex.mul gd n
    rw [dv, value, sum] at cv
    rw [wfq.advance_loop.eq_def]
    simp only [scan, bind_ok, uncurry, read_slice bound, sub, mul, ex.less workOk gc,
      decide_eq_true_eq, ex.copy, ex.equal workOk gc]
    rcases lt_trichotomy (rat service) (rat cost) with low | equal | high
    · obtain ⟨q, div, gq, qv⟩ := ex.div workOk positive
      have add := ex.add tv gq
      rw [qv, sum] at add
      rw [ite_eq_left low, div, bind_ok, ← cv, ite_eq_left low.le]
      exact add
    · have nz : (total ((f,w) :: xs) : Rat) ≠ 0 := by
        rw [← sum]
        exact_mod_cast positive.ne'
      refine ⟨r, by simp [equal], gr, ?_⟩
      simp [equal, cv, value, mul_div_cancel_right₀ _ nz]
    · obtain ⟨t, subtract, gt, tv'⟩ := ex.sub workOk gc high.le
      have again := ih r t gr gt ordered (by rw [value]; exact rest)
        (by rw [value]; exact least) (.inl (by rw [tv']; exact sub_pos.mpr high))
      rw [tv', value] at again
      simpa only [not_lt.mpr high.le, ne_of_gt high, ite_false, subtract, bind_ok,
        ← cv, not_le.mpr high] using again

private theorem run_clock (ex : Exact a) (valid : Valid s) {service : Q} (good : Good service) :
    Represents (wfq.advance_loop a (rates s) (ends s) s.virtual_time service)
      (drain (sorted (active (clock s).virtualTime ((clock s).finishTimes.zip (weights s))))
        (clock s).virtualTime (rat service)) := by
  let v := rat s.virtual_time
  let xs := active v (records (rates s) (ends s))
  have perm := (sorted_perm xs).symm
  have future : Future s v (sorted xs) := by
    have h : (active v xs).Perm (active v (sorted xs)) := perm.filter _
    unfold xs at h
    rw [active_after le_rfl] at h
    exact h
  have strict : ∀ x ∈ sorted xs, v < x.1 := fun x mem =>
    active_strict v _ _ (perm.mem_iff.mpr mem)
  have run := integrate ex valid _ service valid.time good (sorted xs) (sorted_pairwise xs)
    future (fun x h => (strict x h).le) (.inr strict)
  simpa only [xs, v, records, ends, rates, deref_val, weights, clock] using run

/-- Advancing from any admitted checkpoint implements the LeanGuard
clock exactly. Elapsed nanoseconds and bit rate are multiplied in ℕ. -/
theorem advance_refines (ex : Exact a) (valid : Valid s) (now rate : U64) (node : NodeId)
    (monotone : s.last_updated_ns.val ≤ now.val) :
    ∃ v, wfq.advance a (rates s) (ends s) s.virtual_time s.last_updated_ns now rate node =
      ok (.Ok (), v) ∧ Good v ∧ rat v = Wfq.advance rate.val (weights s) (clock s) now.val := by
  have h := U64.checked_sub_bv_spec now s.last_updated_ns
  rw [wfq.advance, reference_advance]
  cases result : U64.checked_sub now s.last_updated_ns with
  | none => rw [result] at h; exact (not_lt_of_ge monotone h).elim
  | some delta =>
    rw [result] at h
    have elapsed := h.2.1
    simp only [lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
    by_cases zero : delta = 0#u64
    · refine ⟨s.virtual_time, by simp [zero], valid.time, ?_⟩
      have e : now.val - (clock s).lastUpdatedNs = 0 := by
        change now.val - s.last_updated_ns.val = 0
        rw [← elapsed, zero]; rfl
      rw [e, show work rate.val 0 = 0 by simp [work], drain_zero]
      · rfl
      intro x member
      exact (active_strict _ _ x ((sorted_perm _).mem_iff.mp member)).le
    · obtain ⟨w, make, gw, value⟩ := ex.fraction delta rate 1000000000#u64 (by decide)
      obtain ⟨v, run, okv, eq⟩ := run_clock ex valid gw
      refine ⟨v, ?_, okv, ?_⟩
      · rw [ite_eq_right zero, make]
        simp [run]
      rw [eq, value, elapsed]
      rfl

end WfqProof
