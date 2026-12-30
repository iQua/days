import Proof.Time.Funs
import Proof.Words

/-! A join can also contain keys from another connection. The receiver and sender
windows must occur in order amongst those keys. The scan does not rely on sorting. -/

namespace StageProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image
open RustTime.validate.rendezvous

abbrev Id := event.FlowId
abbrev Table := Slice Id

def keys (joins : Table) : StagePredecessors → List Id
  | .None => []
  | .One k => [k]
  | .Join a n => joins.val.slice a.val (a.val + n.val)

def Fits (joins : Table) : StagePredecessors → Prop
  | .Join a n => a.val + n.val ≤ joins.val.length
  | _ => True

/-- The suffix ending at the task in question, bounded by the number of slots. -/
def lastWindow (xs : List Id) (width : Nat) := xs.drop (xs.length - width)

private theorem suffix (x : Table) (i j : Usize) (a : Id) (lt : i.val < x.val.length)
    (at_i : a = x.val[i.val]) (step : j.val = i.val + 1) :
    x.val.drop i.val = a :: x.val.drop j.val := by
  rw [step, List.drop_eq_getElem_cons lt, at_i]

private theorem advance (x : Table) (i : Usize) (lt : i.val < x.val.length) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  exact success (Usize.add_spec (x := i) (y := 1#usize) (by
    have := x.property
    change i.val + 1 ≤ Usize.max
    omega))

/-- A successful scan consumes exactly a subsequence of the remaining join.
Matching the first equal key never discards a possible match. -/
theorem scan (tasks run : Table) (n i : Usize)
    (hn : n.val ≤ tasks.val.length) (hi : i.val ≤ run.val.length) :
    ∃ out, covers_loop1 tasks n run i = ok out ∧
      (out = Slice.len tasks ↔ (tasks.val.drop n.val).Sublist (run.val.drop i.val)) := by
  rw [covers_loop1.eq_def]
  by_cases hr : i.val < run.val.length
  · have ir : i < Slice.len run := by simpa [Slice.len] using hr
    simp only [ir, ite_true]
    by_cases ht : n.val < tasks.val.length
    · have nt : n < Slice.len tasks := by simpa [Slice.len] using ht
      obtain ⟨a, ha, av⟩ := success (Slice.index_usize_spec run i hr)
      obtain ⟨b, hb, bv⟩ := success (Slice.index_usize_spec tasks n ht)
      obtain ⟨j, hj, jv⟩ := advance run i hr
      obtain ⟨m, hm, mv⟩ := advance tasks n ht
      have left := suffix tasks n m b ht bv mv
      have right := suffix run i j a hr av jv
      simp only [nt, ite_true, ha, hb, bind_ok]
      by_cases eq : a = b
      · obtain ⟨out, ho, hv⟩ := scan tasks run m j (by omega) (by omega)
        refine ⟨out, by simp only [eq, ite_true, hm, hj, bind_ok, ho], ?_⟩
        rw [hv, left, right, eq, List.cons_sublist_cons]
      · obtain ⟨out, ho, hv⟩ := scan tasks run n j hn (by omega)
        refine ⟨out, by simp only [eq, ite_false, hj, bind_ok, ho], ?_⟩
        rw [hv, left, right, List.cons_sublist_cons']
        simp [Ne.symm eq]
    · have finished : n = Slice.len tasks := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len]; omega
      exact ⟨n, by simp [finished], by simp [finished, Slice.len]⟩
  · have finished : i = Slice.len run := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len]; omega
    refine ⟨n, by simp [finished], ?_⟩
    rw [UScalar.eq_equiv]
    simp [finished, Slice.len]
    omega
termination_by run.val.length - i.val
decreasing_by all_goals omega

private theorem read_join (joins : Table) (first count : U32)
    (fits : first.val + count.val ≤ joins.val.length) :
    ∃ run, StagePredecessors.join_run (.Join first count) joins = ok run ∧
      run.val = keys joins (.Join first count) := by
  let a := UScalar.cast .Usize first
  let b := UScalar.cast .Usize count
  have av : a.val = first.val := U32.cast_Usize_val_eq first
  have bv : b.val = count.val := U32.cast_Usize_val_eq count
  obtain ⟨stop, add, sv⟩ := success (Usize.add_spec (x := a) (y := b)
    (by have := joins.property; omega))
  have bound : stop ≤ Slice.len joins := by rw [UScalar.le_equiv]; simp [Slice.len]; omega
  obtain ⟨run, hr, rv, -⟩ := success (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := a, «end» := stop } joins (by simp [UScalar.le_equiv]; omega)
    (by simp [Slice.length]; omega))
  refine ⟨run, ?_, ?_⟩
  · simp only [StagePredecessors.join_run, lift, bind_ok, core.slice.index.Slice.index]
    rw [add, bind_ok, ite_eq_left bound]
    exact hr
  · simpa only [keys, sv, av, bv] using rv

private theorem start_val (n w : Usize) :
    (core.num.Usize.saturating_sub n w).val = n.val - w.val := by
  have hn := n.hBounds
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max] at *
  apply Nat.mod_eq_of_lt
  omega

/-- An inline key and a stored run implement the same test. Extra keys are
allowed, but none of the last `width` tasks may be omitted or reordered. -/
theorem covers_spec (p : StagePredecessors) (joins tasks : Table) (width : Usize)
    (fits : Fits joins p) (positive : 0 < width.val) (someTask : 0 < tasks.val.length) :
    ∃ b, covers p joins tasks width = ok b ∧
      (b = true ↔ (lastWindow tasks.val width.val).Sublist (keys joins p)) := by
  let n := core.num.Usize.saturating_sub (Slice.len tasks) width
  have defn : core.num.Usize.saturating_sub (Slice.len tasks) width = n := rfl
  have nv : n.val = tasks.val.length - width.val := start_val (Slice.len tasks) width
  have nt : n.val < tasks.val.length := by omega
  have step := List.drop_eq_getElem_cons (l := tasks.val) nt
  have tail : lastWindow tasks.val width.val =
      tasks.val[n.val] :: tasks.val.drop (n.val + 1) := by
    unfold lastWindow; rw [← nv, step]
  cases p with
  | None =>
    have start : covers_loop0 tasks n (Array.to_slice (Std.Array.empty Id)) 0#usize = ok n := by
      rw [covers_loop0.eq_def]
      simp [Slice.len, Std.Array.empty]
    have ne : n ≠ Slice.len tasks := by rw [Ne, UScalar.eq_equiv]; simp [Slice.len]; omega
    refine ⟨false, ?_, by simp [keys, tail]; exact nt⟩
    simp only [covers, lift, bind_ok, defn, StagePredecessors.join_run, start]
    simp [ne]
  | One key =>
    obtain ⟨next, add, nextVal⟩ := advance tasks n nt
    obtain ⟨v, idx, value⟩ := success (Slice.index_usize_spec tasks n nt)
    simp only [covers, lift, bind_ok, defn, add, idx]
    by_cases atEnd : next = Slice.len tasks
    · have en : n.val + 1 = tasks.val.length := by
        rw [← nextVal, atEnd]; rfl
      refine ⟨decide (v = key), by simp only [atEnd, ite_true], ?_⟩
      simp [keys, tail, en, value]
    · have more : n.val + 1 < tasks.val.length := by
        rw [UScalar.eq_equiv] at atEnd
        simp [Slice.len] at atEnd
        omega
      rw [ite_eq_right atEnd]
      refine ⟨false, rfl, ?_⟩
      rw [tail, List.drop_eq_getElem_cons more]
      simp only [keys, Bool.false_eq_true, false_iff]
      intro h
      have := h.length_le
      simp at this; omega
  | Join a k =>
    obtain ⟨run, fetch, vals⟩ := read_join joins a k fits
    obtain ⟨out, exec, result⟩ := scan tasks run n 0#usize (by omega) (by simp)
    refine ⟨_, by simp only [covers, lift, bind_ok, defn, fetch, exec]; rfl, ?_⟩
    simpa [lastWindow, nv, vals] using result

end StageProof.Window
