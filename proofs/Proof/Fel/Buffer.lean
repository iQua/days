import Proof.Fel.Buckets

/-! # Large-bucket in-place compaction

The destination may be chosen by any capacity policy. Each retained event
is written into the already scanned prefix or its own slot, and each other
event is scattered separately. The final truncate keeps exactly the selected
subsequence. The small-buffer path needs no compaction.
-/

namespace FelProof

open DaysExecutor

/-- Read from the mutating buffer itself. A failed bound check has no
    result, so the success theorem includes safety of both indices. -/
def compact (keep : Event → Bool) (buf : List Event) (read write : Nat) :
    Nat → Option (List Event)
  | 0 => if write ≤ buf.length then some (buf.take write) else none
  | n + 1 =>
    match buf[read]? with
    | none => none
    | some a =>
      if keep a then
        if write < buf.length then compact keep (buf.set write a) (read+1) (write+1) n
        else none
      else compact keep buf (read+1) write n

theorem compact_spec (keep : Event → Bool) (buf : List Event) (read write n : Nat)
    (behind : write ≤ read) (len : read + n = buf.length) :
    compact keep buf read write n =
      some (buf.take write ++ (buf.drop read).filter keep) := by
  induction n generalizing buf read write with
  | zero =>
    have eq : read = buf.length := by omega
    simp [compact, eq, show write ≤ buf.length by omega]
  | succ n ih =>
    have hr : read < buf.length := by omega
    have hw : write < buf.length := by omega
    rw [compact, List.getElem?_eq_getElem hr, List.drop_eq_getElem_cons hr]
    by_cases yes : keep buf[read] = true
    · simp only [yes, ↓reduceIte, hw, List.filter_cons]
      rw [ih _ _ _ (by omega) (by rw [List.length_set]; omega),
        List.drop_set_of_lt (by omega : write < read + 1), List.take_add_one,
        List.take_set_of_le le_rfl]
      simp [hw]
    · simp only [List.filter_cons, yes, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ (by omega) (by omega)

theorem compact_keeps (keep : Event → Bool) (buf : List Event) :
    compact keep buf 0 0 buf.length = some (buf.filter keep) := by
  simpa using compact_spec keep buf 0 0 buf.length le_rfl (Nat.zero_add _)

/-- Reuse one of the strictly lower destinations in the old allocation.
    It need not be the largest for correctness. -/
def keepAt (t dst : Nat) (e : Event) : Bool :=
  decide (e.key.timeNs ≠ t ∧ bucket t e.key.timeNs = dst)

theorem compact_pull {q : Layout} {p : List Event} {b t : Nat}
    (r : Rep q p) (emptyHeap : q.heap = []) (m : First q.later b t)
    (safe : ∀ e ∈ q.timers, t ≤ e.key.timeNs) (dst : Nat) :
    let buf := bin q.later b
    let keep := keepAt t dst
    ∃ kept, compact keep buf 0 0 buf.length = some kept ∧
      (∀ e ∈ kept, t < e.key.timeNs ∧ bucket t e.key.timeNs = dst ∧ dst < b) ∧
      let next := scatter (reset q b t) (kept ++ buf.filter (fun e => !(keep e)))
      Rep next p ∧ next.floor = some t ∧ next.heap ≠ [] := by
  refine ⟨_, compact_keeps _ _, ?_, pull_permutation r emptyHeap m _ (List.filter_append_perm ..) safe⟩
  intro e he
  obtain ⟨mem, hit⟩ := List.mem_filter.mp he
  obtain ⟨later, low⟩ := (m.destination r.toShape e mem).resolve_left (of_decide_eq_true hit).1
  exact ⟨later, (of_decide_eq_true hit).2, (of_decide_eq_true hit).2 ▸ low⟩

end FelProof
