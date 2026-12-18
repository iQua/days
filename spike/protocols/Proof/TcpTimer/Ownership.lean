import Proof.TcpTimer.Installation

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar

variable {e : Event} {xs : List Entry} {t : SupersededTimer}

/-- If an older carrier is present, the rearmed timeout remains queued
    after the next cancellation. The minimum older carrier is consumed. -/
theorem earlier_residue (hs : Ordered xs) (ix : Indexed xs)
    (earlier : ∃ x ∈ xs, key x.1 < key e.key ∧ eligible t x = true) :
    ∃ old ys, remove_superseded_timer (store e xs) t = ok (.Ok old, ys) ∧
      (old.key, old) ∈ xs ∧ key old.key < key e.key ∧ (e.key, e) ∈ ys ∧
      ∀ y ∈ ys, eligible t y = true → key old.key < key y.1 := by
  obtain ⟨y, hy, lt, hit⟩ := earlier
  have present : ((smaller e.key xs).find? (eligible t)).isSome = true :=
    List.find?_isSome.mpr ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true lt⟩, hit⟩
  obtain ⟨x, found⟩ := Option.isSome_iff_exists.mp present
  have mem := List.mem_of_find?_eq_some found
  have hx := List.find?_some found
  have inxs := (List.mem_filter.mp mem).1
  have before : key x.1 < key e.key := of_decide_eq_true (List.mem_filter.mp mem).2
  have stored := ix x inxs (by
    simp only [eligible, candidate, Bool.and_eq_true, beq_iff_eq] at hx
    exact hx.2.1.1)
  have first : (store e xs).find? (eligible t) = some x := by
    rw [store, List.find?_append, found]
    rfl
  have sorted := store_ordered e _ hs
  refine ⟨x.2, (store e xs).eraseP (eligible t), ?_, ?_, ?_, ?_, ?_⟩
  · rw [remove_refines _ _ sorted, first]
    rfl
  · rw [← stored]
    exact inxs
  · rwa [← stored]
  · rw [store, List.eraseP_append_left hx _ mem]
    simp
  · rw [← stored]
    exact (least_key _ sorted first).2.2.2

/-- Exact domain for undoing insertion. Freshness of the key alone does
    not exclude an earlier carrier with the same timer identity. -/
theorem round_trip_iff (hs : Ordered xs) (ix : Indexed xs)
    (hit : eligible t (e.key, e) = true) :
    remove_superseded_timer (store e xs) t = ok (.Ok e, xs) ↔
      oldValue e.key xs = none ∧ ∀ x ∈ xs, key x.1 < key e.key → ¬ eligible t x := by
  have split := (insert_map e xs hs).2
  constructor
  · intro run
    constructor
    · obtain ⟨x, hx, _, h, _, rest⟩ := removed_entry (store_ordered e xs hs) run
      have len := congrArg List.length rest
      rw [List.length_eraseP_of_mem hx h] at len
      have orig := congrArg List.length split
      cases old : oldValue e.key xs with
      | none => rfl
      | some v =>
        simp [old] at orig
        simp [store] at len
        omega
    · intro y hy earlier matchRow
      obtain ⟨old, ys, consumed, _, less, _⟩ := earlier_residue hs ix ⟨y, hy, earlier, matchRow⟩
      rw [run] at consumed
      simp at consumed
      rw [consumed.1] at less
      exact DaysExecutor.EventKey.lt_irrefl _ less
  · rintro ⟨fresh, earliest⟩
    have miss : ∀ x ∈ smaller e.key xs, ¬ eligible t x := fun x hx =>
      earliest x (List.mem_filter.mp hx).1 (of_decide_eq_true (List.mem_filter.mp hx).2)
    rw [remove_refines _ _ (store_ordered e xs hs), store, List.find?_append,
      List.find?_eq_none.mpr miss, List.find?_cons_of_pos hit,
      List.eraseP_append_right _ miss, List.eraseP_cons_of_pos hit]
    simp [fresh] at split
    rw [← split]
    rfl

end TcpTimerProof
