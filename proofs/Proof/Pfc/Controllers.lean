import Proof.Pfc.Control

/-! Controller assignments and wakeup at either end of a Days PFC lane. -/
namespace PfcControl

open DaysExecutor LeanGuard.Days.Semantics

private theorem assigned (m : Pfc.PauseMask) (f : Frame) :
    (f.maskAfter m).getD f.header.priority [] =
      let xs := m.getD f.header.priority []
      if f.header.pause then
        if f.controller ∈ xs then xs else (f.controller :: xs).mergeSort
      else xs.erase f.controller := by
  cases h : f.header.pause <;> simp [Frame.maskAfter, Pfc.applyControl, h]
  split <;> simp_all

theorem step_other_priority (o : Owner) (p : Port) (f : Frame) {i : Nat}
    (h : i ≠ f.header.priority) :
    (step o p f).port.mask.getD i [] = p.mask.getD i [] := by
  change (f.maskAfter p.mask).getD i [] = _
  cases hp : f.header.pause <;>
    simp [Frame.maskAfter, Pfc.applyControl, hp, Std.HashMap.getD_insert, Ne.symm h]
  split <;> simp [Std.HashMap.getD_insert, Ne.symm h]

/-- One assignment changes exactly the sender's membership at its priority. -/
theorem step_controller_mem (o : Owner) (p : Port) (f : Frame) (a : NodeId)
    (h : (p.mask.getD f.header.priority []).Nodup) :
    a ∈ (step o p f).port.mask.getD f.header.priority [] ↔
      if a = f.controller then f.header.pause = true else a ∈ p.mask.getD f.header.priority [] := by
  change a ∈ (f.maskAfter p.mask).getD f.header.priority [] ↔ _
  rw [assigned]
  by_cases he : a = f.controller <;> cases hp : f.header.pause <;>
    simp [he, h.mem_erase_iff] <;> split <;> simp_all

private theorem strict_sort {xs : List NodeId} (h : xs.Nodup) :
    xs.mergeSort.Pairwise (· < ·) := by
  have ordered := List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
    (by simp; omega) (by simp; omega) xs
  have distinct : xs.mergeSort.Nodup := (List.mergeSort_perm xs _).nodup_iff.mpr h
  exact ordered.imp₂ (fun _ _ le ne => Nat.lt_of_le_of_ne (of_decide_eq_true le) ne) distinct

/-- Every slot retains strictly increasing, hence duplicate-free, controller order. -/
theorem step_strict (o : Owner) (p : Port) (f : Frame) (i : Nat)
    (h : (p.mask.getD i []).Pairwise (· < ·)) :
    ((step o p f).port.mask.getD i []).Pairwise (· < ·) := by
  by_cases he : i = f.header.priority
  · subst i
    change ((f.maskAfter p.mask).getD f.header.priority []).Pairwise (· < ·)
    simp only [assigned]
    split
    · split
      · exact h
      · exact strict_sort (List.nodup_cons.mpr ⟨by assumption, h.imp Nat.ne_of_lt⟩)
    · exact h.erase _
  · rw [step_other_priority o p f he]
    exact h

/-- The frame is a terminal control input. It cannot preempt or dequeue. -/
theorem step_preserves_service (o : Owner) (p : Port) (f : Frame) :
    (step o p f).port.busy = p.busy ∧ (step o p f).port.waiting = p.waiting ∧
    (step o p f).record.frame = f ∧
    (step o p f).record.before = p.mask.getD f.header.priority [] ∧
    (step o p f).record.after = (step o p f).port.mask.getD f.header.priority [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem released_iff (p : Port) (f : Frame) :
    released p f ↔ f.header.pause = false ∧ p.mask.getD f.header.priority [] = [f.controller] := by
  unfold released Pfc.eligible
  rw [assigned]
  cases h : f.header.pause
  · simp
    grind
  · simp
    split
    · simp
    · intro _ he
      have := congrArg List.length he
      simp at this

/-- Without the final release, neither a ready token nor a restart is possible. -/
theorem step_no_release (o : Owner) (p : Port) (f : Frame)
    (h : f.header.pause = true ∨ p.mask.getD f.header.priority [] ≠ [f.controller]) :
    (step o p f).owner = o ∧ (step o p f).resumes = [] ∧ (step o p f).children = [] ∧
    (step o p f).port.ready = p.ready ∧ (step o p f).port.cursor = p.cursor := by
  have hr : released p f = false := by
    rw [← Bool.not_eq_true, released_iff]
    grind
  have idle : restartPairs o p f = (o, []) := by cases o <;> simp [restartPairs, hr]
  simp [step, idle, wake, hr, requests, issue]

/-- A repeated PAUSE or an unmatched RESUME still has a control row, but
changes no observed controller list and issues no child. -/
theorem step_stale (o : Owner) (p : Port) (f : Frame)
    (h : f.controller ∈ p.mask.getD f.header.priority [] ↔ f.header.pause) :
    (∀ i, (step o p f).port.mask.getD i [] = p.mask.getD i []) ∧ (step o p f).children = [] := by
  constructor
  · intro i
    by_cases he : i = f.header.priority
    · subst i
      change (f.maskAfter p.mask).getD f.header.priority [] = _
      rw [assigned]
      cases hp : f.header.pause <;> simp [h, hp]
    · exact step_other_priority o p f he
  · have silent : f.header.pause = true ∨ p.mask.getD f.header.priority [] ≠ [f.controller] := by
      by_cases hp : f.header.pause = true
      · exact .inl hp
      · exact .inr fun he => hp (h.mp (by simp [he]))
    exact (step_no_release o p f silent).2.2.1

theorem step_idempotent (o : Owner) (p : Port) (f : Frame)
    (h : (p.mask.getD f.header.priority []).Nodup) :
    let first := step o p f
    let again := step first.owner first.port f
    (∀ i, again.port.mask.getD i [] = first.port.mask.getD i []) ∧ again.children = [] := by
  apply step_stale
  simpa using step_controller_mem o p f f.controller h

/-- A wakeup names the first eligible waiter in physical queue order. -/
theorem wake_iff (p : Port) (f : Frame) (id : PayloadId) :
    wake p f = some id ↔
      f.header.pause = false ∧ p.mask.getD f.header.priority [] = [f.controller] ∧
      p.busy = none ∧ p.ready = false ∧
      ∃ w : Waiting, (f.maskAfter p.mask).getD w.priority [] = [] ∧
        (∃ left right, p.waiting = left ++ w :: right ∧
          ∀ earlier ∈ left, (f.maskAfter p.mask).getD earlier.priority [] ≠ []) ∧
        w.payload = id := by
  simp [wake, released_iff, List.find?_eq_some_iff_append, Pfc.eligible, and_assoc]

/-- An existing pending token survives. Otherwise an idle port needs an
eligible waiter and a final release to claim a token. -/
theorem step_ready_iff (o : Owner) (p : Port) (f : Frame) :
    (step o p f).port.ready ↔ p.ready ∨
      f.header.pause = false ∧ p.mask.getD f.header.priority [] = [f.controller] ∧
      p.busy = none ∧ ∃ w ∈ p.waiting, (step o p f).port.mask.getD w.priority [] = [] := by
  change (p.ready || (wake p f).isSome) = true ↔ _
  cases hr : p.ready
  · simp [step, hr, wake, released_iff, Pfc.eligible, and_assoc]
    split <;> simp_all
  · simp

end PfcControl
