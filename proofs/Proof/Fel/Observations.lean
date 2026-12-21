import Proof.Fel.Prepare

/-! # Observing the standard-library containers

The model uses sorted insertion to present a heap in removal order.
The library can use any representation whose observations satisfy the
contract below. A vector may append or prepend an occurrence.
-/

namespace FelProof

open DaysExecutor

/-- `actual.heap` is the sequence of removals, not the heap's backing vector.
    Only the indexed vector occurrences have no order requirement. -/
structure Observes (actual model : Layout) : Prop where
  floor : actual.floor = model.floor
  heap : actual.heap.Perm model.heap
  popOrder : Ordered actual.heap
  timers : actual.timers.Perm model.timers
  keyOrder : Ordered actual.timers
  buckets : actual.later.Perm model.later

variable {actual model : Layout} {pending : List Event}

theorem Observes.shape (ops : Observes actual model) (r : Shape model) :
    Shape actual := by
  refine ⟨ops.popOrder, ops.keyOrder, ?_, ?_, ?_⟩
  · intro e he
    rw [AtFloor, Layout.base, ops.floor]
    exact r.current _ (ops.heap.subset he)
  · intro e he
    rw [InMap, Layout.base, ops.floor]
    exact r.timeout _ (ops.timers.subset he)
  · intro x hx
    simp only [InBucket, Layout.base, ops.floor]
    exact r.future _ (ops.buckets.subset hx)

theorem Observes.contents (ops : Observes actual model) :
    actual.contents.Perm model.contents :=
  ops.heap.append (ops.timers.append (ops.buckets.map Prod.snd))

theorem Observes.ready (ops : Observes actual model) (r : Ready model) :
    Ready actual := by
  rcases r with heap | empty | ⟨a, tail, timers, first⟩
  · exact Or.inl fun none => heap (List.Perm.eq_nil (none ▸ ops.heap.symm))
  · exact Or.inr (Or.inl (List.Perm.eq_nil (empty ▸ ops.buckets)))
  · have mem : a ∈ actual.timers := ops.timers.symm.subset (by simp [timers])
    obtain ⟨b, rest, eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem mem)
    have order := ops.keyOrder
    rw [eq] at order mem
    exact .inr (.inr ⟨b, rest, eq, fun x hx =>
      Nat.lt_of_le_of_lt (time_le (order.first _ mem)) (first x (ops.buckets.subset hx))⟩)

theorem Observes.rep (ops : Observes actual model) (r : Rep model pending) :
    Rep actual pending := by
  refine ⟨ops.shape r.toShape, r.valid, ops.contents.trans r.perm, r.fits, ?_⟩
  rw [ops.floor, ops.heap.length_eq]
  exact r.small

/-- A consistent witness for every library contract at a shaped layout. -/
theorem observes_self (s : Shape model) : Observes model model :=
  ⟨rfl, .refl _, s.heap, .refl _, s.timers, .refl _⟩

/-- The observable order is forced even if the physical containers differ. -/
theorem Observes.determined (ops : Observes actual model) (r : Rep model pending) :
    actual.heap = model.heap ∧ actual.timers = model.timers := by
  have agree {xs ys : List Event} (a : Ordered xs) (b : Ordered ys) (pm : xs.Perm ys)
      (part : ∀ e ∈ ys, e ∈ model.contents) : xs = ys :=
    List.Perm.eq_of_pairwise (fun x y hx hy xy yx =>
      key_injective r.valid (r.perm.subset (part _ (pm.subset hx))) (r.perm.subset (part _ hy))
        (EventKey.le_antisymm xy yx)) a b pm
  exact ⟨agree ops.popOrder r.heap ops.heap (fun _ h => List.mem_append_left _ h),
    agree ops.keyOrder r.timers ops.timers
      (fun _ h => List.mem_append_right _ (List.mem_append_left _ h))⟩

end FelProof
