import Proof.Fel.Buckets

/-! # The timestamp peek and the conditional pull before the two-head comparison -/

namespace FelProof

open DaysExecutor

def headTime (xs : List Event) := xs.head?.map fun a => a.key.timeNs

def earlierTime : Option Nat → Option Nat → Option Nat
  | some x, some y => some (min x y)
  | x, y => x.or y

/-- If the radix heap is populated its head is at the floor. For a small
    queue the bucket list is empty. Both use the smaller head time. -/
def peek (q : Layout) : Option Nat :=
  earlierTime ((headTime q.heap).or ((lowest q.later).map Prod.snd)) (headTime q.timers)

def prepare (q : Layout) : Layout :=
  match q.heap, lowest q.later with
  | [], some (b,t) =>
    if q.timers.head?.any (fun a => a.key.timeNs < t) then q else pull q b t
  | _, _ => q

/-- If the heap is empty but future buckets remain, a timer must precede
    every bucket member. An equal *time* does not suffice here. -/
def Ready (q : Layout) : Prop :=
  q.heap ≠ [] ∨ q.later = [] ∨
    ∃ a tail, q.timers = a :: tail ∧ ∀ x ∈ q.later, a.key.timeNs < x.2.key.timeNs

variable {q : Layout} {p : List Event} {b t : Nat}

theorem scatter_timers (q : Layout) (xs : List Event)
    (plain : ∀ a ∈ xs, a.kind ≠ .retransmissionTimeout) :
    (scatter q xs).timers = q.timers := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
    change (scatter (q.put a) xs).timers = _
    rw [ih _ (fun x hx => plain x (List.mem_cons_of_mem _ hx))]
    rw [Layout.put, ite_eq_right (plain a List.mem_cons_self)]
    split <;> rfl

theorem pull_timers (s : Shape q) (b t : Nat) :
    (pull q b t).timers = q.timers :=
  scatter_timers (reset q b t) _ fun _ ha => (s.future _ ((mem_bin ..).mp ha)).2.1

theorem head_floor (s : Shape q) (fl : q.floor = some t) (h : q.heap ≠ []) :
    headTime q.heap = some t := by
  obtain ⟨a, tail, heap⟩ := List.exists_cons_of_ne_nil h
  have time := (s.current a (by simp [heap])).2.resolve_left (by simp [fl])
  simp [headTime, heap, time, Layout.base, fl]

/-- A strictly earlier timer blocks the pull. Otherwise the map's first
    key bounds the time of every map entry, so moving the floor is safe. -/
theorem prepare_shape (r : Shape q) :
    Shape (prepare q) ∧ (prepare q).contents.Perm q.contents ∧
    ((prepare q).floor = none → prepare q = q) ∧ Ready (prepare q) ∧
      peek q = earlierTime (headTime (prepare q).heap) (headTime (prepare q).timers) := by
  by_cases emptyHeap : q.heap = []
  · cases low : lowest q.later with
    | none =>
      have eq : prepare q = q := by simp [prepare, emptyHeap, low]
      rw [eq]
      exact ⟨r, .refl _, fun _ => rfl, .inr (.inl (lowest_none.mp low)), by simp [peek, low]⟩
    | some pair =>
      obtain ⟨b,t⟩ := pair
      have m := lowest_spec low
      by_cases early : q.timers.head?.any (fun a => a.key.timeNs < t) = true
      · have eq : prepare q = q := by simp only [prepare, emptyHeap, low, early, ↓reduceIte]
        rw [eq]
        cases ht : q.timers with
        | nil => simp [ht] at early
        | cons a tail =>
          have earlier : a.key.timeNs < t := by simpa [ht] using early
          exact ⟨r, .refl _, fun _ => rfl, .inr (.inr ⟨a, tail, ht, fun x hx =>
            Nat.lt_of_lt_of_le earlier (m.all r x hx)⟩),
            by simp [peek, emptyHeap, low, ht, headTime, earlierTime, Nat.min_eq_right earlier.le]⟩
      · have eq : prepare q = pull q b t := by simp only [prepare, emptyHeap, low, ite_eq_right early]
        have safe : ∀ e ∈ q.timers, t ≤ e.key.timeNs := by
          cases ht : q.timers with
          | nil => simp
          | cons a tail =>
            have first : t ≤ a.key.timeNs := by simpa [ht] using early
            have ordered := r.timers
            rw [ht] at ordered
            exact fun e he => first.trans (time_le (ordered.first e he))
        obtain ⟨rep, pm, fl, filled⟩ := pull_shape r emptyHeap m _ (.refl _) safe
        change Shape (pull q b t) at rep
        change (pull q b t).floor = some t at fl
        rw [eq]
        refine ⟨rep, pm, fun h => by simp [fl] at h, .inl filled, ?_⟩
        rw [head_floor rep fl filled, pull_timers r]
        simp [peek, emptyHeap, low, headTime]
  · obtain ⟨a, tail, heap⟩ := List.exists_cons_of_ne_nil emptyHeap
    have eq : prepare q = q := by simp [prepare, heap]
    rw [eq]
    exact ⟨r, .refl _, fun _ => rfl, .inl emptyHeap, by simp [peek, heap, headTime]⟩

theorem prepare_spec (r : Rep q p) :
    Rep (prepare q) p ∧ Ready (prepare q) ∧
      peek q = earlierTime (headTime (prepare q).heap) (headTime (prepare q).timers) := by
  obtain ⟨sh, pm, same, ready, time⟩ := prepare_shape r.toShape
  refine ⟨⟨sh, r.valid, pm.trans r.perm, r.fits, ?_⟩, ready, time⟩
  intro small
  have eq := same small
  rw [eq] at small ⊢
  exact r.small small

end FelProof
