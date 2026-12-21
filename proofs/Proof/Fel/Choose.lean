import Proof.Fel.Prepare

/-! # The full-key choice between heap and timer map -/

namespace FelProof

open DaysExecutor

def tailHeap (q : Layout) (xs : List Event) := { q with heap := xs }
def tailTimers (q : Layout) (xs : List Event) := { q with timers := xs }

def choose (q : Layout) : Option (Event × Layout) :=
  match q.heap, q.timers with
  | [], [] => none
  | a :: tail, [] => some (a, tailHeap q tail)
  | [], t :: rest => some (t, tailTimers q rest)
  | a :: tail, t :: rest =>
    if t.key < a.key then some (t, tailTimers q rest)
    else some (a, tailHeap q tail)

/-- This certificate does not assume uniqueness. It applies before the
    duplicate check, including the equal-key heap/map case. -/
structure Choice (q : Layout) (e : Event) (next : Layout) : Prop where
  shape : Shape next
  perm : q.contents.Perm (e :: next.contents)
  heap : ∀ x ∈ next.heap, e.key ≤ x.key
  timers : ∀ x ∈ next.timers, e.key ≤ x.key
  later : ∀ x ∈ next.later, e.key.timeNs < x.2.key.timeNs
  floor : next.floor = q.floor
  size : next.heap.length ≤ q.heap.length
  time : earlierTime (headTime q.heap) (headTime q.timers) = some e.key.timeNs

variable {q next : Layout} {e : Event} {tail : List Event}

theorem heap_before_bins (s : Shape q) (he : e ∈ q.heap)
    (x : Nat × Event) (hx : x ∈ q.later) : e.key.timeNs < x.2.key.timeNs := by
  obtain ⟨radix, _, later, _⟩ := s.future x hx
  rw [(s.current e he).2.resolve_left radix]
  exact later

private theorem choose_heap (s : Shape q) (hh : q.heap = e :: tail)
    (other : ∀ x ∈ q.timers, e.key ≤ x.key)
    (time : earlierTime (headTime q.heap) (headTime q.timers) = some e.key.timeNs) :
    Choice q e { q with heap := tail } := by
  have ordered := s.heap
  rw [hh] at ordered
  have ord := List.pairwise_cons.mp ordered
  refine ⟨⟨ord.2, s.timers, ?_, s.timeout, s.future⟩, ?_, ord.1, other,
    heap_before_bins (q := q) s (by simp [hh]), rfl, ?_, time⟩
  · exact fun x hx => s.current x (by rw [hh]; exact List.mem_cons_of_mem _ hx)
  · simp [Layout.contents, hh]
  · simp [hh]

private theorem choose_timer (s : Shape q) (ready : Ready q) (ht : q.timers = e :: tail)
    (other : ∀ x ∈ q.heap, e.key ≤ x.key)
    (time : earlierTime (headTime q.heap) (headTime q.timers) = some e.key.timeNs) :
    Choice q e { q with timers := tail } := by
  have ordered := s.timers
  rw [ht] at ordered
  have ord := List.pairwise_cons.mp ordered
  refine ⟨⟨s.heap, ord.2, s.current, ?_, s.future⟩, ?_, other, ord.1, ?_, rfl, le_rfl, time⟩
  · exact fun x hx => s.timeout x (by rw [ht]; exact List.mem_cons_of_mem _ hx)
  · simp only [Layout.contents, ht, List.cons_append]
    exact List.perm_middle
  · intro x hx
    rcases ready with filled | flat | ⟨a, rest, timers, earlier⟩
    · obtain ⟨v, vs, head⟩ := List.exists_cons_of_ne_nil filled
      have hv : v ∈ q.heap := by simp [head]
      exact Nat.lt_of_le_of_lt (time_le (other _ hv)) (heap_before_bins s hv x hx)
    · change x ∈ q.later at hx
      simp [flat] at hx
    · cases ht.symm.trans timers
      exact earlier x hx

theorem choose_spec (s : Shape q) (ready : Ready q) :
    match choose q with
    | none => q.contents = [] ∧ earlierTime (headTime q.heap) (headTime q.timers) = none
    | some (a, after) => Choice q a after := by
  cases hh : q.heap with
  | nil =>
    cases ht : q.timers with
    | nil =>
      have flat : q.later = [] := by simpa [Ready, hh, ht] using ready
      simp [choose, Layout.contents, hh, ht, flat, headTime, earlierTime]
    | cons t ts =>
      simp only [choose, hh, ht]
      exact choose_timer s ready ht (by simp [hh]) (by simp [hh, ht, headTime, earlierTime])
  | cons a as =>
    cases ht : q.timers with
    | nil =>
      simp only [choose, hh, ht]
      exact choose_heap s hh (by simp [ht]) (by simp [hh, ht, headTime, earlierTime])
    | cons t ts =>
      simp only [choose, hh, ht]
      by_cases timer : t.key < a.key
      · rw [ite_eq_left timer]
        have le := EventKey.lt_implies_le timer
        apply choose_timer s ready ht
        · have ord := s.heap
          rw [hh] at ord ⊢
          exact fun x hx => EventKey.le_trans le (ord.first x hx)
        · simp [hh, ht, headTime, earlierTime, Nat.min_eq_right (time_le le)]
      · rw [ite_eq_right timer]
        have le : a.key ≤ t.key := by
          rcases (EventKey.lt_trichotomy t.key a.key).resolve_left timer with eq | lt
          · exact eq ▸ EventKey.le_refl _
          · exact EventKey.lt_implies_le lt
        apply choose_heap s hh
        · have ord := s.timers
          rw [ht] at ord ⊢
          exact fun x hx => EventKey.le_trans le (ord.first x hx)
        · simp [hh, ht, headTime, earlierTime, Nat.min_eq_left (time_le le)]

theorem Choice.least (c : Choice q e next) (x : Event) (hx : x ∈ next.contents) :
    e.key ≤ x.key := by
  simp only [Layout.contents, List.mem_append, List.mem_map] at hx
  rcases hx with h | h | ⟨y, hy, rfl⟩
  · exact c.heap _ h
  · exact c.timers _ h
  · exact Or.inl (c.later _ hy)

end FelProof
