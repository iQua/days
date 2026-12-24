import Proof.Card.Spec

/-!
# The laws of the network card of a host

* `serves_somebody`: the card serves somebody exactly if somebody waits in a class that is not paused.
* `served_between`: between two services of one place, every other place that waits all the time is
  served.
* `in_turn`: it is served exactly once if the first place waits all the time as well.
* `waits_one_round`: a place that waits is served after at most one service of each other place.
* `choose_eq_source`: the choice is that of the loop in `GetNextQindex`.
-/

namespace CardSpec

/-- In the round that starts at `s`, the place `p` comes before `q`. -/
def Before (s p q : Nat) : Prop := s ≤ p ∧ (q < s ∨ p < q) ∨ p < s ∧ q < s ∧ p < q

/-- A place that has just been served comes after all others. -/
theorem Before.served {p q : Nat} (other : q ≠ p) : Before (p + 1) q p := by unfold Before; omega

/-- If the card serves `r`, which comes before `q`, then `q` stays before `p`. -/
theorem Before.step {s r q p : Nat} (first : Before s r q) (second : Before s q p) : Before (r + 1) q p := by
  unfold Before at *; omega

theorem Before.asymm {s p q : Nat} (h : Before s p q) : ¬Before s q p := by unfold Before at *; omega

/-- In a sorted list, the first element from `s` on, or else the head, comes before all others. -/
theorem first_before {l : List Nat} (sorted : l.Pairwise (· < ·)) {s p : Nat}
    (first : (l.find? (s ≤ ·) <|> l.head?) = some p) : p ∈ l ∧ ∀ q ∈ l, q ≠ p → Before s p q := by
  cases found : l.find? (s ≤ ·) with
  | some r =>
    rw [found] at first
    cases first
    obtain ⟨from_s, front, back, rfl, small⟩ := List.find?_eq_some_iff_append.mp found
    refine ⟨by simp, fun q mem other => ?_⟩
    have ahead := (List.pairwise_append.mp sorted).2.1
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | mem
    · exact .inl ⟨by simpa using from_s, .inl (by simpa using small q mem)⟩
    · exact absurd rfl other
    · exact .inl ⟨by simpa using from_s, .inr ((List.pairwise_cons.mp ahead).1 q mem)⟩
  | none =>
    rw [found] at first
    have small := List.find?_eq_none.mp found
    cases l with
    | nil => cases first
    | cons r t =>
      cases first
      refine ⟨by simp, fun q mem other => .inr ?_⟩
      have low : p < s := by simpa using small p (by simp)
      have high : q < s := by simpa using small q mem
      exact ⟨low, high, (List.pairwise_cons.mp sorted).1 q ((List.mem_cons.mp mem).resolve_left other)⟩

namespace Card

variable {c : Card} {paused : Class → Bool} {p q : Nat}

theorem mem_ready : p ∈ c.ready paused ↔ ∃ k, paused k = false ∧ p ∈ c.waiting k := by simp [ready]

theorem choose_eq_none : c.choose paused = none ↔ c.ready paused = ∅ := by
  unfold choose
  constructor
  · intro none
    have empty : ((c.ready paused).sort) = [] := by
      cases places : (c.ready paused).sort with
      | nil => rfl
      | cons r t => cases found : (r :: t).find? (c.next ≤ ·) <;> simp [places, found] at none
    ext q
    rw [← Finset.mem_sort (· ≤ ·), empty]
    simp
  · intro empty
    simp [empty]

/-- **The chosen place**: it is ready, and it comes before all others that are ready. -/
theorem choose_eq_some : c.choose paused = some p ↔
    p ∈ c.ready paused ∧ ∀ q ∈ c.ready paused, q ≠ p → Before c.next p q := by
  have here : ∀ {r}, c.choose paused = some r →
      r ∈ c.ready paused ∧ ∀ q ∈ c.ready paused, q ≠ r → Before c.next r q := fun first => by
    simpa using first_before (Finset.sortedLT_sort _).pairwise first
  refine ⟨here, fun ⟨mem, first⟩ => ?_⟩
  cases found : c.choose paused with
  | none => rw [choose_eq_none.mp found] at mem; simp at mem
  | some r =>
    by_contra other
    have ne : r ≠ p := fun e => other (by rw [e])
    exact (first r (here found).1 ne).asymm ((here found).2 p mem ne.symm)

/-- **The card serves somebody** exactly if somebody waits in a class that is not paused. -/
theorem serves_somebody : (c.choose paused).isSome ↔ ∃ k, paused k = false ∧ (c.waiting k).Nonempty := by
  rw [Option.isSome_iff_ne_none, ne_eq, choose_eq_none, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨p, mem⟩
    obtain ⟨k, runs, mem⟩ := mem_ready.mp mem
    exact ⟨k, runs, p, mem⟩
  · rintro ⟨k, runs, p, mem⟩
    exact ⟨p, mem_ready.mpr ⟨k, runs, mem⟩⟩

/-- With link credit: exactly if the credit suffices for the chosen one. -/
theorem sends_eq_some {affords : Nat → Bool} :
    c.sends paused affords = some p ↔ c.choose paused = some p ∧ affords p = true := by
  simp [sends, Option.filter_eq_some_iff]

/-- **The choice is that of the source.** `GetNextQindex` looks at the `n` queue pairs in the order
    `(i + last) % n` for `i = 1, …, n`, where `last` is the one served last, and takes the first one that is ready. -/
theorem choose_eq_source {n last : Nat} (low : last < n) (all : ∀ p ∈ c.ready paused, p < n)
    (next : c.next = last + 1) :
    c.choose paused = ((List.range n).map fun i => (i + 1 + last) % n).find? (· ∈ c.ready paused) := by
  have value : ∀ i < n, (i + 1 + last) % n = if i + 1 + last < n then i + 1 + last else i + 1 + last - n := by
    intro i small
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have reach : ∀ q < n, ∃ j < n, (j + 1 + last) % n = q := by
    intro q small
    by_cases after : last < q
    · exact ⟨q - last - 1, by omega, by rw [value _ (by omega)]; split <;> omega⟩
    · exact ⟨q + n - last - 1, by omega, by rw [value _ (by omega)]; split <;> omega⟩
  cases found : ((List.range n).map fun i => (i + 1 + last) % n).find? (· ∈ c.ready paused) with
  | none =>
    rw [choose_eq_none, Finset.eq_empty_iff_forall_notMem]
    intro q mem
    obtain ⟨j, small, rfl⟩ := reach q (all q mem)
    have := List.find?_eq_none.mp found _ (List.mem_map_of_mem (List.mem_range.mpr small))
    simp [mem] at this
  | some p =>
    obtain ⟨mem, k, bound, here, earlier⟩ := List.find?_eq_some_iff_getElem.mp found
    simp only [List.length_map, List.length_range] at bound
    simp only [List.getElem_map, List.getElem_range] at here earlier
    refine choose_eq_some.mpr ⟨by simpa using mem, fun q wait other => ?_⟩
    obtain ⟨j, small, rfl⟩ := reach q (all q wait)
    have later : k < j := by
      rcases Nat.lt_trichotomy j k with less | rfl | more
      · have := earlier j less
        simp [wait] at this
      · exact absurd here other
      · exact more
    rw [value _ bound] at here
    rw [value _ small, next]
    unfold Before
    split at here <;> split <;> omega

end Card

/-- **What happens at a card** while the places in `steady` wait all the time, none of them in a paused
    class: from the card `c`, places join and leave, classes are paused and released, and the card serves
    the places of the list in this order. At the end it is the card `d`. -/
inductive History (steady : Nat → Prop) : Card → List Nat → Card → Prop
  | done {c} : History steady c [] c
  | join {c k p l d} : History steady (c.join k p) l d → History steady c l d
  | leave {c k p l d} : ¬steady p → History steady (c.leave k p) l d → History steady c l d
  | serve {c paused p l d} : (∀ q, steady q → q ∈ c.ready paused) → c.choose paused = some p →
      History steady (c.serve p) l d → History steady c (p :: l) d

namespace History

variable {steady : Nat → Prop} {c d : Card} {p q : Nat}

/-- As long as a waiting place is not served, no place that comes after it is served. -/
theorem unserved {l : List Nat} (h : History steady c l d) (waits : steady q) (not : q ∉ l)
    (before : Before c.next q p) : p ∉ l := by
  induction h with
  | done => simp
  | join _ ih => exact ih not before
  | leave _ _ ih => exact ih not before
  | @serve c paused r l d ready chosen _ ih =>
    simp only [List.mem_cons, not_or] at not
    have first := (Card.choose_eq_some.mp chosen).2 q (ready q waits) not.1
    simp only [List.mem_cons, not_or]
    refine ⟨?_, ih not.2 (first.step before)⟩
    rintro rfl
    exact first.asymm before

/-- The first services of a history are a history. -/
theorem split {l r : List Nat} (h : History steady c (l ++ r) d) :
    ∃ e, History steady c l e ∧ History steady e r d := by
  generalize whole : l ++ r = s at h
  induction h generalizing l with
  | done => obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp whole; exact ⟨_, .done, .done⟩
  | join _ ih => obtain ⟨e, a, b⟩ := ih whole; exact ⟨e, .join a, b⟩
  | leave free _ ih => obtain ⟨e, a, b⟩ := ih whole; exact ⟨e, .leave free a, b⟩
  | serve ready chosen rest ih =>
    cases l with
    | nil => subst whole; exact ⟨_, .done, .serve ready chosen rest⟩
    | cons x l =>
      obtain ⟨rfl, tail⟩ := List.cons.inj whole
      obtain ⟨e, a, b⟩ := ih tail
      exact ⟨e, .serve ready chosen a, b⟩

/-- **Nobody is passed over**: between two services of `p`, every other place that waits all the time is
    served. -/
theorem served_between {between : List Nat} (h : History steady (c.serve p) (between ++ [p]) d)
    (waits : steady q) (other : q ≠ p) : q ∈ between := by
  by_contra not
  exact h.unserved waits (by simp [not, other]) (Before.served other) (by simp)

/-- What follows the service of a place in a history is a history. -/
theorem after {l : List Nat} (h : History steady c (p :: l) d) : ∃ e : Card, History steady (e.serve p) l d := by
  generalize whole : p :: l = s at h
  induction h with
  | done => cases whole
  | join _ ih => exact ih whole
  | leave _ _ ih => exact ih whole
  | @serve c _ _ _ _ _ _ rest _ => cases whole; exact ⟨c, rest⟩

/-- **In turn**: if `p` and `q` both wait all the time, then between a service of `p` and the next one the
    card serves `q` exactly once. (If `p` leaves the card in between, `q` may be served more often.) -/
theorem in_turn {between : List Nat} (h : History steady (c.serve p) (between ++ [p]) d)
    (again : p ∉ between) (first : steady p) (waits : steady q) (other : q ≠ p) : between.count q = 1 := by
  obtain ⟨front, back, rfl, fresh⟩ := List.eq_append_cons_of_mem (h.served_between waits other)
  simp only [List.mem_append, List.mem_cons, not_or] at again
  obtain ⟨_, run, _⟩ := h.split
  obtain ⟨_, _, run⟩ := run.split
  obtain ⟨_, run⟩ := run.after
  have none := run.unserved first again.2.2 (Before.served other.symm)
  simp [List.count_append, List.count_eq_zero.mpr fresh, List.count_eq_zero.mpr none]

/-- **A place that waits is served after at most one round**: until then no other place is served twice. -/
theorem waits_one_round {l : List Nat} (h : History steady c l d) (waits : steady q) (not : q ∉ l) : l.Nodup := by
  induction h with
  | done => exact .nil
  | join _ ih => exact ih not
  | leave _ _ ih => exact ih not
  | @serve c _ r l d _ _ rest ih =>
    simp only [List.mem_cons, not_or] at not
    exact List.nodup_cons.mpr ⟨rest.unserved waits not.2 (Before.served not.1), ih not.2⟩

/-- Why `in_turn` asks that `p` waits all the time as well: after its service, the place 0 leaves the card,
    1 is served twice, and 0 comes back. -/
example : ∃ (c : Card) (d : Card), History (· = 1) (c.serve 0) [1, 1, 0] d := by
  refine ⟨(({} : Card).join 0 0).join 0 1, _, .leave (k := 0) (p := 0) (by decide)
    (.serve (paused := fun _ => false) ?_ (Card.choose_eq_some.mpr ⟨?_, ?_⟩)
    (.serve (paused := fun _ => false) ?_ (Card.choose_eq_some.mpr ⟨?_, ?_⟩) (.join (k := 0) (p := 0)
    (.serve (paused := fun _ => false) ?_ (Card.choose_eq_some.mpr ⟨?_, ?_⟩) .done))))⟩
  all_goals first
    | decide
    | (rintro _ rfl; decide)
    | (unfold Before; decide)

end History

end CardSpec
