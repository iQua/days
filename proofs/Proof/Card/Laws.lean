import Proof.Card.Spec

/-!
# The laws of the network card of a host

* `serves_somebody`: the card serves somebody exactly if a packet in the queue may leave or somebody waits
  in a class that is not paused.
* `control_first`: an ACK, a NACK or a CNP goes before all others.
* `served_between`: between two services of one place, every other place that waits all the time is
  served.
* `in_turn`: it is served exactly once if the first place waits all the time as well.
* `waits_one_round`: a place that waits is served after at most one service of each other place.
* `first_eq_source`: the choice among the places is that of the loop in `GetNextQindex`.
-/

namespace CardSpec

/-- In the round that starts at `s`, the place `p` comes before `q`. -/
def Before (s p q : Nat) : Prop := s ≤ p ∧ (q < s ∨ p < q) ∨ p < s ∧ q < s ∧ p < q

/-- A place that has just been served comes after all others of the host. -/
theorem Before.served {c : Card} {senders q : Nat} (s : Choice) (host : q ≤ senders) (other : q ≠ s.place senders) :
    Before (c.serve s).next q (s.place senders) := by
  cases s <;> simp only [Choice.place, Card.serve] at * <;> unfold Before <;> omega

/-- If the card serves a place that comes before `q`, then `q` stays before `p`. -/
theorem Before.step {c : Card} {senders q p : Nat} (s : Choice) (host : q ≤ senders)
    (first : Before c.next (s.place senders) q) (second : Before c.next q p) : Before (c.serve s).next q p := by
  cases s <;> simp only [Choice.place, Card.serve] at * <;> unfold Before at * <;> omega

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

variable {c : Card} {senders : Nat} {paused : Class → Bool} {front : Option Packet} {places : Finset Nat} {p q : Nat}

theorem first_eq_none : c.first places = none ↔ places = ∅ := by
  unfold first
  constructor
  · intro none
    have empty : places.sort = [] := by
      cases sorted : places.sort with
      | nil => rfl
      | cons r t => cases found : (r :: t).find? (c.next ≤ ·) <;> simp [sorted, found] at none
    ext q
    rw [← Finset.mem_sort (· ≤ ·), empty]
    simp
  · rintro rfl
    simp

/-- **The first place**: it is one of the places, and it comes before all others. -/
theorem first_eq_some : c.first places = some p ↔ p ∈ places ∧ ∀ q ∈ places, q ≠ p → Before c.next p q := by
  have here : ∀ {r}, c.first places = some r → r ∈ places ∧ ∀ q ∈ places, q ≠ r → Before c.next r q := fun first => by
    simpa using first_before (Finset.sortedLT_sort _).pairwise first
  refine ⟨here, fun ⟨mem, first⟩ => ?_⟩
  cases found : c.first places with
  | none => rw [first_eq_none.mp found] at mem; simp at mem
  | some r =>
    by_contra other
    have ne : r ≠ p := fun e => other (by rw [e])
    exact (first r (here found).1 ne).asymm ((here found).2 p mem ne.symm)

theorem mem_ready : p ∈ c.ready senders paused front ↔
    (∃ k, paused k = false ∧ p ∈ c.waiting k) ∨ front = some .plain ∧ p = senders := by
  unfold ready
  split <;> simp_all [or_comm]

/-- **A control packet goes first.** -/
theorem control_first : c.choose senders paused (some .control) = some .queue := rfl

/-- Without a control packet the card chooses the first ready place. -/
theorem choose_eq_some (round : front ≠ some .control) {s : Choice} (chosen : c.choose senders paused front = some s) :
    c.first (c.ready senders paused front) = some (s.place senders) := by
  simp only [choose, round, ite_false, Option.map_eq_some_iff] at chosen
  obtain ⟨p, first, rfl⟩ := chosen
  rw [first]
  split
  · next last => rw [last]; rfl
  · rfl

/-- **The card serves somebody** exactly if a packet of the queue may leave, or if somebody waits in a class
    that is not paused. -/
theorem serves_somebody : (c.choose senders paused front).isSome ↔
    front.isSome ∨ ∃ k, paused k = false ∧ (c.waiting k).Nonempty := by
  unfold choose
  split
  · next control => simp [control]
  · next round =>
    rw [Option.isSome_map, Option.isSome_iff_ne_none, ne_eq, first_eq_none, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨p, mem⟩
      rcases mem_ready.mp mem with ⟨k, runs, mem⟩ | ⟨plain, _⟩
      · exact .inr ⟨k, runs, p, mem⟩
      · exact .inl (by simp [plain])
    · rintro (some | ⟨k, runs, p, mem⟩)
      · refine ⟨senders, mem_ready.mpr (.inr ⟨?_, rfl⟩)⟩
        match front, some, round with
        | .some .plain, _, _ => rfl
        | .some .control, _, no => exact absurd rfl no
      · exact ⟨p, mem_ready.mpr (.inl ⟨k, runs, mem⟩)⟩

/-- With link credit: the chosen one, if the credit suffices for it. -/
theorem sends_eq_some {affords : Choice → Bool} {s : Choice} :
    c.sends senders paused front affords = some s ↔ c.choose senders paused front = some s ∧ affords s = true := by
  simp [sends, Option.filter_eq_some_iff]

/-- **The choice is that of the source.** `GetNextQindex` looks at the `n` queue pairs in the order
    `(i + last) % n` for `i = 1, …, n`, where `last` is the one served last, and takes the first one that is ready.
    The last place is that of the queue; after it the round goes on at 0. -/
theorem first_eq_source {n last : Nat} (low : last < n) (all : ∀ p ∈ places, p < n)
    (next : c.next = last + 1 ∨ c.next = 0 ∧ last + 1 = n) :
    c.first places = ((List.range n).map fun i => (i + 1 + last) % n).find? (· ∈ places) := by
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
  cases found : ((List.range n).map fun i => (i + 1 + last) % n).find? (· ∈ places) with
  | none =>
    rw [first_eq_none, Finset.eq_empty_iff_forall_notMem]
    intro q mem
    obtain ⟨j, small, rfl⟩ := reach q (all q mem)
    have := List.find?_eq_none.mp found _ (List.mem_map_of_mem (List.mem_range.mpr small))
    simp [mem] at this
  | some p =>
    obtain ⟨mem, k, bound, here, earlier⟩ := List.find?_eq_some_iff_getElem.mp found
    simp only [List.length_map, List.length_range] at bound
    simp only [List.getElem_map, List.getElem_range] at here earlier
    refine first_eq_some.mpr ⟨by simpa using mem, fun q wait other => ?_⟩
    obtain ⟨j, small, rfl⟩ := reach q (all q wait)
    have later : k < j := by
      rcases Nat.lt_trichotomy j k with less | rfl | more
      · have := earlier j less
        simp [wait] at this
      · exact absurd here other
      · exact more
    rw [value _ bound] at here
    rw [value _ small]
    unfold Before
    split at here <;> split <;> omega

end Card

/-- **What happens at a card** while the places in `steady` wait all the time, none of them in a paused
    class: from the card `c`, places join and leave, classes are paused and released, and the card serves
    the places of the list in this order. At the end it is the card `d`. The queue is one of the places, with
    the number `senders`. Control packets go in between; they do not change the card. -/
inductive History (senders : Nat) (steady : Nat → Prop) : Card → List Nat → Card → Prop
  | done {c} : History senders steady c [] c
  | join {c k p l d} : History senders steady (c.join k p) l d → History senders steady c l d
  | leave {c k p l d} : ¬steady p → History senders steady (c.leave k p) l d → History senders steady c l d
  | serve {c paused front s l d} : front ≠ some .control → (∀ q, steady q → q ∈ c.ready senders paused front) →
      c.choose senders paused front = some s → History senders steady (c.serve s) l d →
      History senders steady c (s.place senders :: l) d

namespace History

variable {senders : Nat} {steady : Nat → Prop} {c d : Card} {p q : Nat} {s : Choice}

/-- As long as a waiting place is not served, no place that comes after it is served. -/
theorem unserved {l : List Nat} (h : History senders steady c l d) (waits : steady q) (host : q ≤ senders) (not : q ∉ l)
    (before : Before c.next q p) : p ∉ l := by
  induction h with
  | done => simp
  | join _ ih => exact ih not before
  | leave _ _ ih => exact ih not before
  | @serve c paused front s l d round ready chosen _ ih =>
    simp only [List.mem_cons, not_or] at not
    have first := (Card.first_eq_some.mp (Card.choose_eq_some round chosen)).2 q (ready q waits) not.1
    simp only [List.mem_cons, not_or]
    refine ⟨?_, ih not.2 (first.step s host before)⟩
    rintro rfl
    exact first.asymm before

/-- The first services of a history are a history. -/
theorem split {l r : List Nat} (h : History senders steady c (l ++ r) d) :
    ∃ e, History senders steady c l e ∧ History senders steady e r d := by
  generalize whole : l ++ r = s at h
  induction h generalizing l with
  | done => obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp whole; exact ⟨_, .done, .done⟩
  | join _ ih => obtain ⟨e, a, b⟩ := ih whole; exact ⟨e, .join a, b⟩
  | leave free _ ih => obtain ⟨e, a, b⟩ := ih whole; exact ⟨e, .leave free a, b⟩
  | serve round ready chosen rest ih =>
    cases l with
    | nil => subst whole; exact ⟨_, .done, .serve round ready chosen rest⟩
    | cons x l =>
      obtain ⟨rfl, tail⟩ := List.cons.inj whole
      obtain ⟨e, a, b⟩ := ih tail
      exact ⟨e, .serve round ready chosen a, b⟩

/-- **Nobody is passed over**: between two services of one place, every other place that waits all the time is
    served. -/
theorem served_between {between : List Nat} (h : History senders steady (c.serve s) (between ++ [s.place senders]) d)
    (waits : steady q) (host : q ≤ senders) (other : q ≠ s.place senders) : q ∈ between := by
  by_contra not
  exact h.unserved waits host (by simp [not, other]) (Before.served s host other) (by simp)

/-- What follows the service of a place in a history is a history. -/
theorem after {l : List Nat} (h : History senders steady c (p :: l) d) :
    ∃ (e : Card) (s : Choice), p = s.place senders ∧ History senders steady (e.serve s) l d := by
  generalize whole : p :: l = s at h
  induction h with
  | done => cases whole
  | join _ ih => exact ih whole
  | leave _ _ ih => exact ih whole
  | @serve c _ _ s _ _ _ _ _ rest _ => cases whole; exact ⟨c, s, rfl, rest⟩

/-- **In turn**: if two places wait all the time, then between a service of the one and its next service the card
    serves the other exactly once. (If the first one leaves the card in between, the other may be served more often.) -/
theorem in_turn {between : List Nat} (h : History senders steady (c.serve s) (between ++ [s.place senders]) d)
    (again : s.place senders ∉ between) (first : steady (s.place senders)) (own : s.place senders ≤ senders)
    (waits : steady q) (host : q ≤ senders) (other : q ≠ s.place senders) : between.count q = 1 := by
  obtain ⟨front, back, rfl, fresh⟩ := List.eq_append_cons_of_mem (h.served_between waits host other)
  simp only [List.mem_append, List.mem_cons, not_or] at again
  obtain ⟨_, run, _⟩ := h.split
  obtain ⟨_, _, run⟩ := run.split
  obtain ⟨_, t, rfl, rest⟩ := run.after
  have none := rest.unserved first own again.2.2 (Before.served t own other.symm)
  simp [List.count_append, List.count_eq_zero.mpr fresh, List.count_eq_zero.mpr none]

/-- **A place that waits is served after at most one round**: until then no other place is served twice. -/
theorem waits_one_round {l : List Nat} (h : History senders steady c l d) (waits : steady q) (host : q ≤ senders)
    (not : q ∉ l) : l.Nodup := by
  induction h with
  | done => exact .nil
  | join _ ih => exact ih not
  | leave _ _ ih => exact ih not
  | @serve c _ _ s l d _ _ _ rest ih =>
    simp only [List.mem_cons, not_or] at not
    exact List.nodup_cons.mpr ⟨rest.unserved waits host not.2 (Before.served s host not.1), ih not.2⟩

/-- Why `in_turn` asks that `p` waits all the time as well: after its service, the place 0 leaves the card,
    1 is served twice, and 0 comes back. -/
example : ∃ (c : Card) (d : Card), History 2 (· = 1) (c.serve (.sender 0)) [1, 1, 0] d := by
  have step : ∀ {c : Card} {p : Nat}, p ≠ 2 → p ∈ c.ready 2 (fun _ => false) none →
      (∀ q ∈ c.ready 2 (fun _ => false) none, q ≠ p → Before c.next p q) →
      c.choose 2 (fun _ => false) none = some (.sender p) := fun other mem first => by
    simp [Card.choose, Card.first_eq_some.mpr ⟨mem, first⟩, other]
  refine ⟨(({} : Card).join 0 0).join 0 1, _, .leave (k := 0) (p := 0) (by decide)
    (.serve (s := .sender 1) (by decide) ?_ (step (by decide) ?_ ?_)
    (.serve (s := .sender 1) (by decide) ?_ (step (by decide) ?_ ?_) (.join (k := 0) (p := 0)
    (.serve (s := .sender 0) (by decide) ?_ (step (by decide) ?_ ?_) .done))))⟩
  all_goals first
    | decide
    | (rintro _ rfl; decide)
    | (unfold Before; decide)

end History

end CardSpec
