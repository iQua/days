import Proof.Card.Laws

/-! # The choice of the card from two scans

The engine looks for the first waiting place class by class, first from `next` on and then from 0.
`choose_scanned` shows that this is the choice of the card. -/

namespace CardSpec.Card

variable {c : Card} {senders from' : Nat} {paused : Class → Bool} {front : Option Packet}

/-- The result of one scan: the least place from `from'` on that waits in a class that is not paused, with its class. -/
def Scanned (c : Card) (paused : Class → Bool) (from' : Nat) : Option (Nat × Class) → Prop
  | none => ∀ k, paused k = false → ∀ q ∈ c.waiting k, q < from'
  | some (p, k) => (paused k = false ∧ p ∈ c.waiting k) ∧ from' ≤ p ∧
      ∀ k', paused k' = false → ∀ q ∈ c.waiting k', from' ≤ q → p ≤ q

/-- The choice from two scans: `later` starts at `next` and `all` at 0. The queue lies between them. -/
def chosen (later all : Option (Nat × Class)) (front : Option Packet) : Option Choice :=
  match later, front with
  | none, some _ => some .queue
  | none, none => all.map (.sender ·.1)
  | some _, some .control => some .queue
  | some (p, _), _ => some (.sender p)

/-- **Two scans give the choice.** Each waiting place is one of the host's senders. -/
theorem choose_scanned (host : ∀ k, ∀ p ∈ c.waiting k, p < senders) (round : c.next ≤ senders)
    {later all : Option (Nat × Class)} (one : c.Scanned paused c.next later) (two : c.Scanned paused 0 all) :
    c.choose senders paused front = chosen later all front := by
  have queue : ∀ q ∈ c.ready senders paused front, q ≠ senders → ∃ k, paused k = false ∧ q ∈ c.waiting k :=
    fun q mem other => (mem_ready.mp mem).resolve_right fun last => other last.2
  have sender : ∀ {p}, c.first (c.ready senders paused front) = some p → p < senders → front ≠ some .control →
      c.choose senders paused front = some (.sender p) := by
    intro p first less data
    simp [choose, data, first, Nat.ne_of_lt less]
  match front, later, one with
  | some .control, none, _ | some .control, some _, _ => simp [choose, chosen]
  | some .plain, none, past =>
    have first : c.first (c.ready senders paused (some .plain)) = some senders :=
      first_eq_some.mpr ⟨mem_ready.mpr (.inr ⟨rfl, rfl⟩), fun q mem other => by
        obtain ⟨k, runs, waits⟩ := queue q mem other
        exact .inl ⟨round, .inl (past k runs q waits)⟩⟩
    simp [choose, chosen, first]
  | none, none, past =>
    match all, two with
    | none, empty =>
      have none' : c.first (c.ready senders paused none) = none := first_eq_none.mpr <| by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun q mem => ?_
        rcases mem_ready.mp mem with ⟨k, runs, waits⟩ | ⟨is, _⟩
        · exact absurd (empty k runs q waits) (Nat.not_lt_zero _)
        · cases is
      simp [choose, chosen, none']
    | some (p, k), ⟨⟨runs, waits⟩, _, least⟩ =>
      refine sender (first_eq_some.mpr ⟨mem_ready.mpr (.inl ⟨k, runs, waits⟩), fun q mem other => ?_⟩) (host k p waits) (by simp)
      rcases mem_ready.mp mem with ⟨k', runs', waits'⟩ | ⟨is, _⟩
      · have := least k' runs' q waits' (Nat.zero_le _)
        exact .inr ⟨past k runs p waits, past k' runs' q waits', by omega⟩
      · cases is
  | none, some (p, k), ⟨⟨runs, waits⟩, above, least⟩ | some .plain, some (p, k), ⟨⟨runs, waits⟩, above, least⟩ =>
    refine sender (first_eq_some.mpr ⟨mem_ready.mpr (.inl ⟨k, runs, waits⟩), fun q mem other => .inl ⟨above, ?_⟩⟩)
      (host k p waits) (by simp)
    rcases mem_ready.mp mem with ⟨k', runs', waits'⟩ | ⟨_, rfl⟩
    · by_cases past : q < c.next
      · exact .inl past
      · have := least k' runs' q waits' (by omega)
        exact .inr (by omega)
    · exact .inr (host k p waits)

end CardSpec.Card
