import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay
import Proof.Card.Scan

/-!
# LeanGuard's replay and the specification choose the same sender

LeanGuard's replay of a run (`LeanGuard.Days.LinkReplay.replay`) decides with `turn` whom the card of a host
serves, and with `turnAfter` where the round goes on. It names a sender by its flow number. The specification
(`Card.choose`, `Card.serve`) names it by its place at the host. Here `flow p` is the flow number of the sender at the
place `p`, and `senders` is the number of senders of the host.

**The order of the flow numbers.** The theorems need that the flow numbers of the senders of a host increase with their
places. This holds in every image that the validator accepts: `validate::senders::sender_flow` refuses any other image.
`DispatchProof.Senders.placed` proves it for the senders of an accepted image. A run changes neither the flow nor
the place of a sender.

**What is not proved here.** The theorems start from a state of the replay that shows the card (`Shows`). That the replay
keeps this up when a sender begins or ceases to wait, or when a class is paused or released, is not proved. The replay knows
no link credit and refuses a run with it, so nothing here speaks of `Card.sends`.
-/

namespace CardSpec

open LeanGuard.Days.LinkReplay
open private isControl from LeanGuard.Days.LinkReplay

/-- What the card sees of `queued`, the first packet of the queue whose class is not paused. -/
def front (queued : Option LeanGuard.Shared.Witness.Packet) : Option Packet :=
  queued.map fun p => if isControl p then .control else .plain

/-- **The state of the replay shows the card `c`** of the host `id`. -/
structure Shows (flow : Nat → Nat) (senders : Nat) (ps : Pauses) (id served : Nat) (paused : Class → Bool) (c : Card) :
    Prop where
  /-- In each class, the flows that wait are those of the places that wait. -/
  waiting : ∀ (k : Class) f, f ∈ (ps.getD (id, k.val) {}).waiting ↔ ∃ p ∈ c.waiting k, flow p = f
  /-- Only senders of the host wait. -/
  host : ∀ k, ∀ p ∈ c.waiting k, p < senders
  /-- The paused classes are those with a controller that pauses them. -/
  paused : ∀ k : Class, paused k = !(ps.getD (id, k.val) {}).controllers.isEmpty
  /-- The round goes on after the same sender, or it starts from the first one. This does not depend on who waits or
      which classes are paused, so it stays true between two services. -/
  round : served = 0 ∧ c.next = 0 ∨ ∃ p < senders, served = flow p + 1 ∧ c.next = p + 1

namespace Shows

variable {flow : Nat → Nat} {senders : Nat} {ps : Pauses} {id served : Nat} {paused : Class → Bool} {c : Card}
  {queued : Option LeanGuard.Shared.Witness.Packet}

/-- At the start of a run nobody waits, no class is paused, and the round starts from the first sender. -/
theorem start (fresh : ∀ k : Class, ps.getD (id, k.val) {} = {}) : Shows flow senders ps id 0 (fun _ => false) {} :=
  ⟨by simp [fresh], by simp, by simp [fresh], .inl ⟨rfl, rfl⟩⟩

/-- The flows that `turn` looks at. -/
private def runnable (ps : Pauses) (id : Nat) : List Nat := (List.range 8).flatMap fun priority =>
  let held := ps.getD (id, priority) {}
  if held.controllers.isEmpty then held.waiting else []

private theorem mem_runnable (h : Shows flow senders ps id served paused c) {f : Nat} :
    f ∈ runnable ps id ↔ ∃ k, paused k = false ∧ ∃ p ∈ c.waiting k, flow p = f := by
  simp only [runnable, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨k, small, mem⟩
    split at mem
    · next free => exact ⟨⟨k, small⟩, by rw [h.paused, free]; rfl, (h.waiting ⟨k, small⟩ f).mp mem⟩
    · simp at mem
  · rintro ⟨k, runs, waits⟩
    refine ⟨k.val, k.isLt, ?_⟩
    rw [h.paused, Bool.not_eq_false'] at runs
    simpa only [runs, ite_true] using (h.waiting k f).mpr waits

/-- The least flow number from `floor` on is that of the least place from `from'` on. -/
private theorem scan (h : Shows flow senders ps id served paused c)
    (order : ∀ p q, p < q → q < senders → flow p < flow q) {floor from' : Nat}
    (same : ∀ p < senders, floor ≤ flow p ↔ from' ≤ p) :
    ∃ found, c.Scanned paused from' found ∧ ((runnable ps id).filter (floor ≤ ·)).min? = found.map (flow ·.1) := by
  cases least : ((runnable ps id).filter (floor ≤ ·)).min? with
  | none =>
    refine ⟨none, fun k runs q waits => Nat.lt_of_not_le fun past => ?_, rfl⟩
    have mem : flow q ∈ (runnable ps id).filter (floor ≤ ·) := List.mem_filter.mpr
      ⟨h.mem_runnable.mpr ⟨k, runs, q, waits, rfl⟩, by simpa using (same q (h.host k q waits)).mpr past⟩
    rw [List.min?_eq_none_iff.mp least] at mem
    simp at mem
  | some f =>
    obtain ⟨mem, first⟩ := List.min?_eq_some_iff.mp least
    obtain ⟨mem, past⟩ := List.mem_filter.mp mem
    obtain ⟨k, runs, p, waits, rfl⟩ := h.mem_runnable.mp mem
    refine ⟨some (p, k), ⟨⟨runs, waits⟩, (same p (h.host k p waits)).mp (by simpa using past), ?_⟩, rfl⟩
    intro k' runs' q waits' past'
    refine Nat.le_of_not_lt fun less => ?_
    have := first (flow q) (List.mem_filter.mpr
      ⟨h.mem_runnable.mpr ⟨k', runs', q, waits', rfl⟩, by simpa using (same q (h.host k' q waits')).mpr past'⟩)
    have := order q p less (h.host k p waits)
    omega

/-- **The same choice.** `turn` returns the flow of the sender that the card chooses. It returns nobody exactly if the card
    chooses the queue or nobody. -/
theorem turn_eq (h : Shows flow senders ps id served paused c) (order : ∀ p q, p < q → q < senders → flow p < flow q) :
    turn ps id served queued = (c.choose senders paused (front queued)).bind fun
      | .queue => none
      | .sender p => some (flow p) := by
  have next : c.next ≤ senders := by rcases h.round with ⟨_, zero⟩ | ⟨p, _, _, _⟩ <;> omega
  have past : ∀ q < senders, served ≤ flow q ↔ c.next ≤ q := by
    intro q inside
    rcases h.round with ⟨zero, zero'⟩ | ⟨p, inside', one, one'⟩
    · omega
    · rcases Nat.lt_trichotomy p q with less | rfl | more
      · have := order p q less inside; omega
      · omega
      · have := order q p more inside'; omega
  obtain ⟨later, one, one'⟩ := h.scan order past
  obtain ⟨all, two, two'⟩ := h.scan order (floor := 0) (from' := 0) (by simp)
  have whole : (runnable ps id).filter (0 ≤ ·) = runnable ps id := by simp
  rw [whole] at two'
  rw [Card.choose_scanned h.host next one two]
  change (if queued.any isControl then none
    else ((runnable ps id).filter (served ≤ ·)).min? <|> if queued.isNone then (runnable ps id).min? else none) = _
  rw [one', two']
  cases queued with
  | none => cases later <;> cases all <;> rfl
  | some p => cases control : isControl p <;> cases later <;> simp [front, control, Card.chosen]

/-- **The same round.** `p` is the packet that leaves: the frame of the chosen sender, or the packet of the queue. After it,
    `turnAfter` shows the card that has served this choice, or the same card if it is a control packet. -/
theorem serve (h : Shows flow senders ps id served paused c) (order : ∀ p q, p < q → q < senders → flow p < flow q)
    {s : Choice} (chosen : c.choose senders paused (front queued) = some s) {p : LeanGuard.Shared.Witness.Packet}
    (leaves : turn ps id served queued = none → queued = some p) :
    Shows flow senders ps id (turnAfter served (turn ps id served queued) p) paused
      (if front queued = some .control then c else c.serve s) := by
  rw [h.turn_eq order, chosen] at leaves ⊢
  cases s with
  | queue =>
    obtain rfl := leaves rfl
    cases control : isControl p
    · simpa [front, control, turnAfter] using ⟨h.waiting, h.host, h.paused, .inl ⟨rfl, rfl⟩⟩
    · simpa [front, control, turnAfter] using h
  | sender q =>
    have data : front queued ≠ some .control := fun is => by simp [Card.choose, is] at chosen
    have inside : q < senders := by
      simp only [Card.choose, data, ite_false, Option.map_eq_some_iff] at chosen
      obtain ⟨r, first, is⟩ := chosen
      split at is
      · cases is
      · next other =>
        cases is
        rcases Card.mem_ready.mp (Card.first_eq_some.mp first).1 with ⟨k, _, waits⟩ | ⟨_, last⟩
        · exact h.host k q waits
        · exact absurd last other
    rw [ite_eq_right data]
    exact ⟨h.waiting, h.host, h.paused, .inr ⟨q, inside, rfl, rfl⟩⟩

/-- **The same wake-up.** The replay asks whether somebody waits who may be served, wherever the round is. This is whether
    the card would serve somebody if its queue were empty (`Card.serves_somebody`). -/
theorem wakes (h : Shows flow senders ps id served paused c) :
    (turn ps id 0 none).isSome = (c.choose senders paused none).isSome := by
  have some : (turn ps id 0 none).isSome ↔ runnable ps id ≠ [] := by
    change (((runnable ps id).filter (0 ≤ ·)).min? <|> (runnable ps id).min?).isSome ↔ _
    have whole : (runnable ps id).filter (0 ≤ ·) = runnable ps id := by simp
    rw [whole, ne_eq, ← List.min?_eq_none_iff]
    cases (runnable ps id).min? <;> simp
  rw [Bool.eq_iff_iff, some, Card.serves_somebody]
  simp only [Option.isSome_none, Bool.false_eq_true, false_or]
  constructor
  · intro runs
    obtain ⟨_, mem⟩ := List.exists_mem_of_ne_nil _ runs
    obtain ⟨k, runs, p, waits, _⟩ := h.mem_runnable.mp mem
    exact ⟨k, runs, p, waits⟩
  · rintro ⟨k, runs, p, waits⟩
    exact List.ne_nil_of_mem (h.mem_runnable.mpr ⟨k, runs, p, waits, rfl⟩)

end Shows

end CardSpec
