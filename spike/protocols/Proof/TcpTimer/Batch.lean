import Proof.TcpTimer.Witness

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar

/-- Successful calls to the extracted map helper, in dispatch order. The
    relation does not assume distinct identities or distinct deadlines. -/
inductive Removed : List Entry → List SupersededTimer → List Event → List Entry → Prop
  | nil (xs) : Removed xs [] [] xs
  | cons {xs ys zs t ts e es} (step : remove_superseded_timer xs t = ok (.Ok e, ys))
      (rest : Removed ys ts es zs) : Removed xs (t :: ts) (e :: es) zs

def same (t u : SupersededTimer) : Bool :=
  t.target.val == u.target.val && t.payload.val == u.payload.val &&
    t.deadline_ns.val == u.deadline_ns.val

def Covers (xs : List Entry) (ts : List SupersededTimer) : Prop :=
  ∀ t, ts.countP (same t) ≤ xs.countP (eligible t)

variable {xs ys zs : List Entry} {t : SupersededTimer} {ts : List SupersededTimer}
  {e : Event} {es : List Event}

theorem removed_entry (hs : Ordered xs)
    (step : remove_superseded_timer xs t = ok (.Ok e, ys)) :
    ∃ x ∈ xs, xs.find? (eligible t) = some x ∧ eligible t x = true ∧
      e = x.2 ∧ ys = xs.eraseP (eligible t) := by
  rw [remove_refines t xs hs] at step
  cases found : xs.find? (eligible t) with
  | none => simp [found, reply] at step
  | some x =>
    simp [found, reply] at step
    exact ⟨x, List.mem_of_find?_eq_some found, rfl, List.find?_some found,
      step.1.symm, step.2.symm⟩

theorem count_removed (u : SupersededTimer) {x : Entry}
    (found : xs.find? (eligible t) = some x) :
    xs.countP (eligible u) = (xs.eraseP (eligible t)).countP (eligible u) +
      if same u t then 1 else 0 := by
  obtain ⟨hit, pre, post, rfl, before⟩ := List.find?_eq_some_iff_append.mp found
  have miss : ∀ y ∈ pre, ¬ eligible t y := by simpa using before
  have unique : eligible u x = same u t := by
    simp only [eligible, window, candidate, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
    obtain ⟨⟨hd, hp, ho⟩, ⟨hk, hn⟩, ha⟩ := hit
    apply Bool.eq_iff_iff.mpr
    simp only [eligible, window, candidate, same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      hd, hp, ho, hk, hn, ha]
    constructor
    · rintro ⟨⟨deadline, _, target⟩, _, payload⟩
      exact ⟨⟨target.symm, payload.symm⟩, deadline.symm⟩
    · rintro ⟨⟨target, payload⟩, deadline⟩
      exact ⟨⟨deadline.symm, True.intro, target.symm⟩, ⟨True.intro, target.symm⟩, payload.symm⟩
  rw [List.eraseP_append_right _ miss, List.eraseP_cons_of_pos hit,
    List.countP_append, List.countP_append, List.countP_cons, unique, Nat.add_assoc]

/-- Equalities for every identity, including identities never requested. -/
theorem counts (hs : Ordered xs) (run : Removed xs ts es ys) :
    Ordered ys ∧ ys.Sublist xs ∧
    ∀ u, xs.countP (eligible u) = ys.countP (eligible u) + ts.countP (same u) := by
  induction run with
  | nil xs => exact ⟨hs, .refl _, by simp⟩
  | @cons xs mid ys t ts e es step rest ih =>
    obtain ⟨x, _, found, _, _, rfl⟩ := removed_entry hs step
    obtain ⟨sorted, sub, count⟩ := ih (List.Pairwise.eraseP _ hs)
    refine ⟨sorted, sub.trans List.eraseP_sublist, ?_⟩
    intro u
    rw [count_removed u found, count, List.countP_cons, Nat.add_assoc]

/-- A whole list of removals succeeds precisely when the map contains
    enough matching entries for each requested identity. -/
theorem removable_iff (hs : Ordered xs) (ts : List SupersededTimer) :
    (∃ es ys, Removed xs ts es ys) ↔ Covers xs ts := by
  constructor
  · rintro ⟨es, ys, run⟩ t
    rw [(counts hs run).2.2 t]
    omega
  induction ts generalizing xs with
  | nil => exact fun _ => ⟨[], xs, .nil xs⟩
  | cons t ts ih =>
    intro cover
    cases found : xs.find? (eligible t) with
    | none =>
      have h := cover t
      have no := List.countP_eq_zero.mpr (List.find?_eq_none.mp found)
      simp [same, no] at h
    | some x =>
      have tail : Covers (xs.eraseP (eligible t)) ts := by
        intro u
        have h := cover u
        rw [count_removed u found, List.countP_cons] at h
        omega
      obtain ⟨es, ys, run⟩ := ih (List.Pairwise.eraseP _ hs) tail
      refine ⟨x.2 :: es, ys, .cons ?_ run⟩
      rw [remove_refines _ _ hs, found]
      rfl

end TcpTimerProof
