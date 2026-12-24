import LeanGuard.Days.Turn
import Mathlib.Tactic.SplitIfs

/-!
# What follows from the rule of the pacer

`LeanGuard.Days.Turn` says what a RoCE sender does after each of its steps. These are its consequences: nobody who could
send is forgotten, nobody who cannot send waits at the card, and nobody joins the card before its turn.
-/

namespace LeanGuard.Days.Turn

/-- What the pacer of a sender says about its need, between two steps: who waits at the card can send, and who could send does
not rest. A sender with a tick may have lost its window since the tick was set. -/
def Pacer.Fits (need : Need) : Pacer → Prop
  | .armed _ => True
  | .waiting => need = .send
  | .resting => need ≠ .send
  | .stopped _ => need = .send ∨ need = .rest

/-- It holds after every step, whatever was before. -/
theorem Pacer.fits_next (p : Pacer) (need : Need) (turn tick by_ stop : Nat) :
    (p.next need turn tick by_ stop).Fits need := by
  cases p <;> simp only [Pacer.next, schedule] <;> (try split_ifs) <;> simp_all [Pacer.Fits]

/-- **Nobody is forgotten.** A sender that could send after a step waits at the card, or it has a tick, or its turn comes after
the end of the run. -/
theorem Pacer.next_send (p : Pacer) (turn tick by_ stop : Nat) :
    let q := p.next .send turn tick by_ stop
    q = .waiting ∨ (∃ t, q = .armed t) ∨ ∃ t, q = .stopped t := by
  cases p <;> simp only [Pacer.next, schedule] <;> (try split_ifs) <;> simp_all

/-- **Who waits at the card after a step:** a sender that could send, and that waited before or whose turn has come. -/
theorem Pacer.next_waiting {p : Pacer} {need : Need} {turn tick by_ stop : Nat} :
    p.next need turn tick by_ stop = .waiting ↔ need = .send ∧ (p = .waiting ∨ p = .resting ∧ turn ≤ by_) := by
  cases p <;> simp only [Pacer.next, schedule] <;> (try split_ifs) <;> simp_all

/-- **A new tick** is set only by a sender that could send and whose turn is still to come. It is within the run. -/
theorem Pacer.next_armed {p : Pacer} {need : Need} {turn tick by_ stop t : Nat}
    (h : p.next need turn tick by_ stop = .armed t) (new : p ≠ .armed t) :
    p = .resting ∧ need = .send ∧ by_ < turn ∧ t = tick ∧ t ≤ stop := by
  cases p <;> simp only [Pacer.next, schedule] at h <;> (try split_ifs at h) <;> simp_all

/-- A sender stops only if it could send and its next tick would come after the end of the run. -/
theorem Pacer.next_stopped {p : Pacer} {need : Need} {turn tick by_ stop t : Nat}
    (h : p.next need turn tick by_ stop = .stopped t) (new : p ≠ .stopped t) :
    p = .resting ∧ need = .send ∧ by_ < turn ∧ t = tick ∧ stop < t := by
  cases p <;> simp only [Pacer.next, schedule] at h <;> (try split_ifs at h) <;> simp_all

end LeanGuard.Days.Turn
