import Proof.Card.Turn

/-!
# The stop time in a trace

A checker of a trace may not know when the run stops. It then takes any stop time that fits the pacer of the row
(`Pacer.next_free`), and compares the rows with each other.
-/

namespace LeanGuard.Days.Turn

/-- A tick that is set lies within the run, and the next turn of a stopped sender does not. -/
def Pacer.Within (stop : Nat) : Pacer → Prop
  | .armed t => t ≤ stop
  | .stopped t => stop < t
  | .waiting | .resting => True

theorem Pacer.within_next {p : Pacer} {need : Need} {turn tick by_ stop : Nat} (h : p.Within stop) :
    (p.next need turn tick by_ stop).Within stop := by
  cases p <;> simp only [Pacer.next, schedule] <;> (try split_ifs) <;> simp_all [Pacer.Within]

/-- **Any stop time that fits the result gives the same result.** -/
theorem Pacer.next_free {p : Pacer} {need : Need} {turn tick by_ stop other : Nat}
    (fits : (p.next need turn tick by_ stop).Within other) :
    p.next need turn tick by_ other = p.next need turn tick by_ stop := by
  cases p <;> simp only [Pacer.next, schedule] at fits ⊢ <;> (try split_ifs at fits ⊢) <;>
    simp_all [Pacer.Within] <;> omega

end LeanGuard.Days.Turn
