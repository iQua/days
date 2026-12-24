import Proof.Card.Turn
import Proof.Swift.Spec

/-!
# No Swift sender is left behind

A sender that has data left and has no packet on its way gets no ACK. So it needs a tick or a place at the card, or it would send nothing
again. These laws say that it has one of them.
-/

namespace SwiftSpec

open LeanGuard.Days

variable {c : SenderConfig} {s : SenderState}

/-- The window lets at least one packet through. So a sender with data left and nothing on its way can send. -/
theorem need_send (left : s.sndUna < c.totalBytes) (idle : s.nextPsn = s.sndUna) : need c s = .send := by
  have empty : inFlightPackets c s = 0 := by
    simp only [inFlightPackets, packetsForBytes, divCeil, idle, Nat.sub_self, Nat.zero_add]
    split
    · rfl
    · exact Nat.div_eq_of_lt (by omega)
  have one : 1 ≤ allowedPackets (effectiveCwndQ16 s) := Nat.le_max_left ..
  have open_ : windowOpen c s = true := by simp only [windowOpen, empty, decide_eq_true_eq]; omega
  simp only [need, Nat.not_le.mpr left, idle, open_, ite_false, decide_false, Bool.not_true, Bool.or_false, Bool.false_eq_true]

/-- **A sender with data left and nothing on its way waits at the card or it has a tick**, after each step, unless its turn comes
after the end of the run. `past` is about a sender that had stopped before the step, and it holds again after it. -/
theorem settle_served {byNs stopNs : Nat} (left : s.sndUna < c.totalBytes) (idle : s.nextPsn = s.sndUna)
    (past : ∀ t, s.pacer = .stopped t → stopNs < t) :
    let after := settle c byNs stopNs s
    after.pacer = .waiting ∨ (∃ t, after.pacer = .armed t) ∨ ∃ t, after.pacer = .stopped t ∧ stopNs < t := by
  dsimp only [settle]
  rw [need_send left idle]
  rcases s.pacer.next_send (turnNs s) (turnNs s) byNs stopNs with wait | tick | ⟨t, stop⟩
  · exact .inl wait
  · exact .inr (.inl tick)
  · refine .inr (.inr ⟨t, stop, ?_⟩)
    by_cases before : s.pacer = .stopped t
    · exact past t before
    · exact (Turn.Pacer.next_stopped stop before).2.2.2.2

/-- The end of the run stays before the turn of a sender that has stopped. -/
theorem settle_past {byNs stopNs : Nat} (past : ∀ t, s.pacer = .stopped t → stopNs < t) :
    ∀ t, (settle c byNs stopNs s).pacer = .stopped t → stopNs < t := by
  intro t stop
  by_cases before : s.pacer = .stopped t
  · exact past t before
  · exact (Turn.Pacer.next_stopped stop before).2.2.2.2

end SwiftSpec
