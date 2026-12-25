import LeanGuard.Days.DcqcnEventLog
import Proof.Roce.Control
import Proof.Time.Key

/-!
# The rows of a controller with DCQCN

A step writes a row of the controller only if its rate changes or may have changed, or if the sender ends. The checker of a sender
takes the rate from such a row, and else the rate from before the step. `Advanced.join` and `reacted_join` say that this is the
present rate.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.dcqcn DcqcnProof LeanGuard.Days.Dcqcn

def controllerKind : DcqcnTransitionKind → LeanGuard.Days.DcqcnEventLog.Kind
  | .Feedback => .feedback
  | .Tick => .tick
  | .Advance => .advance

/-- A row of a controller, as the checker reads it. -/
def controllerRow (x : DcqcnTransitionRecord) (line : Nat) : LeanGuard.Days.DcqcnEventLog.Row where
  key := EventProof.key x.key
  nodeId := x.node.val
  flowId := x.flow.val
  kind := controllerKind x.kind
  boundNs := x.bound_ns.val
  frozen := x.frozen
  counts := counts x.advance
  config := cfg x.before.config
  before := state x.before
  after := state x.after
  srcLine := line

/-- The rate that the checker of a sender takes from the row of the controller. -/
def rateAfter (row : Option DcqcnTransitionRecord) (line old : Nat) : Nat :=
  ((row.map (controllerRow · line)).map (·.after.currentRateBps)).getD old

variable {old current : DcqcnController} {line : Nat}

/-- A controller without a change of the rate and without an echo does not change. -/
theorem idle {v : Config} {s : State} {b : Nat}
    (none_ : (materialize v s b).2.increaseFires + (materialize v s b).2.decreaseCuts = 0) : materialize v s b = (s, {}) := by
  have grows : ∀ s a, a.increaseFires + a.decreaseCuts ≤ (materialize v s b a).2.increaseFires + (materialize v s b a).2.decreaseCuts := by
    intro s a
    fun_induction materialize v s b a <;> simp only at * <;> omega
  by_cases stop : b ≤ min (increaseDue s) (decreaseDue s) ∨ maxU64 ≤ min (increaseDue s) (decreaseDue s) ∨ v.increaseIntervalNs = 0
  · rw [materialize, dite_eq_left stop]
  · exfalso
    rw [materialize, dite_eq_right stop] at none_
    split at none_
    · have := grows (increaseFire v s (increaseDue s)) { increaseFires := 0 + 1 }
      simp only [Nat.zero_add] at this none_
      omega
    · have := grows (decreaseCheck v (alphaThrough v s (decreaseDue s)).1 (decreaseDue s))
        { alphaTicks := 0 + (alphaThrough v s (decreaseDue s)).2, decreaseCuts := 0 + 1 }
      simp only [Nat.zero_add] at this none_
      omega

/-- After a tick or a frame. -/
theorem Advanced.join {parent : Event} {id : FlowId} {frozen : Bool} {row : Option DcqcnTransitionRecord}
    (h : Advanced parent id true frozen old current row) : rateAfter row line old.current_rate_bps.val = current.current_rate_bps.val := by
  have line_ := h.row
  have same := h.state_
  cases frozen <;> simp only [true_and, Bool.false_eq_true, ite_true, ite_false] at line_ same
  · split at line_
    · obtain ⟨b, a, -, -, rfl⟩ := line_
      rfl
    · rename_i none_
      subst line_
      rw [idle (by omega)] at same
      exact (congrArg State.currentRateBps same).symm
  · subst line_
    exact (congrArg State.currentRateBps same).symm

/-- After a reply or a timeout. `k` counts the timers of the controller. -/
theorem reacted_join {r : RoceGenerator} {halt finish cut : Bool} {now : U64} {d : DcqcnController} {k : DcqcnAdvance}
    (h : (state d, counts k) = reacted r halt finish cut now)
    (none_ : (cut || finish || (0 < (counts k).increaseFires + (counts k).decreaseCuts)) = false) :
    d.current_rate_bps.val = rate r := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at none_
  obtain ⟨⟨rfl, rfl⟩, still⟩ := none_
  have same : state d = state r.controller := by
    unfold reacted at h
    cases halt
    · simp only [Bool.false_eq_true, ite_false] at h
      have counted := congrArg Prod.snd h
      dsimp only at counted
      rw [counted] at still
      rw [idle (by omega)] at h
      exact congrArg Prod.fst h
    · exact congrArg Prod.fst h
  exact congrArg State.currentRateBps same

end RoceProof
