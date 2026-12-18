import Proof.DcqcnHost.Decode
import LeanGuard.Days.RoceEventLog

namespace DcqcnHostProof

open LeanGuard.Days.Dcqcn LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row Kind)

/-- Scalar's phase-zero feedback and freeze guards, on projected sender
    inputs. The checker applies its due test to both arrivals and timers. -/
def complete (w : SenderRow) : Bool := decide (w.before.sndUna ≥ w.config.totalBytes)

def echo (w : SenderRow) : Bool :=
  (w.kind = .ack || w.kind = .nack) && w.inputCeEcho = some true &&
    w.after.sndUna < w.config.totalBytes

def freezes (w : SenderRow) : Bool :=
  !complete w && w.after.sndUna ≥ w.config.totalBytes

def pastDue (w : SenderRow) (previous : Option State) : Bool :=
  !complete w && previous.any
    (fun c => min (increaseDue c) (decreaseDue c) < w.key.timeNs + w.key.phase)

def requested (w : SenderRow) (previous : Option State) : Prop :=
  w.config.congestionControl ≠ .none ∧ (echo w ∨ freezes w ∨ pastDue w previous)

def rateFits (rate : Nat) (known : Option Nat) (low : Nat) (high : Option Nat) : Prop :=
  match known with
  | some r => rate = r
  | none => low ≤ rate ∧ high.all (rate < ·)

private theorem require_ok {α : Type} (role : String) (line : Nat) (c : Bool) (msg : String)
    (k : Unit → Except String α) (x : α) :
    (requireAt role line c msg >>= k) = .ok x ↔ c ∧ k () = .ok x := by
  cases c
  · exact iff_of_false (by intro h; cases h) (fun h => by cases h.1)
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

private theorem pure_success {α : Type} (x y : α) :
    (pure x : Except String α) = .ok y ↔ x = y := ⟨Except.ok.inj, congrArg Except.ok⟩

theorem missing_iff (w : SenderRow) (previous : Option State)
    (known : Option Nat) (low : Nat) (high : Option Nat) (out : Option Nat × Option State) :
    checkControllerJoin w none previous known low high = .ok out ↔
      ¬requested w previous ∧ (known, previous) = out := by
  by_cases mode : w.config.congestionControl = .none <;>
    simp only [checkControllerJoin, requested, pastDue, freezes, echo, complete, mode,
      ite_true, ite_false, require_ok, pure_success] <;>
    simp only [ne_eq, mode, not_true_eq_false, not_false_eq_true, not_or, false_and, true_and,
      Bool.not_eq_true', Bool.not_eq_true, and_assoc]

theorem present_iff (w : SenderRow) (d : Row) (previous : Option State)
    (known : Option Nat) (low : Nat) (high : Option Nat) (out : Option Nat × Option State) :
    checkControllerJoin w (some d) previous known low high = .ok out ↔
      d.nodeId = w.nodeId ∧ requested w previous ∧
      d.kind = (if echo w then .feedback else .advance) ∧ d.frozen = freezes w ∧
      d.config.maximumRateBps = w.config.maximumRateBps ∧
      d.config.initialRateBps = w.config.initialRateBps ∧
      (∀ c, previous = some c → d.before = c) ∧
      rateFits d.before.currentRateBps known low high ∧
      (some d.after.currentRateBps, some d.after) = out := by
  by_cases mode : w.config.congestionControl = .none
  · simp [checkControllerJoin, mode, requested]
  · cases previous <;> cases known <;>
      simp only [checkControllerJoin, requested, pastDue, freezes, echo, complete, mode,
        ite_false, rateFits, revealRate, require_ok, pure_success] <;>
      simp [mode, or_assoc, and_assoc]

end DcqcnHostProof
