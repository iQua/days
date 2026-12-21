import Proof.Roce.Movement
import Proof.Roce.Ceiling
import Proof.Roce.Timeline

/-! Charging an open replay costs an ordinary slot. A closed-window
tick consumes only its own pacing event and cannot grow credit. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RustTime.image
open PfcControl.Grid (senderConfig senderState)

def Accrued (c : SenderConfig) (initial used : Nat) (s : SenderState) : Prop :=
  s.creditQuanta ≤ initial + used * tickCredit c c.maximumRateBps

variable {c : SenderConfig} {s : SenderState} {initial used rate : Nat}

theorem Accrued.deposit (h : Accrued c initial used s) (cap : rate ≤ c.maximumRateBps) :
    s.creditQuanta + tickCredit c rate ≤
      initial + (used + 1) * tickCredit c c.maximumRateBps := by
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact Nat.add_le_add h (Nat.mul_le_mul_right _ cap)

theorem Accrued.tick (h : Accrued c initial used s) (cap : rate ≤ c.maximumRateBps)
    (n due stop : Nat) (paused : Bool) :
    let blocked := decide (s.nextPsn < c.totalBytes ∧ windowBound c rate s)
    let cost := if paused then 1 else charge blocked
    Accrued c initial (used + cost) (RoceSpec.tick c s rate n due stop paused).state := by
  have add := h.deposit cap
  dsimp only
  rw [RoceSpec.tick]
  split
  · exact (Nat.le_add_right s.creditQuanta _).trans add
  · split
    · rename_i block
      rw [decide_eq_true block]
      exact h
    · rename_i free
      rw [decide_eq_false free, tick_parts]
      unfold Accrued
      simp only [(finish_same ..).credit, pay, charge, Bool.false_eq_true, ite_false]
      split_ifs <;> simp only [withDeadline] <;> omega

theorem Accrued.other (h : Accrued c initial used s) (rate n ack due : Nat)
    (nack within : Bool) (ce : Option Bool) (floor : Option Nat) :
    Accrued c initial used (onFeedback c rate n ack due nack ce within floor s).state ∧
    Accrued c initial used (onTimeout c rate n within s).state ∧
    Accrued c initial used (onResume c rate n within s).state := by
  unfold Accrued
  rw [(feedback_data ..).credit, timeout_data.credit, release_data.credit, ackState]
  split <;> exact ⟨h, h, h⟩

/-- The validator's credit check pays for the next addition at every
ordinary slot. Pacing restarts themselves consume no credit. -/
theorem Admitted.next_credit {g : FlowGeneratorState} {r a : RoceGenerator} {i : Inventory}
    {j : FlowGeneratorState} {bill : Usage} {replies : Nat} (entry : Admitted g r i)
    (same : senderConfig a = senderConfig r)
    (cap : Capped (DcqcnProof.cfg a.controller.config) (DcqcnProof.state a.controller))
    (credit : Accrued (senderConfig r) r.pacer.credit_quanta.val used (senderState j a))
    (slot : used < bill.ordinary)
    (funds : Funded (senderConfig r) (initialState g r) i.stop.val (i.first.map Aeneas.Std.UScalar.val)
      (opportunityCount g r i.gated i.stop i.first) replies r.window_parked bill) :
    credited a ≤ maxU128 := by
  have allowed : a.controller.current_rate_bps.val ≤ (senderConfig r).maximumRateBps := by
    rw [← same]; exact cap.1
  have amount := credit.deposit allowed
  have room := of_decide_eq_true entry.credit
  rw [credited, same]
  exact amount.trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.lt_of_lt_of_le slot funds.data)) _).trans room)

end RoceProof
