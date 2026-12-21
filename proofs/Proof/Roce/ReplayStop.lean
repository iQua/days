import Proof.Roce.Fronts

/-! LeanGuard reads the stop answer from the post-transition pacer.
If the transition never asked for a tick, either answer replays it. -/

namespace RoceProof

open LeanGuard.Days.Roce

def Recoverable (run : Bool → SenderResult) : Prop :=
  run true = run false ∨
    (run true).state.pacer ≠ .stopped ∧ (run false).state.pacer = .stopped

theorem Recoverable.replay {run : Bool → SenderResult} (h : Recoverable run) (within : Bool) :
    run ((run within).state.pacer != .stopped) = run within := by
  rcases h with same | ⟨on, off⟩
  · generalize ((run within).state.pacer != .stopped) = b
    cases within <;> cases b <;>
      first | rfl | exact same | exact same.symm
  · cases within
    · rw [off]; rfl
    · rw [bne_iff_ne.mpr on]

theorem restart_recoverable (c : SenderConfig) (s : SenderState) (rate n : Nat) (clocked : Bool) :
    Recoverable (fun b => settled c rate (restart c n b clocked s)) := by
  simp only [Recoverable, restart, Bool.false_eq_true, ite_false, ite_true]
  split
  · exact .inl rfl
  · rename_i active
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at active
    right
    simp [settled, settle, active.2]

theorem fresh_recoverable (c : SenderConfig) (s : SenderState) (rate n due : Nat)
    (floor : Option Nat) :
    Recoverable (fun b => settled c rate (freshRestart c rate n due b floor s)) := by
  simp only [Recoverable, freshRestart, Bool.false_eq_true, ite_false, ite_true]
  split
  · exact .inl rfl
  · rename_i active
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at active
    cases floor with
    | none => exact restart_recoverable c s rate n false
    | some f =>
      simp only
      split
      · split
        · exact .inl rfl
        · right
          simp [settled, settle, active.2]
      · exact restart_recoverable c s rate n true

theorem feedback_recoverable (c : SenderConfig) (s : SenderState) (rate n ack due : Nat)
    (nack : Bool) (ce : Option Bool) (floor : Option Nat) :
    Recoverable (fun b => onFeedback c rate n ack due nack ce b floor s) := by
  by_cases valid : freshAck s ack nack
  · simp only [feedback_fresh _ _ _ _ _ _ _ _ _ _ valid]
    exact fresh_recoverable ..
  simp only [Recoverable, onFeedback, ite_eq_left (stale_condition _ _ _ valid)]
  cases floor
  · exact .inl rfl
  · simp only [ite_true, Bool.false_eq_true, ite_false]
    split
    · rename_i recheck
      have active : s.sndUna < c.totalBytes := by simp at recheck; grind
      right
      simp [settle, Nat.not_le.mpr active]
    · exact .inl rfl

theorem finish_recoverable (c : SenderConfig) (s : SenderState) (rate n due : Nat)
    (e : Option Emission) (order : s.sndUna ≤ s.nextPsn) :
    Recoverable (fun b => finishTick c rate n due b s e) := by
  simp only [Recoverable, finishTick, Bool.false_eq_true, ite_false, ite_true]
  by_cases todo : s.nextPsn < c.totalBytes
  · have active := Nat.not_le.mpr (order.trans_lt todo)
    simp only [todo, ite_true]
    split <;> right <;> simp [settle, active]
  · simp [todo]

theorem paid_order (c : SenderConfig) (s : SenderState) (rate n : Nat)
    (order : s.sndUna ≤ s.nextPsn) :
    (pay c rate n s).1.sndUna ≤ (pay c rate n s).1.nextPsn := by
  simp only [pay]
  split_ifs <;> simp only [withDeadline] <;> omega

theorem tick_recoverable (c : SenderConfig) (s : SenderState) (rate n due : Nat)
    (order : s.sndUna ≤ s.nextPsn) :
    Recoverable (fun b => onTick c rate rate n due b s) :=
  finish_recoverable c (pay c rate n s).1 rate n due (pay c rate n s).2
    (paid_order c s rate n order)

end RoceProof
