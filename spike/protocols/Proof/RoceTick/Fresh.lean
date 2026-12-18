import Proof.RoceTick.Hidden

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

theorem first_unpriced (p : SenderTrack) (w : SenderRow) (rate : Nat)
    (fresh : p.flows.get? (w.nodeId, w.flowId) = none)
    (initial : w.before = initialSender w.config w.before.gridAnchorNs rate) :
    ∃ f, unpricedPrior p w rate f := by
  have pair (b : Nat × Option Nat) :
      ∃ f : FlowTrack, f.pauseParked = false ∧ (f.rateLow, f.rateHigh) = b := by
    exact ⟨{initialFlow w with rateLow := b.1, rateHigh := b.2}, rfl, rfl⟩
  obtain ⟨f, parked, limits⟩ := pair (firstBounds w.config rate)
  refine ⟨f, ?_⟩
  rw [unpricedPrior, fresh]
  exact ⟨parked, limits, initial⟩

theorem passive_tick (c : SenderConfig) (rate now due : Nat) (inside : Bool) (s : SenderState) :
    (onTick c rate rate now due inside s).state.sndUna = s.sndUna := by
  have hd : (debit c rate now s).1.sndUna = s.sndUna := by
    simp only [debit, withDeadline]
    split_ifs <;> rfl
  rw [factor, finish_cases]
  dsimp only
  split_ifs <;> exact hd

theorem passive_row {w : SenderRow} {rate stopNs : Nat} (h : Local w rate stopNs) :
    w.after.sndUna = w.before.sndUna := by
  rw [h.state, inferred]
  split_ifs
  · rfl
  · rfl
  · exact passive_tick ..

theorem first_join {w : SenderRow} {rate stopNs : Nat} (h : Local w rate stopNs) :
    checkControllerJoin w none none (some rate) 0 none = .ok (some rate, none) := by
  cases mode : w.config.congestionControl <;>
    simp [checkControllerJoin, h.tag, mode, passive_row h, requireAt] <;> rfl

def payloadOrder (p : SenderTrack) (w : SenderRow) : Prop :=
  ∀ id previous, w.emittedPayload = some id → p.lastPayload.get? w.nodeId = some previous →
    previous < id

theorem first_context (p : SenderTrack) (w : SenderRow) (rate stopNs : Nat)
    (h : Local w rate stopNs) (fresh : p.flows.get? (w.nodeId, w.flowId) = none)
    (initial : w.before = initialSender w.config w.before.gridAnchorNs rate)
    (rateEq : rate = w.config.initialRateBps) (priced : w.rateBps = some rate)
    (due : w.controllerDueNs = maxU64) (room : w.key.timeNs + w.config.rtoNs ≤ maxU64)
    (ordered : payloadOrder p w) :
    Context p w none (initialFlow w) rate none := by
  refine ⟨?_, ?_, ?_, due, fun _ => rateEq, room, ordered⟩
  · rw [continuity, fresh]
    exact ⟨rfl, rate, priced, initial⟩
  · have empty : w.before.rtoDeadlineNs = none := congrArg SenderState.rtoDeadlineNs initial
    rw [empty]; rfl
  · refine ⟨some rate, ?_, rfl⟩
    simp only [initialFlow, priced]
    exact first_join h

theorem first_priced (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (o : Output) (line : Nat)
    (ready : Ready i g r key) (h : Faithful i g r false o)
    (initial : senderState g r = initialSender (senderConfig r)
      (senderState g r).gridAnchorNs r.controller.current_rate_bps.val) :
    (row i g r key dataClass o line).rateBps = some r.controller.current_rate_bps.val := by
  have zero : (senderState g r).nextPsn = 0 := congrArg SenderState.nextPsn initial
  have empty := first_window (senderConfig r) r.controller.current_rate_bps.val _ zero
  have openGate : reason g r false = none := by simp [reason, policy, empty]
  have cfg := ready.config
  simp only [validSenderConfig, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at cfg
  have pos : 0 < (senderConfig r).totalBytes := cfg.2.2.1
  have hp : r.next_psn < r.pacer.total_bytes := by
    rw [UScalar.lt_equiv]
    change (senderState g r).nextPsn < (senderConfig r).totalBytes
    rw [zero]
    exact pos
  simp only [row, h.rate, openGate, reportedRate, hp, decide_true, Option.isNone_none,
    Bool.true_and, ite_true, Option.map_some]

end RoceTickProof
