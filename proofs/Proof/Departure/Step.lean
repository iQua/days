import Proof.Queue.Bridge
import Proof.Queue.MarkAtDeparture

/-!
# `executor/src/mark_point.rs` is the mark at departure of the specification

[The specification](../Queue/MarkAtDeparture.lean) also governs the arrival and replay proofs in Queue.
-/

namespace DepartureProof

open Aeneas Aeneas.Std Result Protocols RustTime QueueSpec
open EcnProof (cfg action draws)
open QueueProof (ramp toAqm)

def pointOf : mark_point.MarkPoint → MarkPoint
  | .Arrival => .arrival
  | .Departure => .departure

def refusalOf : mark_point.MarkRefusal → MarkRefusal
  | .NoRamp => .noRamp
  | .LinkCredits => .linkCredits

def isRamp : Policy → Bool
  | .tailDrop _ => false
  | .ramp _ => true

/-- **The checks of `ecn_mark`.** -/
theorem refusal_refines (m : mark_point.MarkPoint) (pol : Policy) (credits : Bool) :
    ∃ r, mark_point.refusal m (isRamp pol) credits = ok r ∧ r.map refusalOf = (pointOf m).refusal pol credits := by
  cases m <;> cases pol <;> cases credits <;> exact ⟨_, rfl, rfl⟩

/-- The capacity-only decision used by the queue. -/
theorem arriving_decision (p : model.EcnRampPolicy) (valid : (ramp (cfg p)).admissible)
    (queued size : U64) (u : Nat) :
    mark_point.arriving p queued size =
      ok (action (toAqm ((ramp (cfg p)).decide false queued.val size.val u))) := by
  unfold mark_point.arriving
  rw [EcnProof.decision_exact, EcnProof.withDraw, ite_eq_right (by simp [draws]), EcnProof.expected,
    QueueProof.decide_refines _ ((QueueProof.admissible_iff _).mpr valid) _ _ _ _ (by norm_num [word])]
  congr 3

/-- **The arrival with the option** is `MarkPoint.onArrival`: the decision for a packet that cannot be marked. A kept packet joins as it
came, and only a drop has a row. No variate matters. -/
theorem arriving_refines (p : model.EcnRampPolicy) (valid : (ramp (cfg p)).admissible) (queued size : U64) (port : Port)
    (x : Packet) (u : Nat) (depth : queued.val = port.depth) (bytes : size.val = x.bytes) :
    ∃ a, mark_point.arriving p queued size = ok (action (toAqm a)) ∧ a ≠ .mark ∧
      MarkPoint.departure.onArrival (.ramp (ramp (cfg p))) port x u false =
        some (port.accept x a, a, if a = .drop then aqmRow (.ramp (ramp (cfg p))) port.depth x a else none) := by
  refine ⟨(ramp (cfg p)).decide false queued.val size.val u, ?_, arrival_unmarked _ _ _ _, ?_⟩
  · exact arriving_decision p valid queued size u
  · rw [depth, bytes]; rfl

/-- **The departure** is `Ramp.leaving`, for every variate that the draw gives. It never drops a packet of a queue within its
capacity. The draw is not run where the mark does not depend on it. -/
theorem leaving_refines {T : Type} (draw : core.ops.function.FnOnce T Unit U64) (p : model.EcnRampPolicy)
    (valid : (ramp (cfg p)).admissible) (behind : U64) (capable : Bool) (arg : T) (u : U64)
    (gives : draws (cfg p) capable behind.val 0 → draw.call_once arg () = ok u) :
    mark_point.leaving draw p behind capable arg = ok (action (toAqm ((ramp (cfg p)).leaving capable behind.val u.val))) ∧
      (behind.val ≤ p.capacity_bytes.val → (ramp (cfg p)).leaving capable behind.val u.val ≠ .drop) := by
  have formed := (QueueProof.admissible_iff _).mpr valid
  constructor
  · unfold mark_point.leaving
    rw [EcnProof.decision_refines draw p behind 0#u64 capable arg u fun d => ⟨gives d, EcnProof.draw_product_fits formed u⟩,
      QueueProof.decide_refines _ formed _ _ _ _ (u.hBounds)]
    rfl
  · intro fits
    rw [leaving_eq _ _ _ _ fits (by have := U64.le_max p.capacity_bytes; simp only [ramp, cfg, maxWord, word]; omega)]
    split <;> simp

/-- What the caller does with the decision: the packet on the wire has the mark exactly if it had one before or the ramp says so. -/
theorem leave_mark (r : Ramp) (behind : Nat) (x : Packet) (u : Nat) :
    (MarkPoint.departure.leave (.ramp r) behind x u).1 =
      { x with ce := x.ce || r.leaving x.capable behind u = .mark } := by
  simp only [MarkPoint.leave]
  cases r.leaving x.capable behind u <;> simp [Packet.after]

end DepartureProof
