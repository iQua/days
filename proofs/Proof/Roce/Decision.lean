import Proof.Roce.Retain
import Proof.Roce.Stale

/-! The event's clock question and the observable transport result.
The controller input below is the one after earlier instants have
been materialized, before the echo or freeze is applied. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def frontier (r : RoceGenerator) (h : RoceAckHeader) :=
  max r.snd_una.val h.acknowledgment.val

def enabled (r : RoceGenerator) := decide ((senderConfig r).congestionControl = .dcqcn)

def feed (r : RoceGenerator) (h : RoceAckHeader) : Bool :=
  h.ce_echo && frontier r h < r.pacer.total_bytes.val && enabled r

def freeze (r : RoceGenerator) (h : RoceAckHeader) : Bool :=
  r.snd_una.val < r.pacer.total_bytes.val && r.pacer.total_bytes.val ≤ frontier r h && enabled r

def clockAnswer (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader)
    (nack : Bool) (now stop : U64) :=
  if RoceSpec.fresh r.snd_una.val h.acknowledgment.val nack then
    decide (feedbackTime g r now ≤ stop.val)
  else decide (g.next_emission.departure_time_ns.val ≤ stop.val)

def intended (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader)
    (nack : Bool) (now stop : U64) (d : DcqcnController) : SenderResult :=
  onFeedback (senderConfig r) d.current_rate_bps.val now.val h.acknowledgment.val
    (controllerDue d) nack (some h.ce_echo) (clockAnswer g r h nack now stop)
    (windowFloor g r) (senderState g r)

def feedbackFits (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader)
    (nack : Bool) (now : U64) : Prop :=
  ackFits g r h.acknowledgment nack now ∧
    (freshAck (senderState g r) h.acknowledgment.val nack →
      r.window_parked = false → gridFits (updated g r h.acknowledgment nack now) now)

structure BeforeEcho (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (h : RoceAckHeader) (nack : Bool) (now stop : U64)
    (j : FlowGeneratorState) (a : RoceGenerator) (t : Option U64) : Prop where
  run : qp.acknowledge g r p h.acknowledgment nack now stop =
    ok (.Ok (changes g r h.acknowledgment nack now t), j, a)
  control : a.controller = r.controller
  una : a.snd_una.val = frontier r h
  mode : enabled a = enabled r
  unique : a.window_parked = true → t = none

structure Reacted (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader)
    (nack : Bool) (now stop : U64) (d : DcqcnController)
    (j : FlowGeneratorState) (a : RoceGenerator) (t : Option U64) : Prop where
  frame : retimed g j
  config : senderConfig a = senderConfig r
  control : a.controller = d
  token : a.pacing_timer_payload = r.pacing_timer_payload
  una : a.snd_una.val = frontier r h
  floor : Retained g r.window_parked j a
  view : responseView j a = (intended g r h nack now stop d).state
  timer : t.map UScalar.val = (intended g r h nack now stop d).stopQuery.filter (· ≤ stop.val)
  stopQuery : RoceSpec.consistentStop stop.val (clockAnswer g r h nack now stop)
    (intended g r h nack now stop d)
  silent : (intended g r h nack now stop d).emission = none

theorem fresh_at (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader) (nack : Bool) :
    RoceSpec.fresh r.snd_una.val h.acknowledgment.val nack = true ↔
      freshAck (senderState g r) h.acknowledgment.val nack := fresh_test (senderState g r) h.acknowledgment.val nack

theorem stale_frontier (g : FlowGeneratorState) (r : RoceGenerator) (h : RoceAckHeader)
    (nack : Bool) (stale : ¬freshAck (senderState g r) h.acknowledgment.val nack) :
    frontier r h = r.snd_una.val := by
  unfold frontier
  cases nack <;> simp [freshAck, senderState] at stale <;> omega

theorem fresh_intended (g : FlowGeneratorState) (r : RoceGenerator)
    (h : RoceAckHeader) (nack : Bool) (now stop : U64) (d : DcqcnController)
    (fixed : d.config = r.controller.config)
    (hf : freshAck (senderState g r) h.acknowledgment.val nack)
    (fit : ackFits g r h.acknowledgment nack now) :
    let a := controlled (updated g r h.acknowledgment nack now) d
    intended g r h nack now stop d =
      settled (senderConfig a) d.current_rate_bps.val
        (freshRestart (senderConfig a) d.current_rate_bps.val now.val
          (controllerDue d) (decide (feedbackTime g a now ≤ stop.val))
          (windowFloor g a) (senderState g a)) := by
  intro a
  have cfg : senderConfig a = senderConfig r := same_config r d fixed
  have view : senderState g a =
      afterAck (senderConfig r) now.val h.acknowledgment.val nack (senderState g r) :=
    updated_view g r _ _ now hf (fit hf)
  rw [intended, feedback_fresh _ _ _ _ _ _ _ _ _ _ hf, view, cfg, clockAnswer,
    ite_eq_left ((fresh_at g r h nack).mpr hf)]
  rfl

theorem feedback_domain (g : FlowGeneratorState) (r : RoceGenerator) (now : U64)
    (varOk : variableOk r) (fits : r.window_parked = false → gridFits r now) :
    feedbackDomain g r now :=
  ⟨fits, fun live _ _ => boundDomain_pending r varOk live.2.1⟩

theorem fresh_query (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (rate due : Nat) (t : Nat)
    (query : (freshRestart (senderConfig r) rate now.val due
      (decide (feedbackTime g r now ≤ stop.val)) (windowFloor g r) (senderState g r)).2 = some t) :
    t = feedbackTime g r now := by
  simp only [freshRestart, restart, windowFloor, feedbackTime] at query
  cases hw : r.window_parked <;> simp only [hw, Bool.false_eq_true, ite_false, ite_true] at query
  · simp only [feedbackTime, hw, Bool.false_eq_true, ite_false, gridTick]
    split_ifs at query <;> simp [senderState] at query <;> exact query.symm
  · simp only [feedbackTime, hw, ite_true]
    by_cases early : now.val ≤ g.next_emission.departure_time_ns.val
    · rw [max_eq_right early]
      simp only [early, ite_true] at query
      split_ifs at query <;> simp at query <;> exact query.symm
    · rw [max_eq_left (Nat.le_of_not_ge early)]
      simp only [early, ite_false] at query
      split_ifs at query <;> simp at query <;> exact query.symm

end RoceProof
