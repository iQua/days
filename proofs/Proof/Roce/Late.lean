import Proof.Roce.Fresh

/-! Stale feedback never moves either frontier and never renews an RTO.
An echo on a stale packet can still reopen a parked variable window. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.dcqcn LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState)

def retry (r : RoceGenerator) (h : RoceAckHeader) : Bool :=
  feed r h && r.variable_window && r.window_parked

theorem stale_intended (g : FlowGeneratorState) (r : RoceGenerator)
    (h : RoceAckHeader) (nack : Bool) (now stop : U64) (d : DcqcnController)
    (stale : ¬freshAck (senderState g r) h.acknowledgment.val nack) :
    intended g r h nack now stop d =
      if retry r h then
        settled (senderConfig r) d.current_rate_bps.val (rechecked g (controlled r d) now stop)
      else settled (senderConfig r) d.current_rate_bps.val (senderState g r, none) := by
  simp only [intended, onFeedback, stale_condition _ _ _ stale, ite_true, clockAnswer,
    ite_eq_right (mt (fresh_at g r h nack).mp stale)]
  simp only [retry, feed, stale_frontier g r h nack stale, enabled, windowFloor]
  cases hw : r.window_parked
  · simp [settled]
  · simp only [rechecked, dueBy, controlled, Bool.and_eq_true, decide_eq_true_eq,
      Option.some.injEq, and_true, ite_true, settled,
      show (senderConfig r).variableWindow = r.variable_window from rfl,
      show (senderConfig r).totalBytes = r.pacer.total_bytes.val from rfl,
      show (senderState g r).sndUna = r.snd_una.val from rfl]
    split_ifs <;> first | rfl | grind

theorem recheck_retains (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (pre : floorOk g r)
    {t : Option U64} {j : FlowGeneratorState} {a : RoceGenerator}
    (step : recheck_window_park_due g r now stop = ok (t, j, a)) :
    Retained g r.window_parked j a := by
  rw [recheck_all, ok.injEq] at step
  split at step
  · unfold floorTick at step
    split at step <;> simp only [Prod.mk.injEq] at step <;>
      rcases step with ⟨rfl, rfl, rfl⟩ <;> simp [Retained, waiting, updateStatus, PfcControl.Grid.status]
  · simp only [Prod.mk.injEq] at step
    rcases step with ⟨rfl, rfl, rfl⟩
    exact unchanged_floor g r pre

theorem stale_refines (g : FlowGeneratorState) (r : RoceGenerator) (p : PacketDescriptor)
    (h : RoceAckHeader) (nack : Bool) (now stop : U64) (d : DcqcnController)
    (floor : floorOk g r) (bound : h.acknowledgment.val ≤ g.bytes_emitted.val)
    (stale : ¬freshAck (senderState g r) h.acknowledgment.val nack)
    (fixed : d.config = r.controller.config) :
    ∃ j a t, BeforeEcho g r p h nack now stop g r none ∧
      retest g r none d (feed r h) now stop = ok (t, j, a) ∧ Reacted g r h nack now stop d j a t := by
  have hf := mt (fresh_at g r h nack).mp stale
  have old := stale_frontier g r h nack stale
  have before : BeforeEcho g r p h nack now stop g r none := by
    refine ⟨?_, rfl, old.symm, rfl, fun _ => rfl⟩
    simp [acknowledge_cases, Nat.not_lt.mpr bound, hf, noTimers, changes, removeTime, installTime]
  have cfg := same_config r d fixed
  have answer := stale_intended g r h nack now stop d stale
  change ∃ j a t, _ ∧ (if retry r h then recheck_window_park_due g (controlled r d) now stop
    else ok (none, g, controlled r d)) = ok (t, j, a) ∧ _
  by_cases check : retry r h = true
  · rw [ite_eq_left check] at answer
    have hw : r.window_parked = true := by
      simp only [retry, Bool.and_eq_true] at check
      exact check.2
    obtain ⟨t, j, a, result, m⟩ := recheck_refines g (controlled r d) now stop (floor hw).1
    refine ⟨j, a, t, before, by rw [ite_eq_left check]; exact result, m.writes,
      m.config.trans cfg, m.control, m.token, ?_, recheck_retains g (controlled r d) now stop floor
        result, ?_, ?_, ?_, ?_⟩
    · rw [m.acknowledged, old]
      rfl
    · rw [answer, ← cfg]
      exact m.view
    · rw [answer]
      exact m.scheduled
    · rw [answer, clockAnswer, ite_eq_right hf]
      intro x query
      simp only [settled, rechecked] at query
      split_ifs at query <;> simp at query <;> rw [← query, decide_eq_true_eq]
    · rw [answer]; rfl
  · rw [ite_eq_right check] at answer
    refine ⟨g, controlled r d, none, before, by rw [ite_eq_right check], rfl, cfg, rfl, rfl,
      old.symm, unchanged_floor g (controlled r d) floor, ?_, ?_, ?_, ?_⟩
    · rw [answer, ← cfg]; rfl
    · rw [answer]; rfl
    · rw [answer]; intro _ h; contradiction
    · rw [answer]; rfl

end RoceProof
