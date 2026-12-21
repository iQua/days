import Proof.Roce.Finish
import Proof.Pfc.Settlement

/-! The ordinary response supplies the two cursors, installation status
and independent window bit to the PFC inventory proof. The host writes
the settled sender at the same table position. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState pacerFor status)
open PfcControl.HostRole (Transport expected Signal)

def responseView (j : FlowGeneratorState) (a : RoceGenerator) : SenderState :=
  settle (senderConfig a) a.controller.current_rate_bps.val (senderState j a)
    (status j.next_emission.status)

def writes (g j : FlowGeneratorState) : Prop :=
  j = {g with
    next_emission := {g.next_emission with
      status := j.next_emission.status
      departure_time_ns := j.next_emission.departure_time_ns}
    feedback := {g.feedback with arrivals := j.feedback.arrivals}}

theorem writes_retimed {g j : FlowGeneratorState} (h : retimed g j) : writes g j := by
  unfold writes
  rw [h]

theorem total_same {r a : RoceGenerator} (eq : senderConfig a = senderConfig r) :
    a.pacer.total_bytes = r.pacer.total_bytes := by
  rw [UScalar.eq_equiv]
  exact congrArg SenderConfig.totalBytes eq

theorem transport_of_view {g j : FlowGeneratorState} {r a : RoceGenerator}
    {answer : SenderState × Bool} (frame : writes g j)
    (cfg : senderConfig a = senderConfig r)
    (view : responseView j a = answer.1) (floor : a.window_parked = answer.2) :
    Transport g j r a answer := by
  refine ⟨frame, total_same cfg, ?_, ?_, ?_, ?_, floor⟩
  · rw [← view]; rfl
  · rw [← view]; rfl
  · rw [← view]
    cases h : a.pacer_armed <;>
      simp [responseView, settle, senderState, h, pacerFor]
    split_ifs <;> simp
  · intro off unfinished
    rw [← view]
    simp [responseView, settle, senderConfig, senderState, pacerFor, off, Nat.not_le.mpr unfinished]
    split <;> simp_all

variable {g j : FlowGeneratorState} {r a : RoceGenerator} {stop : U64}
  {out : SenderState × Option Nat} {tick : Option U64}

theorem RestartMatches.view (m : RestartMatches g r stop out tick j a) :
    responseView j a = settle (senderConfig r) r.controller.current_rate_bps.val
      out.1 out.1.status := by
  rw [responseView, m.config, m.rate, show status j.next_emission.status = (senderState j a).status
    from rfl, m.state]

/-- All transport premises of respond_refines, including the mirror
subtraction bound and positive denominator when the window scales. -/
structure Response (parent : Event) (signal : Signal) (g j : FlowGeneratorState)
    (r a : RoceGenerator) (inside : Bool) : Prop where
  transport : Transport g j r a (expected parent signal g r a inside)
  outstanding : a.snd_una.val ≤ j.bytes_emitted.val
  maximum : variableOk a
  view : responseView j a = (expected parent signal g r a inside).1
  config : senderConfig a = senderConfig r
  token : a.pacing_timer_payload = r.pacing_timer_payload

end RoceProof
