import Proof.Pfc.GridTick

namespace PfcControl.Grid

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

/-- The host installs `r'` into `t.kind` after these two calls. Until
then, the complete generator changes only at its departure, status and
two outstanding-byte mirrors. The timer is absent exactly on a stop. -/
structure Output (g : FlowGeneratorState) (r : RoceGenerator) (now stop : U64)
    (q : Parked) (scheduled : Option U64) (t : FlowGeneratorState) (r' : RoceGenerator) : Prop where
  flow : t.flow.val = q.flow
  token : r'.pacing_timer_payload.val = q.token
  tick : t.next_emission.departure_time_ns.val = (q.restart now.val stop.val).tick
  armed : r'.pacer_armed = (q.restart now.val stop.val).armed
  timer : scheduled.map UScalar.val =
    if (q.restart now.val stop.val).armed then some (q.restart now.val stop.val).tick else none
  sender : onResume (senderConfig r) r.controller.current_rate_bps.val now.val
      (q.restart now.val stop.val).armed (senderState g r) =
    ⟨senderState t r', none, some (q.restart now.val stop.val).tick⟩
  pair : r' = {r with pacer_armed := (q.restart now.val stop.val).armed}
  generator : t = {g with
    next_emission := {g.next_emission with
      status := t.next_emission.status
      departure_time_ns := t.next_emission.departure_time_ns}
    feedback := {g.feedback with
      outstanding_bytes := t.feedback.outstanding_bytes
      unacknowledged_bytes := t.feedback.outstanding_bytes}}
  outstanding : t.feedback.outstanding_bytes.val = g.bytes_emitted.val - r.snd_una.val

variable {g : FlowGeneratorState} {r : RoceGenerator} {q : Parked}

theorem Input.parked (inp : Input g r q) : (senderState g r).pacer = .parked := by
  have hs : status g.next_emission.status ≠ .stopped := by
    cases eq : g.next_emission.status <;> simp [status]
    exact inp.unstopped eq
  simp [senderState, pacerFor, inp.unarmed, hs]

private theorem status_on_release (inp : Input g r q) (a : Bool) :
    ∃ k, settled_status {r with pacer_armed := a}
      (if a then g.next_emission.status else .Stopped) = ok k ∧
      status k = if a then
        armedStatus (senderConfig r) r.controller.current_rate_bps.val (senderState g r)
      else .stopped := by
  simp only [settled_status, ge_iff_le, UScalar.le_equiv, Nat.not_le_of_lt inp.unfinished, ite_false]
  cases a
  · exact ⟨.Stopped, rfl, rfl⟩
  · exact armed_status_refines g {r with pacer_armed := true} inp.pending inp.maximum

/-- Restart and settle the selected sender on the original pacing grid.
The executable control specification determines both timer presence and
the stop query. LeanGuard determines the entire final sender view. -/
theorem resume_refines (now stop : U64) (inp : Input g r q)
    (fits : (q.restart now.val stop.val).tick ≤ maxWord) :
    ∃ tick g' r' t, scalar.restart_roce_pacer g r now stop false = ok (.Ok tick, g', r') ∧
      scalar.settle_roce_sender g' r' g'.next_emission.status = ok t ∧
      Output g r now stop q tick t r' := by
  let row := q.restart now.val stop.val
  obtain ⟨u, hu, restart⟩ := restart_fits now stop inp fits
  obtain ⟨k, hk, status_eq⟩ := status_on_release inp row.armed
  obtain ⟨n, sub, count, _⟩ := success
    (U64.sub_spec (x := g.bytes_emitted) (y := r.snd_una) inp.outstanding)
  let t := {g with
    next_emission := {g.next_emission with status := k, departure_time_ns := u}
    feedback := {g.feedback with outstanding_bytes := n, unacknowledged_bytes := n}}
  refine ⟨_, _, _, t, restart, ?_, inp.flow, inp.token, hu, rfl, ?_, ?_, rfl, rfl, count⟩
  · simp only [scalar.settle_roce_sender, timed, row, hk, sub, bind_ok, t]
  · split <;> simp [hu]
  · have ref := (restart_sender q now.val stop.val r.controller.current_rate_bps.val
      (senderConfig r) (senderState g r) inp.anchor inp.interval inp.positive inp.parked
      inp.pending inp.unfinished).2
    rw [ref]
    dsimp only [t, row] at status_eq ⊢
    cases a : (q.restart now.val stop.val).armed <;>
      simp [a, senderState, pacerFor, hu, status_eq] at status_eq ⊢

end PfcControl.Grid
