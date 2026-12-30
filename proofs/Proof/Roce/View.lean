import Proof.Card.Decide
import Proof.Card.Time
import LeanGuard.Days.Roce.Semantics

/-!
# A Rust sender with Go-back-N, seen as a sender of the specification

`senderConfig` and `senderState` read the Rust sender. Its rate is the present rate of its controller.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image LeanGuard.Days LeanGuard.Days.Roce

def senderConfig (r : RoceGenerator) : SenderConfig where
  mtuBytes := r.pacer.mtu_bytes.val
  totalBytes := r.pacer.total_bytes.val
  rtoNs := r.rto_ns.val
  windowBytes := r.window_bytes.val
  variableWindow := r.variable_window
  maximumRateBps := r.controller.config.maximum_rate_bps.val
  initialRateBps := r.controller.config.initial_rate_bps.val
  congestionControl := match r.congestion_control with
    | .Dcqcn => .dcqcn
    | .None => .none
    -- NSCC does not change the rate. Its window is not part of this specification.
    | .Nscc => .none

def senderState (g : FlowGeneratorState) (r : RoceGenerator) : SenderState where
  nextPsn := r.next_psn.val
  sndUna := r.snd_una.val
  bytesEmitted := g.bytes_emitted.val
  packetsEmitted := g.packets_emitted.val
  rtoDeadlineNs := if r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val then some r.rto_deadline_ns.val else none
  lastFrameNs := r.pacer.first_pacing_time_ns.val
  pacer := CardProof.pacerOf false g.next_emission r.pacer_armed

/-- Without a timeout on its way, the saved time of the timeout is 0. The first state of a run has this (`Admitted.timeout`), and
each step keeps it. Only the witness reads the saved time then. -/
def Quiet (g : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  (senderState g r).rtoDeadlineNs = none → r.rto_deadline_ns.val = 0

theorem quiet_live {g : FlowGeneratorState} {r : RoceGenerator} (on : r.rto_ns.val ≠ 0)
    (more : r.snd_una.val < g.bytes_emitted.val) : Quiet g r := fun h => by simp [senderState, on, more] at h

theorem quiet_off {g g' : FlowGeneratorState} {r r' : RoceGenerator} (quiet : Quiet g r) (off : r.rto_ns.val = 0)
    (deadline : r'.rto_deadline_ns = r.rto_deadline_ns) : Quiet g' r' :=
  fun _ => by rw [deadline]; exact quiet (by simp [senderState, off])

/-- The present rate of the controller. -/
def rate (r : RoceGenerator) : Nat := r.controller.current_rate_bps.val

/-- What the pacer of a row of the trace says. -/
def pacerView (v : roce.RoceSenderView) : Turn.Pacer :=
  match v.pacer with
  | .Armed => .armed ((v.next_tick_ns.map (·.val)).getD 0)
  | .Stopped => .stopped ((v.next_tick_ns.map (·.val)).getD 0)
  | .Waiting => .waiting
  | .Parked => .resting

/-- A sender in a row of the trace. -/
def senderView (v : roce.RoceSenderView) : SenderState where
  nextPsn := v.next_psn.val
  sndUna := v.snd_una.val
  bytesEmitted := v.bytes_emitted.val
  packetsEmitted := v.packets_emitted.val
  rtoDeadlineNs := v.rto_deadline_ns.map (·.val)
  lastFrameNs := v.last_frame_ns.val
  pacer := pacerView v

/-- **A row shows the sender as it is.** -/
theorem sender_view_refines (g : FlowGeneratorState) (r : RoceGenerator) :
    ∃ v, roce.RoceSenderView.of g r = ok v ∧ senderView v = senderState g r ∧ v.status = g.next_emission.status ∧
      ((v.pacer = .Armed ∨ v.pacer = .Stopped) ↔ v.next_tick_ns.isSome) := by
  have deadline : ∀ b : Bool, core.bool.Bool.then_some b r.rto_deadline_ns =
      ok (if b then some r.rto_deadline_ns else none) := fun b => by cases b <;> rfl
  have tick : ∀ b : Bool, core.bool.Bool.then_some b g.next_emission.departure_time_ns =
      ok (if b then some g.next_emission.departure_time_ns else none) := fun b => by cases b <;> rfl
  have live : (if r.rto_ns != 0#u64 then ok (decide (r.snd_una < g.bytes_emitted)) else ok false) =
      ok (decide (r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val)) := by
    by_cases off : r.rto_ns.val = 0 <;> simp [off, UScalar.eq_equiv]
  unfold roce.RoceSenderView.of roce.RocePacerState.of
  simp only [live, deadline, tick, bind_ok]
  cases armed : r.pacer_armed <;> cases status : g.next_emission.status <;>
    simp [senderView, senderState, pacerView, CardProof.pacerOf, armed, status, apply_ite (Option.map _)]

end RoceProof
