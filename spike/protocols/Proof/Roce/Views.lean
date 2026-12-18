import Proof.Roce.Receiver

namespace RoceProof

open Aeneas Aeneas.Std Result RustRoce RustRoce.image RustRoce.roce LeanGuard.Days.Roce

/-- The two optional view columns describe the same optional NACK mark. -/
theorem receiver_view_refines (s : RoceReceiverState) :
    ∃ v, RoceReceiverView.of s = ok v ∧
      v.expected_psn.val = (receiverState s).expectedPsn ∧
      v.packets_since_ack.val = (receiverState s).packetsSinceAck ∧
      v.last_nack_psn.map UScalar.val = (receiverState s).lastNack.map NackMark.expectedPsn ∧
      v.last_nack_time_ns.map UScalar.val = (receiverState s).lastNack.map NackMark.timeNs := by
  unfold RoceReceiverView.of receiverState
  cases s.last_nack <;> simp [core.option.Option.map,
    RoceReceiverView.of.closure.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkU64.call_once,
    RoceReceiverView.of.closure_1.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkU64.call_once]

def senderConfig (r : RoceGenerator) : SenderConfig where
  mtuBytes := r.pacer.mtu_bytes.val
  totalBytes := r.pacer.total_bytes.val
  pacingIntervalNs := r.pacer.pacing_interval_ns.val
  rtoNs := r.rto_ns.val
  windowBytes := r.window_bytes.val
  variableWindow := r.variable_window
  maximumRateBps := r.controller.config.maximum_rate_bps.val
  initialRateBps := r.controller.config.initial_rate_bps.val
  congestionControl := match r.congestion_control with
    | .Dcqcn => .dcqcn
    | .None => .none

def status : GeneratorStatus → Status
  | .Scheduled => .scheduled
  | .Blocked => .blocked
  | .Finished => .finished
  | .Stopped => .stopped

def pacer : RocePacerState → Pacer
  | .Armed => .armed
  | .Stopped => .stopped
  | .Parked => .parked

def senderView (v : RoceSenderView) : SenderState where
  nextPsn := v.next_psn.val
  sndUna := v.snd_una.val
  bytesEmitted := v.bytes_emitted.val
  packetsEmitted := v.packets_emitted.val
  creditQuanta := v.credit_quanta.val
  rtoDeadlineNs := v.rto_deadline_ns.map UScalar.val
  pacer := pacer v.pacer
  nextTickNs := v.next_tick_ns.map UScalar.val
  status := status v.status
  gridAnchorNs := v.grid_anchor_ns.val

def pacerFor (armed : Bool) (current : Status) : Pacer :=
  if armed then .armed else if current = .stopped then .stopped else .parked

def senderState (g : FlowGeneratorState) (r : RoceGenerator) : SenderState where
  nextPsn := r.next_psn.val
  sndUna := r.snd_una.val
  bytesEmitted := g.bytes_emitted.val
  packetsEmitted := g.packets_emitted.val
  creditQuanta := r.pacer.credit_quanta.val
  rtoDeadlineNs := if r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val then
      some r.rto_deadline_ns.val else none
  pacer := pacerFor r.pacer_armed (status g.next_emission.status)
  nextTickNs := if pacerFor r.pacer_armed (status g.next_emission.status) = .parked then
      none else some g.next_emission.departure_time_ns.val
  status := status g.next_emission.status
  gridAnchorNs := r.pacer.first_pacing_time_ns.val

private theorem stopped (x : GeneratorStatus) :
    image.GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq x .Stopped =
      ok (decide (status x = .stopped)) := by
  cases x <;> rfl

private theorem unparked (x : RocePacerState) :
    core.cmp.PartialEq.ne.trait_default RocePacerState.Insts.CoreCmpPartialEqRocePacerState x .Parked =
      ok (decide (pacer x ≠ .parked)) := by
  cases x <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    RocePacerState.Insts.CoreCmpPartialEqRocePacerState.eq] <;> decide

theorem branch {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then ok x else ok y) = ok (if p then x else y) := by
  split <;> rfl

theorem sender_view_refines (g : FlowGeneratorState) (r : RoceGenerator) :
    ∃ v, RoceSenderView.of g r = ok v ∧ senderView v = senderState g r := by
  simp [RoceSenderView.of, stopped, unparked, core.bool.Bool.then_some, senderView,
    senderState, pacerFor, branch]
  cases r.pacer_armed <;> simp [apply_ite (Option.map UScalar.val), pacer]
  split <;> simp_all

end RoceProof
