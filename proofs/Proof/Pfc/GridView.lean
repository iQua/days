import Proof.Pfc.Restart
import Proof.Time.Funs
import Proof.Words

namespace PfcControl.Grid

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.roce LeanGuard.Days.Roce

/-- The configuration consumed by the LeanGuard sender on a host release. -/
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

private theorem branch {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then ok x else ok y) = ok (if p then x else y) := by
  split <;> rfl

/-- The executable sender view and the field projection agree for every generator. -/
theorem sender_view_refines (g : FlowGeneratorState) (r : RoceGenerator) :
    ∃ v, RoceSenderView.of g r = ok v ∧ senderView v = senderState g r := by
  simp [RoceSenderView.of, stopped, unparked, core.bool.Bool.then_some, senderView,
    senderState, pacerFor, branch]
  cases r.pacer_armed <;> simp [apply_ite (Option.map UScalar.val), pacer]
  split <;> simp_all

/-- The typed RESUME record carries both sender views and the next
controller deadline. It has no feedback input or emission. -/
def resumeRecord (key : event.EventKey) (node : event.NodeId) (flow : event.FlowId)
    (priority : U8) (r : RoceGenerator) (before after : RoceSenderView) (due : U64) :
    RoceSenderRecord where
  key := key
  node := node
  flow := flow
  kind := .Resume
  class_paused := false
  window_blocked := false
  data_class := priority
  mtu_bytes := r.pacer.mtu_bytes
  total_bytes := r.pacer.total_bytes
  pacing_interval_ns := r.pacer.pacing_interval_ns
  rto_ns := r.rto_ns
  window_bytes := r.window_bytes
  variable_window := r.variable_window
  maximum_rate_bps := r.controller.config.maximum_rate_bps
  initial_rate_bps := r.controller.config.initial_rate_bps
  congestion_control := r.congestion_control
  rate_bps := none
  input_acknowledgment := none
  input_ce_echo := none
  emitted := none
  before := before
  after := after
  controller_due_ns := due

theorem sender_record (key : event.EventKey) (node : event.NodeId) (flow : event.FlowId)
    (priority : U8) (r : RoceGenerator) (before after : RoceSenderView) {due : U64}
    (hdue : r.controller.due_ns = ok due) :
    scalar.roce_sender_record key node flow .Resume none priority r none none none before after =
      ok (.Roce (.Sender (resumeRecord key node flow priority r before after due))) := by
  simp [scalar.roce_sender_record, core.option.Option.map, hdue, resumeRecord]

end PfcControl.Grid
