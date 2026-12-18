import Proof.QueuePfc.Funs
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay

namespace QueuePfcProof

open Aeneas Aeneas.Std Result RustQueuePfc.image RustQueuePfc.mechanism_trace
open LeanGuard.Days LeanGuard.Days.Semantics LeanGuard.Days.MechanismEventLog
open LeanGuard.Days.MechanismEventLog.EcmpLog (RunFlow)
open private LeanGuard.Days.LinkReplay.priority LeanGuard.Days.LinkReplay.isControl
  from LeanGuard.Days.LinkReplay

def view : Option SwitchLinkControl → Option PfcQueueState
  | some (.Pfc p) => some p
  | _ => none

def replace (control : Option SwitchLinkControl) (next : Option PfcQueueState) :
    Option SwitchLinkControl :=
  match control, next with
  | some (.Pfc _), some p => some (.Pfc p)
  | _, _ => control

/-- The mutable borrow preserves the outer variant and all fields other
    than the selected PFC state. Credit and disabled queues cannot be written. -/
theorem switch_access_refines (q : SwitchQueueState) :
    q.pfc_state = ok (view q.pfc) ∧
    q.pfc_state_mut = ok (view q.pfc, fun next => {q with pfc := replace q.pfc next}) := by
  simp only [SwitchQueueState.pfc_state, SwitchQueueState.pfc_state_mut,
    RustQueuePfc.core.option.Option.as_ref, RustQueuePfc.core.option.Option.as_mut,
    bind_ok, Aeneas.Std.uncurry]
  cases q.pfc with
  | none => simp [view, replace]
  | some c =>
    cases c <;> simp [view, replace]
    funext next
    cases next <;> rfl

theorem switch_picked_iff (q : SwitchQueueState) (s : PfcQueueState) :
    q.pfc_state = ok (some s) ↔ q.pfc = some (.Pfc s) := by
  rw [(switch_access_refines q).1, Result.ok.injEq]
  cases q.pfc with
  | none => simp [view]
  | some c => cases c <;> simp [view]

theorem control_access_refines (c : SwitchLinkControl) :
    c.as_pfc = ok (view (some c)) ∧
    c.as_pfc_mut = ok (view (some c), fun next => (replace (some c) next).getD c) := by
  cases c <;> simp [SwitchLinkControl.as_pfc, SwitchLinkControl.as_pfc_mut, view, replace]
  funext next
  cases next <;> rfl

def packetName : PacketKind → String
  | .Data => "data"
  | .Feedback => "feedback"
  | .TcpData _ => "tcp_data"
  | .TcpAck _ => "tcp_ack"
  | .Pfc _ => "pfc"
  | .DcqcnCnp _ => "dcqcn_cnp"
  | .RoceData _ => "roce_data"
  | .RoceAck _ => "roce_ack"
  | .RoceNack _ => "roce_nack"
  | .RocePacingTimer => "roce_pacing_timer"
  | .StageNotify => "stage_notify"
  | .CreditReturn _ => "credit_return"

theorem priority_refines (flow : FlowDescriptor) (k : PacketKind) (p : LeanGuard.Shared.Witness.Packet) (f : RunFlow)
    (named : p.kind = packetName k) (primary : f.priority = flow.priority.val)
    (feedback : f.feedback = flow.feedback_priority.val) :
    ∃ i h, RustQueuePfc.certificate_capture.packet_kind_name k = ok (toStr p.kind h) ∧
      flow.packet_priority k = ok i ∧ i.val = LeanGuard.Days.LinkReplay.priority p f := by
  unfold LeanGuard.Days.LinkReplay.priority LeanGuard.Days.LinkReplay.isControl
  rw [named, primary, feedback]
  cases k <;> exact ⟨_, by simp only [packetName, U32.max_eq]; decide +kernel, rfl, rfl, rfl⟩

def occupancy : PfcOccupancyAction → PfcLog.OccupancyAction
  | .Admit => .admit
  | .Drain => .drain

def action : PfcControlAction → Pfc.Control
  | .Pause => .pause
  | .Resume => .resume

theorem occupancy_label_refines (a : PfcOccupancyAction) :
    ∃ s h, occupancy_action a = ok (toStr s h) ∧
      PfcLog.parseOptOccupancyAction s = .ok (some (occupancy a)) := by
  cases a with
  | Admit => exact ⟨"admit", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩
  | Drain => exact ⟨"drain", by rw [U32.max_eq]; decide +kernel, rfl, rfl⟩

theorem control_label_refines (a : PfcControlAction) :
    ∃ s h, control a = ok (toStr s h) ∧
      PfcLog.parseControl s = .ok (action a) ∧ PfcLog.parseOptControl s = .ok (some (action a)) := by
  cases a with
  | Pause => exact ⟨"pause", by rw [U32.max_eq]; decide +kernel, rfl, rfl, rfl⟩
  | Resume => exact ⟨"resume", by rw [U32.max_eq]; decide +kernel, rfl, rfl, rfl⟩

theorem bit_refines (b : Bool) :
    ∃ n, bit b = ok n ∧ PfcLog.parseOptBit (toString n.val) = .ok (some b) := by
  cases b <;> exact ⟨_, rfl, rfl⟩

def cause : PfcOccupancyAction → RustQueuePfc.event.EventKind
  | .Admit => .RemoteArrival
  | .Drain => .TxReady

theorem phase_refines (a : PfcOccupancyAction) :
    ∃ phase, RustQueuePfc.event.event_phase (cause a) = ok phase ∧
      phase.val = if occupancy a = .admit then 0 else 2 := by
  cases a <;> exact ⟨_, rfl, rfl⟩

end QueuePfcProof
