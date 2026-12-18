import Proof.Transport.Funs
import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.LinkReplay
import LeanGuard.Days.TcpWitness

namespace TransportProof

open Aeneas Aeneas.Std Result RustTransport RustTransport.image
open LeanGuard.Days LeanGuard.Shared.Witness LeanGuard.Days.MechanismEventLog.EcmpLog
open private LeanGuard.Days.LinkReplay.route LeanGuard.Days.LinkReplay.isData
  LeanGuard.Days.LinkReplay.isControl
  from LeanGuard.Days.LinkReplay
open private LeanGuard.Days.Transport.feedback from LeanGuard.Days.Transport

def label : PacketKind → String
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

theorem label_refines (k : PacketKind) :
    ∃ h, certificate_capture.packet_kind_name k = ok (toStr (label k) h) := by
  cases k <;> exact ⟨by rw [U32.max_eq]; simp only [label]; decide +kernel, rfl⟩

/-- Transport excludes link-control frames from its feedback predicate.
    The real Rust classifier includes them. -/
theorem classify (k : PacketKind) (p : Packet) (same : p.kind = label k) :
    k.is_data = ok (LeanGuard.Days.LinkReplay.isData p) ∧
    k.is_roce_control = ok (LeanGuard.Days.LinkReplay.isControl p) ∧
    ∃ frame, k.is_control_frame = ok frame ∧
      k.is_feedback = ok (LeanGuard.Days.Transport.feedback p || frame) ∧
      (frame = true ↔ p.kind = "pfc" ∨ p.kind = "credit_return") := by
  unfold LeanGuard.Days.LinkReplay.isData LeanGuard.Days.LinkReplay.isControl
    LeanGuard.Days.Transport.feedback
  rw [same]
  cases k <;> exact ⟨rfl, rfl, _, rfl, rfl, by simp only [label]; decide +kernel⟩

def flow (f : FlowDescriptor) : RunFlow :=
  ⟨f.source.val, f.target.val, f.priority.val, f.feedback_priority.val,
    f.route.val.map UScalar.val, f.reverse_route.val.map UScalar.val⟩

def noPath : PacketKind → Bool
  | .RocePacingTimer | .StageNotify => true
  | _ => false

/-- Timer tokens and notifications have an empty validation route.
    The notification terminates at the target. -/
theorem routing (f : FlowDescriptor) (k : PacketKind) (p : Packet) (same : p.kind = label k) :
    ∃ route terminal,
      validate.packet_route f k = ok route ∧ validate.packet_terminal f k = ok terminal ∧
      route.val.map UScalar.val =
        (if noPath k then [] else LeanGuard.Days.LinkReplay.route p (flow f)) ∧
      terminal.val =
        (if LeanGuard.Days.LinkReplay.isData p || p.kind == "stage_notify"
         then (flow f).target else (flow f).source) := by
  unfold LeanGuard.Days.LinkReplay.route LeanGuard.Days.LinkReplay.isData
  rw [same]
  cases k <;> refine ⟨_, _, rfl, rfl, ?_, rfl⟩ <;>
    simp only [alloc.vec.Vec.deref, Slice.from_val, Array.to_slice, Aeneas.Std.Array.empty] <;> rfl

def declared (f : FlowDescriptor) (s : Transport.Source) : Prop :=
  s.node = f.source.val ∧ s.target = f.target.val ∧
  s.route.map DaysExecutor.LinkDescriptor.id = (flow f).route ∧
  s.reverseRoute.map DaysExecutor.LinkDescriptor.id = (flow f).reverse

/-- The validation route and end host are the ones used by transport
    dispatch for every data packet and every in-band feedback kind. -/
theorem transport_route (f : FlowDescriptor) (s : Transport.Source) (k : PacketKind) (p : Packet)
    (desc : declared f s) (same : p.kind = label k)
    (path : noPath k = false) (inBand : k.is_control_frame = ok false) :
    let back := LeanGuard.Days.Transport.feedback p
    let links := if back then s.reverseRoute else s.route
    k.is_feedback = ok back ∧
    ∃ ids terminal, validate.packet_route f k = ok ids ∧
      validate.packet_terminal f k = ok terminal ∧
      ids.val.map UScalar.val = links.map DaysExecutor.LinkDescriptor.id ∧
      terminal.val = (if back then s.node else s.target) := by
  have direction : LeanGuard.Days.LinkReplay.isData p = !LeanGuard.Days.Transport.feedback p ∧
      (p.kind == "stage_notify") = false := by
    unfold LeanGuard.Days.LinkReplay.isData LeanGuard.Days.Transport.feedback
    rw [same]
    cases k <;> first | exact ⟨rfl, rfl⟩ | contradiction | simp [PacketKind.is_control_frame] at inBand
  obtain ⟨_, _, frame, hframe, back, _⟩ := classify k p same
  rw [inBand] at hframe
  have eq := Result.ok_injective hframe
  subst frame
  obtain ⟨ids, terminal, rid, endpt, routes, terminalEq⟩ := routing f k p same
  obtain ⟨a, b, forward, reverse⟩ := desc
  refine ⟨by simpa only [Bool.or_false] using back, ids, terminal, rid, endpt, ?_, ?_⟩
  · rw [routes]
    simp only [path, Bool.false_eq_true, ite_false, LeanGuard.Days.LinkReplay.route, direction.1]
    cases LeanGuard.Days.Transport.feedback p <;> simp only [Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true, forward, reverse]
  · rw [terminalEq, direction.1, direction.2, a, b]
    cases LeanGuard.Days.Transport.feedback p <;> rfl

end TransportProof
