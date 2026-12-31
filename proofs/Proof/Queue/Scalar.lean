import Proof.Queue.Mix
import Proof.Queue.Decision
import LeanGuard.Days.AqmEventLog

namespace EcnProof

open Aeneas Aeneas.Std Result Protocols RustTime LeanGuard.Days Semantics

def kindName : image.PacketKind → String
  | .Data => "data"
  | .Feedback => "feedback"
  | .TcpData _ => "tcp_data"
  | .TcpAck _ => "tcp_ack"
  | .Pfc _ => "pfc"
  | .RoceData _ => "roce_data"
  | .RoceAck _ => "roce_ack"
  | .RoceNack _ => "roce_nack"
  | .RoceSelectiveAck _ => "roce_selective_ack"
  | .RoceSelectiveNack _ => "roce_selective_nack"
  | .RocePacingTimer => "roce_pacing_timer"
  | .HpccData _ => "hpcc_data"
  | .HpccAck _ => "hpcc_ack"
  | .HpccNack _ => "hpcc_nack"
  | .HpccPacingTimer => "hpcc_pacing_timer"
  | .StageNotify => "stage_notify"
  | .CreditReturn _ => "credit_return"
  | .SwiftData _ => "swift_data"
  | .SwiftAck _ => "swift_ack"
  | .SwiftNack _ => "swift_nack"
  | .SwiftResourceNack _ => "swift_resource_nack"
  | .SwiftPacingTimer => "swift_pacing_timer"
  | .SwiftDrainTimer => "swift_drain_timer"
  | .RoceTrimmed _ => "roce_trimmed"
  | .RoceNsccAck _ => "roce_nscc_ack"
  | .TcpSackAck _ => "tcp_sack_ack"
  | .FalconData _ => "falcon_data"
  | .FalconAck _ => "falcon_ack"
  | .FalconExtendedAck _ => "falcon_eack"
  | .FalconNack _ => "falcon_nack"
  | .FalconPacingTimer => "falcon_pacing_timer"
  | .FalconAckTimer => "falcon_ack_timer"
  | .TcpPacingTimer => "tcp_pacing_timer"

def data (k : image.PacketKind) : Bool :=
  match AqmEventLog.dataKind (kindName k) with
  | .ok b => b
  | .error _ => false

def admission : Aqm.Action → scalar.QueueAdmissionAction
  | .enqueue => .Enqueue
  | .mark => .Mark
  | .drop => .Drop

/-- The exact bytes of the label used by the CSV writer, and the data bit
    used for marking. The row classifier defaults to false for unknown tags. -/
theorem packet_kind_refines (k : image.PacketKind) :
    (∃ h, aqm_trace.packet_kind k = ok (toStr (kindName k) h)) ∧ k.is_data = ok (data k) := by
  cases k <;> exact ⟨⟨by rw [U32.max_eq]; simp only [kindName]; decide +kernel, rfl⟩, rfl⟩

/-- Incoming credit returns bypass AQM in Scalar. They have a Rust label,
    but LeanGuard's AQM CSV grammar does not accept them. -/
theorem kind_in_grammar (k : image.PacketKind) :
    (AqmEventLog.dataKind (kindName k) = .ok (data k)) ↔
      (match k with | .CreditReturn _ => False | _ => True) := by
  cases k <;> simp only [data, kindName] <;> decide +kernel

def sample (seed node queue payload : U64) : Nat :=
  Aqm.draw (Aqm.queueKey seed.val node.val queue.val) payload.val

/-- This is the actual FnOnce implementation generated for Scalar's closure. -/
theorem callback_refines (seed node queue payload : U64) :
    ∃ u, scalar.ecn_ramp_action.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once
        (seed, node, queue, payload) () = ok u ∧
      u.val = sample seed node queue payload := by
  obtain ⟨k, hk, kv⟩ := key_refines seed node queue
  obtain ⟨u, hu, uv⟩ := draw_refines k payload
  refine ⟨u, ?_, ?_⟩
  · change (Aeneas.Std.bind (ecn_ramp.ecn_queue_key seed node queue) fun k =>
      ecn_ramp.ecn_draw k payload) = ok u
    rw [hk, bind_ok]
    exact hu
  · rw [uv, kv, sample]

/-- The whole private Scalar helper, without a supplied draw or data bit.
    The sole arithmetic premise is needed only on the interior branch. -/
theorem scalar_refines (p : model.EcnRampPolicy) (q : U64) (pkt : image.PacketDescriptor)
    (seed node queue payload : U64)
    (fits : draws (cfg p) (data pkt.kind) q.val pkt.size_bytes.val →
      sample seed node queue payload * span (cfg p) ≤ U128.max) :
    scalar.ecn_ramp_action p q pkt seed node queue payload =
      ok (admission (Aqm.rampDecision (cfg p) (data pkt.kind) q.val pkt.size_bytes.val
        (sample seed node queue payload))) := by
  obtain ⟨u, hu, uv⟩ := callback_refines seed node queue payload
  have step := decision_refines scalar.ecn_ramp_action.closure.Insts.CoreOpsFunctionFnOnceTupleU64
    p q pkt.size_bytes (data pkt.kind) (seed, node, queue, payload) u
    (fun i => ⟨hu, by rw [uv]; exact fits i⟩)
  rw [uv] at step
  simp only [scalar.ecn_ramp_action, (packet_kind_refines pkt.kind).2, bind_ok, step]
  cases Aqm.rampDecision (cfg p) (data pkt.kind) q.val pkt.size_bytes.val
    (sample seed node queue payload) <;> rfl

end EcnProof
