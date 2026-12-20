import Proof.Roce.State
import Proof.Roce.Receiver

/-! The partner must have a reachable frontier. Data may be replayed,
and a cumulative reply may be stale but cannot run ahead of that frontier. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState packet_size_refines)

def peerOk (g : FlowGeneratorState) (r : RoceGenerator) (p : RoceReceiverState) : Prop :=
  RoceSpec.eligibleReceiver (senderConfig r) (senderState g r) (receiverConfig p) (receiverState p) =
    true ∧ RoceSpec.cadence (senderConfig r) r.controller.config.minimum_rate_bps.val
      p.ack_every_packets.val = true

theorem receiver_refines (g : FlowGeneratorState) (r : RoceGenerator) (p : RoceReceiverState)
    (mtu : 0 < r.pacer.mtu_bytes.val)
    (bounds : r.controller.config.minimum_rate_bps.val ≤ r.controller.config.initial_rate_bps.val ∧
      r.controller.config.initial_rate_bps.val ≤ r.controller.config.maximum_rate_bps.val) :
    qp.receiver r g.bytes_emitted p = ok (.Ok ()) ↔ peerOk g r p := by
  have marks : ∀ m : RoceNackMark, m.time_ns.val ≤ maxU64 := fun _ => U64.le_max _
  cases duplicate : p.duplicate_ack <;> cases nack : p.last_nack <;>
    simp only [qp.receiver, duplicate, nack, boundary_refines, bind_ok, cadence_refines _ _ mtu bounds,
      core.option.Option.is_some_and,
      qp.receiver.closure.Insts.CoreOpsFunctionFnOnceTupleRoceNackMarkBool.call_once,
      Bool.false_eq_true, ite_false, ite_true, rejectL, rejectR] <;>
    simp [UScalar.eq_equiv, UScalar.le_equiv, UScalar.lt_equiv, peerOk, RoceSpec.eligibleReceiver,
      receiverConfig, receiverState, senderConfig, senderState, validReceiverState, nack,
      duplicate, marks] <;> grind

theorem aligned_iff (r : RoceGenerator) (psn : U64) :
    roce_boundary psn r.pacer.mtu_bytes r.pacer.total_bytes =
      ok (RoceSpec.aligned r.pacer.mtu_bytes.val r.pacer.total_bytes.val psn.val) := by
  rw [boundary_refines]
  simp [RoceSpec.aligned, boundary, senderConfig, Bool.and_comm, Bool.or_comm]
  grind

def packetOk (p : PacketDescriptor) (g : FlowGeneratorState) (r : RoceGenerator)
    (peer : Option (U64 × U64)) : Prop :=
  match p.kind with
  | .RoceData h => RoceSpec.dataAllowed (senderConfig r) g.bytes_emitted.val
      h.psn.val p.size_bytes.val = true
  | .RoceAck h | .RoceNack h =>
    ∃ high size, peer = some (high, size) ∧ p.size_bytes.val = size.val ∧
      RoceSpec.replyAllowed (senderConfig r) high.val h.acknowledgment.val = true
  | _ => True

theorem packet_refines {T : Type} (f : core.ops.function.FnOnce T Unit (Option (U64 × U64)))
    (p : PacketDescriptor) (g : FlowGeneratorState) (arg : T) (peer : Option (U64 × U64))
    (readPeer : f.call_once arg () = ok peer) :
    qp.packet f p g arg = ok (.Ok ()) ↔
      ∃ r, g.kind = .Roce r ∧ packetOk p g r peer := by
  cases kind : g.kind <;> simp [qp.packet, kind]
  rename_i r
  cases packet : p.kind <;> simp [packetOk, packet, readPeer, aligned_iff]
  · rename_i header
    by_cases inRange : header.psn.val ≤ r.pacer.total_bytes.val
    · obtain ⟨n, hn, vn⟩ := packet_size_refines r header.psn inRange
      simp [hn, vn, RoceSpec.dataAllowed, senderConfig]
      grind
    · simp [RoceSpec.dataAllowed, RoceSpec.aligned, senderConfig, inRange]
  all_goals
    rcases peer with _ | ⟨high, size⟩ <;>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        UScalar.eq_equiv, RoceSpec.replyAllowed, senderConfig]
    grind

end RoceProof
