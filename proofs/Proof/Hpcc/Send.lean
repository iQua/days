import Proof.Hpcc.Stands
import Proof.Roce.Allocate

/-!
# The packet that leaves with a frame

`hpcc::emit` builds the next packet. It is `Sender.send` of the specification.
-/

namespace HpccProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event
open HpccSpec (Flow Sender)
open CardProof (ran)
open RoceProof (freshPayload)

variable {g g' : FlowGeneratorState} {q q' : hpcc.HpccGenerator} {history : List hpcc.HpccHistoryEntry}

/-- A packet and its bytes on the wire in the terms of the specification. -/
def dataOf (e : roce.RoceEmission) (wire : U64) : HpccSpec.Data := ⟨e.psn.val, e.bytes.val, wire.val, e.retransmission⟩

/-- What a new packet changes in the Rust state. The tick and the status are not among it. -/
structure Sent (g : FlowGeneratorState) (q : hpcc.HpccGenerator) (now : U64) (g' : FlowGeneratorState) (q' : hpcc.HpccGenerator) :
    Prop where
  sender : q' = { q with
    pacer := { q.pacer with first_pacing_time_ns := now }
    next_psn := q'.next_psn, rto_deadline_ns := q'.rto_deadline_ns }
  generator : g' = { g with packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted }
  quiet : Quiet g q → Quiet g' q'

/-- The timeout that the packet starts, if nothing else was on its way. -/
def sendTimer (f : Flow) (s : Sender) (now : Nat) : Option Nat :=
  if f.rto ≠ 0 ∧ s.sent ≤ s.una then some (now + f.rto) else none

/-- The HPCC sender takes the payloads of the host as the other queue pairs do. -/
theorem allocate_same : scalar.hpcc.allocate = scalar.qp.allocate := by
  funext node count next sourced
  unfold scalar.hpcc.allocate scalar.qp.allocate
  rfl

/-- **`hpcc::emit` is `Sender.send`.** -/
theorem emit_spec {node : NodeId} {count now next sourced next' sourced' wire : U64} {flow : FlowId}
    {e : roce.RoceEmission} {timer : Option U64} (mtu : 0 < q.pacer.mtu_bytes.val)
    (una : q.snd_una.val ≤ q.next_psn.val) (left : q.next_psn.val < q.pacer.total_bytes.val)
    (run : scalar.hpcc.emit g q next sourced node count now flow = ok (.Ok ((e, wire), timer), g', q', next', sourced')) :
    ({ senderOf g' q' history with pacer := .resting }, dataOf e wire) = (senderOf g q history).send (flowOf q) now.val ∧
      timer.map (·.val) = sendTimer (flowOf q) (senderOf g q history) now.val ∧ 0 < e.bytes.val ∧
      freshPayload node count next sourced e.payload next' sourced' ∧ Sent g q now g' q' := by
  unfold scalar.hpcc.emit at run
  obtain ⟨size, sized, run⟩ := ran run
  obtain ⟨size', again, value⟩ := packet_payload_bytes_refines q.pacer.mtu_bytes q.pacer.total_bytes q.next_psn
  obtain rfl : size = size' := CardProof.same (sized.symm.trans again)
  have wide : 0 < size.val := by
    rw [value]
    unfold HpccSpec.packetPayloadBytes
    omega
  sum run as wire' wired
  rw [allocate_same] at run
  obtain ⟨⟨res, n, s⟩, alloc, run⟩ := ran run
  pass run as id
  have fresh := RoceProof.allocated alloc
  obtain ⟨top, added, run⟩ := ran run
  have top_eq := CardProof.more added
  have none_ : q.rto_ns != 0#u64 ↔ q.rto_ns.val ≠ 0 := by simp [UScalar.eq_equiv]
  have parts : dataOf ⟨q.next_psn, size, decide (q.next_psn < g.bytes_emitted), id⟩ wire' =
      ((senderOf g q history).send (flowOf q) now.val).2 := by
    simp only [dataOf, Sender.send, Flow.wire, value, wired]
    rfl
  have width : HpccSpec.packetPayloadBytes (flowOf q).mtu (flowOf q).total q.next_psn.val = size.val := value.symm
  split at run
  · rename_i replay
    have replay : q.next_psn.val < g.bytes_emitted.val := replay
    have busy : q.snd_una.val < g.bytes_emitted.val := by omega
    split at run
    · rename_i on
      have on := none_.mp on
      rw [ite_eq_left (show q.snd_una < g.bytes_emitted from busy)] at run
      cases CardProof.same run
      refine ⟨Prod.ext ?_ parts, ?_, wide, fresh, rfl, rfl, fun _ idle => absurd ⟨on, busy⟩ idle⟩
      · simp [senderOf, controlOf, Sender.send, replay, busy, on, top_eq, width]
      · simp [sendTimer, senderOf, busy]
    · rename_i off
      have off : q.rto_ns.val = 0 := by simpa [UScalar.eq_equiv] using off
      cases CardProof.same run
      refine ⟨Prod.ext ?_ parts, ?_, wide, fresh, rfl, rfl, fun quiet _ => quiet (by simp [off])⟩
      · simp [senderOf, controlOf, Sender.send, flowOf, replay, off, top_eq, value]
      · simp [sendTimer, flowOf, off]
  · rename_i first
    have first : ¬q.next_psn.val < g.bytes_emitted.val := first
    have busy : q.snd_una.val < top.val := by omega
    sum run as total counted
    have counted : total.val = g.packets_emitted.val + 1 := counted
    split at run
    · rename_i on
      have on := none_.mp on
      split at run
      · rename_i before
        have before : q.snd_una.val < g.bytes_emitted.val := before
        cases CardProof.same run
        refine ⟨Prod.ext ?_ parts, ?_, wide, fresh, rfl, rfl, fun _ idle => absurd ⟨on, busy⟩ idle⟩
        · have set : (flowOf q).rto ≠ 0 := on
          simp [senderOf, controlOf, Sender.send, first, busy, before, on, set, width, ← top_eq, counted]
        · simp [sendTimer, senderOf, before]
      · rename_i before
        have before : ¬q.snd_una.val < g.bytes_emitted.val := before
        sum run as deadline due
        cases CardProof.same run
        refine ⟨Prod.ext ?_ parts, ?_, wide, fresh, rfl, rfl, fun _ idle => absurd ⟨on, busy⟩ idle⟩
        · have set : (flowOf q).rto ≠ 0 := on
          simp [senderOf, controlOf, Sender.send, first, busy, Nat.le_of_not_lt before, on, set, width, ← top_eq, counted, due]
          rfl
        · have set : (flowOf q).rto ≠ 0 := on
          simp [sendTimer, senderOf, Nat.le_of_not_lt before, set, due]
          rfl
    · rename_i off
      have off : q.rto_ns.val = 0 := by simpa [UScalar.eq_equiv] using off
      cases CardProof.same run
      refine ⟨Prod.ext ?_ parts, ?_, wide, fresh, rfl, rfl, fun quiet _ => quiet (by simp [off])⟩
      · simp [senderOf, controlOf, Sender.send, flowOf, first, off, top_eq, value, counted]
      · simp [sendTimer, flowOf, off]

end HpccProof
