import Proof.Roce.Settle
import Proof.Roce.Allocate

/-!
# The packet that leaves with a frame

`qp::emit` builds the next packet. It is `send` of the specification.
-/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.event LeanGuard.Days LeanGuard.Days.Roce
open CardProof (ran)

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator}

/-- A packet in the terms of the specification. -/
def emission (e : roce.RoceEmission) : Emission := ⟨e.psn.val, e.bytes.val, e.retransmission⟩

/-- What a new packet changes in the Rust state. The tick and the status are not among it. -/
structure Sent (g : FlowGeneratorState) (r : RoceGenerator) (now : U64) (g' : FlowGeneratorState) (r' : RoceGenerator) :
    Prop where
  sender : r' = { r with
    pacer := { r.pacer with first_pacing_time_ns := now }
    next_psn := r'.next_psn, rto_deadline_ns := r'.rto_deadline_ns }
  generator : g' = { g with packets_emitted := g'.packets_emitted, bytes_emitted := g'.bytes_emitted }
  quiet : Quiet g r → Quiet g' r'

/-- The timeout that the packet starts, if nothing else was on its way. -/
def sendTimer (c : SenderConfig) (s : SenderState) (now : Nat) : Option Nat :=
  if c.rtoNs ≠ 0 ∧ ¬s.sndUna < s.bytesEmitted then some (now + c.rtoNs) else none

/-- **`qp::emit` is `send`.** -/
theorem emit_spec {node : NodeId} {count now next sourced next' sourced' : U64} {flow : FlowId}
    {e : roce.RoceEmission} {timer : Option U64} (mtu : 0 < r.pacer.mtu_bytes.val)
    (una : r.snd_una.val ≤ r.next_psn.val) (left : r.next_psn.val < r.pacer.total_bytes.val)
    (run : scalar.qp.emit g r next sourced node count now flow = ok (.Ok (e, timer), g', r', next', sourced')) :
    { senderState g' r' with pacer := .resting } = (send (senderConfig r) now.val (senderState g r)).1 ∧
      emission e = (send (senderConfig r) now.val (senderState g r)).2 ∧
      timer.map (·.val) = sendTimer (senderConfig r) (senderState g r) now.val ∧
      freshPayload node count next sourced e.payload next' sourced' ∧ Sent g r now g' r' := by
  unfold scalar.qp.emit at run
  obtain ⟨size, sized, run⟩ := ran run
  obtain ⟨size', again, value⟩ := packet_size_refines r r.next_psn left.le
  obtain rfl : size = size' := CardProof.same (sized.symm.trans again)
  have wide : 0 < size.val := by
    rw [value]
    simp only [packetSize, senderConfig]
    omega
  obtain ⟨⟨res, n, s⟩, alloc, run⟩ := ran run
  pass run as id
  have fresh := allocated alloc
  obtain ⟨top, added, run⟩ := ran run
  have top_eq := CardProof.more added
  have none_ : r.rto_ns != 0#u64 ↔ r.rto_ns.val ≠ 0 := by simp [UScalar.eq_equiv]
  have parts : emission ⟨r.next_psn, size, decide (r.next_psn < g.bytes_emitted), id⟩ =
      (send (senderConfig r) now.val (senderState g r)).2 := by
    simp only [emission, send, value]
    rfl
  split at run
  · rename_i replay
    have replay : r.next_psn.val < g.bytes_emitted.val := replay
    have busy : r.snd_una.val < g.bytes_emitted.val := by omega
    split at run
    · rename_i on
      have on := none_.mp on
      rw [ite_eq_left (show r.snd_una < g.bytes_emitted from busy)] at run
      cases CardProof.same run
      refine ⟨?_, parts, ?_, fresh, rfl, rfl, fun _ => quiet_live on (show r.snd_una.val < _ from busy)⟩
      · simp [senderState, send, senderConfig, replay, busy, on, top_eq, value]
      · simp [sendTimer, senderState, busy]
    · rename_i off
      have off : r.rto_ns.val = 0 := by simpa [UScalar.eq_equiv] using off
      cases CardProof.same run
      refine ⟨?_, parts, ?_, fresh, rfl, rfl, fun q => quiet_off q off rfl⟩
      · simp [senderState, send, senderConfig, replay, off, top_eq, value]
      · simp [sendTimer, senderConfig, off]
  · rename_i first
    have first : ¬r.next_psn.val < g.bytes_emitted.val := first
    have busy : r.snd_una.val < top.val := by omega
    sum run as total counted
    have counted : total.val = g.packets_emitted.val + 1 := counted
    split at run
    · rename_i on
      have on := none_.mp on
      split at run
      · rename_i before
        have before : r.snd_una.val < g.bytes_emitted.val := before
        cases CardProof.same run
        refine ⟨?_, parts, ?_, fresh, rfl, rfl, fun _ => quiet_live on (show r.snd_una.val < _ from busy)⟩
        · have set : (senderConfig r).rtoNs ≠ 0 := on
          have width : packetSize (senderConfig r) r.next_psn.val = size.val := value.symm
          simp [senderState, send, first, busy, before, on, set, width, ← top_eq, counted]
        · simp [sendTimer, senderState, before]
      · rename_i before
        have before : ¬r.snd_una.val < g.bytes_emitted.val := before
        sum run as deadline due
        cases CardProof.same run
        refine ⟨?_, parts, ?_, fresh, rfl, rfl, fun _ => quiet_live on (show r.snd_una.val < _ from busy)⟩
        · have set : (senderConfig r).rtoNs ≠ 0 := on
          have width : packetSize (senderConfig r) r.next_psn.val = size.val := value.symm
          simp [senderState, send, first, busy, before, on, set, width, ← top_eq, counted, due]
          rfl
        · simp [sendTimer, senderState, senderConfig, before, on, due]
    · rename_i off
      have off : r.rto_ns.val = 0 := by simpa [UScalar.eq_equiv] using off
      cases CardProof.same run
      refine ⟨?_, parts, ?_, fresh, rfl, rfl, fun q => quiet_off q off rfl⟩
      · simp [senderState, send, senderConfig, first, off, top_eq, value, counted]
      · simp [sendTimer, senderConfig, off]

end RoceProof
