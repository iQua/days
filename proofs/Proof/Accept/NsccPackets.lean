import Proof.Dispatch.OnSpec.NsccPackets
import Proof.Selective.Admit

/-! # A pair that has sent nothing has no copies in the image

Every copy must name an ordinal strictly below the sender's high
ordinal. This applies to the trigger of an NSCC ACK after decoding it.
The ordinary selective ACK is refused for an NSCC sender. -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime RustTime.roce_selective
open Completion (bound same)

variable {g : image.FlowGeneratorState} {r : image.RoceGenerator} {s : RoceSelectiveSenderState}
  {q : image.PacketDescriptor} {p : RoceSelectiveReceiverState} {trim : Option trim.TrimConfig}
  {first : U64} {ack : Option (U64 × Bool)}

private theorem controlled (mode : r.congestion_control = .Nscc) :
    image.RoceCongestionControl.Insts.CoreCmpPartialEqRoceCongestionControl.eq r.congestion_control .Nscc = ok true := by
  rw [mode]; rfl

private theorem no_ack {header : nscc.RoceNsccAckHeader}
    (kind : g.kind = .Roce r) (mode : r.congestion_control = .Nscc) (silent : s.high_ord.val = 0)
    (is : q.kind = .RoceNsccAck header)
    (run : validate.selective.packet q g s p trim first ack = ok (.Ok ())) : False := by
  have noAnchor (a b c : U64) : legal_ack_anchor a b c s.high_ord s.reorder_packets = ok false := by
    rw [SelectiveProof.legal_ack_anchor_refines]
    simp [LeanGuard.Days.RoceSelective.legalAckAnchor, silent]
  cases ack with
  | none => simp [validate.selective.packet, kind, controlled mode, is] at run
  | some entry =>
    obtain ⟨received, queued⟩ := entry
    simp only [validate.selective.packet, kind, controlled mode, is, noAnchor, lift, bind_ok,
      Bool.false_eq_true, ↓reduceIte] at run
    repeat' first | (exact nomatch same run) | (split at run) | (obtain ⟨_, _, run⟩ := bound run)

/-- A validator call with the actual sender rules out all five kinds of
    copy, whatever the order of the initial packets. -/
theorem no_copy (kind : g.kind = .Roce r) (mode : r.congestion_control = .Nscc)
    (mtu : 0 < r.pacer.mtu_bytes.val) (silent : s.high_ord.val = 0) (watched : Watched q.kind)
    (run : validate.selective.packet q g s p trim first ack = ok (.Ok ())) : False := by
  cases is : q.kind <;> rw [is] at watched <;> try contradiction
  case RoceData =>
    have lt := (SelectiveProof.validate_selective_packet_admits_data trim first ack kind is mtu run).2
    rw [silent] at lt
    exact Nat.not_lt_zero _ lt
  case RoceTrimmed =>
    obtain ⟨_, _, _, _, lt, _⟩ := SelectiveProof.validate_selective_packet_admits_header kind is mtu run
    rw [silent] at lt
    exact Nat.not_lt_zero _ lt
  case RoceSelectiveNack =>
    have lt := (SelectiveProof.validate_selective_packet_admits_nack trim first ack kind is mtu run).2.2.2.1
    rw [silent] at lt
    exact Nat.not_lt_zero _ lt
  case RoceSelectiveAck => simp [validate.selective.packet, kind, controlled mode, is] at run
  case RoceNsccAck => exact no_ack kind mode silent is run

end DispatchProof.OnSpec.Nscc
