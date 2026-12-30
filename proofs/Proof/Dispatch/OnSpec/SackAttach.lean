import Proof.Sack.Witness
import Proof.PacketStore.Basic

/-! Constructing the SACK option. The transport of the resulting row is
a separate obligation of the host dispatch. -/

namespace DispatchProof.OnSpec.Sack

open Aeneas Aeneas.Std Result RustTime
open image scalar

structure AttachInputs (ack : PacketDescriptor) (h : TcpAckHeader) (b : sack.SackBlocks) : Prop where
  /-- The TCP data handler builds a cumulative ACK before attaching options. -/
  header : ack.kind = .TcpAck h
  /-- The receiver reports the first four blocks at most. -/
  count : b.count.val ≤ SackSpec.maxBlocks

def Attached (x : TransitionState) (node : NodeDescriptor) (ack : PacketDescriptor)
    (h : TcpAckHeader) (b : sack.SackBlocks) (y : TransitionState) (reply : PacketDescriptor) : Prop :=
  if b.count.val = 0 then y = x ∧ reply = ack
  else
    scalar.sack.TransitionState.put_sack x node ack.id ⟨h.acknowledged_bytes, b.ranges⟩ =
      ok (.Ok (), y) ∧
    ∃ (size : U64) (count : U8),
      size.val = ack.size_bytes.val + SackSpec.optionBytes b.count.val ∧ count.val = b.count.val ∧
      reply = { ack with
        size_bytes := size
        kind := .TcpSackAck ⟨h.acknowledgment, h.echoed_sent_time_ns, count⟩ }

section
open SackProof.Witness

/-- The trigger was a 1,000-byte data segment. Its ACK was 52 bytes,
including the one-block option, and retained the data timestamp. -/
theorem attach_witness (x y : TransitionState) (node : NodeDescriptor)
    (put : scalar.sack.TransitionState.put_sack x node 579#u64
      ⟨1000#u64, captured.reply.ack.blocks.ranges⟩ = ok (.Ok (), y)) :
    Attached x node
      ⟨579#u64, 1#u64, 40#u64, false, .TcpAck ⟨10000#u64, 1000#u64, 97320#u64⟩⟩
      ⟨10000#u64, 1000#u64, 97320#u64⟩ captured.reply.ack.blocks y
      ⟨579#u64, 1#u64, 52#u64, false, .TcpSackAck ⟨10000#u64, 97320#u64, 1#u8⟩⟩ := by
  rw [Attached, ite_eq_right (by decide)]
  exact ⟨put, 52#u64, 1#u8, rfl, rfl, rfl⟩

end

/-- Empty blocks pass the cumulative ACK through unchanged. A nonempty
option installs its row at this payload and changes only size and kind. -/
theorem attach_spec {x y : TransitionState} {node : NodeDescriptor} {ack reply : PacketDescriptor}
    {h : TcpAckHeader} {b : sack.SackBlocks} (input : AttachInputs ack h b)
    (run : scalar.sack.TransitionState.attach_sack x node ack b = ok (.Ok (), y, reply)) :
    Attached x node ack h b y reply := by
  have limit : b.count.val ≤ 4 := input.count
  have cast8 : (UScalar.cast .U8 b.count).val = b.count.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  have cast64 : (UScalar.cast .U64 b.count).val = b.count.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  simp only [scalar.sack.TransitionState.attach_sack, UScalar.eq_equiv,
    show (0#usize).val = 0 from rfl] at run
  by_cases empty : b.count.val = 0
  · simp only [empty, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    rw [Attached, ite_eq_left empty]
    exact ⟨run.2.1.symm, run.2.2.symm⟩
  · obtain ⟨n, bytes, val⟩ := SackProof.option_bytes_spec (UScalar.cast .U64 b.count)
      (cast64.symm ▸ input.count)
    rw [cast64] at val
    simp only [empty, ↓reduceIte, input.header, lift, bind_ok, bytes] at run
    obtain ⟨size, add, run⟩ := StoreProof.returned run
    obtain ⟨⟨r, z⟩, put, done⟩ := StoreProof.returned run
    simp only [uncurry, ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl, rfl⟩ := done
    have sum := UScalar.add_equiv ack.size_bytes n
    rw [add] at sum
    rw [Attached, ite_eq_right empty]
    exact ⟨put, size, _, val ▸ sum.2.1, cast8, rfl⟩

end DispatchProof.OnSpec.Sack
