import Proof.Selective.Receiver
import Proof.Selective.Sender
import Proof.Trim.Admit

/-!
# The receiver's answer to a trimmed packet, and what the sender learns of its path
-/

namespace TrimProof

open Aeneas Aeneas.Std Result Protocols RustTime

def arrivalOf (x : image.RoceTrimmedHeader) (ce : Bool) (choice : Option Nat) : TrimSpec.TrimmedArrival :=
  ⟨x.psn.val, ce, x.retransmission, x.last_hop, choice⟩

/-- The header holds the NACK of the specification. The path choice travels beside it. -/
structure Says (mtu : Nat) (h : image.RoceSelectiveNackHeader) (n : TrimSpec.Nack) : Prop where
  psn : h.acknowledgment.val = n.target.targetPsn
  ord : h.acknowledgment.val / mtu = n.target.targetOrd
  ce : h.ce_echo = n.target.ceEcho
  reason : h.reason = match n.reason with | .trimmed => .Trimmed | .trimmedLastHop => .TrimmedLastHop
  retransmission : h.retransmission = n.retransmission

/-- `trim(pkt)` in the header: the fields of the data packet stay, and the kind tells of the last hop. The size and the mark are
fields of the packet, not of the header (`arrive_refines`). -/
theorem trimmed_header_refines (d : image.RoceDataHeader) (lastHop : Bool) (ce : Bool) (choice : Option Nat) :
    ∃ h, trim.trimmed_header d lastHop = ok h ∧ h.sent_time_ns = d.sent_time_ns ∧
      arrivalOf h ce choice = ⟨d.psn.val, ce, d.retransmission, lastHop, choice⟩ := ⟨_, rfl, rfl, rfl⟩

/-- The window of `onTrimmed`, without a sum that could exceed 64 bits. -/
theorem outside_refines (expected window ord : U64) : trim.outside_window expected window ord =
    ok (expected.val + window.val ≤ ord.val || ord.val + window.val < expected.val) := by
  unfold trim.outside_window
  by_cases ahead : expected.val ≤ ord.val
  · obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := ord) (y := expected) ahead)
    simp only [ge_iff_le, UScalar.le_equiv, ahead, ite_true, hd, bind_ok, Result.ok.injEq]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.or_eq_true]; omega
  · obtain ⟨d, hd, vd, _⟩ := success (U64.sub_spec (x := expected) (y := ord) (by omega))
    simp only [ge_iff_le, UScalar.le_equiv, ahead, ite_false, hd, bind_ok, Result.ok.injEq, gt_iff_lt, UScalar.lt_equiv]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.or_eq_true]; omega

/-- **The answer of the receiver is `onTrimmed`.** The function has no way to change a state, as the specification demands
(`TrimSpec.receiver_unchanged`). Besides the fields of the specification, the NACK has the sent time of the packet and its size
before the trim. -/
theorem answer_refines (r : roce_selective.RoceSelectiveReceiverState) (x : image.RoceTrimmedHeader) (ce : Bool)
    (choice : Option Nat) (small : r.mtu_bytes.val < 2 ^ 32) :
    ∃ a, trim.answer_trimmed r x ce = ok a ∧
      match a, TrimSpec.onTrimmed r.mtu_bytes.val r.total_bytes.val r.reorder_packets.val (SelectiveProof.receiverState r)
        (arrivalOf x ce choice) with
      | .Invalid, none => True
      | .Silent, some out => out.reply = none
      | .Nack h, some out => ∃ n, out.reply = some n ∧ Says r.mtu_bytes.val h n ∧ n.choice = choice ∧
          h.echoed_sent_time_ns = x.sent_time_ns ∧
          h.acknowledged_bytes.val = SelectiveSpec.sizeOfOrd r.mtu_bytes.val r.total_bytes.val n.target.targetOrd
      | _, _ => False := by
  have wide : (UScalar.cast .U64 r.reorder_packets).val = r.reorder_packets.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
    exact Nat.mod_eq_of_lt (by have := U32.le_max r.reorder_packets; omega)
  unfold trim.answer_trimmed TrimSpec.onTrimmed
  simp only [arrivalOf]
  by_cases zero : r.mtu_bytes.val = 0
  · exact ⟨.Invalid, by simp [UScalar.eq_equiv, zero], by simp [zero]⟩
  by_cases past : r.total_bytes.val ≤ x.psn.val
  · exact ⟨.Invalid, by simp [UScalar.le_equiv, zero, past], by simp [zero, past]⟩
  obtain ⟨rem, hrem, vrem⟩ := success (U64.rem_spec x.psn (y := r.mtu_bytes) zero)
  obtain ⟨ord, hord, vord⟩ := success (U64.div_spec x.psn (y := r.mtu_bytes) zero)
  by_cases inside : x.psn.val % r.mtu_bytes.val = 0
  swap
  · refine ⟨.Invalid, ?_, by simp [zero, past, inside]⟩
    simp [UScalar.eq_equiv, UScalar.le_equiv, zero, past, hrem, vrem, inside]
  have spec : (r.mtu_bytes.val = 0 || r.total_bytes.val ≤ x.psn.val || x.psn.val % r.mtu_bytes.val ≠ 0) = false := by
    simp [zero, past, inside]
  have window := outside_refines r.expected_ord (UScalar.cast .U64 r.reorder_packets) ord
  rw [wide, vord] at window
  have start : ord.val * r.mtu_bytes.val ≤ r.total_bytes.val := by
    have := Nat.div_mul_le_self x.psn.val r.mtu_bytes.val
    rw [vord]; omega
  obtain ⟨size, hsize, vsize⟩ := SelectiveProof.size_of_ord_refines r.mtu_bytes r.total_bytes ord start
  have narrow : (UScalar.cast .U32 size).val = size.val := by
    rw [UScalar.cast_val_eq, UScalarTy.U32_numBits_eq]
    refine Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ small)
    rw [vsize, SelectiveSpec.sizeOfOrd]; exact Nat.min_le_left _ _
  have named : (SelectiveProof.receiverState r).expectedOrd = r.expected_ord.val := rfl
  have none_ : (0#u64).val = 0 := rfl
  simp only [UScalar.eq_equiv, none_, ge_iff_le, UScalar.le_equiv, zero, past, hrem, hord, bind_ok, ite_false, lift, bne_iff_ne, ne_eq,
    vrem, inside, not_true_eq_false, named, window, hsize, decide_false, Bool.or_false,
    Bool.false_eq_true]
  cases out : (decide (r.expected_ord.val + r.reorder_packets.val ≤ x.psn.val / r.mtu_bytes.val) ||
      decide (x.psn.val / r.mtu_bytes.val + r.reorder_packets.val < r.expected_ord.val))
  · have bytes : (UScalar.cast .U32 size).val =
        SelectiveSpec.sizeOfOrd r.mtu_bytes.val r.total_bytes.val (x.psn.val / r.mtu_bytes.val) := by rw [narrow, vsize, vord]
    by_cases hop : x.last_hop = true
    · refine ⟨.Nack ⟨x.psn, x.sent_time_ns, UScalar.cast .U32 size, ce, .TrimmedLastHop, x.retransmission⟩, by simp only [hop, Bool.false_eq_true,
        ite_false, ite_true], ?_⟩
      simp only [hop, Bool.false_eq_true, ite_false, ite_true]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, by trivial, by trivial, bytes⟩
    · refine ⟨.Nack ⟨x.psn, x.sent_time_ns, UScalar.cast .U32 size, ce, .Trimmed, x.retransmission⟩, by simp only [hop, Bool.false_eq_true,
        ite_false], ?_⟩
      simp only [hop, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, by trivial, by trivial, bytes⟩
  · exact ⟨.Silent, by simp only [ite_true], by simp only [ite_true]⟩

/-- **`blames_path` is `penalized`**: with a path choice the NACK reports it exactly if the function says so. -/
theorem blames_refines (g : image.FlowGeneratorState) (r : image.RoceGenerator) (s : roce_selective.RoceSelectiveSenderState)
    (h : image.RoceSelectiveNackHeader) (n : TrimSpec.Nack) (told : Says r.pacer.mtu_bytes.val h n)
    (mtu : r.pacer.mtu_bytes.val ≠ 0) (words : 0 < s.acked.length ∧ s.acked.length ≤ 510) :
    ∃ b, trim.blames_path r.pacer.mtu_bytes s h = ok b ∧
      TrimSpec.penalized (SelectiveProof.selectiveSenderState g r s) n = if b then n.choice else none := by
  obtain ⟨ord, hord, vord⟩ := success (U64.div_spec h.acknowledgment (y := r.pacer.mtu_bytes) mtu)
  have same : ord.val = n.target.targetOrd := vord.trans told.ord
  have member := SelectiveProof.mem_sliceSet s.acked s.una_ord.val s.high_ord.val ord.val words.1
  have reads := SelectiveProof.ring_test_refines s.acked ord words.1 words.2
  have none_ : (0#u64).val = 0 := rfl
  unfold trim.blames_path TrimSpec.penalized TrimSpec.outstanding
  simp only [UScalar.eq_equiv, none_, mtu, ite_false, hord, bind_ok, UScalar.lt_equiv, ge_iff_le, UScalar.le_equiv,
    SelectiveProof.selectiveSenderState, ← same, reads, member]
  by_cases low : ord.val < s.una_ord.val
  · exact ⟨false, by simp [low], by simp [Nat.not_le.mpr low]⟩
  by_cases high : s.high_ord.val ≤ ord.val
  · exact ⟨false, by simp [low, high], by simp [Nat.not_lt.mpr high]⟩
  have window : s.una_ord.val ≤ ord.val ∧ ord.val < s.high_ord.val := by omega
  have reason := told.reason
  have ce := told.ce
  cases acked : SelectiveProof.sliceBit s.acked ((ord.val / 64) % s.acked.length) (ord.val % 64)
  · cases why : n.reason <;> rw [why] at reason <;> simp only [low, high, ite_false, reason, Bool.false_eq_true]
    · exact ⟨true, rfl, by simp [window]⟩
    · exact ⟨h.ce_echo, rfl, by simp [window, ce]⟩
  · exact ⟨false, by simp [low, high], by simp [window]⟩

end TrimProof
