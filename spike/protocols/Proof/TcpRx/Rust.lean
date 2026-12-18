import Proof.TcpRx.Frontier

namespace TcpRxProof

open Aeneas Aeneas.Std Result Protocols
open RustTcpRx.image RustTcpRx.scalar

/-- The exact short-circuit cases of the Rust helper need no representation invariant. -/
theorem receive_ignore (s : TcpReceiverState) (a b : U64)
    (h : b.val ≤ a.val ∨ b.val ≤ s.next_expected_sequence.val) :
    tcp_receive_range s a b = ok s := by
  rcases h with h | h <;> simp [tcp_receive_range, h]

/-- Rust normalizes arbitrary nonempty pending ranges on a new arrival.
    The input need not already be sorted, disjoint, or above the frontier. -/
theorem receive_normalizes (s : TcpReceiverState) (a b : U64)
    (hnew : a.val < b.val ∧ s.next_expected_sequence.val < b.val)
    (hvalid : ∀ x ∈ s.out_of_order.val, x.start.val < x.end.val)
    (hspace : s.out_of_order.val.length < Usize.max) :
    ∃ out, tcp_receive_range s a b = ok out ∧
      out.flow = s.flow ∧ out.ack_size_bytes = s.ack_size_bytes ∧
      Runs (out.next_expected_sequence.val + 1) (out.out_of_order.val.map span) ∧
      ∀ i, Seen out.next_expected_sequence.val (out.out_of_order.val.map span) i ↔
        Seen s.next_expected_sequence.val (s.out_of_order.val.map span) i ∨
          (a.val ≤ i ∧ i < b.val) := by
  let x : TcpReceiveRange := ⟨a, b⟩
  obtain ⟨v, ep, vp⟩ := success (alloc.vec.Vec.push_spec s.out_of_order x hspace)
  obtain ⟨sorted, es, hp, ho, _⟩ := sort_contract v.slice
  let it : Buffer := ⟨sorted⟩
  have perm : it.val.Perm (s.out_of_order.val ++ [x]) := by
    rw [← vp]
    exact hp
  have valid : ∀ y ∈ it.val, 0 ≤ y.start.val ∧ y.start.val < y.end.val := by
    intro y hy
    refine ⟨Nat.zero_le _, ?_⟩
    rcases List.mem_append.mp (perm.mem_iff.mp hy) with hy | hy
    · exact hvalid y hy
    · rw [List.mem_singleton.mp hy]
      exact hnew.1
  obtain ⟨merged, em, hr, hc⟩ := merge_spec 0 it (alloc.vec.Vec.new _)
    (by simp [Runs]) valid ho (by simp) (by simp)
  obtain ⟨next, out, ef, hf, hs⟩ := frontier_spec merged s.next_expected_sequence hr
  refine ⟨{s with next_expected_sequence := next, out_of_order := out}, ?_, rfl, rfl, hf, ?_⟩
  · unfold extractedKey extractedOrder at es
    simp [tcp_receive_range, Nat.not_le.mpr hnew.1, Nat.not_le.mpr hnew.2, ep, x,
      alloc.vec.Vec.deref_mut, lift, es,
      RustTcpRx.alloc.vec.Vec.drain, alloc.vec.Vec.with_capacity,
      alloc.vec.IntoIteratorVec.into_iter]
    change (do
      let m ← tcp_receive_range_loop0 it (alloc.vec.Vec.new _)
      let i : Buffer ← ok m
      let (next', keep') ← tcp_receive_range_loop1 i s.next_expected_sequence (alloc.vec.Vec.new _)
      ok {s with next_expected_sequence := next', out_of_order := keep'}) = _
    simp [em, ef]
  · intro i
    change Seen next.val (out.val.map span) i ↔ _
    have he : Covers (it.val.map span) i ↔ Covers ((s.out_of_order.val ++ [x]).map span) i := by
      simp only [Covers, (perm.map span).mem_iff]
    rw [hs]
    simp at hc
    simp only [Seen, hc, he,
      List.map_append, List.map_singleton, covers_append, covers_cons, x, span, or_assoc]
    simp [Covers]

end TcpRxProof
