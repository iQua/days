import Proof.Tcp.HostBase

/-! The receiving host. The byte delta is the movement of the contiguous
frontier, regardless of payload length, duplication or a gap. The returned
ACK echoes the segment, including when that delta is zero. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost TcpStream

set_option maxHeartbeats 700000

/-- Both TCP directions check their receiving endpoint before dispatch.
The combined test and its second comparison return the flow's profile
on a match and the original route error for every other ID. -/
theorem arrival_profile (node endpoint : Node) (flow : event.FlowId) (dctcp : Bool) :
    scalar.tcp.arrival_profile node endpoint flow dctcp =
      if node = endpoint then ok (.Ok dctcp) else ok (.Err (.FlowRouteMiss flow node)) := by
  have same : node.val ^^^ endpoint.val = 0 ↔ node.val = endpoint.val := by
    constructor
    · intro h
      have cancel := congrArg (fun x : ℕ => x ^^^ endpoint.val) h
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] using cancel
    · intro h
      rw [h, Nat.xor_self]
  simp only [scalar.tcp.arrival_profile, lift, bind_ok, event.NodeId.Insts.CoreCmpPartialEqNodeId.eq,
    decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_or, UScalar.val_xor, UScalar.cast_fromBool_val_eq,
    zero_val, Nat.or_eq_zero_iff, same]
  cases dctcp <;> by_cases h : node.val = endpoint.val <;> simp [h]

def Reception (r r' : Rx) (start size total advance : ℕ) : Prop :=
  r'.flow = r.flow ∧ r'.ack_size_bytes = r.ack_size_bytes ∧
  Receive r.next_expected_sequence.val (heldOf r.out_of_order) start (start + size)
    r'.next_expected_sequence.val (heldOf r'.out_of_order) ∧
  ReceiverAdmitted total r'.next_expected_sequence.val (heldOf r'.out_of_order) ∧
  r'.next_expected_sequence.val = r.next_expected_sequence.val + advance

/-- **A segment that the receiver takes is a step of the specification**, from the success of the call. -/
theorem received {node : Node} {r r' : Rx} {start size n : U64} {total : ℕ}
    (domain : ReceiverAdmitted total r.next_expected_sequence.val (heldOf r.out_of_order))
    (endPos : start.val + size.val ≤ total) (run : scalar.tcp.receive node r start size = ok (.Ok n, r')) :
    Reception r r' start.val size.val total n.val := by
  unfold scalar.tcp.receive at run
  by_cases room : start.val + size.val ≤ word
  · obtain ⟨stop, sum, val⟩ := add node start size room
    simp only [sum, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨r2, merged, run⟩ := stepped run
    obtain ⟨d, moved, run⟩ := stepped run
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    obtain ⟨flow, ack, eq⟩ := receive_ran merged
    have sem := Merge.merge_receive _ _ start.val stop.val domain.2.1
    have valid := Merge.merge_admitted start.val stop.val domain (val ▸ endPos)
    rw [← eq] at sem valid
    have back := UScalar.sub_equiv r2.next_expected_sequence r.next_expected_sequence
    rw [moved] at back
    have back : _ ∧ r2.next_expected_sequence.val = d.val + r.next_expected_sequence.val ∧ _ := back
    exact ⟨flow, ack, val ▸ sem, valid, by omega⟩
  · rw [overflow node start size (Nat.lt_of_not_ge room)] at run
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run

theorem receive (node : Node) (r : Rx) (start size total : U64)
    (domain : ReceiverAdmitted total.val r.next_expected_sequence.val (heldOf r.out_of_order))
    (endPos : start.val + size.val ≤ total.val)
    (small : r.out_of_order.val.length < Usize.max) :
    ∃ n r', scalar.tcp.receive node r start size = ok (.Ok n, r') ∧
      Reception r r' start.val size.val total.val n.val := by
  obtain ⟨stop, sum, val⟩ := add node start size (le_trans endPos (fits total))
  obtain ⟨r', run, -, -, sem⟩ := receive_refines r start stop domain.2.1 small
  have le : r.next_expected_sequence.val ≤ r'.next_expected_sequence.val := by
    by_contra! h
    have covered := (sem.2 r'.next_expected_sequence.val).mpr (Or.inl (Or.inl h))
    rcases covered with lt | ⟨a, mem, lo, _⟩
    · exact (lt_irrefl _ lt)
    · exact not_le.mpr (Merge.canonical_mem sem.1 _ mem).1 lo
  obtain ⟨d, sub, -⟩ := Protocols.success (U64.sub_spec (x := r'.next_expected_sequence)
      (y := r.next_expected_sequence) le)
  have run : scalar.tcp.receive node r start size = ok (.Ok d, r') := by
    simp only [scalar.tcp.receive, sum, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, run, sub]
  exact ⟨d, r', run, received domain endPos run⟩

theorem data_arrival (node : Node) (nodes total : U64) (r : Rx) (p : Packet) (h : Header) (dctcp : Bool)
    (cursor received sourced : U64)
    (domain : ReceiverAdmitted total.val r.next_expected_sequence.val (heldOf r.out_of_order))
    (endPos : h.sequence.val + p.size_bytes.val ≤ total.val)
    (small : r.out_of_order.val.length < Usize.max)
    (space : Space node nodes cursor 1) (rc : received.val < word) (sc : sourced.val < word) :
    ∃ advance r' ack cursor' received' sourced',
      scalar.tcp.receive node r h.sequence p.size_bytes = ok (.Ok advance, r') ∧
      scalar.tcp.reply node nodes p h.sent_time_ns dctcp r' cursor received sourced =
        ok (.Ok ack, cursor', received', sourced') ∧
      Reception r r' h.sequence.val p.size_bytes.val total.val advance.val ∧
      (let response := TcpSpec.Dctcp.reply (payload node.val nodes.val cursor.val)
          r.ack_size_bytes.val r'.next_expected_sequence.val (data p h) p.ecn_marked
       replyOf ack = some response.1 ∧ ack.ecn_marked = (dctcp && response.2)) ∧
      cursor'.val = cursor.val + 1 ∧
      received'.val = received.val + 1 ∧ sourced'.val = sourced.val + 1 := by
  obtain ⟨n, r', run, effect⟩ := receive node r h.sequence p.size_bytes total domain endPos small
  obtain ⟨id, c, alloc, label, cv, _⟩ := allocate node nodes cursor (n := 0) space
  obtain ⟨x, rcv, xv⟩ := inc node received rc
  obtain ⟨y, src, yv⟩ := inc node sourced sc
  simp only [scalar.tcp.reply, alloc, bind_ok, uncurry, core.result.Result.Insts.CoreOpsTry.branch,
    rcv, src]
  refine ⟨n, r', _, c, x, y, run, rfl, effect, ⟨?_, rfl⟩, cv, xv, yv⟩
  simp only [replyOf, data, TcpSpec.Dctcp.reply, TcpHost.reply, label, effect.2.1]

theorem end_of_import {p : Packet} {h : Header} {s : Sender} {e : Emit}
    (kind : p.kind = .TcpData h) (ok : Admit.Allowed s e p) :
    h.sequence.val + p.size_bytes.val ≤ s.total_bytes.val := by
  simp only [Admit.Allowed, kind] at ok
  exact ok.1

end TcpProof.Host
