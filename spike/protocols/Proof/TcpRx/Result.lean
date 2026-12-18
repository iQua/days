import Proof.TcpRx.History

namespace TcpRxProof

open Aeneas Aeneas.Std Result
open RustTcpRx.image RustTcpRx.scalar
open LeanGuard.Shared.Witness LeanGuard.Days.Transport
open private Receiver Receiver.frontier Receiver.ranges LeanGuard.Days.TcpWitness.insert
  receive observeRx from LeanGuard.Days.TcpWitness

private theorem require_return (line : Nat) (b : Bool) (msg : String) (r t : Receiver) :
    (LeanGuard.Shared.require line b msg >>= fun _ => pure r) = .ok t ↔ b = true ∧ t = r := by
  cases b <;> simp [LeanGuard.Shared.require, Bind.bind, Except.bind, throw, throwThe,
    Pure.pure, Except.pure, eq_comm]

private theorem ack_iff (src : Source) (step : Step) (p : Packet) (r t : Receiver)
    (a b : Nat) (hseq : p.sequence = some a) (hend : a + p.bytes = b) :
    receive src step p r = .ok t ↔
      t = LeanGuard.Days.TcpWitness.insert r a b ∧
      ∃ ack, step.enqueued.head? = some ack ∧ ack.kind = "tcp_ack" ∧
        ack.flow = src.flow ∧ ack.bytes = src.feedback ∧
        ack.ack = some (Receiver.frontier (LeanGuard.Days.TcpWitness.insert r a b)) ∧
        ack.ackedBytes = some p.bytes ∧ ack.echoTime = p.sentTime := by
  cases he : step.enqueued.head? with
  | none => simp [receive, hseq, he, throw, throwThe]
  | some ack =>
    simp only [receive, hseq, hend, he, require_return]
    simp [and_assoc]
    tauto

/-- For a matched arrival, the witness accepts exactly the ACK fields
    determined by the extracted receiver and this packet. The theorem
    treats the enqueued list as an input to LeanGuard. -/
theorem receive_ack_iff (s : TcpReceiverState) (r : Receiver) (a b : U64)
    (src : Source) (step : Step) (p : Packet)
    (hflow : s.flow.val = src.flow) (hack : s.ack_size_bytes.val = src.feedback)
    (hseq : p.sequence = some a.val) (hend : a.val + p.bytes = b.val)
    (hf : s.next_expected_sequence.val = Receiver.frontier r)
    (hx : s.out_of_order.val.map span = (Receiver.ranges r).toList)
    (hactive : Receiver.frontier r < b.val →
      Canonical r ∧ Receiver.frontier r ≤ a.val ∧ a.val < b.val ∧
      (∀ x ∈ (Receiver.ranges r).toList, a.val < x.1 → b.val ≤ x.1) ∧
      s.out_of_order.val.length < Usize.max) :
    let next := LeanGuard.Days.TcpWitness.insert r a.val b.val
    ∃ out, tcp_receive_range s a b = ok out ∧
      (∀ boundary, observeRx src next boundary =
        (out.ack_size_bytes.val, out.next_expected_sequence.val, out.out_of_order.val.length,
          if boundary then String.intercalate ";"
            ((out.out_of_order.val.map span).map fun (lo, hi) => s!"{lo}:{hi}") else "")) ∧
      ∀ t, receive src step p r = .ok t ↔
        t = next ∧ ∃ ack, step.enqueued.head? = some ack ∧ ack.kind = "tcp_ack" ∧
          ack.flow = out.flow.val ∧ ack.bytes = out.ack_size_bytes.val ∧
          ack.ack = some out.next_expected_sequence.val ∧ ack.ackedBytes = some p.bytes ∧
          ack.echoTime = p.sentTime := by
  obtain ⟨out, eo, ofl, oa, ofr, ox, os⟩ := receive_range_refines s r a b hf hx hactive
  refine ⟨out, eo, ?_, ?_⟩
  · intro boundary
    simp only [observeRx, oa, hack, ofr, os, ox]
  · intro t
    rw [ofl, hflow, oa, hack, ofr]
    exact ack_iff src step p r t a.val b.val hseq hend

end TcpRxProof
