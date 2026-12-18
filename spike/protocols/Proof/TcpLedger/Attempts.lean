import Proof.TcpLedger.Capacity

namespace TcpSendProof

open Aeneas Aeneas.Std Result RustTcp.tcp RustTcpLedger.image
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog LeanGuard.Shared.Witness
open private Flow Flow.state Flow.ledger Flow.sent State State.ack State.next State.control
  State.last allowance from LeanGuard.Days.TcpWitness

structure Segment where
  id : U64
  seq : U64
  bytes : U64
  retry : Bool

def descriptor (r : Request) (t : Segment) : PacketDescriptor :=
  ⟨t.id, r.flow, t.bytes, false, .TcpData ⟨t.seq, r.now, t.retry⟩⟩

def packet (r : Request) (stamp : Stamp) (t : Segment) : Packet :=
  ⟨stamp, t.id.val, r.flow.val, "tcp_data", t.bytes.val, false, some t.seq.val, some r.now.val,
    some t.retry, none, none, none, none, none, none, none, none⟩

def represents (desc : PacketDescriptor) (p : Packet) : Prop :=
  desc.id.val = p.payload ∧ desc.flow.val = p.flow ∧ desc.size_bytes.val = p.bytes ∧
  desc.ecn_marked = false ∧ p.kind = "tcp_data" ∧
  ∃ h, desc.kind = .TcpData h ∧ p.sequence = some h.sequence.val ∧
    p.sentTime = some h.sent_time_ns.val ∧ p.retransmission = some h.retransmission

theorem descriptors (r : Request) (stamp : Stamp) (xs : List Segment) :
    List.Forall₂ (TcpLedgerProof.Attempt represents r.flow) (xs.map (descriptor r))
      (xs.map (packet r stamp)) := by
  induction xs with
  | nil => exact .nil
  | cons t xs ih =>
    exact .cons ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl⟩ ih

/-- The allocator rejects the final cursor even if its current ID would
    fit. Each admitted attempt consumes exactly one cursor value. -/
def Acquire (r : Request) (x : SenderWords) (id cursor : U64) : Prop :=
  RustTcpLedger.scalar.allocate_payload_id r.node r.count x.cursor = ok (some id) ∧
  U64.checked_add x.cursor 1#u64 = some cursor

theorem checked_iff (x y z : U64) :
    U64.checked_add x y = some z ↔ z.val = x.val + y.val := by
  have spec := U64.checked_add_bv_spec x y
  have bound := U64.le_max z
  rw [← U64.max_eq] at bound
  cases h : U64.checked_add x y <;> rw [h] at spec
  · exact iff_of_false (by simp) (by omega)
  rw [Option.some.injEq, UScalar.eq_equiv]
  omega

theorem acquire_iff (r : Request) (x : SenderWords) (id cursor : U64) :
    Acquire r x id cursor ↔
      id.val = r.node.val + r.count.val * x.cursor.val ∧ cursor.val = x.cursor.val + 1 := by
  have result := allocate r x
  dsimp only at result
  rw [Acquire, checked_iff, show (1#u64).val = 1 from rfl]
  split at result
  · obtain ⟨p, call, eq⟩ := result
    rw [call, Result.ok.injEq, Option.some.injEq, UScalar.eq_equiv, eq]
    exact and_congr_left' eq_comm
  have hi := U64.le_max id
  have hc := U64.le_max cursor
  rw [← U64.max_eq] at hi hc
  rw [result]
  exact iff_of_false (by simp) (by rintro ⟨_, _⟩; omega)

def Advance (r : Request) (x : SenderWords) (n : U64) (y : SenderWords) : Prop :=
  Acquire r x y.last y.cursor ∧ U64.checked_add x.next n = some y.next ∧
  U64.checked_add x.flight n = some y.flight ∧ U64.checked_add x.packets 1#u64 = some y.packets ∧
  U64.checked_add x.bytes n = some y.bytes

/-- Successful paths of the loop at scalar.rs:8032–8111. The optional
    retry provides the size at highest_ack after lookup and filtering.
    A fresh send in fast recovery prevents a second fresh send. -/
inductive Plan (r : Request) :
    SenderWords → Option U64 → Bool → List Segment → SenderWords → Prop
  | idle (x : SenderWords) : Plan r x none false [] x
  | full {x : SenderWords} (stop : offer r x = ok none) : Plan r x none true [] x
  | retry {x z : SenderWords} {n id cursor : U64} {fill : Bool} {rest : List Segment}
      (alloc : Acquire r x id cursor)
      (tail : Plan r {x with last := id, cursor} none fill rest z) :
      Plan r x (some n) fill (⟨id, r.ack, n, true⟩ :: rest) z
  | fresh {x y z : SenderWords} {n : U64} {phase : TcpPhase} {rest : List Segment}
      (size : offer r x = ok (some n))
      (add : Advance r x n y)
      (read : r.control.phase = ok phase)
      (tail : Plan r y none (decide (TcpProof.phase phase ≠ .fastRecovery)) rest z) :
      Plan r x none true (⟨y.last, x.next, n, false⟩ :: rest) z

def RetryAt (r : Request) (f : Flow) : Option U64 → Prop
  | none => True
  | some n => 0 < n.val ∧
      ∃ p, (Flow.ledger f)[r.ack.val]? = some p ∧ p.bytes = n.val

theorem positive_offer {r : Request} {x : SenderWords} {src : Source} {f : Flow} {n : U64}
    (config : Matching r src) (sync : Aligned r x f) (call : offer r x = ok (some n)) :
    n.val = allowance src (Flow.state f) ∧ 0 < n.val := by
  rw [← budget_refines _ _ _ _ config sync]
  have spec := offer_refines r x config.1 config.2.1
  split at spec
  · rw [call, Result.ok.injEq] at spec
    contradiction
  obtain ⟨w, run, eq⟩ := spec
  rw [call, Result.ok.injEq, Option.some.injEq] at run
  subst w
  exact ⟨eq, by omega⟩

end TcpSendProof
