import Proof.Tcp.Admission
import Proof.Tcp.Limits
import Proof.Tcp.Domain

/-! TCP sender invariants and word operations used by all host handlers. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 600000

abbrev Sender := image.TcpGenerator
abbrev Gen := image.FlowGeneratorState
abbrev Rx := image.TcpReceiverState
abbrev Packet := image.PacketDescriptor
abbrev Node := event.NodeId
abbrev Emit := image.ScheduledEmission
abbrev Header := image.TcpDataHeader
abbrev Timer := image.TcpTimerState
abbrev Error := scalar.ExecutionError
abbrev Status := image.GeneratorStatus
abbrev word := TcpStream.word

theorem fits (x : U64) : x.val ≤ word := u64_le x

structure Valid (s : Sender) : Prop where
  ack : s.highest_ack.val ≤ s.next_sequence.val
  sent : s.next_sequence.val ≤ s.total_bytes.val
  flight : s.bytes_in_flight.val = s.next_sequence.val - s.highest_ack.val
  mss : 0 < s.mss_bytes.val
  control : (controlOf s.control).Valid s.mss_bytes.val s.next_sequence.val

theorem valid_of_checks (s : Sender) (f : image.GeneratorFeedbackState)
    (bal : validate.tcp.consistent s f = ok true)
    (sent : s.next_sequence.val ≤ s.total_bytes.val) (mss : 0 < s.mss_bytes.val)
    (ctrl : (controlOf s.control).Valid s.mss_bytes.val s.next_sequence.val) : Valid s := by
  obtain ⟨b, test, relation⟩ := Admit.consistent s f
  rw [test] at bal
  simp only [ok.injEq] at bal
  have good := relation.mp bal
  exact ⟨good.1, sent, good.2.1, mss, ctrl⟩

def stored (g : Gen) (s : Sender) : Gen :=
  { g with
    kind := .Tcp s
    feedback := {g.feedback with
      outstanding_bytes := s.bytes_in_flight, unacknowledged_bytes := s.bytes_in_flight} }

theorem store (g : Gen) (s : Sender) : scalar.tcp.store g s = ok (stored g s) := rfl

theorem balanced {s : Sender} (v : Valid s) (g : Gen) :
    Admit.Balanced s (stored g s).feedback := ⟨v.ack, v.flight, rfl, rfl⟩

def data (p : Packet) (h : Header) : Data :=
  ⟨p.id.val, p.flow.val, p.size_bytes.val, h.sequence.val, h.sent_time_ns.val, h.retransmission⟩

def carries (p : Packet) : Option Data :=
  match p.kind with
  | .TcpData h => some (data p h)
  | _ => none

def replyOf (p : Packet) : Option Ack :=
  match p.kind with
  | .TcpAck h =>
    some ⟨p.id.val, p.flow.val, p.size_bytes.val, h.acknowledgment.val,
      h.acknowledged_bytes.val, h.echoed_sent_time_ns.val⟩
  | _ => none

theorem checked (a b : U64) (h : a.val + b.val ≤ word) :
    ∃ x, U64.checked_add a b = some x ∧ x.val = a.val + b.val := by
  have c := Admit.add_opt a b
  rw [ite_eq_left h] at c
  obtain ⟨x, eq, val⟩ := Option.map_eq_some_iff.mp c
  exact ⟨x, eq, val⟩

theorem add (node : Node) (a b : U64) (h : a.val + b.val ≤ word) :
    ∃ x, scalar.tcp.add node a b = ok (.Ok x) ∧ x.val = a.val + b.val := by
  obtain ⟨x, eq, val⟩ := checked a b h
  exact ⟨x, by simp only [scalar.tcp.add, eq, lift, bind_ok, core.option.Option.ok_or], val⟩

theorem overflow (node : Node) (a b : U64) (h : word < a.val + b.val) :
    scalar.tcp.add node a b = ok (.Err (.CounterOverflow node)) := by
  have c := Admit.add_opt a b
  rw [ite_eq_right (not_le.mpr h)] at c
  simp only [Option.map_eq_none_iff] at c
  simp only [scalar.tcp.add, c, lift, bind_ok, core.option.Option.ok_or]

theorem inc (node : Node) (a : U64) (h : a.val < word) :
    ∃ x, scalar.tcp.add node a 1#u64 = ok (.Ok x) ∧ x.val = a.val + 1 := add node a _ h

/-- Consecutive IDs allocated to this node. The same cursor also serves
other local sources. Its reservation is per node, not per flow. -/
structure Space (node : Node) (nodes cursor : U64) (n : ℕ) : Prop where
  endPos : cursor.val + n ≤ word
  slot : ∀ i, i < n → payload node.val nodes.val (cursor.val + i) ≤ word

theorem Space.mono {node : Node} {nodes cursor : U64} {n m : ℕ} (h : Space node nodes cursor n)
    (le : m ≤ n) : Space node nodes cursor m :=
  ⟨by have := h.endPos; omega, fun i hi => h.slot i (by omega)⟩

theorem Space.tail {node : Node} {nodes cursor cursor' : U64} {n : ℕ}
    (h : Space node nodes cursor (n+1)) (next : cursor'.val = cursor.val + 1) :
    Space node nodes cursor' n := by
  refine ⟨by have := h.endPos; omega, fun i hi => ?_⟩
  rw [show cursor'.val + i = cursor.val + (i+1) by omega]
  exact h.slot _ (by omega)

theorem allocate (node : Node) (nodes cursor : U64) {n : ℕ} (space : Space node nodes cursor (n+1)) :
    ∃ id cursor', scalar.tcp.allocate node nodes cursor = ok (.Ok id, cursor') ∧
      id.val = payload node.val nodes.val cursor.val ∧ cursor'.val = cursor.val + 1 ∧
      Space node nodes cursor' n := by
  have idBound := space.slot 0 (by omega)
  rw [Nat.add_zero] at idBound
  have room : cursor.val + 1 ≤ word := by have := space.endPos; omega
  have halloc := EventProof.from_node_sequence_refines node nodes cursor
  dsimp only at halloc
  have maxEq : U64.max = word := by simp [U64.max_eq, word, TcpStream.word]
  have cap : cursor.val < word ∧ node.val + nodes.val * cursor.val ≤ word := ⟨room, idBound⟩
  rw [maxEq, ite_eq_left cap] at halloc
  obtain ⟨id, alloc, val⟩ := halloc
  obtain ⟨c, next, cv⟩ := checked cursor 1#u64 room
  refine ⟨id, c, ?_, val, cv, space.tail cv⟩
  simp only [scalar.tcp.allocate, scalar.allocate_payload_id, alloc, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, lift, next]

end TcpProof.Host
