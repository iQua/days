import Proof.Tcp.Allowance
import Proof.Tcp.Initial

/-! A prefix of the sender's new-data burst. Every element is a complete
wire descriptor, including the source timestamp and the next strided ID. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost

set_option maxHeartbeats 700000

abbrev Source := scalar.tcp.Source
abbrev Packets := alloc.vec.Vec Packet

def segment (x : Source) (id seq n : U64) (retry : Bool) : Packet :=
  ⟨id, x.flow, n, false, .TcpData ⟨seq, x.now, retry⟩⟩

def packetOf (x : Source) (id seq n : ℕ) (retry : Bool) : Data :=
  ⟨id, x.flow.val, n, seq, x.now.val, retry⟩

def wire (p : Packet) (d : Data) : Prop := carries p = some d ∧ p.ecn_marked = false

theorem segment_eq (x : Source) (id seq n : U64) (retry : Bool) :
    x.data id seq n retry = ok (segment x id seq n retry) ∧
    wire (segment x id seq n retry) (packetOf x id.val seq.val n.val retry) := ⟨rfl, rfl, rfl⟩

def lastId (x : Source) (cursor old n : ℕ) : ℕ :=
  if n = 0 then old else payload x.node.val x.nodes.val (cursor + (n - 1))

theorem last_cons (x : Source) (cursor old n : ℕ) :
    lastId x cursor old (n+1) =
      lastId x (cursor+1) (payload x.node.val x.nodes.val cursor) n := by
  unfold lastId
  split_ifs <;> first | contradiction | (congr 1; omega)

def chosen (enable : Bool) (s : Sender) : List ℕ := if enable then sizes s else []

theorem no_data {s : Sender} (zero : nextSize s = 0) : sizes s = [] := by
  unfold sizes
  rw [lengths]
  unfold nextSize at zero
  simp only [zero, ↓reduceDIte]

theorem more_data {s : Sender} {n seq fly id : U64}
    (sz : n.val = nextSize s) (pos : 0 < n.val)
    (endSeq : seq.val = s.next_sequence.val + n.val)
    (endFly : fly.val = s.bytes_in_flight.val + n.val) :
    sizes s = n.val :: chosen (!recovery s) (advance s seq fly id) := by
  have ne := Nat.ne_of_gt pos
  unfold sizes
  rw [lengths]
  unfold nextSize at sz
  simp only [ne, ↓reduceDIte, ← sz, chosen, sizes]
  have a : left (advance s seq fly id) = left s - n.val := by
    simp only [left, advance, endSeq, Nat.sub_sub]
  have b : room (advance s seq fly id) = room s - n.val := by
    simp only [room, advance, endFly, Nat.sub_sub]
  rw [a, b]
  have r : recovery (advance s seq fly id) = recovery s := rfl
  rw [r]
  cases recovery s <;> rfl

structure Filled (x : Source) (s : Sender) (cursor count : U64) (ns : List ℕ)
    (t : Sender) (cursor' count' : U64) (ps : List Packet) : Prop where
  frame : t = advance s t.next_sequence t.bytes_in_flight t.last_attempt
  valid : Valid t
  seq : t.next_sequence.val = s.next_sequence.val + ns.sum
  flight : t.bytes_in_flight.val = s.bytes_in_flight.val + ns.sum
  last : t.last_attempt.val = lastId x cursor.val s.last_attempt.val ns.length
  used : cursor'.val = cursor.val + ns.length
  sent : count'.val = count.val + ns.length
  data : List.Forall₂ wire ps (fresh x.node.val x.nodes.val x.flow.val x.now.val
    s.next_sequence.val cursor.val ns)

theorem Filled.nil (x : Source) (s : Sender) (cursor count : U64) (v : Valid s) :
    Filled x s cursor count [] s cursor count [] :=
  ⟨rfl, v, rfl, rfl, rfl, rfl, rfl, .nil⟩

theorem Filled.cons {x : Source} {s t : Sender} {cursor count c a cursor' count' n seq fly id : U64}
    {ns : List ℕ} {ps : List Packet}
    (seqv : seq.val = s.next_sequence.val + n.val)
    (flyv : fly.val = s.bytes_in_flight.val + n.val)
    (idv : id.val = payload x.node.val x.nodes.val cursor.val)
    (cv : c.val = cursor.val + 1) (av : a.val = count.val + 1)
    (h : Filled x (advance s seq fly id) c a ns t cursor' count' ps) :
    Filled x s cursor count (n.val :: ns) t cursor' count'
      (segment x id s.next_sequence n false :: ps) := by
  obtain ⟨frame, valid, snd, flight, last, used, sent, packets⟩ := h
  simp only [advance, seqv, flyv, cv, av, idv] at snd flight last used sent packets
  refine ⟨frame, valid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.sum_cons]; omega
  · rw [List.sum_cons]; omega
  · rw [List.length_cons, last_cons, last]
  · rw [List.length_cons]; omega
  · rw [List.length_cons]; omega
  · rw [fresh]
    refine .cons ?_ packets
    rw [← idv]
    exact (segment_eq _ _ _ _ _).2

end TcpProof.Host
