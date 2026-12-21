import Proof.Tcp.Fill
import Proof.Tcp.Arm
import Proof.Tcp.Retry

/-! The two possible prefixes to a window fill. A retry spends a new ID,
never advances the right edge and precedes the new data. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost
open Aeneas.Std.alloc.vec (Vec)

set_option maxHeartbeats 1200000

def retryOf (r : Retry) : Option (ℕ × ℕ) := r.map (fun p => (p.1.val,p.2.val))

def attempts (s : Sender) (r : Retry) (enable : Bool) : ℕ :=
  r.toList.length + (chosen enable s).length

def batch (x : Source) (s : Sender) (r : Retry) (enable : Bool) (cursor : U64) : List Data :=
  burst x.node.val x.nodes.val x.flow.val x.now.val s.next_sequence.val cursor.val
    (retryOf r) (chosen enable s)

theorem batch_length (x : Source) (s : Sender) (r : Retry) (enable : Bool) (cursor : U64) :
    (batch x s r enable cursor).length = attempts s r enable := by
  rw [batch, Window.burst_length]
  cases r <;> rfl

def resent (s : Sender) (id : U64) : Sender := {s with last_attempt := id}

inductive Began (x : Source) (s : Sender) (cursor : U64) :
    Retry → Sender → U64 → Packets → Prop
  | skip : Began x s cursor none s cursor (Vec.new _)
  | retry (k n id c : U64) (q : Packets) (lt : k.val < s.total_bytes.val)
      (alloc : scalar.tcp.allocate x.node x.nodes cursor = ok (.Ok id, c))
      (label : id.val = payload x.node.val x.nodes.val cursor.val)
      (cv : c.val = cursor.val + 1)
      (push : Vec.push (Vec.new _) (segment x id k n true) = ok q)
      (qv : q.val = [segment x id k n true]) :
      Began x s cursor (some (k,n)) (resent s id) c q

theorem begin_send (x : Source) (s : Sender) (cursor : U64) (r : Retry) (enable : Bool)
    (v : Valid s) (gap : ∀ p ∈ r, Gap s p.1)
    (ids : Space x.node x.nodes cursor (attempts s r enable))
    (vec : attempts s r enable ≤ Usize.max) :
    ∃ u c q, Began x s cursor r u c q ∧ Valid u ∧ chosen enable u = chosen enable s ∧
      Space x.node x.nodes c (chosen enable u).length ∧
      q.val.length + (chosen enable u).length ≤ Usize.max := by
  cases r with
  | none =>
    simp only [attempts, Option.toList_none, List.length_nil, Nat.zero_add] at ids
    exact ⟨_, _, _, .skip, v, rfl, ids, vec⟩
  | some p =>
    obtain ⟨k,n⟩ := p
    obtain ⟨eq, lt⟩ := gap (k,n) rfl
    have less : k.val < s.total_bytes.val := by
      rw [show k = s.highest_ack from eq]
      exact lt.trans_le v.sent
    have cost : attempts s (some (k,n)) enable = (chosen enable s).length + 1 := by
      simp [attempts, Nat.add_comm]
    rw [cost] at ids vec
    obtain ⟨id, c, alloc, label, cv, rem⟩ := allocate x.node x.nodes cursor ids
    obtain ⟨q, push, qv⟩ := Protocols.success
      (Vec.push_spec (Vec.new _) (segment x id k n true) (show 0 < Usize.max by omega))
    have exactQ : q.val = [segment x id k n true] := qv
    refine ⟨_, _, _, .retry _ _ _ _ _ less alloc label cv push exactQ,
      ⟨v.ack, v.sent, v.flight, v.mss, v.control⟩, rfl, rem, ?_⟩
    rw [exactQ, List.length_singleton, Nat.add_comm]
    exact vec

def emission (g : Gen) (t : Sender) (reserved : Bool) : Emit :=
  if reserved then g.next_emission else
    {g.next_emission with status := if t.total_bytes ≤ t.highest_ack then .Finished else .Blocked}

def planned (g : Gen) (t : Sender) (a : U64) (reserved : Bool) : Gen :=
  stored {g with
    packets_emitted := a, bytes_emitted := t.next_sequence
    next_emission := emission g t reserved} t

theorem plan_size (ps : Packets) :
    (UScalar.cast .U64 ps.len).val = ps.val.length := by simp

end TcpProof.Host
