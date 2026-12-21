import Proof.Tcp.Record
import Proof.Tcp.Issue

/-! Successful preparation supplies the premises for recording every
packet. The tile end advances by exactly the newly emitted bytes.
A reservation is never overwritten by a window fill. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost Ledger Bank

set_option maxHeartbeats 850000

variable {L S : Type} {ops : tcp_ledger.Flows L S} {view : S → Queue}
  {read : L → Flow → Option S}

theorem chosen_fits (s : Sender) (v : Valid s) (enable : Bool) :
    Window.Fits (recovery s) s.mss_bytes.val (left s) (room s) (chosen enable s) := by
  cases enable with
  | false => exact Window.empty _ _ _ _
  | true => exact Window.fits _ _ v.mss _ _

theorem record_tail (c : Contract ops view read) (x : Source) (s : Sender) (enable : Bool)
    (cursor : ℕ) (ps : List Packet) (l : L) (slot : Option ℕ)
    (v : Valid s) (held : slot.isSome → enable = false)
    (tiled : Tiled s.highest_ack.val s.next_sequence.val slot (content view read l x.flow))
    (generated : List.Forall₂ wire ps (fresh x.node.val x.nodes.val x.flow.val x.now.val
      s.next_sequence.val cursor (chosen enable s))) :
    ∃ l', Bank.pass raw (content view read l) ps = some (content view read l') ∧
      Tiled s.highest_ack.val (s.next_sequence.val + (chosen enable s).sum) slot
        (content view read l' x.flow) := by
  cases slot with
  | none =>
    exact record_fresh_list c x _ _ _ _ _ _ (fun n h => ((chosen_fits s v enable).sizes n h).1)
      tiled generated
  | some n =>
    have h := held rfl
    subst enable
    cases generated
    exact ⟨l,rfl,tiled⟩

theorem record_batch (c : Contract ops view read) (x : Source) (s : Sender) (enable : Bool)
    (cursor : U64) (r : Retry) (ps : List Packet) (l : L) (slot : Option ℕ)
    (v : Valid s) (held : slot.isSome → enable = false)
    (tiled : Tiled s.highest_ack.val s.next_sequence.val slot (content view read l x.flow))
    (sel : Selected s (content view read l x.flow) r)
    (generated : List.Forall₂ wire ps (batch x s r enable cursor)) :
    ∃ l', Bank.pass raw (content view read l) ps = some (content view read l') ∧
      Tiled s.highest_ack.val (s.next_sequence.val + (chosen enable s).sum) slot
        (content view read l' x.flow) := by
  cases r with
  | none => exact record_tail c x s enable cursor.val ps l slot v held tiled generated
  | some pair =>
    obtain ⟨k,n⟩ := pair
    simp only [batch, retryOf, Option.map_some, burst] at generated
    cases generated with
    | @cons p _ ps _ w rest =>
      obtain ⟨l1, step, keep⟩ := record_old c l x p tiled sel w
      obtain ⟨l', run, val⟩ := record_tail c x s enable (cursor.val+1) ps l1 slot v held keep rest
      exact ⟨l', by rw [Bank.pass, step, Option.bind_some]; exact run, val⟩

theorem install_ledger (c : Contract ops view read) (l : L) (x : Source) (s t : Sender)
    (enable : Bool) (cursor count c' a' : U64) (r : Retry) (q : Packets)
    (ps : Slice Packet) (vec : ps.val = q.val) (slot : Option ℕ)
    (v : Valid s) (held : slot.isSome → enable = false)
    (tiled : Tiled s.highest_ack.val s.next_sequence.val slot (content view read l x.flow))
    (sel : Selected s (content view read l x.flow) r)
    (b : BatchResult x s cursor count r enable t c' a' q) :
    ∃ l', scalar.tcp.record_attempts ops l ps = ok (.Ok (), l') ∧
      Bank.pass raw (content view read l) ps.val = some (content view read l') ∧
      Tiled t.highest_ack.val t.next_sequence.val slot (content view read l' x.flow) := by
  obtain ⟨m, run, state⟩ := record_batch c x s enable cursor r _ l slot v held tiled sel b.data
  obtain ⟨status, l', call, step⟩ := record_attempts c l ps
  rw [← vec] at run
  rw [run] at step
  cases status with
  | Err _ => cases step
  | Ok _ =>
    have ack : t.highest_ack = s.highest_ack := by rw [b.frame]; rfl
    have book := Option.some.inj step
    exact ⟨l', call, run.trans step, by rw [ack, b.seq, ← book]; exact state⟩

end TcpProof.Host
