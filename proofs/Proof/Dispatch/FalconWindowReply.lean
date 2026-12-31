import Proof.Dispatch.FalconWindowAck
import Proof.Dispatch.FalconCapacity
import Proof.Falcon.Reply

/-! # Acknowledgment advances the base and preserves the sent frontier -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

variable {s s' : falcon.FalconSender} {reply : falcon.FalconReply} {b rtt count : U64}

theorem Tracks.cumulative (t : Tracks w k) (start : w.base.val ≤ b.val) (sent : b.val ≤ w.next.val)
    (run : acknowledge_below w b = ok (count, w')) : Tracks w' k ∧ w'.base = b ∧ w'.next = w.next := by
  obtain ⟨v, a, ps, e, h⟩ := t
  rw [e.base, h.baseEq] at start
  rw [e.next, h.nextEq] at sent
  obtain ⟨⟨_, v'⟩, done, _, good⟩ := success (acknowledge_below_spec v ps h (b.val - a) (by omega) b (by omega))
  have eq := e.cumulative run done
  refine ⟨⟨v', _, _, eq, good⟩, UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_⟩
  · rw [eq.base, good.baseEq]; omega
  · rw [eq.next, good.nextEq, List.length_drop, e.next, h.nextEq]; omega

theorem Tracks.bits (t : Tracks w k) {mask : U64} (start : w.base.val ≤ b.val)
    (sent : ∀ j, mask.val.testBit j = true → b.val + j < w.next.val)
    (run : acknowledge_bits w b mask = ok (count, w')) : Tracks w' k ∧ w'.base = w.base ∧ w'.next = w.next := by
  obtain ⟨v, a, ps, e, h⟩ := t
  rw [e.base, h.baseEq] at start
  rw [e.next, h.nextEq] at sent
  obtain ⟨⟨_, v'⟩, done, _, good⟩ := success (acknowledge_bits_spec (off := b.val - a) v ps h b mask (by omega)
    (fun j bit => by have := sent j bit; omega))
  have eq := e.bits run done
  refine ⟨⟨v', _, _, eq, good⟩, UScalar.eq_of_val_eq ?_, UScalar.eq_of_val_eq ?_⟩
  · rw [eq.base, good.baseEq, e.base, h.baseEq]
  · rw [eq.next, good.nextEq, ackWhere_length, e.next, h.nextEq]

theorem fits (ok' : falcon.reply_fits s reply b rtt = ok true) :
    b.val ≤ s.window.next.val ∧ (reply.kind = .ExtendedAck →
      ∀ j, (bitmapOf reply.bitmap).testBit j = true → b.val + j < s.window.next.val) := by
  unfold falcon.reply_fits at ok'
  obtain ⟨_, _, ok'⟩ := ran ok'
  split at ok'
  · cases same ok'
  split at ok'
  · cases same ok'
  rename_i le
  refine ⟨Nat.le_of_not_lt le, fun kind j bit => ?_⟩
  rw [kind] at ok'
  obtain ⟨sent, sub, ok'⟩ := ran ok'
  have test := bits_fit_spec reply.bitmap sent
  simp only [ok', WP.spec_ok, eq_comm (a := true), decide_eq_true_eq] at test
  have := CardProof.less sub
  by_contra late
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le test (Nat.pow_le_pow_right (by decide) (by omega : sent.val ≤ j)))] at bit
  contradiction

theorem Bounded.ack (old : Bounded s k) (start : s.window.base.val ≤ b.val)
    (ok' : falcon.reply_fits s reply b rtt = ok true)
    (run : falcon.acknowledge_reply s reply b = ok (count, s')) :
    Bounded s' k ∧ s'.window.base = b := by
  obtain ⟨end', inside⟩ := fits ok'
  unfold falcon.acknowledge_reply at run
  obtain ⟨⟨w, _, _⟩, one, run⟩ := ran run
  have ⟨t, eq, front⟩ : Tracks w k ∧ w.base = b ∧ w.next = s.window.next := by
    split at one
    · obtain ⟨⟨_, _⟩, below, one⟩ := ran one
      cases same one
      exact old.window.cumulative start end' below
    · cases same one
      exact ⟨old.window, UScalar.eq_of_val_eq (by scalar_tac), rfl⟩
  simp only [uncurry] at run
  have bound : ∀ {v : FalconWindow}, Tracks v k → v.next = s.window.next → v.next.val ≤ s.packets.val :=
    fun _ next => by rw [next]; exact old.sent
  cases kind : reply.kind <;> rw [kind] at run
  case Ack | Nack =>
    cases same run
    exact ⟨⟨t, old.capacity, old.room, bound t front, old.packets⟩, eq⟩
  case ExtendedAck =>
    obtain ⟨_, i0, rfl⟩ := success (index_bitmap reply.bitmap).1
    obtain ⟨_, i1, rfl⟩ := success (index_bitmap reply.bitmap).2
    simp only [i0, i1, bind_ok] at run
    obtain ⟨⟨_, w₁⟩, bits₁, run⟩ := ran run
    obtain ⟨_, _, run⟩ := ran run
    obtain ⟨b₁, add, run⟩ := ran run
    obtain ⟨⟨_, w₂⟩, bits₂, run⟩ := ran run
    obtain ⟨_, _, run⟩ := ran run
    cases same run
    obtain ⟨t₁, eq₁, front₁⟩ := t.bits (by rw [eq]) (by
      intro j bit
      have lt : j < 64 := by
        by_contra! ge
        have upper : (reply.bitmap.val[0]!).val < 2 ^ 64 := (reply.bitmap.val[0]!).hBounds
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le upper (Nat.pow_le_pow_right (by decide) ge))] at bit
        contradiction
      rw [front]; apply inside kind; rw [bitmap_testBit, ite_eq_left lt]; exact bit) bits₁
    have ad : b₁.val = b.val + 64 := CardProof.more add
    obtain ⟨t₂, eq₂, front₂⟩ := t₁.bits (by rw [eq₁, eq, ad]; omega) (by
      intro j bit
      rw [ad, Nat.add_assoc, front₁, front]; apply inside kind
      rw [bitmap_testBit, ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact bit) bits₂
    exact ⟨⟨t₂, old.capacity, old.room, bound t₂ (front₂.trans (front₁.trans front)), old.packets⟩,
      eq₂.trans (eq₁.trans eq)⟩

end DispatchProof.Window
