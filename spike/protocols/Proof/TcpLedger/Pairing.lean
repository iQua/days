import Proof.TcpLedger.Ack
import Proof.TcpLedger.Retire

namespace TcpLedgerProof

open Aeneas Aeneas.Std Result RustTcpLedger RustTcpLedger.image RustTcpLedger.tcp_ledger
open LeanGuard.Shared.Witness
open private Ledger retire from LeanGuard.Days.TcpWitness

/-- Equal sequence keys and byte counts, with an arbitrary additional
    packet relation that every retained entry must still satisfy. -/
def Related (R : PacketDescriptor → Packet → Prop)
    (x : U64 × PacketDescriptor) (y : Nat × Packet) : Prop :=
  x.1.val = y.1 ∧ x.2.size_bytes.val = y.2.bytes ∧ R x.2 y.2

abbrev Paired (R : PacketDescriptor → Packet → Prop) (xs : Segments) (ys : Entries) :=
  List.Forall₂ (Related R) xs ys

variable {R : PacketDescriptor → Packet → Prop} {xs : Segments} {ys : Entries}

theorem paired_order {w : Ledger} (h : Paired R xs w.toList) : Ordered xs := by
  have keys : xs.map (fun x => x.1.val) = w.toList.map Prod.fst := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.imp (fun _ _ hx => hx.1)
  have hs : (w.toList.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr (keys_ordered w)
  rw [← keys, List.pairwise_map] at hs
  exact hs

theorem paired_filter {p : U64 × PacketDescriptor → Bool} {q : Nat × Packet → Bool}
    (hp : ∀ x y, Related R x y → (p x = true ↔ q y = true))
    (h : Paired R xs ys) : Paired R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys hxy _ ih =>
    by_cases hpx : p x = true
    · rw [List.filter_cons_of_pos hpx, List.filter_cons_of_pos ((hp x y hxy).mp hpx)]
      exact .cons hxy ih
    · rw [List.filter_cons_of_neg hpx, List.filter_cons_of_neg (mt (hp x y hxy).mpr hpx)]
      exact ih

theorem paired_aligned (ack : U64) (h : Paired R xs ys) :
    Aligned ack.val ys ↔
      ∀ x ∈ xs, x.1.val < ack.val → x.1.val + x.2.size_bytes.val ≤ ack.val := by
  induction h with
  | nil => simp [Aligned]
  | @cons x y xs ys hxy _ ih =>
    simp only [Aligned] at ih
    simp only [Aligned, List.forall_mem_cons, hxy.1, hxy.2.1, ih]

/-- Exact comparison of the in-place nested map update with the private
    witness loop. The per-flow byte sequence need not be gap-free. -/
theorem acknowledge_refines (R : PacketDescriptor → Packet → Prop)
    (bank : Bank) (flow ack : U64) (w : Ledger) (ho : Ordered bank)
    (h : Paired R (atFlow bank flow) w.toList) (ha : Aligned ack.val w.toList) :
    ∃ out w', acknowledge_segments bank flow ack = ok (.Ok (), out) ∧
      retire w ack.val = .ok w' ∧
      out = publish bank flow (retain ack (atFlow bank flow)) ∧ Ordered out ∧
      Paired R (atFlow out flow) w'.toList ∧
      ∀ q, q ≠ flow → atFlow out q = atFlow bank q := by
  have hs := paired_order h
  have hb := (paired_aligned ack h).mp ha
  have em := acknowledge_boundary bank flow ack ho hs (by
    intro x hl
    obtain ⟨hx, hk⟩ := List.mem_filter.mp (List.mem_of_getLast? hl)
    exact hb x hx (of_decide_eq_true hk))
  obtain ⟨w', ew, hw⟩ := retire_boundary w ack.val ha
  obtain ⟨hout, _, hf, hother⟩ := publish_spec bank flow (retain ack (atFlow bank flow)) ho
  refine ⟨_, w', em, ew, rfl, hout, ?_, hother⟩
  rw [hf, hw]
  exact paired_filter (fun x y hxy => by simp [hxy.1]) h

end TcpLedgerProof
