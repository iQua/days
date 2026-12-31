import Proof.Dispatch.FalconCapacity

/-! # A transmission keeps every earlier in-flight leaf

The first transmission appends a packet. A retransmission writes a place
that was waiting, so in both cases a former minimum can only decrease. -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

structure Leaves (w w' : FalconWindow) : Prop where
  base : w'.base = w.base
  next : w.next.val ≤ w'.next.val
  minimum : ∀ a b, earliest_departure w = ok a → earliest_departure w' = ok b → b.val ≤ a.val
  covered : ∀ (l : U64) a b, w.base.val < l.val → earliest_departure_below w l = ok a →
    earliest_departure_below w' l = ok b → b.val ≤ a.val

private theorem lower {qs : List Packet} {n m : Nat} {x y : U64}
    (a : Earliest ps n x.val) (b : Earliest qs m y.val) (le : n ≤ m)
    (keep : ∀ (i : Nat) (p : Packet), ps[i]? = some p → p.place = .inFlight → qs[i]? = some p) : y.val ≤ x.val := by
  rcases a.2 with end' | ⟨i, p, before, found, flew, rfl'⟩
  · rw [end']; have : y.val < 2 ^ 64 := y.hBounds; unfold never; omega
  · rw [← rfl']; exact b.1 i p (before.trans_le le) (keep _ _ found flew) flew

private theorem leaves {qs : List Packet} (e : Same w v) (h : Holds v k base ps)
    (e' : Same w' v') (h' : Holds v' k base qs) (le : ps.length ≤ qs.length)
    (keep : ∀ (i : Nat) (p : Packet), ps[i]? = some p → p.place = .inFlight → qs[i]? = some p) : Leaves w w' := by
  refine ⟨UScalar.eq_of_val_eq ?_, ?_, ?_, ?_⟩
  · rw [e.base, e'.base, h.baseEq, h'.baseEq]
  · rw [e.next, e'.next, h.nextEq, h'.nextEq]; omega
  · intro a b m n
    rw [e.earliest] at m
    rw [e'.earliest] at n
    have first := earliest_departure_spec h
    have last := earliest_departure_spec h'
    simp only [m, n, WP.spec_ok] at first last
    exact lower (first _ le_rfl) (last _ le_rfl) le keep
  · intro l a b lt m n
    rw [e.base, h.baseEq] at lt
    rw [e.below] at m
    rw [e'.below] at n
    have first := earliest_departure_below_spec h l lt
    have last := earliest_departure_below_spec h' l lt
    simp only [m, n, WP.spec_ok] at first last
    exact lower first last le_rfl keep

theorem Tracks.first {now : U64} (t : Tracks w k) (room : w.next.val - w.base.val < 2 ^ k)
    (small : w.next.val < 2 ^ 32) (finite : now.val < never) (run : send_first w now = ok w') :
    Tracks w' k ∧ Leaves w w' ∧ w'.next.val = w.next.val + 1 := by
  obtain ⟨v, b, ps, e, h⟩ := t
  rw [e.next, h.nextEq, e.base, h.baseEq] at room
  rw [e.next, h.nextEq] at small
  obtain ⟨v', step, good, _⟩ := success (send_first_spec h now (by omega) small finite)
  have eq := e.first run step
  refine ⟨⟨_, _, _, eq, good⟩, leaves e h eq good (by simp) ?_, ?_⟩
  · intro i p at' _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]; exact at'
  · rw [eq.next, good.nextEq, e.next, h.nextEq, List.length_append]; simp [Nat.add_assoc]

theorem Tracks.again {now n : U64} (t : Tracks w k) (low : lowest_waiting w = ok (some n))
    (finite : now.val < never) (run : send_again w n now = ok w') :
    Tracks w' k ∧ Leaves w w' ∧ w'.next = w.next := by
  obtain ⟨v, b, ps, e, h⟩ := t
  rw [e.lowest] at low
  have first := lowest_waiting_spec h
  simp only [low, WP.spec_ok, Option.map_some] at first
  obtain ⟨⟨_, probe⟩, found, rfl'⟩ := Option.map_eq_some_iff.mp first.symm
  obtain ⟨i, p, at', waiting, num⟩ := lowestWaiting_index found
  obtain ⟨v', step, good⟩ := success (send_again_spec h at' waiting n now (rfl'.symm.trans num) finite)
  have eq := e.again run step
  refine ⟨⟨_, _, _, eq, good⟩, leaves e h eq good (by simp) ?_, UScalar.eq_of_val_eq ?_⟩
  · intro j q read flight
    have ne : i ≠ j := by
      rintro rfl
      cases at'.symm.trans read
      cases waiting.symm.trans flight
    rw [List.getElem?_set_ne ne]; exact read
  · rw [eq.next, good.nextEq, e.next, h.nextEq, List.length_set]

end DispatchProof.Window
