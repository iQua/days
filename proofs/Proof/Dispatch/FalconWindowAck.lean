import Proof.Dispatch.FalconWindowWrite

/-! # Cumulative and bitmap acknowledgment at a saved window -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

variable {n count other : U64}

theorem Same.ack (e : Same w v) (act : acknowledge w n = ok (count, w'))
    (ref : acknowledge v n = ok (other, v')) : count = other ∧ Same w' v' := by
  unfold acknowledge at act ref
  simp only [e.opened, e.waiting, e.lost, e.unack, e.tree, place_of, e.len] at act ref
  obtain ⟨⟨b, o⟩, bit, act⟩ := ran act
  simp only [bit, bind_ok, uncurry] at ref
  cases b
  · cases same act; cases same ref
    exact ⟨rfl, e.base, e.next, rfl, rfl, rfl, rfl, rfl, e.length⟩
  simp only [uncurry, ite_true] at act ref
  obtain ⟨u, unack, act⟩ := ran act
  simp only [unack, bind_ok] at ref
  split at act <;> rename_i lost
  · rw [ite_eq_left lost] at ref
    obtain ⟨⟨b, z⟩, wait, act⟩ := ran act
    simp only [wait, bind_ok, uncurry] at ref
    cases b
    · simp only [uncurry, Bool.false_eq_true, ite_false] at act ref
      obtain ⟨p, place, act⟩ := ran act
      obtain ⟨_, _, act⟩ := ran act
      obtain ⟨_, tree, act⟩ := ran act
      cases same act
      simp only [place, tree, bind_ok] at ref
      obtain ⟨_, _, ref⟩ := ran ref
      cases same ref
      exact ⟨rfl, e.base, e.next, rfl, rfl, rfl, rfl, rfl, e.length⟩
    · simp only [uncurry, ite_true] at act ref
      obtain ⟨_, less, act⟩ := ran act
      cases same act
      simp only [less, bind_ok] at ref
      cases same ref
      exact ⟨rfl, e.base, e.next, rfl, rfl, rfl, rfl, rfl, e.length⟩
  · rw [ite_eq_right lost] at ref
    obtain ⟨p, place, act⟩ := ran act
    obtain ⟨_, _, act⟩ := ran act
    obtain ⟨_, tree, act⟩ := ran act
    cases same act
    simp only [place, tree, bind_ok] at ref
    obtain ⟨_, _, ref⟩ := ran ref
    cases same ref
    exact ⟨rfl, e.base, e.next, rfl, rfl, rfl, rfl, rfl, e.length⟩

private abbrev Above := U64 × U64 × U64 × U64 × Slice U64 × Slice U64 × Slice U64 × Slice FalconRepeats × U64

private def raise (b : U64) : Above → FalconWindow
  | (next, left, lost, repeated, opened, waiting, tree, counters, _) =>
    ⟨b, next, left, lost, repeated, opened, waiting, tree, counters⟩

private theorem paired_below {w v : FalconWindow} (e : Same w v) (b x c : U64) {r r' : Above}
    (act : acknowledge_below_loop w x c = ok r) (ref : acknowledge_below_loop v x c = ok r') :
    Same (raise b r) (raise b r') := by
  rw [acknowledge_below_loop, e.base] at act
  rw [acknowledge_below_loop] at ref
  split at act <;> rename_i on
  · rw [ite_eq_left on] at ref
    obtain ⟨n, prev, act⟩ := ran act
    obtain ⟨⟨d, y⟩, doOne, act⟩ := ran act
    obtain ⟨c', more, act⟩ := ran act
    simp only [prev, bind_ok] at ref
    obtain ⟨⟨d', z⟩, doTwo, ref⟩ := ran ref
    obtain ⟨rfl, next⟩ := e.ack doOne doTwo
    simp only [uncurry, more, bind_ok] at ref
    exact paired_below next b n c' act ref
  · rw [ite_eq_right on] at ref
    cases same act; cases same ref
    exact ⟨rfl, e.next, e.unack, e.lost, e.opened, e.waiting, e.tree, e.length⟩
termination_by x.val
decreasing_by have := CardProof.less prev; have : (1#u64).val = 1 := rfl; omega

theorem Same.cumulative (e : Same w v) (act : acknowledge_below w n = ok (count, w'))
    (ref : acknowledge_below v n = ok (other, v')) : Same w' v' := by
  unfold acknowledge_below at act ref
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, a, act⟩ := ran act
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, b, ref⟩ := ran ref
  cases same act; cases same ref
  exact paired_below e n _ _ a b

private theorem paired_bits {w v : FalconWindow} (e : Same w v) (start bits c : U64)
    (act : acknowledge_bits_loop w start bits c = ok (count, w'))
    (ref : acknowledge_bits_loop v start bits c = ok (other, v')) : Same w' v' := by
  rw [acknowledge_bits_loop] at act ref
  split at act <;> rename_i on
  · rw [ite_eq_left on] at ref
    obtain ⟨i, zeros, act⟩ := ran act
    simp only [zeros, lift, bind_ok] at act ref
    obtain ⟨n, add, act⟩ := ran act
    obtain ⟨⟨d, y⟩, doOne, act⟩ := ran act
    obtain ⟨c', more, act⟩ := ran act
    obtain ⟨b, clear, act⟩ := ran act
    simp only [add, bind_ok] at ref
    obtain ⟨⟨d', z⟩, doTwo, ref⟩ := ran ref
    obtain ⟨rfl, next⟩ := e.ack doOne doTwo
    simp only [uncurry, more, bind_ok, clear] at ref
    exact paired_bits next start (bits &&& b) c' act ref
  · rw [ite_eq_right on] at ref
    cases same act; cases same ref; exact e
termination_by bits.val
decreasing_by
  have := CardProof.less clear
  rw [UScalar.val_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by have : (1#u64).val = 1 := rfl; omega)

theorem Same.bits (e : Same w v) {start : U64} (act : acknowledge_bits w start n = ok (count, w'))
    (ref : acknowledge_bits v start n = ok (other, v')) : Same w' v' := by
  unfold acknowledge_bits at act ref
  rw [e.opened, e.next] at act
  obtain ⟨mask, bits, act⟩ := ran act
  simp only [bits, lift, bind_ok] at ref
  simp only [lift, bind_ok] at act
  exact paired_bits e start _ _ act ref

end DispatchProof.Window
