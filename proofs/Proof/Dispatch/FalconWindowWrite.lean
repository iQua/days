import Proof.Dispatch.FalconWindow

/-! # The positions after a transmission or loss -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

private theorem update_length {α : Type} {x y : Slice α} {i : Usize} {a : α} (step : x.update i a = ok y) :
    y.length = x.length := by
  unfold Slice.update at step
  split at step
  · simp at step
  · cases same step; simp [Slice.length]

theorem Same.first (e : Same w v) {now : U64} (act : send_first w now = ok w') (ref : send_first v now = ok v') :
    Same w' v' := by
  unfold send_first at act ref
  simp only [e.next, e.opened, e.tree, e.unack, e.place] at act
  obtain ⟨p, hp, act⟩ := ran act
  obtain ⟨_, upd, act⟩ := ran act
  obtain ⟨t, tree, act⟩ := ran act
  obtain ⟨⟨_, o⟩, ring, act⟩ := ran act
  obtain ⟨_, unack, act⟩ := ran act
  obtain ⟨_, next, act⟩ := ran act
  cases same act
  simp only [hp, tree, ring, unack, next, bind_ok, uncurry] at ref
  obtain ⟨_, upd', ref⟩ := ran ref
  cases same ref
  exact ⟨e.base, rfl, rfl, e.lost, rfl, e.waiting, rfl,
    (update_length upd).trans (e.length.trans (update_length upd').symm)⟩

theorem Same.again (e : Same w v) {now n : U64} (act : send_again w n now = ok w') (ref : send_again v n now = ok v') :
    Same w' v' := by
  unfold send_again at act ref
  simp only [e.tree, e.waiting, e.lost, e.place] at act
  obtain ⟨p, hp, act⟩ := ran act
  obtain ⟨_, tree, act⟩ := ran act
  obtain ⟨⟨_, _⟩, ring, act⟩ := ran act
  obtain ⟨_, lost, act⟩ := ran act
  obtain ⟨_, _, act⟩ := ran act
  cases same act
  simp only [hp, tree, ring, lost, bind_ok, uncurry] at ref
  obtain ⟨_, _, ref⟩ := ran ref
  cases same ref
  exact ⟨e.base, e.next, e.unack, rfl, e.opened, rfl, rfl, e.length⟩

private theorem lost_fields {n count : U64} {timeout : Bool} (step : lose_packet w n timeout = ok (count, w')) :
    ∃ p tree waiting l, place_of w n = ok p ∧ tree_set w.departures p NOT_IN_FLIGHT = ok tree ∧
      (∃ b, roce_selective.ring_set w.waiting n = ok (b, waiting)) ∧ w.lost + 1#u64 = ok l ∧
      Same w' { w with lost := l, departures := tree, waiting := waiting } := by
  unfold lose_packet at step
  obtain ⟨p, hp, step⟩ := ran step
  obtain ⟨_, _, step⟩ := ran step
  obtain ⟨⟨_, _⟩, _, step⟩ := ran step
  obtain ⟨⟨_, back⟩, rb, step⟩ := ran step
  unfold Slice.index_mut_usize at rb
  obtain ⟨_, _, rb⟩ := ran rb
  cases same rb
  obtain ⟨tree, ht, step⟩ := ran step
  obtain ⟨⟨b, wait⟩, hw, step⟩ := ran step
  obtain ⟨l, hl, step⟩ := ran step
  refine ⟨p, tree, wait, l, hp, ht, ⟨b, hw⟩, hl, ?_⟩
  obtain ⟨_, _, step⟩ := ran step
  obtain ⟨_, _, step⟩ := ran step
  obtain ⟨_, _, step⟩ := ran step
  split at step
  · obtain ⟨_, _, step⟩ := ran step
    cases same step; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Slice.set_length ..⟩
  · cases same step; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Slice.set_length ..⟩

theorem Same.symm (e : Same w v) : Same v w :=
  ⟨e.base.symm, e.next.symm, e.unack.symm, e.lost.symm, e.opened.symm, e.waiting.symm, e.tree.symm, e.length.symm⟩

theorem Same.lose (e : Same w v) {n c c' : U64} {timeout : Bool}
    (act : lose_packet w n timeout = ok (c, w')) (ref : lose_packet v n timeout = ok (c', v')) : Same w' v' := by
  obtain ⟨_, _, _, _, p, t, ⟨_, r⟩, l, a⟩ := lost_fields act
  obtain ⟨_, _, _, _, p', t', ⟨_, r'⟩, l', b⟩ := lost_fields ref
  rw [e.place] at p
  cases same (p.symm.trans p')
  rw [e.tree] at t
  rw [e.waiting] at r
  rw [e.lost] at l
  cases same (t.symm.trans t')
  cases same (r.symm.trans r')
  cases same (l.symm.trans l')
  refine a.trans (Same.trans ?_ b.symm)
  exact ⟨e.base, e.next, e.unack, rfl, e.opened, rfl, rfl, e.length⟩

end DispatchProof.Window
