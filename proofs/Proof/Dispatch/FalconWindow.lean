import Proof.Falcon.Window
import Proof.Card.Call

/-! # A Falcon window at a cut without the retransmission history

A saved waiting packet need not have a positive repeat count. Relate its
two bitmaps and departure tree to a window with the same packet positions.
The relation ignores only the values of the repeat counters. Successful
mutations below preserve it. This is for the deadline and frame bounds.
The specification theorem uses the actual counters. -/

namespace DispatchProof.Window

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window FalconSpec FalconProof
open CardProof (ran same)

variable {w v w' v' : FalconWindow} {k base : Nat} {ps : List Packet}

structure Same (w v : FalconWindow) : Prop where
  base : w.base = v.base
  next : w.next = v.next
  unack : w.unacknowledged = v.unacknowledged
  lost : w.lost = v.lost
  opened : w.open = v.open
  waiting : w.waiting = v.waiting
  tree : w.departures = v.departures
  length : w.repeats.length = v.repeats.length

def Tracks (w : FalconWindow) (k : Nat) : Prop := ∃ v b ps, Same w v ∧ Holds v k b ps

theorem Same.refl (w : FalconWindow) : Same w w := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tracks (h : Holds w k base ps) : Tracks w k := ⟨w, base, ps, .refl _, h⟩

theorem Tracks.order (t : Tracks w k) : w.base.val ≤ w.next.val ∧ w.next.val ≤ 2 ^ 32 := by
  obtain ⟨_, _, _, eq, h⟩ := t
  rw [eq.base, eq.next, h.baseEq, h.nextEq]
  exact ⟨Nat.le_add_right .., h.bound⟩

theorem Same.trans {u} (a : Same w v) (b : Same v u) : Same w u :=
  ⟨a.base.trans b.base, a.next.trans b.next, a.unack.trans b.unack, a.lost.trans b.lost, a.opened.trans b.opened,
    a.waiting.trans b.waiting, a.tree.trans b.tree, a.length.trans b.length⟩

theorem Same.len (e : Same w v) : Slice.len w.repeats = Slice.len v.repeats :=
  UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.len_val, e.length])

theorem Same.place (e : Same w v) (n : U64) : place_of w n = place_of v n := by
  unfold place_of
  rw [e.len]

theorem Same.next_departed_eq (e : Same w v) (a limit bound : U64) :
    next_departed w a limit bound = next_departed v a limit bound := by
  unfold next_departed
  simp only [e.next, e.tree, e.len, e.place]

theorem Same.earliest (e : Same w v) : earliest_departure w = earliest_departure v := by
  simp only [earliest_departure, e.tree]

theorem Same.below (e : Same w v) (l : U64) :
    earliest_departure_below w l = earliest_departure_below v l := by
  unfold earliest_departure_below
  simp only [e.base, e.next, e.tree, e.earliest, e.place, e.len]

theorem Same.lowest (e : Same w v) : lowest_waiting w = lowest_waiting v := by
  simp only [lowest_waiting, e.lost, e.waiting, e.base, e.next]

/-- Give the comparison window a unit counter at every position. This
    leaves room for either kind of loss even after many earlier losses. -/
def unitCount (p : Packet) : Packet := { p with timeouts := 0, early := 1 }

theorem reset (h : Holds w k base ps) :
    ∃ v, Same w v ∧ Holds v k base (ps.map unitCount) := by
  let rs : Slice FalconRepeats :=
    Slice.from (List.replicate w.repeats.length ⟨0#u32, 1#u32⟩) (by rw [List.length_replicate]; exact w.repeats.property)
  have bd : dorrc (ps.map unitCount) < 2 ^ 64 := by
    have a := dorrc_le (ps.map unitCount)
    rw [List.length_map] at a
    have := h.fits
    have : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h.small
    omega
  let v := { w with repeats := rs, repeated := UScalar.ofNatCore _ bd }
  have n : rs.length = w.repeats.length := by simp [rs, Slice.length]
  refine ⟨v, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, n.symm⟩, ?_⟩
  refine ⟨h.small, n.trans h.places, h.tree, h.baseEq, ?_, ?_, ?_, h.openLen, h.waitLen, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map]; exact h.nextEq
  · rw [List.length_map]; exact h.fits
  · rw [List.length_map]; exact h.bound
  · rw [List.length_map]; exact h.openInv
  · rw [List.length_map]; exact h.waitInv
  · intro i p at'
    rw [List.getElem?_map] at at'
    obtain ⟨q, was, rfl⟩ := Option.map_eq_some_iff.mp at'
    exact h.openBit i q was
  · intro i p at'
    rw [List.getElem?_map] at at'
    obtain ⟨q, was, rfl⟩ := Option.map_eq_some_iff.mp at'
    exact h.waitBit i q was
  · intro i p at'
    rw [List.getElem?_map] at at'
    obtain ⟨q, was, rfl⟩ := Option.map_eq_some_iff.mp at'
    exact h.leafAt i q was
  · rw [List.length_map]; exact h.leafOut
  · intro i p at'
    rw [List.getElem?_map] at at'
    obtain ⟨q, was, rfl⟩ := Option.map_eq_some_iff.mp at'
    exact h.time i q was
  · intro i p at' _
    rw [List.getElem?_map] at at'
    obtain ⟨q, was, rfl⟩ := Option.map_eq_some_iff.mp at'
    have lt : (base + i) % 2 ^ k < w.repeats.length := by rw [h.places]; exact Nat.mod_lt _ (by positivity)
    exact ⟨⟨0#u32, 1#u32⟩, by simp [v, rs, lt], rfl, rfl⟩
  · intro i p at' _
    rw [List.getElem?_map] at at'
    obtain ⟨q, was, rfl⟩ := Option.map_eq_some_iff.mp at'
    exact Nat.le_refl 1
  · rw [dorc, List.countP_map]; exact h.unacknowledged
  · rw [List.countP_map]; exact h.lost
  · exact UScalar.ofNatCore_val_eq ..

end DispatchProof.Window
