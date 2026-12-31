import Proof.Accept.WindowCells

/-! # The two bitmaps and the departure tree at a saved cut -/

namespace DispatchProof.Accept.WindowRows

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window
open FalconSpec FalconProof SelectiveProof
open CardProof (ran same)

variable {w v : falcon_window.FalconWindow} {k base i : Nat} {ps : List Packet}

theorem node_read {t : Slice U64} {j : Usize} {x : U64} (read : Slice.index_usize t j = ok x) :
    node t j.val = x.val := by
  unfold Slice.index_usize at read
  cases at' : t.val[j.val]? <;> simp_all [node]

theorem twice {a b : Usize} (run : 2#usize * a = ok b) : b.val = 2 * a.val := by
  have eq := UScalar.mul_equiv 2#usize a
  rw [show UScalar.mul _ _ = ok b from run] at eq
  simpa using eq.2.1

theorem add {a b c : Usize} (run : a + b = ok c) : c.val = a.val + b.val := by
  have eq := UScalar.add_equiv a b
  rw [run] at eq
  exact eq.2.1

theorem branch {t : Slice U64} {j : Usize} (run : validate.falcon.branch t j = ok true) :
    NodeOk t j.val := by
  unfold validate.falcon.branch at run
  obtain ⟨a, ha, run⟩ := ran run
  obtain ⟨l, hl, run⟩ := ran run
  obtain ⟨b, hb, run⟩ := ran run
  obtain ⟨r, hr, run⟩ := ran run
  obtain ⟨c, hc, run⟩ := ran run
  have eq : a = core.cmp.impls.OrdU64.min b c := by simpa [lift] using run
  have left := twice hl
  have right : r.val = 2 * j.val + 1 := by simpa [left] using add hr
  rw [NodeOk, node_read ha, ← right, ← left, node_read hb, node_read hc, eq, core.cmp.impls.OrdU64.min_val]

structure Shape (w : falcon_window.FalconWindow) (k : Nat) : Prop where
  small : k ≤ 10
  places : w.repeats.length = 2 ^ k
  tree : Tree w.departures k
  openLen : w.open.length * 64 = max 64 (2 ^ k)
  waitLen : w.waiting.length = w.open.length
  order : w.base.val ≤ w.next.val
  fits : w.next.val - w.base.val ≤ 2 ^ k

def Branches (w v : falcon_window.FalconWindow) : Prop :=
  ∀ i, 1 ≤ i → i < v.repeats.length →
    ∃ j : Usize, j.val = i ∧ validate.falcon.branch w.departures j = ok true

theorem shape (empty : Holds v k 0 []) (run : validate.falcon.window_shape w v = ok true)
    (nodes : Branches w v) : Shape w k := by
  unfold validate.falcon.window_shape at run
  dsimp only at run
  split at run
  case isFalse => cases same run
  rename_i counts
  split at run
  case isFalse => cases same run
  rename_i opened
  split at run
  case isFalse => cases same run
  rename_i wait
  obtain ⟨n, mul, run⟩ := ran run
  split at run
  case isFalse => cases same run
  rename_i len
  split at run
  case isFalse => cases same run
  obtain ⟨span, sub, run⟩ := ran run
  have le : span.val ≤ (UScalar.cast .U64 (Slice.len v.repeats)).val := by simpa [lift] using run
  obtain ⟨order, eq⟩ := CardProof.less sub
  have repeats : w.repeats.length = v.repeats.length := by simpa using congrArg UScalar.val counts
  have ml : w.open.length = v.open.length := by simpa using congrArg UScalar.val opened
  have mr : w.waiting.length = v.waiting.length := by simpa using congrArg UScalar.val wait
  refine ⟨empty.small, repeats.trans empty.places, ⟨?_, ?_⟩, by rw [ml, empty.openLen],
    by rw [ml, mr, empty.waitLen], order, ?_⟩
  · have two := twice mul
    have sz := congrArg UScalar.val len
    simpa [empty.places] using sz.trans two
  · intro i lo hi
    obtain ⟨j, rfl, check⟩ := nodes i lo (by rw [empty.places]; exact hi)
    exact branch check
  · rw [← eq]
    refine le.trans ?_
    rw [UScalar.cast_val_eq, ← empty.places, ← Slice.len_val]
    exact Nat.mod_le ..

/-- The two physical populations and the leaves counted by the validator. -/
theorem occupancy {alive lost bits waits : U64} {air : Usize}
    (check : validate.falcon.occupancy alive lost (bits, waits) air = ok true) :
    bits.val = alive.val ∧ waits.val = lost.val ∧ air.val = alive.val - lost.val := by
  by_cases a : alive = bits
  case neg => simp [validate.falcon.occupancy, a] at check
  by_cases b : lost = waits
  case neg => simp [validate.falcon.occupancy, a, b] at check
  subst bits waits
  simp [validate.falcon.occupancy, lift] at check
  obtain ⟨n, sub, check⟩ := ran check
  have eq : UScalar.cast .U64 air = n := by simpa using check
  have cast : (UScalar.cast .U64 air).val = air.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (air.hBounds.trans_le (Nat.pow_le_pow_right (by decide)
      (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
  exact ⟨rfl, rfl, by rw [← cast, eq, (CardProof.less sub).2]⟩

end DispatchProof.Accept.WindowRows
