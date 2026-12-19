import Proof.Endpoints.StructuralTypes

namespace EndpointProof

open Aeneas Aeneas.Std Result RustEndpoints.topos.build.grid GridSpec

def shiftPolicy (across : Bool) : Policy :=
  if across then .switchOffsetHalf else .sameSwitchNext

/-- A positive cyclic stride smaller than the population cannot fix a point. -/
private theorem moved {x d n : Nat} (pos : 0 < d) (small : d < n) : x ≠ (x + d) % n := by
  intro eq
  have lt : x < n := eq ▸ Nat.mod_lt _ (by omega)
  by_cases h : x + d < n
  · rw [Nat.mod_eq_of_lt h] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at eq
    omega

private theorem unshift {x y d n : Nat} (hx : x < n) (hy : y < n) (hd : d ≤ n)
    (eq : (x + d) % n = (y + d) % n) : x = y := by
  have undo : ∀ z, z < n → ((z + d) % n + (n - d)) % n = z := by
    intro z lt
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le hd, Nat.add_mod_right,
      Nat.mod_eq_of_lt lt]
  exact (undo x hx).symm.trans (by rw [eq, undo y hy])

variable {layout : List Entry} {s w i j k : Nat} {across : Bool}

theorem shift_moves (rect : Rectangle layout s w)
    (rule : if across then s % 2 = 0 else 2 ≤ w)
    (shift : Shift (shiftPolicy across) s w i j) : i ≠ j := by
  intro eq
  subst j
  cases across
  · change 2 ≤ w at rule
    exact moved (by decide : 0 < 1) rule shift.2
  · change s % 2 = 0 at rule
    have := rect.rows
    exact moved (by omega : 0 < s / 2) (by omega : s / 2 < s) shift.1

theorem shift_injective (rect : Rectangle layout s w) (hi : i < layout.length)
    (hk : k < layout.length) (first : Shift (shiftPolicy across) s w i j)
    (second : Shift (shiftPolicy across) s w k j) : i = k := by
  rw [rect.size] at hi hk
  have join : i / w = k / w → i % w = k % w → i = k := by
    intro row col
    rw [← Nat.div_add_mod i w, row, col, Nat.div_add_mod]
  cases across
  · exact join (first.1.symm.trans second.1)
      (unshift (Nat.mod_lt _ rect.cols) (Nat.mod_lt _ rect.cols) rect.cols
        (first.2.symm.trans second.2))
  · exact join (unshift ((Nat.div_lt_iff_lt_mul rect.cols).mpr hi)
        ((Nat.div_lt_iff_lt_mul rect.cols).mpr hk) (Nat.div_le_self s 2)
        (first.1.symm.trans second.1)) (first.2.symm.trans second.2)

/-- The flattened half-turn moves by whole rows. Use subtraction in the second half. -/
private theorem half_turn {n : Nat} (size : n = s * w) (pw : 0 < w) (even : s % 2 = 0)
    (hi : i < n) :
    let j := if i < n / 2 then i + n / 2 else i - n / 2
    j < n ∧ Shift .switchOffsetHalf s w i j := by
  have twice : n = s / 2 * w + s / 2 * w := by
    rw [← Nat.add_mul, show s / 2 + s / 2 = s by omega, size]
  have half : n / 2 = s / 2 * w := by omega
  have row : i / w < s := (Nat.div_lt_iff_lt_mul pw).mpr (by omega)
  dsimp only [Shift]
  split
  · rename_i lt
    have low : i / w < s / 2 := (Nat.div_lt_iff_lt_mul pw).mpr (by omega)
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : i / w + s / 2 < s), half,
      Nat.add_mul_div_right _ _ pw, Nat.add_mul_mod_self_right]
    exact ⟨rfl, rfl⟩
  · have prior : i - n / 2 + s / 2 * w = i := by omega
    have rank := congrArg (· / w) prior
    have col := congrArg (· % w) prior
    rw [Nat.add_mul_div_right _ _ pw] at rank
    rw [Nat.add_mul_mod_self_right] at col
    refine ⟨by omega, ?_, col⟩
    rw [← rank, Nat.add_assoc, show s / 2 + s / 2 = s by omega, Nat.add_mod_right]
    exact (Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul pw).mpr (by omega))).symm

/-- The next position either stays in the same row or wraps to the start of it. -/
private theorem local_step {n : Nat} (size : n = s * w) (pw : 0 < w) (hi : i < n) :
    let j := if (i + 1) % w = 0 then i + 1 - w else i + 1
    j < n ∧ Shift .sameSwitchNext s w i j := by
  dsimp only [Shift]
  rw [Nat.mod_add_mod]
  split
  · rename_i last
    have dvd := Nat.dvd_iff_mod_eq_zero.mpr last
    have le := Nat.le_of_dvd (by omega : 0 < i + 1) dvd
    have prev : i + 1 - w + w = i + 1 := by omega
    have rank := congrArg (· / w) prev
    have col := congrArg (· % w) prev
    rw [Nat.add_div_right _ pw, Nat.succ_div, ite_eq_left dvd] at rank
    rw [Nat.add_mod_right] at col
    exact ⟨by omega, by omega, col⟩
  · rename_i more
    have rem : n % w = 0 := by rw [size, Nat.mul_mod_left]
    have ne : i + 1 ≠ n := fun h => more (h.symm ▸ rem)
    rw [Nat.succ_div, ite_eq_right (fun h => more (Nat.mod_eq_zero_of_dvd h))]
    exact ⟨by omega, rfl, rfl⟩

theorem grid_partner (i n width : Usize) (rect : Rectangle layout s width.val)
    (size : layout.length = n.val) (hi : i.val < n.val)
    (rule : if across then s % 2 = 0 else 2 ≤ width.val) :
    ∃ j, partner i n width across = ok j ∧ j.val < n.val ∧
      Shift (shiftPolicy across) s width.val i.val j.val := by
  have len := size.symm.trans rect.size
  cases across
  · have move := local_step len rect.cols hi
    obtain ⟨next, add, nv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize)
      (by scalar_tac))
    change next.val = i.val + 1 at nv
    obtain ⟨b, test, bv⟩ := Protocols.success (core.num.Usize.is_multiple_of.spec next width)
    simp only [partner, Bool.false_eq_true, ↓reduceIte, add, bind_ok, test, bv, nv]
    split
    · rename_i last
      have fits : width.val ≤ next.val :=
        Nat.le_of_dvd (by omega) (Nat.dvd_iff_mod_eq_zero.mpr (by rw [nv, last]))
      obtain ⟨j, sub, val, _⟩ := Protocols.success (Usize.sub_spec fits)
      exact ⟨j, sub, by simpa only [val, nv, last, Bool.false_eq_true, ↓reduceIte, shiftPolicy] using move⟩
    · rename_i more
      exact ⟨next, rfl, by simpa only [nv, more, Bool.false_eq_true, ↓reduceIte, shiftPolicy] using move⟩
  · change s % 2 = 0 at rule
    have move := half_turn len rect.cols rule hi
    obtain ⟨half, div, hv⟩ := Protocols.success (Usize.div_spec n (y := 2#usize) (by decide))
    change half.val = n.val / 2 at hv
    simp only [partner, ↓reduceIte, div, bind_ok, UScalar.lt_equiv, hv]
    split
    · rename_i low
      have room : i.val + half.val ≤ n.val := by omega
      obtain ⟨j, add, val⟩ := Protocols.success (Usize.add_spec (x := i) (y := half)
        (by scalar_tac))
      exact ⟨j, add, by simpa only [val, hv, low, ↓reduceIte, shiftPolicy] using move⟩
    · rename_i high
      obtain ⟨j, sub, val, _⟩ := Protocols.success
        (Usize.sub_spec (x := i) (y := half) (by omega))
      exact ⟨j, sub, by simpa only [val, hv, high, ↓reduceIte, shiftPolicy] using move⟩

end EndpointProof
