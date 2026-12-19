import Proof.Endpoints.StructuralPrefix

namespace EndpointProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.topos.build RustEndpoints.topos.build.grid

/-- The complete structural decision for an arbitrary configured attachment list.
Only the order and permutation properties of standard sorting are required. -/
theorem structural_refines {α : Type} (sort : GridSort α) (order : α)
    (entries : Slice HostAttachment) (policy : PairingPolicy) (k : Usize)
    (valid : GridOrder sort order) (unique : ((attachments entries.val).map Prod.snd).Nodup) :
    ∃ result, pairs sort order entries policy k = ok result ∧
      match result with
      | .Err e => GridSpec.Refused (attachments entries.val) (gridPolicy policy) k.val (gridError e)
      | .Ok out => GridSpec.Structural (attachments entries.val) (gridPolicy policy) k.val
          (members out) := by
  by_cases empty : entries.length = 0
  · refine ⟨.Err .Empty, by simp [pairs, core.slice.Slice.is_empty, empty], ?_⟩
    exact .inl ⟨List.eq_nil_of_length_eq_zero ((grid_length entries).trans empty), rfl⟩
  obtain ⟨grid, sorted, ranked⟩ := valid.switches entries unique
  have val : grid.deref.val = grid.val := by simp [Vec.deref]
  rw [← val] at ranked
  have len := ranked.1.length_eq
  rw [grid_length, grid_length] at len
  have positive : 0 < grid.deref.length := by omega
  have present : attachments grid.deref.val ≠ [] :=
    List.ne_nil_of_length_pos (by rw [grid_length]; exact positive)
  obtain ⟨width, b, first, check, shape⟩ := grid_shape grid.deref ranked positive
  simp only [pairs, core.slice.Slice.is_empty, empty, decide_false, Bool.false_eq_true,
    ↓reduceIte, bind_ok, sorted, first, check]
  cases b with
  | false => exact ⟨.Err .Ragged, rfl,
      .inr ⟨_, ranked, present, .inl ⟨rfl, shape⟩⟩⟩
  | true =>
    have rect : GridSpec.Rectangle (attachments grid.deref.val)
        (grid.deref.length / width.val) width.val := shape
    have n : grid.len.val = grid.deref.length := by simp [Vec.deref]
    have size : grid.len.val = grid.deref.length / width.val * width.val :=
      n.trans ((grid_length grid.deref).symm.trans rect.size)
    have refuse (e : GridError)
        (why : GridSpec.refusal (gridPolicy policy) k.val (grid.deref.length / width.val)
          width.val = some (gridError e)) :
        GridSpec.Refused (attachments entries.val) (gridPolicy policy) k.val (gridError e) :=
      .inr ⟨_, ranked, present, .inr ⟨_, _, rect, why⟩⟩
    by_cases large : k > grid.len
    · refine ⟨.Err (.TooManySources k grid.len), by simp [large], refuse _ ?_⟩
      have gt : grid.len.val < k.val := (UScalar.lt_equiv _ _).mp large
      simp only [GridSpec.refusal, ← size, gt, ↓reduceIte, gridError]
    have enough : k.val ≤ grid.deref.length := by
      rw [← n]
      exact Nat.le_of_not_lt (fun h => large ((UScalar.lt_equiv _ _).mpr h))
    have fits : ¬ k.val > grid.deref.length / width.val * width.val := by omega
    obtain ⟨switches, div, sv⟩ := Protocols.success
      (Usize.div_spec grid.len (y := width) (Nat.ne_of_gt rect.cols))
    rw [n] at sv
    simp only [large, ↓reduceIte, div, bind_ok]
    cases policy with
    | Random =>
      exact ⟨.Err .Random, rfl, refuse _ (by simp [GridSpec.refusal, gridPolicy, fits, gridError])⟩
    | SwitchOffsetHalf =>
      obtain ⟨even, test, ev⟩ := Protocols.success
        (core.num.Usize.is_multiple_of.spec switches 2#usize)
      change (even = true) = (switches.val % 2 = 0) at ev
      rw [sv] at ev
      simp only [test, bind_ok, ev]
      split
      · rename_i okRows
        obtain ⟨positions, out, byHost, run, done⟩ :=
          grid_prefix valid grid.deref width k true unique ranked rect enough okRows
        exact ⟨.Ok out, by simp only [byHost, bind_ok, run], done⟩
      · rename_i odd
        refine ⟨.Err (.OddSwitches switches), rfl, refuse _ ?_⟩
        simp [GridSpec.refusal, gridPolicy, fits, odd, gridError, sv]
    | SameSwitchNext =>
      simp only [UScalar.lt_equiv]
      split
      · rename_i thin
        have lt : width.val < 2 := thin
        refine ⟨.Err .TooFewOrdinals, rfl, refuse _ ?_⟩
        simp [GridSpec.refusal, gridPolicy, fits, lt, gridError]
      · rename_i wide
        have room : 2 ≤ width.val :=
          Nat.le_of_not_lt wide
        obtain ⟨positions, out, byHost, run, done⟩ :=
          grid_prefix valid grid.deref width k false unique ranked rect enough room
        exact ⟨.Ok out, by simp only [byHost, bind_ok, run], done⟩

end EndpointProof
