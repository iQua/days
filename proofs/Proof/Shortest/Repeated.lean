import Proof.Shortest.Network

namespace ShortestProof

open Aeneas Aeneas.Std Result alloc.vec RustShortest.topos.route.shortest

variable {N : Type} {vertex : Vertex N} {idx : N → Nat}

private theorem same_suffix (ids : Index vertex idx) (a b : Slice N)
    (len : a.val.length = b.val.length) (k : Usize) :
    ∃ flag, same_path_loop vertex a b k = ok flag ∧
      (flag = true ↔ (a.val.drop k.val).map idx = (b.val.drop k.val).map idx) := by
  rw [same_path_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  by_cases ha : k.val < a.val.length
  · have hb := ha.trans_eq len
    obtain ⟨x, readA, idA⟩ := ids.read a.val[k.val]
    obtain ⟨y, readB, idB⟩ := ids.read b.val[k.val]
    simp only [ha, ↓reduceIte, read_slice _ _ ha, read_slice _ _ hb, readA, readB,
      bind_ok, bne_iff_ne, ne_eq, UScalar.eq_equiv, idA, idB,
      List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, List.map_cons, List.cons.injEq]
    split
    · rename_i diff
      exact ⟨false, rfl, by simp [diff]⟩
    rename_i equal
    obtain ⟨next, add, pos⟩ := advance k a.len (by rwa [Slice.len_val])
    obtain ⟨flag, run, same⟩ := same_suffix ids a b len next
    rw [pos] at same
    exact ⟨flag, by rw [add, bind_ok, run], by rwa [and_iff_right (not_not.mp equal)]⟩
  · have hb : b.val.length ≤ k.val := by omega
    exact ⟨true, by simp [ha], by rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt ha),
      List.drop_eq_nil_of_le hb]; simp⟩
termination_by a.val.length - k.val
decreasing_by omega

theorem same_path_refines (ids : Index vertex idx) (a b : Slice N) :
    ∃ flag, same_path vertex a b = ok flag ∧
      (flag = true ↔ a.val.map idx = b.val.map idx) := by
  simp only [same_path, bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, Slice.length]
  split
  · rename_i diff
    refine ⟨false, rfl, iff_of_false Bool.false_ne_true ?_⟩
    intro same
    exact diff (by simpa only [List.length_map] using congrArg List.length same)
  · rename_i equal
    exact same_suffix ids a b (not_not.mp equal) 0#usize

private theorem read_deref {α : Type} (v : Vec α) (i : Usize) (hi : i.val < v.val.length) :
    Slice.index_usize v.deref i = ok v.val[i.val] := by
  have entry : v.deref.val = v.val := by rw [Vec.deref, Slice.from_val]
  rw [read_slice _ _ (by rwa [entry])]
  simp only [entry]

/-- A repeated row agrees with an earlier one on both endpoints and on
every switch of the returned path, or both rows report disconnection. -/
theorem repeated_refines (ids : Index vertex idx) (requests : Slice (N × N))
    (routes : Vec (Option (Vec N))) (i : Usize) (hi : i.val < requests.val.length)
    (len : requests.val.length = routes.val.length) :
    ∃ b, repeated vertex requests routes.deref i = ok b ∧
      (b = true → ∃ j : Nat, ∃ prev : j < i.val,
        idx requests.val[i.val].1 = idx (requests.val[j]'(Nat.lt_trans prev hi)).1 ∧
        idx requests.val[i.val].2 = idx (requests.val[j]'(Nat.lt_trans prev hi)).2 ∧
        (routes.val[i.val]'(hi.trans_eq len)).map (fun p => p.val.map idx) =
          (routes.val[j]'((Nat.lt_trans prev hi).trans_eq len)).map (fun p => p.val.map idx)) := by
  simp only [repeated, UScalar.eq_equiv, show (0#usize).val = 0 from rfl]
  split
  · exact ⟨false, rfl, by simp⟩
  rename_i nz
  obtain ⟨j, sub, pos, _⟩ := Protocols.success
    (Usize.sub_spec (x := i) (y := 1#usize) (Nat.pos_of_ne_zero nz))
  have prev : j.val < i.val := by scalar_tac
  have hj := Nat.lt_trans prev hi
  obtain ⟨_, readS, valS⟩ := ids.read requests.val[i.val].1
  obtain ⟨_, readT, valT⟩ := ids.read requests.val[i.val].2
  obtain ⟨_, readA, valA⟩ := ids.read requests.val[j.val].1
  obtain ⟨_, readB, valB⟩ := ids.read requests.val[j.val].2
  simp only [sub, bind_ok, read_slice _ _ hi, read_slice _ _ hj, uncurry,
    readS, readT, readA, readB, bne_iff_ne, ne_eq, UScalar.eq_equiv, valS, valT, valA, valB]
  split
  · exact ⟨false, rfl, by simp⟩
  rename_i source
  split
  · exact ⟨false, rfl, by simp⟩
  rename_i target
  replace source := not_not.mp source
  replace target := not_not.mp target
  simp only [read_deref routes i (hi.trans_eq len), read_deref routes j (hj.trans_eq len),
    bind_ok]
  cases routes.val[i.val]'(hi.trans_eq len) with
  | none =>
    cases prior : routes.val[j.val]'(hj.trans_eq len) with
    | none =>
      refine ⟨true, rfl, fun _ => ⟨j.val, prev, source, target, ?_⟩⟩
      rw [prior]
    | some _ => exact ⟨false, rfl, by simp⟩
  | some a =>
    cases prior : routes.val[j.val]'(hj.trans_eq len) with
    | none => exact ⟨false, rfl, by simp⟩
    | some b =>
      obtain ⟨flag, run, same⟩ := same_path_refines ids a.deref b.deref
      refine ⟨flag, run, fun pass => ⟨j.val, prev, source, target, ?_⟩⟩
      rw [prior, Option.map_some, Option.map_some]
      exact congrArg some (by simpa only [Vec.deref, Slice.from_val] using same.mp pass)

end ShortestProof
