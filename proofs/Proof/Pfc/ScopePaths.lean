import Proof.Pfc.ScopeRule

/-! Each adjacent pair is indexed by its arrival hop. An imported
packet can require the next service or any later one. -/

namespace PfcControl.Scope

variable {links : List Nat} {p j : Nat} {a b : Vertex}

theorem uses_iff :
    uses links p j a b ↔ a.2 = p ∧ b.2 = p ∧ ∃ i, j ≤ i + 1 ∧
      links[i]? = some a.1 ∧ links[i + 1]? = some b.1 := by
  simp only [uses, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨pa, pb⟩, ⟨x, i⟩, member, ⟨le, eq⟩, front⟩
    obtain ⟨_, bound, value⟩ := List.mem_zipIdx member
    refine ⟨pa, pb, i, le, ?_, front⟩
    rw [← eq, value]
    simp [List.getElem?_eq_getElem (show i < links.length by omega)]
  · rintro ⟨pa, pb, i, le, back, front⟩
    refine ⟨⟨pa, pb⟩, (a.1, i), ?_, ⟨le, rfl⟩, front⟩
    exact List.mem_of_getElem? (i := i) (by simp [List.getElem?_zipIdx, back])

theorem exhausted (endOfPath : links.length ≤ j) : uses links p j a b = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_, _, i, inside, _, found⟩ := uses_iff.mp h
  rw [List.getElem?_eq_none (by omega)] at found
  contradiction

theorem step_path {x y : Nat} (positive : 0 < j)
    (back : links[j - 1]? = some x) (front : links[j]? = some y) :
    uses links p j a b ↔ (a = (x, p) ∧ b = (y, p)) ∨ uses links p (j+1) a b := by
  rw [uses_iff, uses_iff]
  constructor
  · rintro ⟨pa, pb, i, le, left, right⟩
    by_cases equal : j = i + 1
    · subst j
      exact .inl ⟨Prod.ext (Option.some.inj (left.symm.trans back)) pa,
        Prod.ext (Option.some.inj (right.symm.trans front)) pb⟩
    · exact .inr ⟨pa, pb, i, by omega, left, right⟩
  · rintro (⟨rfl, rfl⟩ | ⟨pa, pb, i, le, left, right⟩)
    · exact ⟨rfl, rfl, j - 1, by omega, back, by rwa [Nat.sub_add_cancel positive]⟩
    · exact ⟨pa, pb, i, by omega, left, right⟩

theorem uses_zero : uses links p 0 a b = uses links p 1 a b := by
  apply Bool.eq_iff_iff.mpr
  simp [uses_iff]

theorem uses_generic {starts : List Nat}
    (first : ∀ i < links.length, j ≤ i ↔ ∃ k ∈ starts, k ≤ i) :
    uses links p j a b = starts.any (fun k => uses links p k a b) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, uses_iff]
  constructor
  · rintro ⟨pa, pb, i, le, left, right⟩
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp right
    obtain ⟨k, mem, covers⟩ := (first _ bound).mp le
    exact ⟨k, mem, uses_iff.mpr ⟨pa, pb, i, covers, left, right⟩⟩
  · rintro ⟨k, mem, h⟩
    obtain ⟨pa, pb, i, le, left, right⟩ := uses_iff.mp h
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp right
    exact ⟨pa, pb, i, (first _ bound).mpr ⟨k, mem, le⟩, left, right⟩

end PfcControl.Scope
