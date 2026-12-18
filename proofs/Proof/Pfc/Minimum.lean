import Proof.Pfc.Ring

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result
open RustTime.scalar.pfc (Keys first_position_loop0 lane)

/-- A key in any unpaused lane, including positions beyond the front. -/
def Selectable (lanes : Aeneas.Std.Array Keys 8#usize)
    (paused : Aeneas.Std.Array Bool 8#usize) (k : U64) : Prop :=
  ∃ i : Nat, ∃ h : i < 8, paused.val[i]'(by simpa using h) = false ∧
    k ∈ keys (lanes.val[i]'(by simpa using h))

private def Least (p : U64 → Prop) : Option U64 → Prop
  | none => ∀ k, ¬ p k
  | some k => p k ∧ ∀ x, p x → k.val ≤ x.val

/-- Comparing with the logical front suffices even when the ring wraps. -/
private theorem lane_minimum (s : Keys) (best : Option U64) (p : U64 → Prop)
    (sorted : (keys s).Pairwise (fun x y => x.val < y.val)) (inv : Least p best) :
    ∃ out, s.minimum best = ok out ∧ Least (fun x => p x ∨ x ∈ keys s) out := by
  rcases s with ⟨left, right⟩
  simp only [keys] at sorted ⊢
  cases h : left.val ++ right.val with
  | nil =>
    obtain ⟨l, r⟩ := List.append_eq_nil_iff.mp h
    refine ⟨best, ?_, by simpa using inv⟩
    simp [Keys.minimum, core.slice.Slice.is_empty, Slice.length, l, r]
  | cons a tail =>
    have front := at_refines core.marker.CopyU64 left right 0#usize (by simp [h])
    simp [h] at front
    have run : Keys.minimum (left, right) best = (match best with
        | none => ok (some a)
        | some b => if b.val < a.val then ok (some b) else ok (some a)) := by
      by_cases l : left.val = []
      · have r : right.val ≠ [] := by intro e; simp [l, e] at h
        cases best <;> simp [Keys.minimum, core.slice.Slice.is_empty, Slice.length, l, r,
          front, UScalar.lt_equiv]
      · cases best <;> simp [Keys.minimum, core.slice.Slice.is_empty, Slice.length, l,
          front, UScalar.lt_equiv]
    rw [h, List.pairwise_cons] at sorted
    have head : ∀ x ∈ a :: tail, a.val ≤ x.val := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact le_rfl
      · exact (sorted.1 x mem).le
    cases best with
    | none =>
      refine ⟨some a, run, Or.inr (by simp), ?_⟩
      exact fun x hx => hx.elim (fun px => (inv x px).elim) (head x)
    | some b =>
      rw [Least] at inv
      by_cases lt : b.val < a.val
      · refine ⟨some b, by simpa [lt] using run, Or.inl inv.1, ?_⟩
        exact fun x hx => hx.elim (inv.2 x) (fun mem => le_trans lt.le (head x mem))
      · refine ⟨some a, by simpa [lt] using run, Or.inr (by simp), ?_⟩
        exact fun x hx => hx.elim (fun px => le_trans (Nat.le_of_not_lt lt) (inv.2 x px)) (head x)

variable (lanes : Aeneas.Std.Array Keys 8#usize) (paused : Aeneas.Std.Array Bool 8#usize)

/-- Restrict eligibility to the lanes already visited. -/
private def Before (n : Nat) (bound : n ≤ 8) (k : U64) : Prop :=
  ∃ i : Nat, ∃ h : i < n, paused.val[i]'(by simpa using Nat.lt_of_lt_of_le h bound) = false ∧
    k ∈ keys (lanes.val[i]'(by simpa using Nat.lt_of_lt_of_le h bound))

private theorem before_succ (n : Nat) (h : n < 8) :
    Before lanes paused (n+1) h = fun x => Before lanes paused n h.le x ∨
      (paused.val[n]'(by simpa using h) = false ∧ x ∈ keys (lanes.val[n]'(by simpa using h))) := by
  funext x
  apply propext
  constructor
  · rintro ⟨i, hi, clear, mem⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact Or.inl ⟨i, lt, clear, mem⟩
    · exact Or.inr ⟨clear, mem⟩
  · rintro (⟨i, hi, clear, mem⟩ | ⟨clear, mem⟩)
    · exact ⟨i, by omega, clear, mem⟩
    · exact ⟨n, Nat.lt_succ_self n, clear, mem⟩

private theorem scan (sorted : ∀ s ∈ lanes.val, (keys s).Pairwise (fun x y => x.val < y.val))
    (p : Usize) (hp : p.val ≤ 8) (best : Option U64) (inv : Least (Before lanes paused p.val hp) best) :
    ∃ out, first_position_loop0 lanes paused best p = ok out ∧ Least (Selectable lanes paused) out := by
  rw [first_position_loop0]
  by_cases active : p.val < 8
  · have hl : p.val < lanes.val.length := by simpa using active
    have hb : p.val < paused.val.length := by simpa using active
    obtain ⟨j, add, hj⟩ := Protocols.success (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
    change j.val = p.val + 1 at hj
    have hj8 : j.val ≤ 8 := by omega
    have step : Before lanes paused j.val hj8 = fun x => Before lanes paused p.val hp x ∨
        (paused.val[p.val] = false ∧ x ∈ keys lanes.val[p.val]) := by
      revert hj8
      rw [hj]
      exact fun _ => before_succ lanes paused p.val active
    simp only [ite_eq_left (show p < 8#usize from active), Aeneas.Std.Array.index_usize,
      Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hb, bind_ok]
    cases clear : paused.val[p.val] with
    | true =>
      simp only [↓reduceIte, bind_ok, add]
      apply scan sorted j hj8 best
      simpa [step, clear] using inv
    | false =>
      obtain ⟨out, run, least⟩ := lane_minimum lanes.val[p.val] best _
        (sorted _ (List.getElem_mem hl)) inv
      simp only [Bool.false_eq_true, ↓reduceIte, lane, Aeneas.Std.Array.index_usize,
        Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl, bind_ok, run, add]
      apply scan sorted j hj8 out
      simpa [step, clear] using least
  · refine ⟨best, ite_eq_right (show ¬ p < 8#usize from active), ?_⟩
    have atEnd : p.val = 8 := by omega
    revert hp
    rw [atEnd]
    exact fun _ h => h
termination_by 8 - p.val
decreasing_by all_goals omega

theorem minimum_refines (sorted : ∀ s ∈ lanes.val, (keys s).Pairwise (fun x y => x.val < y.val)) :
    ∃ best, first_position_loop0 lanes paused none 0#usize = ok best ∧
      match best with
      | none => ∀ k, ¬ Selectable lanes paused k
      | some k => Selectable lanes paused k ∧ ∀ x, Selectable lanes paused x → k.val ≤ x.val := by
  obtain ⟨out, run, least⟩ := scan lanes paused sorted 0#usize (by decide) none (by
    simp [Least, Before])
  refine ⟨out, run, ?_⟩
  cases out <;> exact least

end PfcControl.Switch
