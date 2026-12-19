import Proof.Pfc.ScopeRemove
import Proof.Pfc.ScopeFirst

/-! Refine one insertion into the controlled dependency graph. -/

namespace PfcControl.Scope

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open RustTime.validate.pfc.scope
open Validated (Enumerates)

abbrev Rows (A : Type) := A → Raw → Raw → Prop

/-- Map membership and set insertion. The return bit from insertion
is true precisely for the first occurrence. -/
structure EdgeOps {A : Type} (ops : Adjacency A) (row : Rows A) (vs : List Raw) : Prop where
  has : ∀ e v, ops.controlled e v = ok (decide (v ∈ vs))
  add : ∀ e x y, x ∈ vs → y ∈ vs → ∃ fresh e', ops.connect e x y = ok (fresh, e') ∧
    (fresh ↔ ¬row e x y) ∧ ∀ a b, row e' a b ↔ row e a b ∨ (a = x ∧ b = y)

structure Stored {A D : Type} (vs : List Raw) (row : Rows A) (value : D → Raw → Nat)
    (e : A) (d : D) (g : Graph) : Prop where
  arcs : ∀ a ∈ vs, ∀ b, row e a b ↔ b ∈ vs ∧ g (key a) (key b)
  count : ∀ b ∈ vs, value d b = incoming g vs b

def add (g : Graph) (x y : Raw) : Graph :=
  fun a b => g a b || (a == key x && b == key y)

variable {A D : Type} {row : Rows A} {edges : Adjacency A} {access : Counts D}
  {value : D → Raw → Nat} {vs : List Raw} {g : Graph} {x y a b : Raw} {e : A} {d : D}

theorem added : add g x y (key a) (key b) ↔ g (key a) (key b) ∨ a = x ∧ b = y := by
  simp only [add, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact or_congr Iff.rfl (and_congr ⟨key_inj, by rintro rfl; rfl⟩ ⟨key_inj, by rintro rfl; rfl⟩)

theorem Stored.congr {h : Graph} (state : Stored vs row value e d g)
    (eq : ∀ a ∈ vs, ∀ b ∈ vs, g (key a) (key b) ↔ h (key a) (key b)) :
    Stored vs row value e d h := by
  constructor
  · intro a ha b
    rw [state.arcs _ ha]
    exact and_congr_right (eq a ha b)
  · intro b hb
    rw [state.count _ hb]
    exact List.countP_congr (fun a ha => eq a ha b hb)

theorem Stored.outside (state : Stored vs row value e d g)
    (off : x ∉ vs ∨ y ∉ vs) : Stored vs row value e d (add g x y) := by
  apply state.congr
  intro a ha b hb
  rw [added]
  grind

private theorem increment (distinct : vs.Nodup) (source : x ∈ vs)
    (fresh : ¬g (key x) (key y)) (b : Raw) :
    incoming (add g x y) vs b = incoming g vs b + if b = y then 1 else 0 := by
  have same : incoming (add g x y) (vs.erase x) b = incoming g (vs.erase x) b := by
    apply List.countP_congr
    intro a ha
    rw [added]
    simp [(distinct.mem_erase_iff.mp ha).1]
  rw [remove_count source, remove_count (g := g) source, same]
  by_cases h : b = y
  · subst b
    simp [added, fresh]
  · simp [added, h]

/-- A new predecessor is a distinct key. Its degree fits even if
the map is at the maximum representable size. -/
theorem Stored.connect (adj : EdgeOps edges row vs) (cnt : DegreeOps access value vs)
    (distinct : vs.Nodup) (fits : vs.length ≤ Usize.max)
    (state : Stored vs row value e d g) (source : x ∈ vs) (target : y ∈ vs) :
    ∃ fresh e' d', edges.connect e x y = ok (fresh, e') ∧
      (if fresh then do
        let (n, back) ← access.degree d y
        let n' ← n + 1#usize
        ok (back n')
       else ok d) = ok d' ∧ Stored vs row value e' d' (add g x y) := by
  obtain ⟨fresh, e', write, first, changed⟩ := adj.add e x y source target
  have links : ∀ a ∈ vs, ∀ b, row e' a b ↔ b ∈ vs ∧ add g x y (key a) (key b) := by
    intro a ha b
    rw [changed, state.arcs a ha, added]
    grind
  rw [state.arcs x source, and_iff_right target] at first
  cases fresh with
  | false =>
    have old : g (key x) (key y) := by simpa using first
    refine ⟨false, e', d, write, rfl, links, ?_⟩
    intro b hb
    rw [state.count _ hb]
    apply List.countP_congr
    intro a _
    rw [added]
    grind
  | true =>
    have new := first.mp rfl
    obtain ⟨n, back, get, count, change⟩ := cnt d y target
    have bound : incoming (add g x y) vs y ≤ vs.length := List.countP_le_length
    rw [increment distinct source new, ite_eq_left rfl] at bound
    obtain ⟨m, inc, eq⟩ := Protocols.success
      (Usize.add_spec (x := n) (y := 1#usize) (by
        simpa [count, state.count _ target] using bound.trans fits))
    refine ⟨true, e', back m, write, by simp [get, inc], links, ?_⟩
    intro b hb
    rw [change, increment distinct source new]
    by_cases same : b = y
    · subst b; simp [eq, count, state.count y target]
    · simp [same, state.count b hb]

end PfcControl.Scope
