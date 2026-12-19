import Proof.Pfc.ScopeRule
import Proof.Pfc.ValidatedTable

/-! The frontier contains precisely the controlled vertices with
zero incoming edges. Its tie order is immaterial. -/

namespace PfcControl.Scope

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open RustTime.validate.pfc.scope
open Validated (Enumerates)

abbrev Raw := LinkId × U8
abbrev Iter (I A : Type) := core.ops.function.FnMut I Unit (Option A)

def key (v : Raw) : Vertex := (v.1.val, v.2.val)

theorem key_inj {a b : Raw} (h : key a = key b) : a = b :=
  Prod.ext (UScalar.eq_of_val_eq (congrArg Prod.fst h))
    (UScalar.eq_of_val_eq (congrArg Prod.snd h))

def incoming (g : Graph) (vs : List Raw) (b : Raw) : Nat :=
  vs.countP fun a => g (key a) (key b)

/-- Only a raw map read and single-slot writeback. All changes to
the degree, including the duplicate edge test, are in the program. -/
def DegreeOps {D : Type} (ops : Counts D) (value : D → Raw → Nat) (domain : List Raw) : Prop :=
  ∀ d v, v ∈ domain → ∃ n back, ops.degree d v = ok (n, back) ∧ n.val = value d v ∧
    ∀ (m : Usize) w, value (back m) w = if w = v then m.val else value d w

structure SetOps {R : Type} (ops : Frontier R) (has : R → Raw → Prop) : Prop where
  insert : ∀ r v, ∃ r', ops.schedule r v = ok r' ∧ ∀ w, has r' w ↔ w = v ∨ has r w
  take : ∀ r, ∃ hit r', ops.next r = ok (hit, r') ∧
    match hit with
    | none => (∀ v, ¬has r v) ∧ r' = r
    | some v => has r v ∧ ∀ w, has r' w ↔ w ≠ v ∧ has r w

variable {D R I : Type} {ops : Frontier R} {has : R → Raw → Prop}
  {read : Iter I (Raw × Usize)} {it : I} {vs : List Raw} {g : Graph} {v : Raw}

theorem free_iff : Free (vs.map key) g (key v) ↔ incoming g vs v = 0 := by
  rw [incoming, List.countP_eq_zero]
  constructor
  · intro free w hw
    simpa using free _ (List.mem_map_of_mem hw)
  · intro empty x mem
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
    simpa using empty w hw

private theorem build (lib : SetOps ops has) {rows : List (Raw × Usize)}
    (scan : Enumerates read it rows) (r : R) :
    ∃ r', seed_loop ops read r it = ok r' ∧
      ∀ v, has r' v ↔ has r v ∨ (v, 0#usize) ∈ rows := by
  induction rows generalizing it r with
  | nil =>
    obtain ⟨_, stop⟩ := scan
    rw [seed_loop]
    exact ⟨r, by simp [stop], by simp⟩
  | cons row rows ih =>
    obtain ⟨rest, head, more⟩ := scan
    rcases row with ⟨v, n⟩
    rw [seed_loop]
    simp only [head, bind_ok, uncurry]
    split
    case isFalse nonzero =>
      obtain ⟨out, run, h⟩ := ih more r
      exact ⟨out, run, fun w => by simp [h, Ne.symm nonzero]⟩
    case isTrue zero =>
      subst n
      obtain ⟨r', add, installed⟩ := lib.insert r v
      obtain ⟨out, run, h⟩ := ih more r'
      refine ⟨out, by rw [add, bind_ok]; exact run, fun w => ?_⟩
      simp only [h, installed, List.mem_cons, Prod.mk.injEq, and_true]
      grind

theorem seed_refines (lib : SetOps ops has) (r : R) (empty : ∀ v, ¬has r v)
    {rows : List (Raw × Usize)} (scan : Enumerates read it rows)
    (present : ∀ v n, (v, n) ∈ rows ↔ v ∈ vs ∧ n.val = incoming g vs v) :
    ∃ r', seed ops read r it = ok r' ∧
      ∀ v, has r' v ↔ v ∈ vs ∧ incoming g vs v = 0 := by
  obtain ⟨out, run, ready⟩ := build lib scan r
  refine ⟨out, run, fun v => ?_⟩
  rw [ready, present]
  rw [or_iff_right (empty v)]
  exact and_congr Iff.rfl eq_comm

end PfcControl.Scope
