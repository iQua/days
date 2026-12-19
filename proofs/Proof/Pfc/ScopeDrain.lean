import Proof.Pfc.ScopeCounts

/-! One pass over the distinct outgoing edges of a free vertex. -/

namespace PfcControl.Scope

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open RustTime.validate.pfc.scope
open Validated (Enumerates)

variable {D R I : Type} {ops : Frontier R} {has : R → Raw → Prop}
  {access : Counts D} {value : D → Raw → Nat} {r : R} {d : D}
  {vs all todo : List Raw} {g : Graph} {v : Raw}
  {read : Iter I Raw} {it : I}

/-- Removing the chosen source changes each successor count by
exactly one. During the loop the unvisited neighbors still carry
that extra one. -/
structure Pending (all vs todo : List Raw) (g : Graph) (current : Raw → Prop)
    (degree : Raw → Nat) : Prop where
  exact_count : ∀ w ∈ all, degree w = incoming g vs w + if w ∈ todo then 1 else 0
  exact_ready : ∀ w, current w ↔ w ∈ vs ∧ degree w = 0

private theorem reduce {degree : Raw → Nat} {n : Usize} {current : Raw → Prop}
    (prior : Pending all vs (v :: todo) g current degree) (member : v ∈ all)
    (unique : v ∉ todo) (left : v ∈ vs)
    {degree' : Raw → Nat} {current' : Raw → Prop}
    (change : ∀ w, degree' w = if w = v then n.val else degree w)
    (count : n.val = incoming g vs v)
    (schedule : ∀ w, current' w ↔ (w = v ∧ n.val = 0) ∨ current w) :
    Pending all vs todo g current' degree' := by
  have pos : degree v = n.val + 1 := by
    simpa [count] using prior.exact_count v member
  constructor
  · intro w hw
    by_cases eq : w = v
    · subst w; simp [change, count, unique]
    · simpa [change, eq] using prior.exact_count w hw
  · intro w
    rw [schedule, prior.exact_ready, change]
    by_cases eq : w = v
    · subst w; simp [left, pos]
    · simp [eq]

theorem drain_refines (lib : SetOps ops has) (cnt : DegreeOps access value all)
    (scan : Enumerates read it todo) (once : todo.Nodup)
    (targets : ∀ v ∈ todo, v ∈ all ∧ v ∈ vs)
    (state : Pending all vs todo g (has r) (value d)) :
    ∃ r' d', strip_loop0_loop0 read ops access r d it = ok (r', d') ∧
      Pending all vs [] g (has r') (value d') := by
  induction todo generalizing it r d with
  | nil =>
    obtain ⟨_, stop⟩ := scan
    rw [strip_loop0_loop0.eq_def]
    exact ⟨r, d, by simp [stop], state⟩
  | cons v todo ih =>
    obtain ⟨rest, head, more⟩ := scan
    obtain ⟨member, left⟩ := targets v (.head _)
    obtain ⟨unique, nodup⟩ := List.nodup_cons.mp once
    obtain ⟨n, back, atV, count, change⟩ := cnt d v member
    have positive : n.val = incoming g vs v + 1 := by
      simpa [count] using state.exact_count v member
    obtain ⟨m, sub, eq, _⟩ := Protocols.success
      (Usize.sub_spec (x := n) (y := 1#usize) (by simp [positive]))
    have decreased : m.val = incoming g vs v := by simpa [positive] using eq
    have remaining : ∀ w ∈ todo, w ∈ all ∧ w ∈ vs := fun w h => targets w (.tail _ h)
    rw [strip_loop0_loop0.eq_def]
    simp only [head, atV, sub, bind_ok, uncurry]
    split
    case isTrue zero =>
      obtain ⟨r', added, update⟩ := lib.insert r v
      rw [added, bind_ok]
      exact ih more nodup remaining (reduce state member unique left (change m) decreased
        (fun w => by simp [update, zero]))
    case isFalse keep =>
      have nz : m.val ≠ 0 := fun h => keep (UScalar.eq_of_val_eq h)
      exact ih more nodup remaining (reduce state member unique left (change m) decreased (fun _ => by simp [nz]))

end PfcControl.Scope
