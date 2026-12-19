import Proof.Pfc.ScopeDrain

/-! The residual vertex set is closed under outgoing edges. Removed
vertices have zero incoming degree for the remainder of the run. -/

namespace PfcControl.Scope

open Aeneas Aeneas.Std Result RustTime.event RustTime.image
open RustTime.validate.pfc.scope
open Validated (Enumerates)

structure Remaining (all vs : List Raw) (g : Graph) (current : Raw → Prop)
    (degree : Raw → Nat) : Prop where
  subset : vs ⊆ all
  distinct : vs.Nodup
  zero : ∀ w ∈ all, w ∉ vs → incoming g vs w = 0
  count : ∀ w ∈ all, degree w = incoming g vs w
  ready : ∀ w, current w ↔ w ∈ vs ∧ degree w = 0

variable {all vs todo : List Raw} {g : Graph} {v : Raw}
  {q q' : Raw → Prop} {d : Raw → Nat}

/-- The last column is the contribution of this one predecessor. -/
theorem remove_count (member : v ∈ vs) (w : Raw) :
    incoming g vs w = incoming g (vs.erase v) w + if g (key v) (key w) then 1 else 0 := by
  unfold incoming
  rw [(List.perm_cons_erase member).countP_eq, List.countP_cons]

theorem Remaining.free (inv : Remaining all vs g q d) (hit : q v) :
    v ∈ vs ∧ Free (vs.map key) g (key v) := by
  obtain ⟨inside, count⟩ := (inv.ready _).mp hit
  exact ⟨inside, free_iff.mpr ((inv.count _ (inv.subset inside)).symm.trans count)⟩

theorem Remaining.reduce (inv : Remaining all vs g q d) (hit : q v)
    (popped : ∀ w, q' w ↔ w ≠ v ∧ q w)
    (neighbors : ∀ w, w ∈ todo ↔ w ∈ all ∧ g (key v) (key w)) :
    Pending all (vs.erase v) todo g q' d ∧
    (∀ w ∈ todo, w ∈ all ∧ w ∈ vs.erase v) ∧
    (∀ w ∈ all, w ∉ vs.erase v → incoming g (vs.erase v) w = 0) := by
  obtain ⟨member, zero⟩ := inv.free hit
  have count := free_iff.mp zero
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro w hw
    rw [inv.count w hw, remove_count member]
    simp only [neighbors, hw, true_and]
  · intro w
    rw [popped, inv.ready, inv.distinct.mem_erase_iff, and_assoc]
  · intro w link
    obtain ⟨hw, arc⟩ := (neighbors w).mp link
    have pos : 0 < incoming g vs w :=
      List.countP_pos_iff.mpr ⟨_, member, arc⟩
    have neq : w ≠ v := by rintro rfl; omega
    have yes : w ∈ vs := by
      by_contra outside
      have := inv.zero w hw outside
      omega
    exact ⟨hw, inv.distinct.mem_erase_iff.mpr ⟨neq, yes⟩⟩
  · intro w hw out
    have wasZero : incoming g vs w = 0 := by
      by_cases eq : w = v
      · exact eq.symm ▸ count
      · exact inv.zero w hw fun m => out ((List.mem_erase_of_ne eq).mpr m)
    rw [remove_count member] at wasZero
    omega

theorem Remaining.fixed (inv : Remaining all vs g q d) (empty : ∀ w, ¬q w) :
    (accepts (vs.map key) g ↔ vs = []) ∧
      ∀ w ∈ all, d w ≠ 0 ↔ w ∈ vs := by
  constructor
  · constructor
    · intro h
      by_contra ne
      obtain ⟨b, mem, free⟩ := rule.mp h (vs.map key) (fun _ m => m) (by simpa)
      obtain ⟨v, member, rfl⟩ := List.mem_map.mp mem
      exact empty v ((inv.ready v).mpr
        ⟨member, (inv.count v (inv.subset member)).trans (free_iff.mp free)⟩)
    · rintro rfl; rfl
  · intro w hw
    constructor
    · intro nz
      by_contra out
      exact nz ((inv.count _ hw).trans (inv.zero w hw out))
    · exact fun member count => empty w ((inv.ready w).mpr ⟨member, count⟩)

/-- The diagnostic includes vertices downstream of a cycle. It
reports the largest subset with at least one predecessor per vertex. -/
def Blocked (vs : List Raw) (g : Graph) (w : Raw) : Prop :=
  ∃ xs : List Raw, xs ⊆ vs ∧ w ∈ xs ∧
    ∀ y ∈ xs, ∃ x ∈ xs, g (key x) (key y)

theorem Remaining.blocked (inv : Remaining all vs g q d) (empty : ∀ w, ¬q w)
    (w : Raw) (member : w ∈ all) : d w ≠ 0 ↔ Blocked vs g w := by
  rw [(inv.fixed empty).2 w member]
  refine ⟨fun m => ⟨vs, fun _ h => h, m, ?_⟩, ?_⟩
  · intro y my
    have pos := ((inv.fixed empty).2 y (inv.subset my)).mpr my
    rw [inv.count _ (inv.subset my)] at pos
    exact List.countP_pos_iff.mp (Nat.pos_of_ne_zero pos)
  · rintro ⟨xs, sub, mem, _⟩
    exact sub mem

theorem blocked_erase (free : Free (vs.map key) g (key v)) (w : Raw) :
    Blocked vs g w ↔ Blocked (vs.erase v) g w := by
  constructor
  · rintro ⟨xs, sub, mem, held⟩
    refine ⟨xs, ?_, mem, held⟩
    intro a ha
    by_cases eq : a = v
    · subst a
      obtain ⟨x, hx, edge⟩ := held v ha
      simp [free _ (List.mem_map_of_mem (sub hx))] at edge
    · exact (List.mem_erase_of_ne eq).mpr (sub ha)
  · rintro ⟨xs, sub, mem, held⟩
    exact ⟨xs, List.Subset.trans sub (List.erase_subset ..), mem, held⟩

end PfcControl.Scope
