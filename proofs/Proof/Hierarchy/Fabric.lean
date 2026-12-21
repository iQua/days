import Proof.Hierarchy.Scan

/-! One physical width for the whole image, even when each collective
selects a different subset. The compiler supplies the width. At import
the first nonempty group fixes it for every subsequent one. -/

namespace HierarchyProof

open Aeneas Aeneas.Std Result Protocols RustHierarchy HierarchySpec

theorem same_fabric_refines (n last : U64) (prev w : U32) :
    ∃ b, validate.hierarchy.same_fabric n last prev w = ok b ∧
      (b = true ↔ 0 < w.val ∧ (prev.val = 0 ∨ prev = w) ∧ last.val < n.val ∧ w.val ∣ n.val) := by
  by_cases zero : w.val = 0
  · exact ⟨false,by simp [validate.hierarchy.same_fabric,bne_iff_ne,ne_eq,UScalar.eq_equiv,zero],by simp [zero]⟩
  have nz : (UScalar.cast .U64 w).val ≠ 0 := by rwa [widen]
  obtain ⟨r,run,eq⟩ := success (U64.rem_spec n nz)
  refine ⟨decide ((prev.val = 0 ∨ prev = w) ∧ last.val < n.val ∧ w.val ∣ n.val),?_,
    by simp [Nat.pos_of_ne_zero zero]⟩
  simp only [validate.hierarchy.same_fabric,lift,bind_ok,run,bne_iff_ne,ne_eq,UScalar.eq_equiv,
    UScalar.lt_equiv,eq,widen,Nat.dvd_iff_mod_eq_zero,show (0#u32).val = 0 from rfl,
    show (0#u64).val = 0 from rfl,zero]
  split_ifs <;> simp_all

theorem common_width {hosts : List Nat} {g : Nat} {n last : U64} {prev w : U32}
    (rect : Rectangle w.val g hosts) (nonempty : 0 < hosts.length)
    (ending : hostAt hosts (hosts.length - 1) = last.val) :
    validate.hierarchy.same_fabric n last prev w = ok true ↔
      (prev.val = 0 ∨ prev = w) ∧ w.val ∣ n.val ∧ ∀ i < hosts.length, hostAt hosts i < n.val := by
  obtain ⟨b,run,pass⟩ := same_fabric_refines n last prev w
  rw [run, Result.ok.injEq, pass, ← ending]
  constructor
  · rintro ⟨_,prior,high,dvd⟩
    refine ⟨prior,dvd,fun i hi => ?_⟩
    by_cases lt : i < hosts.length - 1
    · exact (rect.ordered i _ lt (by omega)).trans high
    · rwa [show i = hosts.length - 1 by omega]
  · rintro ⟨prior,dvd,valid⟩
    exact ⟨rect.positive.trans_le rect.width,prior,valid _ (by omega),dvd⟩

def consecutive (n : U64) (prev : U32) : List (U32 × U64) → Prop
  | [] => True
  | (w,last) :: xs =>
      validate.hierarchy.same_fabric n last prev w = ok true ∧ consecutive n w xs

theorem uniform {n : U64} {w : U32} (positive : 0 < w.val) (groups : List (U32 × U64)) :
    consecutive n w groups ↔
      ∀ pair ∈ groups, pair.1 = w ∧ pair.2.val < n.val ∧ w.val ∣ n.val := by
  induction groups with
  | nil => simp [consecutive]
  | cons pair xs ih =>
    obtain ⟨d,last⟩ := pair
    obtain ⟨b,run,pass⟩ := same_fabric_refines n last w d
    rw [consecutive,run,Result.ok.injEq,pass,List.forall_mem_cons]
    by_cases same : d = w
    · subst d
      simp [ih,positive]
    · simp [same,Ne.symm same,positive.ne']

end HierarchyProof
