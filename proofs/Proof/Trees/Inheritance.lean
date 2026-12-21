import Proof.Trees.Funs
import Proof.Words

/-! A seeded rank without a send can pass another group's entry conditions to a
successor. Decide which visible exits still force a direct dependency. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustTrees

/-- The sparse groups without a send at this host. A group cannot pass
its own exit to itself. An empty group can be missing on every host. -/
def alternative (source : Nat) (missing : List Nat) : Bool :=
  missing.any fun g => g != source

private theorem thresholds (source : Nat) (missing : List Nat) (nd : missing.Nodup) :
    alternative source missing =
      decide ((if source ∈ missing then 1 else 0) < missing.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [alternative, List.any_eq_true, bne_iff_ne, decide_eq_true_eq]
  by_cases h : source ∈ missing
  · simp only [h, ↓reduceIte]
    constructor
    · rintro ⟨g,hg,hne⟩
      have sub : [source,g] ⊆ missing := by simp [List.cons_subset, h, hg]
      exact List.Nodup.length_le_of_subset (by simp [Ne.symm hne] : [source,g].Nodup) sub
    · intro hl
      by_contra! hall
      have sub : missing ⊆ [source] := fun g hg => by simp [hall g hg]
      have := nd.length_le_of_subset sub
      simp at this
      omega
  · simp only [h, ↓reduceIte]
    cases missing with
    | nil => simp
    | cons g gs =>
      have ne : g ≠ source := fun he => h (by simp [he])
      exact ⟨fun _ => Nat.succ_pos _, fun _ => ⟨g, by simp, ne⟩⟩

/-- Completeness of the map enumeration is the caller's contract. No
density or probabilistic assumption about the routing draws is needed. -/
theorem may_inherit_refines (sparse sending : Usize) (source : Nat)
    (missing : List Nat) (nd : missing.Nodup)
    (total : missing.length + sending.val = sparse.val) :
    validate.trees.may_inherit sparse sending (decide (source ∈ missing)) =
      ok (alternative source missing) := by
  rw [thresholds source missing nd]
  obtain ⟨x,hx,xv,_⟩ := success (UScalar.sub_spec (x := sparse) (y := sending) (by omega))
  have lt : sending < sparse ↔ sending.val < sparse.val := Iff.rfl
  have gt : x > 1#usize ↔ 1 < x.val := Iff.rfl
  simp only [validate.trees.may_inherit, lt, hx, bind_ok, gt, xv]
  by_cases mem : source ∈ missing <;> simp [mem] <;> split <;> simp <;> try omega
  exact List.length_eq_zero_iff.mp (by omega)

private theorem sparse_count (groups : List Nat) (sends : Nat → Bool) :
    (groups.filter fun g => !sends g).length + (groups.filter sends).length = groups.length := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    cases hg : sends g <;> simp [hg] <;> omega

/-- Use the ascending table of sparse groups and the membership of this
host in each set of senders. The same count includes cases where
the declared matrix contributes no network stages. -/
theorem sending_refines (sparse sending : Usize) (source : Nat)
    (groups : List Nat) (sends : Nat → Bool) (nd : groups.Nodup)
    (total : sparse.val = groups.length) (active : sending.val = (groups.filter sends).length) :
    validate.trees.may_inherit sparse sending (decide (source ∈ groups) && !sends source) =
      ok (groups.any fun g => !sends g && g != source) := by
  let missing := groups.filter fun g => !sends g
  have mem : (decide (source ∈ groups) && !sends source) = decide (source ∈ missing) := by
    simp [missing]
  have count : missing.length + sending.val = sparse.val := by
    rw [active, total]
    exact sparse_count groups sends
  rw [mem, may_inherit_refines sparse sending source missing (nd.filter _) count]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [missing, alternative, List.any_eq_true]

/-- Each visible reference has a cause in the declarations. An inherited
reference has a distinct intermediary without a send at that host. One
observation without such an intermediary forces the group-level edge. -/
theorem direct_required {Host : Type} (covered : Host → Prop)
    (missing : Host → List Nat) (source : Nat) (direct : Prop)
    (cause : ∀ h, covered h → direct ∨ ∃ g ∈ missing h, g ≠ source)
    (h : Host) (visible : covered h) (sparse sending : Usize)
    (nd : (missing h).Nodup) (total : (missing h).length + sending.val = sparse.val)
    (no : validate.trees.may_inherit sparse sending (decide (source ∈ missing h)) =
      ok false) : direct := by
  rw [may_inherit_refines sparse sending source (missing h) nd total] at no
  rcases cause h visible with yes|⟨g,mem,ne⟩
  · exact yes
  · have existsOther : alternative source (missing h) = true :=
      List.any_eq_true.mpr ⟨g,mem,bne_iff_ne.mpr ne⟩
    rw [existsOther] at no
    simp at no

end TreeProof
