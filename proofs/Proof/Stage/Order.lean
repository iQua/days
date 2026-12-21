import Proof.Stage.Index

/-! Repeated calls of the extracted search during a single host event. The
driver supplies its iterator and the frame of each successful activation.
A generator can change status as it opens, including remaining blocked. -/
namespace StageProof

open Aeneas Aeneas.Std Result RustTime RustTime.image

abbrev Stages := Nat → Option CollectiveStage

def Eligible (table : Table) (stages : Stages) (i : Nat) : Prop :=
  blocked table i ∧ ∃ s, stages i = some s ∧ s.activated = false ∧
    required s.dependencies = current s.dependencies

/-- One actual scan, on a current ordered view. Its result is observed,
without a hypothesis about which position should win. -/
def Scanned (table : Table) (stages : Stages) (answer : Option Nat) : Prop :=
  ∃ (S : Type) (read : Reader S) (state : S) (positions : List Nat)
    (out : Option Usize) (n : Usize),
    Enumerates read state positions ∧
    (∀ i, table.val.length ≤ i → stages i = none) ∧
    indexed (· ∈ positions) stages ∧ positions.Pairwise (· < ·) ∧
    stage_index.first_blocked read table state = ok (out, n) ∧
    out.map UScalar.val = answer

private theorem Scanned.first {table : Table} {stages : Stages} {out : Option Nat}
    (scan : Scanned table stages out) : StageSpec.First (Eligible table stages) out := by
  obtain ⟨S, read, state, positions, x, n, feed, aligned, view, order, ran, rfl⟩ := scan
  obtain ⟨y, _, call, least, _⟩ :=
    first_ready read table state positions feed stages aligned view order
  rw [ran, ok.injEq, Prod.mk.injEq] at call
  rw [call.1]
  exact least

/-- The loop records the chosen slot as activated. At every other slot it
leaves both the stage and whether the generator is blocked untouched. -/
inductive ReleaseTrace : Table → Stages → List Nat → Prop where
  | stop {table : Table} {stages : Stages} (noneLeft : Scanned table stages none) :
      ReleaseTrace table stages []
  | step {table : Table} {stages : Stages} {next : Table} {after : Stages}
      {i : Nat} {is : List Nat} {s : CollectiveStage} (hit : Scanned table stages (some i))
      (slot : after i = some s) (flag : s.activated = true)
      (frame : ∀ j, j ≠ i → after j = stages j ∧ blocked next j = blocked table j)
      (rest : ReleaseTrace next after is) : ReleaseTrace table stages (i :: is)

/-- Release every initially eligible slot exactly once in increasing order,
including when the table came from a partially completed checkpoint. -/
theorem release_order {table : Table} {stages : Stages} {positions : List Nat}
    (trace : ReleaseTrace table stages positions) :
    positions.Pairwise (· < ·) ∧ ∀ i, i ∈ positions ↔ Eligible table stages i := by
  induction trace with
  | stop noneLeft =>
    have empty : ∀ i, ¬ Eligible _ _ i := noneLeft.first
    exact ⟨.nil, fun i => iff_of_false (by simp) (empty i)⟩
  | @step table stages next after i is s hit slot flag frame _ ih =>
    have least : Eligible table stages i ∧ ∀ j, Eligible table stages j → i ≤ j := hit.first
    have tail : ∀ j, j ∈ is ↔ Eligible table stages j ∧ j ≠ i := by
      intro j
      rw [ih.2]
      by_cases eq : j = i
      · subst j
        simp [Eligible, slot, flag]
      · obtain ⟨a, b⟩ := frame j eq
        simp only [Eligible, a, b]
        exact ⟨fun h => ⟨h, eq⟩, And.left⟩
    constructor
    · refine List.pairwise_cons.mpr ⟨?_, ih.1⟩
      intro j hj
      obtain ⟨old, other⟩ := (tail j).mp hj
      exact Nat.lt_of_le_of_ne (least.2 j old) (Ne.symm other)
    · intro j
      rw [List.mem_cons, tail]
      by_cases eq : j = i
      · simp [eq, least.1]
      · simp [eq]

end StageProof
