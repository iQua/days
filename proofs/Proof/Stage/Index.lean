import Proof.Stage.Progress

/-! The ordered set supplies candidate positions. The generator status is read
at scan time, so stale ready entries cannot win. -/
namespace StageProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.image

abbrev Table := Slice FlowGeneratorState
abbrev Reader (S : Type) := core.ops.function.FnMut S Unit (Option Usize)

def Enumerates {S : Type} (read : Reader S) : S → List Nat → Prop
  | state, [] => ∃ rest, read.call_mut state () = ok (none, rest)
  | state, i :: is => ∃ j rest, read.call_mut state () = ok (some j, rest) ∧ j.val = i ∧
      Enumerates read rest is

def blocked (table : Table) (i : Nat) : Bool :=
  table.val[i]?.any fun g => decide (status g.next_emission.status = .blocked)

def visits (test : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i :: is => if test i then 1 else 1 + visits test is

private theorem is_blocked (s : GeneratorStatus) :
    GeneratorStatus.Insts.CoreCmpPartialEqGeneratorStatus.eq s .Blocked =
      ok (decide (status s = .blocked)) := by cases s <;> rfl

private theorem scan {S : Type} (read : Reader S) (table : Table) (state : S)
    (positions : List Nat) (examined : Usize) (feed : Enumerates read state positions)
    (valid : ∀ i ∈ positions, i < table.val.length)
    (fits : examined.val + positions.length ≤ Usize.max) :
    ∃ out n, stage_index.first_blocked_loop read table state examined = ok (out, n) ∧
      out.map UScalar.val = positions.find? (blocked table) ∧
      n.val = examined.val + visits (blocked table) positions := by
  induction positions generalizing state examined with
  | nil =>
    obtain ⟨rest, done⟩ := feed
    rw [stage_index.first_blocked_loop.eq_def]
    simp only [done, bind_ok]
    exact ⟨_, _, rfl, rfl, rfl⟩
  | cons i is ih =>
    obtain ⟨j, next, step, rfl, more⟩ := feed
    simp only [List.forall_mem_cons] at valid
    rw [List.length_cons] at fits
    obtain ⟨n, inc, v⟩ := success (Usize.add_spec (x := examined) (y := 1#usize)
      (by change examined.val + 1 ≤ Usize.max; omega))
    have advanced : n.val = examined.val + 1 := v
    obtain ⟨g, get, val⟩ := success (Slice.index_usize_spec table j valid.1)
    have atSlot : table.val[j.val]? = some g := by
      rw [List.getElem?_eq_getElem valid.1, val]
    have test : blocked table j.val = decide (status g.next_emission.status = .blocked) := by
      simp [blocked, atSlot]
    rw [stage_index.first_blocked_loop.eq_def]
    simp only [step, bind_ok, uncurry, inc, get, is_blocked, ← test, List.find?_cons, visits]
    by_cases h : blocked table j.val = true
    · simp only [h, ite_true]
      exact ⟨_, _, rfl, rfl, advanced⟩
    · obtain ⟨out, k, run, first, num⟩ := ih next n more valid.2 (by omega)
      simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ite_false]
      exact ⟨out, k, run, first, by omega⟩

private theorem minimum (xs : List Nat) (test : Nat → Bool) (order : xs.Pairwise (· < ·)) :
    StageSpec.First (fun i => i ∈ xs ∧ test i) (xs.find? test) := by
  induction xs with
  | nil => simp [StageSpec.First]
  | cons i is ih =>
    obtain ⟨early, sorted⟩ := List.pairwise_cons.mp order
    rw [List.find?_cons]
    split
    · rename_i found
      refine ⟨⟨.head _, found⟩, ?_⟩
      rintro j ⟨hj, _⟩
      rcases List.mem_cons.mp hj with rfl | mem
      · exact Nat.le_refl _
      · exact (early j mem).le
    · rename_i miss
      have eq : (fun j => j ∈ i :: is ∧ test j = true) =
          (fun j => j ∈ is ∧ test j = true) := by
        funext j
        simp only [List.mem_cons]
        by_cases h : j = i <;> simp_all
      rw [eq]
      exact ih sorted

/-- A contract for the ordered set, with the exact number of positions visited.
No assumption about which generator wins is needed. -/
theorem first_blocked_refines {S : Type} (read : Reader S) (table : Table) (state : S)
    (positions : List Nat) (feed : Enumerates read state positions)
    (valid : ∀ i ∈ positions, i < table.val.length)
    (order : positions.Pairwise (· < ·)) :
    ∃ out n, stage_index.first_blocked read table state = ok (out, n) ∧
      StageSpec.First (fun i => i ∈ positions ∧ blocked table i) (out.map UScalar.val) ∧
      n.val = visits (blocked table) positions := by
  have len : positions.length ≤ table.val.length := by
    have nd := order.imp (fun {a b} h => Nat.ne_of_lt h)
    have sub : positions ⊆ List.range table.val.length := fun i hi =>
      List.mem_range.mpr (valid i hi)
    simpa using List.Nodup.length_le_of_subset nd sub
  have fits : (0#usize).val + positions.length ≤ Usize.max := by
    simpa using len.trans table.length_ineq
  obtain ⟨out, n, run, eq, num⟩ := scan read table state positions 0#usize feed valid fits
  exact ⟨out, n, run, eq.symm ▸ minimum positions (blocked table) order, by simpa using num⟩

end StageProof
