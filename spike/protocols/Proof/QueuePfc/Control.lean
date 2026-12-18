import Proof.QueuePfc.Trace

namespace QueuePfcProof

open Aeneas Aeneas.Std RustQueuePfc.mechanism_trace
open LeanGuard.Days.Semantics.Pfc
open LeanGuard.Days.MechanismEventLog

def names (xs : List U64) := xs.map UScalar.val

def ordered (xs : List U64) : Prop := (names xs).Pairwise (· < ·)

def command (add : Bool) : PfcControlAction := if add then .Pause else .Resume

/-- Abstract effect of BTreeSet::insert and BTreeSet::remove on the list
    of iterated controllers. The calls in scalar.rs:3394–3405,3842–3850
    are inline. Ordered insertion is independent of the reference sort. -/
def update (xs : List U64) (owner : U64) (add : Bool) : List U64 :=
  if add then
    if owner ∈ xs then xs else xs.orderedInsert (fun a b => a.val ≤ b.val) owner
  else xs.erase owner

def resumed (xs : List U64) (owner : U64) (add : Bool) : Bool :=
  !add && xs.contains owner && (update xs owner add).isEmpty

theorem name_injective : Function.Injective (fun x : U64 => x.val) := by
  intro x y h
  exact (UScalar.eq_equiv x y).mpr h

theorem names_injective : Function.Injective names := by
  exact List.map_injective_iff.mpr name_injective

theorem names_contains (xs : List U64) (owner : U64) :
    (names xs).contains owner.val = xs.contains owner := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem]
  exact List.mem_map_of_injective name_injective

theorem increasing_iff (xs : List Nat) :
    PfcLog.strictlyIncreasing xs = true ↔ xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp [PfcLog.strictlyIncreasing]
  | cons x xs ih =>
    cases xs with
    | nil => simp [PfcLog.strictlyIncreasing]
    | cons y ys =>
      rw [PfcLog.strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq, ih,
        List.pairwise_cons_cons_iff_of_trans]

private theorem insert_names (xs : List U64) (owner : U64) :
    names (xs.orderedInsert (fun a b => a.val ≤ b.val) owner) =
      (names xs).orderedInsert (· ≤ ·) owner.val := by
  exact List.map_orderedInsert _ _ _ _ _ (fun _ _ => Iff.rfl)

theorem update_ordered (xs : List U64) (owner : U64) (add : Bool) (sorted : ordered xs) :
    ordered (update xs owner add) := by
  cases add with
  | false =>
    simp only [ordered, update, Bool.false_eq_true, ite_false, names, List.map_erase name_injective]
    exact List.Pairwise.erase _ sorted
  | true =>
    by_cases present : owner ∈ xs
    · simpa [update, present] using sorted
    simp only [ordered, update, ite_true, ite_eq_right present, insert_names]
    have weak : (names xs).Pairwise (· ≤ ·) := sorted.imp Nat.le_of_lt
    have le := List.Pairwise.orderedInsert owner.val _ weak
    have distinct : (owner.val :: names xs).Nodup := List.nodup_cons.mpr
      ⟨fun h => present ((List.mem_map_of_injective name_injective).mp h),
        List.nodup_iff_pairwise_ne.mpr (sorted.imp Nat.ne_of_lt)⟩
    have ne := (List.perm_orderedInsert (· ≤ ·) owner.val (names xs)).symm.nodup distinct
    exact (le.and (List.nodup_iff_pairwise_ne.mp ne)).imp (fun h => Nat.lt_of_le_of_ne h.1 h.2)

theorem update_names (xs : List U64) (owner : U64) (add : Bool) (sorted : ordered xs) :
    names (update xs owner add) =
      if add then
        if (names xs).contains owner.val then names xs else (owner.val :: names xs).mergeSort
      else (names xs).erase owner.val := by
  cases add with
  | false => simp [update, names, List.map_erase name_injective]
  | true =>
    simp only [names_contains, update, List.contains_iff_mem, ite_true]
    by_cases present : owner ∈ xs
    · simp [present]
    simp only [ite_eq_right present, insert_names]
    have weak : (names xs).Pairwise (· ≤ ·) := sorted.imp Nat.le_of_lt
    exact List.Perm.eq_of_pairwise' (List.Pairwise.orderedInsert _ _ weak)
      (List.pairwise_mergeSort' _ _)
      ((List.perm_orderedInsert _ _ _).trans (List.mergeSort_perm _ _).symm)

/-- Duplicate pauses and early resumes are both idempotent here, as in
    the event-log row specification. -/
theorem controllers_refine (mask : PauseMask) (i : Nat) (xs : List U64) (owner : U64)
    (add : Bool) (sorted : ordered xs) (before : mask.getD i [] = names xs) :
    let after := applyControl mask i owner.val (action (command add))
    after.getD i [] = names (update xs owner add) ∧
      eligible after i = (update xs owner add).isEmpty ∧
      ∀ j, j ≠ i → after.getD j [] = mask.getD j [] := by
  dsimp only
  have changed : (applyControl mask i owner.val (action (command add))).getD i [] =
      names (update xs owner add) := by
    rw [update_names xs owner add sorted]
    cases add <;> simp [applyControl, command, action, before]
    split <;> simp [before]
  refine ⟨changed, ?_, ?_⟩
  · simp only [eligible, changed, names, List.isEmpty_map]
  · intro j ne
    cases add <;> simp [applyControl, command, action, Std.HashMap.getD_insert, Ne.symm ne]
    split <;> simp [Std.HashMap.getD_insert, Ne.symm ne]

theorem resumed_iff (xs : List U64) (owner : U64) (add : Bool) :
    resumed xs owner add = true ↔ add = false ∧ xs = [owner] := by
  cases add with
  | true => simp [resumed]
  | false =>
    simp [resumed, update, List.erase_eq_nil_iff]
    constructor
    · rintro ⟨h, rfl | singleton⟩
      · simp at h
      · exact singleton
    · rintro rfl
      simp

/-- The scalar wakeup condition is exactly a transition from paused to
    eligible. A resume from an unrelated controller cannot trigger it. -/
theorem wakeup_refines (mask : PauseMask) (i : Nat) (xs : List U64) (owner : U64)
    (add : Bool) (sorted : ordered xs) (before : mask.getD i [] = names xs) :
    let after := applyControl mask i owner.val (action (command add))
    resumed xs owner add = (!eligible mask i && eligible after i) := by
  obtain ⟨_, eligibleAfter, _⟩ := controllers_refine mask i xs owner add sorted before
  dsimp only
  rw [eligibleAfter, eligible, before, names, List.isEmpty_map]
  cases add with
  | false =>
    by_cases present : owner ∈ xs
    · have nonempty : xs ≠ [] := by intro h; simp [h] at present
      simp [resumed, present, nonempty]
    · simp [resumed, update, present, List.erase_of_not_mem present]
  | true =>
    by_cases present : owner ∈ xs
    · simp [resumed, update, present]
    have nonempty : xs.orderedInsert (fun a b => a.val ≤ b.val) owner ≠ [] := by
      intro eq
      have len := List.orderedInsert_length (fun a b : U64 => a.val ≤ b.val) xs owner
      rw [eq] at len
      simp at len
    simp [resumed, update, present, nonempty]

end QueuePfcProof
