import Proof.Endpoints.KeyRuns
import Proof.Words

namespace KeyProof

open Aeneas.Std Result RustEndpoints.scenario.compile flow_sets
open scoped Classical

variable {α β : Type} {keys : Slice α} {i : Usize} {prev : U64}

private theorem read_key (h : i.val < keys.length) :
    Slice.index_usize keys i = ok keys.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := Protocols.success (Slice.index_usize_spec keys i h)
  exact run

/-- A duplicate can advance at most once per earlier declaration, so the
successor fits in u64 on either supported pointer width. -/
private theorem advance (eq : core.cmp.PartialEq α α)
    (correct : ∀ x y, eq.eq x y = ok (decide (x = y)))
    (room : prev.val ≤ i.val) (h : i.val < keys.length) {d : Nat}
    (step : if (if i.val = 0 then none else keys.val[i.val - 1]?) = some keys.val[i.val]
      then d = prev.val + 1 else d = 0) :
    ∃ n, duplicate_ordinal eq keys i prev = ok n ∧ n.val = d ∧ d ≤ i.val + 1 := by
  rw [duplicate_ordinal]
  split
  · rename_i gt
    have pos : 0 < i.val := (UScalar.lt_equiv _ _).mp gt
    obtain ⟨j, sub, index, _⟩ := Protocols.success
      (Usize.sub_spec (x := i) (y := 1#usize) (by change 1 ≤ i.val; omega))
    change j.val = i.val - 1 at index
    have prior : j.val < keys.length := by omega
    rw [ite_eq_right (Nat.ne_of_gt pos), ← index, List.getElem?_eq_getElem prior] at step
    simp only [read_key h, sub, bind_ok, read_key prior, correct, decide_eq_true_eq]
    by_cases same : keys.val[i.val] = keys.val[j.val]
    · simp [same] at step ⊢
      have width : Usize.max ≤ U64.max := by
        rcases Usize.bounds_eq with w | w <;> rw [w]
        scalar_tac
      have len : keys.length ≤ Usize.max := keys.length_ineq
      obtain ⟨n, add, val⟩ := Protocols.success
        (U64.add_spec (x := prev) (y := 1#u64) (by change prev.val + 1 ≤ U64.max; omega))
      change n.val = prev.val + 1 at val
      exact ⟨n, add, by omega, by omega⟩
    · simp [Ne.symm same] at step
      rw [ite_eq_right same]
      exact ⟨0#u64, rfl, step.symm, by omega⟩
  · rename_i first
    have zero : i.val = 0 := by
      have : ¬0 < i.val := fun lt => first ((UScalar.lt_equiv _ _).mpr lt)
      omega
    simp [zero] at step
    exact ⟨0#u64, rfl, step.symm, by omega⟩

private theorem next (eq : core.cmp.PartialEq α α)
    (correct : ∀ x y, eq.eq x y = ok (decide (x = y)))
    {decode : α → Option β} {todo : List (β × Nat)}
    (cur : Cursor decode keys.val i.val prev todo) (h : i.val < keys.length) :
    ∃ k n rest, decode keys.val[i.val] = some k ∧ duplicate_ordinal eq keys i prev = ok n ∧
      todo = (k, n.val) :: rest ∧ Cursor decode keys.val (i.val + 1) n rest := by
  have run := cur.runs
  rw [List.drop_eq_getElem_cons h] at run
  cases run with
  | step hit step tail =>
    obtain ⟨n, call, rfl, room⟩ := advance eq correct cur.room h step
    refine ⟨_, n, _, hit, call, rfl, h, room, ?_⟩
    simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_eq_getElem h]
      using tail

variable {rs : List RoceTrafficKey}

theorem set_next {keys : Slice FlowSetKey} {todo} (_canon : Canonical rs)
    (cur : Cursor (setKey rs) keys.val i.val prev todo) (h : i.val < keys.length) :
    ∃ k n rest, setKey rs keys.val[i.val] = some k ∧
      duplicate_ordinal FlowSetKey.Insts.CoreCmpPartialEqFlowSetKey keys i prev = ok n ∧
      todo = (k, n.val) :: rest ∧ Cursor (setKey rs) keys.val (i.val + 1) n rest :=
  next _ set_eq cur h

theorem explicit_next {keys : Slice ExplicitFlowKey} {todo} (_canon : Canonical rs)
    (cur : Cursor (explicitKey rs) keys.val i.val prev todo) (h : i.val < keys.length) :
    ∃ k n rest, explicitKey rs keys.val[i.val] = some k ∧
      duplicate_ordinal ExplicitFlowKey.Insts.CoreCmpPartialEqExplicitFlowKey keys i prev = ok n ∧
      todo = (k, n.val) :: rest ∧ Cursor (explicitKey rs) keys.val (i.val + 1) n rest :=
  next _ explicit_eq cur h

end KeyProof
