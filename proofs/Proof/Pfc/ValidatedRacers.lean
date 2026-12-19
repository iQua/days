import Proof.Pfc.ValidatedOrigin
import Proof.Pfc.ValidatedReconcile

namespace PfcControl.Validated

open Aeneas Aeneas.Std Result
open RustTime.validate.pfc.reserve

private theorem count_true {actions : Slice Bool} {result : U128} (total : U128) (i : Usize)
    (run : pauses_loop actions total i = ok result) :
    result.val = total.val + ((actions.val.drop i.val).filter id).length := by
  rw [pauses_loop] at run
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at run
  split at run
  case isFalse stop =>
    rw [← ok.injEq.mp run, List.drop_eq_nil_of_le (Nat.le_of_not_lt stop)]
    simp
  case isTrue more =>
    obtain ⟨next, plus, inc⟩ := increment i (by scalar_tac)
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem more,
      bind_ok, plus] at run
    obtain ⟨subtotal, add, run⟩ := bound run
    have rest := count_true subtotal next run
    rw [List.drop_eq_getElem_cons more, ← inc, List.filter_cons]
    split at add
    case isTrue on =>
      rw [rest, plus_wide add]
      simp [on]; omega
    case isFalse off => simp [off, rest, ← ok.injEq.mp add]
termination_by actions.val.length - i.val
decreasing_by omega

theorem pause_count {actions : Slice Bool} {result : U128}
    (run : pauses actions = ok result) : result.val = (actions.val.filter id).length := by
  simpa using count_true 0#u128 0#usize run

abbrev Commands := Nat → Nat → List Bool

/-- The optional cursor is absent when the entire pending-command
table is empty. A present cursor is precisely a raw assignment slice. -/
def ReadsCommands {H : Type} (ops : History H) (history : Option H) (v : Commands) : Prop :=
  match history with
  | none => ∀ lane p, v lane p = []
  | some ctx => ∀ lane p xs, ops.call ctx (lane, p) = ok xs → xs.val = v lane.val p.val

def commands (v : Commands) (lane : Nat) : List Bool :=
  (List.range 8).flatMap (v lane)

private theorem racers_from {H : Type} {ops : History H} {ctx : H}
    {v : Commands} {lane : U32} {total racing : U128}
    (read : ReadsCommands ops (some ctx) v)
    (a b : U128) (p : U8)
    (run : racers_loop ops lane ctx a b p = ok (total, racing)) :
    let xs := ((List.range 8).drop p.val).flatMap (v lane.val)
    total.val = a.val + xs.length ∧ racing.val = b.val + (xs.filter id).length := by
  rw [racers_loop] at run
  simp only [UScalar.lt_equiv, show (8#u8).val = 8 from rfl] at run
  split at run
  case isFalse stop =>
    simp only [ok.injEq, Prod.mk.injEq] at run
    rw [← run.1, ← run.2]
    simp [List.drop_eq_nil_of_le (show (List.range 8).length ≤ p.val by simp; omega)]
  case isTrue hp =>
    obtain ⟨xs, lookup, run⟩ := bound run
    have exactSlice := read _ _ _ lookup
    simp only [lift, bind_ok] at run
    obtain ⟨a', put, run⟩ := bound run
    obtain ⟨n, paused, run⟩ := bound run
    obtain ⟨b', more, run⟩ := bound run
    obtain ⟨next, step, run⟩ := bound run
    have index := UScalar.add_equiv p 1#u8
    simp [step] at index
    have succ : next.val = p.val + 1 := index.2.1
    have size : (UScalar.cast .U128 xs.len).val = xs.val.length := by
      rw [UScalar.cast_val_mod_pow_greater_numBits_eq]
      · simp
      · rw [UScalarTy.Usize_numBits_eq, UScalarTy.U128_numBits_eq]
        rcases System.Platform.numBits_eq with h | h <;> omega
    obtain ⟨cost, races⟩ := racers_from read a' b' next run
    have inside : p.val < (List.range 8).length := by simpa using hp
    simp only [List.drop_eq_getElem_cons inside, List.getElem_range, ← succ,
      List.flatMap_cons, List.filter_append, List.length_append, cost, races, plus_wide put, size,
      plus_wide more, pause_count paused, exactSlice, Nat.add_assoc, and_self]
termination_by 8 - p.val
decreasing_by rw [succ]; omega

/-- Count every pending command in each of the eight priorities. Only
a PAUSE can take part as the competing frame in a runtime wake race. -/
theorem lane_racers {H : Type} {ops : History H} {history : Option H} {v : Commands}
    {lane : U32} {fresh : U64} {total racing : U128}
    (read : ReadsCommands ops history v)
    (run : racers ops lane fresh history = ok (total, racing)) :
    let xs := commands v lane.val
    total.val = fresh.val + xs.length ∧ racing.val = LaneWork.racers ⟨fresh.val, xs⟩ := by
  simp only [racers, lift, bind_ok] at run
  cases history with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at run
    change ∀ l p, v l p = [] at read
    rw [← run.1, ← run.2]
    have empty : v lane.val = fun _ => [] := funext (read _)
    simp [commands, empty, LaneWork.racers]
  | some ctx =>
    simpa [commands, LaneWork.racers] using racers_from read _ _ 0#u8 run

end PfcControl.Validated
