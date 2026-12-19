import Proof.Endpoints.Funs
import Proof.Words

namespace FlowProof

open Aeneas Aeneas.Std Result
open RustEndpoints.scenario.compile RustEndpoints.scenario.compile.flow_sets

theorem cast_count (count : U64) (h : count.val ≤ Usize.max) :
    (UScalar.cast .Usize count).val = count.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .Usize count (by scalar_tac)

private theorem capacity_from (explicit : Usize) (sets : Slice FlowSetKey) (total i : Usize)
    (todo : List FlowSetKey) (remaining : sets.val.drop i.val = todo) :
    ∃ n, initial_capacity_loop explicit sets total i = ok n ∧
      n.val = (let sum := total.val + (todo.map (fun s => s.flow_count.val)).sum
               if sum ≤ Usize.max then sum else explicit.val) := by
  induction todo generalizing total i with
  | nil =>
    have stop : ¬i < sets.len := by
      rw [UScalar.lt_equiv, Slice.len_val]
      exact Nat.not_lt.mpr (List.drop_eq_nil_iff.mp remaining)
    rw [initial_capacity_loop.eq_def, ite_eq_right stop]
    have bound : total.val ≤ Usize.max := by scalar_tac
    exact ⟨total, rfl, by simp [bound]⟩
  | cons s tail ih =>
    have at_i : sets.val[i.val]? = some s := by
      have head := congrArg List.head? remaining
      simpa using head
    obtain ⟨idx, key⟩ := List.getElem?_eq_some_iff.mp at_i
    have lt : i < sets.len := (UScalar.lt_equiv _ _).mpr (by rwa [Slice.len_val])
    obtain ⟨_, read, rfl⟩ := Protocols.success (Slice.index_usize_spec sets i idx)
    rw [key] at read
    obtain ⟨room, sub, space, _⟩ := Protocols.success
      (Usize.sub_spec (x := core.num.Usize.MAX) (y := total) (by scalar_tac))
    change room.val = Usize.max - total.val at space
    have wide := UScalar.cast_val_mod_pow_greater_numBits_eq .U64 room
      (by rcases System.Platform.numBits_eq with h|h <;> simp [UScalarTy.numBits, h])
    rw [initial_capacity_loop.eq_def]
    simp only [lt, ↓reduceIte, read, bind_ok, sub, lift, gt_iff_lt, UScalar.lt_equiv,
      wide, space, List.map_cons, List.sum_cons]
    by_cases overflow : Usize.max - total.val < s.flow_count.val
    · rw [ite_eq_left overflow, ite_eq_right (by omega)]
      exact ⟨explicit, rfl, rfl⟩
    · have count := cast_count s.flow_count (by omega)
      have bound : total.val ≤ Usize.max := by scalar_tac
      obtain ⟨sum, add, value⟩ := Protocols.success
        (Usize.add_spec (x := total) (y := UScalar.cast .Usize s.flow_count) (by omega))
      obtain ⟨next, increment, index⟩ := Protocols.success
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change next.val = i.val + 1 at index
      have rest : sets.val.drop next.val = tail := by
        rw [index, ← List.drop_drop, remaining]
        rfl
      obtain ⟨n, run, result⟩ := ih sum next rest
      rw [ite_eq_right overflow, add, bind_ok, increment, bind_ok]
      exact ⟨n, run, by simpa only [value, count, Nat.add_assoc] using result⟩

/-- Reserve exactly the aggregate flow count if representable. Otherwise start
with the explicit prefix, so per-set admission retains the first failing set. -/
theorem initial_capacity_refines (explicit : Usize) (sets : Slice FlowSetKey) :
    ∃ n, initial_capacity explicit sets = ok n ∧
      n.val = (let total := explicit.val + (sets.val.map (fun s => s.flow_count.val)).sum
               if total ≤ Usize.max then total else explicit.val) :=
  capacity_from explicit sets explicit 0#usize sets.val (by simp)

end FlowProof
