import Proof.Round.Setup.Dealing
import Proof.Accept.Interpret

/-! # Three processes for two workers

A case for `dealt_run`: the shipped `deal` and `locate` give the slots 0, 1 and 2 to two workers. Their loads are 1, 5 and 3. The process with the largest load comes first, and each goes
to the worker with the least load. So the first worker gets slot 1, and the second gets the slots 2 and 0. -/

namespace SetupProof

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Small DispatchProof.Accept

variable {α : Type}

def three : alloc.vec.Vec (Usize × event.NodeId) := ⟨lit [(0#usize, 0#u64), (1#usize, 1#u64), (2#usize, 2#u64)]⟩
def loads : Slice U128 := lit [1#u128, 5#u128, 3#u128]
def lists : alloc.vec.Vec (alloc.vec.Vec (Usize × event.NodeId)) := ⟨lit [⟨lit [(1#usize, 1#u64)]⟩, ⟨lit [(2#usize, 2#u64), (0#usize, 0#u64)]⟩]⟩
def table : cpu.StaticPlacement := ⟨⟨lit [1#usize, 0#usize, 1#usize]⟩, ⟨lit [1#usize, 0#usize, 0#usize]⟩⟩

theorem unplaced (n : Usize) : alloc.vec.from_elem_global core.clone.CloneUsize core.num.Usize.MAX n = ok ⟨lit (List.replicate n.val core.num.Usize.MAX)⟩ := by
  rw [clones _ _ rfl, vslice]
theorem unloaded (n : Usize) : alloc.vec.from_elem_global core.clone.CloneU128 0#u128 n = ok ⟨lit (List.replicate n.val 0#u128)⟩ := by
  rw [clones _ _ rfl, vslice]

/-- The iterator over a list that is written out. -/
def over (l : List α) : alloc.vec.into_iter.IntoIter α := (⟨lit l⟩ : alloc.vec.Vec α)

theorem begun (l : List α) : alloc.vec.IntoIteratorVec.into_iter (⟨lit l⟩ : alloc.vec.Vec α) = ok (over l) := rfl
theorem taken {x : α} {l : List α} (few : Nat.ble (x :: l).length 4294967295 = true) : alloc.vec.into_iter.IteratorIntoIter.next (over (x :: l)) = ok (some x, over l) := by
  have val : (⟨lit (x :: l)⟩ : alloc.vec.Vec α).val = x :: l := lit_val _ few
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · next none' => exact absurd (val.symm.trans none') (by simp)
  · next y rest eq =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj (val.symm.trans eq)
    rw [vslice]; rfl
theorem ended : alloc.vec.into_iter.IteratorIntoIter.next (over ([] : List α)) = ok (none, over []) := by
  have val : (⟨lit []⟩ : alloc.vec.Vec α).val = [] := lit_val _ rfl
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · next y rest eq => exact absurd (val.symm.trans eq) (by simp)

/-- The orders of three elements. -/
theorem orders {a b c : α} {l : List α} (perm : l.Perm [a, b, c]) : l = [a, b, c] ∨ l = [b, a, c] ∨ l = [c, b, a] ∨ l = [b, c, a] ∨ l = [c, a, b] ∨ l = [a, c, b] := by
  simpa [List.permutations, List.permutationsAux, List.permutationsAux.rec, List.permutationsAux2] using List.mem_permutations.mpr perm

/-- The keys: what is left of the largest number, so the largest load comes first. -/
def keys : List ((U128 × event.NodeId) × (Usize × event.NodeId)) :=
  [((340282366920938463463374607431768211454#u128, 0#u64), (0#usize, 0#u64)), ((340282366920938463463374607431768211450#u128, 1#u64), (1#usize, 1#u64)),
   ((340282366920938463463374607431768211452#u128, 2#u64), (2#usize, 2#u64))]

/-- The sort returns the processes by load, in whatever order it takes them. -/
theorem three_sorted : core.slice.Slice.sort_unstable_by_key (cpu.start.deal.closure.Insts.CoreOpsFunctionFnMutTupleShared2PPairU128NodeId dealing)
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU128 event.NodeId.Insts.CoreCmpOrd) (lit [(0#usize, 0#u64), (1#usize, 1#u64), (2#usize, 2#u64)]) loads
      = ok (lit [(1#usize, 1#u64), (2#usize, 2#u64), (0#usize, 0#u64)]) := by
  have most : core.num.U128.MAX = 340282366920938463463374607431768211455#u128 := rfl
  have val : (lit [((0#usize : Usize), (0#u64 : event.NodeId)), (1#usize, 1#u64), (2#usize, 2#u64)]).val = [(0#usize, 0#u64), (1#usize, 1#u64), (2#usize, 2#u64)] := by
    rw [lit, dite_eq_left (by simp; scalar_tac)]; simp
  have keyed : Sorted.keyed (cpu.start.deal.closure.Insts.CoreOpsFunctionFnMutTupleShared2PPairU128NodeId dealing).call_mut loads [(0#usize, 0#u64), (1#usize, 1#u64), (2#usize, 2#u64)] = ok keys := by
    evaluate [Sorted.keyed, dealing, PairUsizeNodeId.Insts.Days_executorCpuStartPlaced, PairUsizeNodeId.Insts.Days_executorCpuStartPlaced.node, loads, keys, most, core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
  unfold core.slice.Slice.sort_unstable_by_key
  rw [val, keyed, bind_ok]
  obtain ⟨some', perm⟩ := Sorted.shuffled keys
  rcases orders perm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (ev [Sorted.of, Sorted.insert, Pair.Insts.CoreCmpOrd, Pair.Insts.CoreCmpOrd.cmp, core.cmp.OrdU128, core.cmp.impls.OrdU128.cmp, sliceOf]; scalar_tac)

/-- `deal` returns the two lists. -/
theorem three_dealt : cpu.start.deal dealing three (some loads) 2#usize = ok lists := by
  unfold cpu.start.deal
  simp only [three, alloc.vec.Vec.deref_mut, lift, bind_ok, Std.uncurry_apply_pair]
  rw [three_sorted, bind_ok, bind_ok]
  have sums : core.num.U128.saturating_add 0#u128 5#u128 = 5#u128 ∧ core.num.U128.saturating_add 0#u128 3#u128 = 3#u128 ∧ core.num.U128.saturating_add 3#u128 1#u128 = 4#u128 := by
    have most : UScalar.max .U128 = 2 ^ 128 - 1 := by simp
    refine ⟨?_, ?_, ?_⟩ <;>
      (apply UScalar.eq_of_val_eq; simp only [core.num.U128.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat, UScalarTy.U128_numBits_eq, most]; rfl)
  evaluate [dealing, PairUsizeNodeId.Insts.Days_executorCpuStartPlaced.node, loads, lists, sums.1, sums.2.1, sums.2.2, Pair.Insts.CoreCmpPartialOrdPair.lt, Pair.Insts.CoreCmpPartialOrdPair.partial_cmp, core.cmp.PartialOrdU128, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdU128.partial_cmp, core.cmp.impls.PartialOrdUsize.partial_cmp, alloc.vec.Vec.with_capacity, unloaded, begun, taken, ended,
    core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]

/-- `locate` returns the table. -/
theorem three_located : cpu.start.locate dealing (alloc.vec.Vec.deref lists) 3#usize false = ok (.Ok table) := by
  have large : core.num.Usize.MAX ≠ 0#usize ∧ core.num.Usize.MAX ≠ 1#usize := by constructor <;> (intro eq; have := congrArg UScalar.val eq; simp [core.num.Usize.MAX] at this; scalar_tac)
  have returns (b : Bool) : (pure b : Result Bool) = ok b := rfl
  evaluate [dealing, PairUsizeNodeId.Insts.Days_executorCpuStartPlaced.node, lists, table, unplaced, core.slice.Slice.contains, large.1, large.2, returns]

/-- **All premises of `dealt_run` hold**, and `owner_of` finds the process in slot 0 as the second one of the second worker. -/
theorem three_placed : cpu.rounds.owner_of table 0#u64 = ok (.Ok (1#usize, 1#usize)) := by
  have val {l : List (Usize × event.NodeId)} (few : l.length ≤ 3) : (⟨lit l⟩ : alloc.vec.Vec (Usize × event.NodeId)).val = l := by
    show (lit l).val = _
    rw [lit, dite_eq_left (by scalar_tac)]; simp
  have all : three.val = [(0#usize, 0#u64), (1#usize, 1#u64), (2#usize, 2#u64)] := val (by simp)
  have two : lists.val = [⟨lit [(1#usize, 1#u64)]⟩, ⟨lit [(2#usize, 2#u64), (0#usize, 0#u64)]⟩] := by
    show (lit _).val = _
    rw [lit, dite_eq_left (by simp; scalar_tac)]; simp
  refine (dealt_run (I := dealing) (slot := Prod.fst) (id := Prod.snd) (fun _ => rfl) (by rw [all]; simp) (by rw [all]; simp) three_dealt three_located).2.2 1#usize 1#usize
    ⟨lit [(2#usize, 2#u64), (0#usize, 0#u64)]⟩ (0#usize, 0#u64) ?_ ?_
  · rw [two]; rfl
  · rw [val (by simp)]; rfl

end SetupProof
