import Proof.Wfq.Primitives

namespace WfqProof
open Aeneas.Std Result
open core.iter.traits.iterator (IteratorSliceIter)

abbrev Iter := core.slice.iter.Iter
abbrev Zip := core.iter.adapters.zip.Zip (Iter Rat) (Iter U64)

def remaining {T : Type} (it : Iter T) := it.slice.val.drop it.i

abbrev zipNext := core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  (IteratorSliceIter Rat) (IteratorSliceIter U64)

def pairs (it : Zip) := (remaining it.fst).zip ((remaining it.snd).map UScalar.val)

theorem next_slice {T : Type} (it : Iter T) :
    ∃ item rest, (IteratorSliceIter T).next it = ok (item, rest) ∧
      remaining it = match item with
        | none => []
        | some x => x :: remaining rest := by
  change ∃ item rest, core.slice.iter.IteratorSliceIter.next it = _ ∧ _
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i h
    refine ⟨_, _, rfl, ?_⟩
    have bound : it.i < it.slice.val.length := by simpa using h
    exact List.drop_eq_getElem_cons bound
  · rename_i h
    refine ⟨_, _, rfl, ?_⟩
    exact List.drop_eq_nil_of_le (by simpa using h)

theorem next_zip (it : Zip) :
    ∃ item rest, zipNext it = ok (item, rest) ∧
      pairs it = match item with
        | none => []
        | some (f,w) => (f,w.val) :: pairs rest := by
  obtain ⟨x, a, left, rest⟩ := next_slice it.fst
  unfold zipNext core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  rw [left]
  cases x with
  | none =>
    refine ⟨none, ⟨a, it.snd⟩, by simp, ?_⟩
    simp [pairs, rest]
  | some f =>
    obtain ⟨y, b, right, tail⟩ := next_slice it.snd
    change core.slice.iter.IteratorSliceIter.next it.snd = _ at right
    cases y with
    | none =>
      refine ⟨none, ⟨a, b⟩, by simp [right], ?_⟩
      simp [pairs, tail]
    | some w =>
      refine ⟨some (f,w), ⟨a, b⟩, by simp [right], ?_⟩
      simp [pairs, rest, tail]

end WfqProof
