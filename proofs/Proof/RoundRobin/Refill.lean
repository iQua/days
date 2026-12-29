import Proof.RoundRobin.Invariant
import Proof.RoundRobin.Class

/-! Separate one arrival from the debit and the recursive call. A checked
addition can reject this move before any other class is inspected. -/

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open RustTime.image RustTime.scalar

abbrev LoopRun :=
  Result (core.result.Result (Option (Usize × U128)) ExecutionError × Vec U64 × U64)

def advance (i : Usize) (q d : Vec U64) (cursor : U64) (xs : Slice PacketDescriptor)
    (node : U64) (steps : U128) : LoopRun := do
  let j ← i + 1#usize
  let next ← steps + 1#u128
  if j = q.len then round_robin.drr_loop 0#usize q d cursor xs node q.len next
  else round_robin.drr_loop j q d cursor xs node q.len next

/-- The common continuation with the balance after this move. Reading
    the same head again here is valid because the queue has not changed. -/
def attempt (i : Usize) (q d : Vec U64) (cursor : U64) (xs : Slice PacketDescriptor)
    (node : U64) (steps : U128) : LoopRun := do
  let o ← round_robin.head xs q.len i
  match o with
  | none => advance i q d cursor xs node steps
  | some rank =>
    let x ← Slice.index_usize xs rank
    let credit ← Vec.index_usize d i
    if x.size_bytes <= credit then
      let (old, back) ← Vec.index_mut_usize d i
      let left ← old - x.size_bytes
      let winner ← lift (UScalar.cast .U64 i)
      ok (.Ok (some (rank, steps)), back left, winner)
    else advance i q d cursor xs node steps

variable {s : State} {t : Nat} {d q : Vec U64} {xs : Slice PacketDescriptor}

theorem refill_refines (fixed : Fixed s q xs) (valid : Valid s)
    (i : Usize) (index : i.val = position s t) (steps : U128) (count : steps.val = t)
    (h : Holds s (t-1) d) (cursor node : U64) :
    let run := round_robin.drr_loop i q d cursor xs node q.len steps
    (∃ after, Holds s t after ∧ run = attempt i q after cursor xs node steps) ∨
    (¬Fits s t ∧ run = ok (.Err (.InvalidSchedulerState node), d, cursor)) := by
  have inside : i.val < s.count := index ▸ position_lt valid t
  have lt := inside.trans_eq fixed.count.symm
  obtain ⟨o, scan, found⟩ := head_refines xs q.len i lt
  rw [fixed.heads] at found
  dsimp only
  rw [round_robin.drr_loop]
  simp only [attempt, scan, bind_ok]
  cases o with
  | none =>
    change s.head i.val = none at found
    exact .inl ⟨d, h.keep valid index (by simp [balance, found]), rfl⟩
  | some rank =>
    obtain ⟨x, pos, head⟩ := found
    obtain ⟨credit, get, amount⟩ := word d i (inside.trans_eq h.width.symm)
    rw [h.atClass _ inside] at amount
    have update := at_visit valid index head
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, pos, bind_ok, Vec.index_slice_index,
      Vec.index_mut_slice_index, get, advance, bne_iff_ne, ne_eq, UScalar.eq_equiv, count,
      show (0#u128).val = 0 by rfl, UScalar.lt_equiv]
    by_cases start : t = 0
    · rw [ite_eq_left start] at update
      refine .inl ⟨d, h.keep valid index update, ?_⟩
      simp only [start, not_true_eq_false, ↓reduceIte, get, bind_ok]
    rw [ite_eq_right start, grant, amount] at update
    simp only [packet] at update
    by_cases short : credit.val < x.size_bytes.val
    · obtain ⟨quantum, read, value⟩ := word q i lt
      rw [fixed.quanta] at value
      simp only [short, ↓reduceIte, value] at update
      have check := U64.checked_add_bv_spec credit quantum
      cases sum : U64.checked_add credit quantum with
      | none =>
        rw [sum] at check
        change U64.max < credit.val + quantum.val at check
        rw [U64.max_eq] at check
        refine .inr ⟨?_, ?_⟩
        · intro fits
          have small := fits i.val inside
          omega
        · simp only [start, not_false_eq_true, short, ↓reduceIte, read, bind_ok, lift, sum,
            core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
      | some more =>
        rw [sum] at check
        have paid : more.val = balance s t i.val := check.2.1.trans update.symm
        refine .inl ⟨d.set i more, h.write valid index paid, ?_⟩
        simp only [start, not_false_eq_true, short, ↓reduceIte, read, bind_ok, lift, sum,
          core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          Vec.index_mut_usize, bind_tc_ok, uncurry, get]
    · simp only [short, ↓reduceIte] at update
      rw [← amount] at update
      refine .inl ⟨d, h.keep valid index update, ?_⟩
      simp only [start, not_false_eq_true, short, ↓reduceIte, get, bind_ok]

end RoundProof.Drr
