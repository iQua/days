import Proof.RoundRobin.Invariant
import Proof.RoundRobin.Class

/-! Simultaneous grants in the reference correspond to the complete
in-place traversal of the actual counters. The checked addition can
also stop the traversal on a word overflow. -/

namespace RoundProof.Drr

open Aeneas Aeneas.Std Result
open Aeneas.Std.alloc.vec (Vec)
open RustTime.image RustTime.scalar

def Refilled (s : State) (t : Nat) (node : U64)
    (run : Result (core.result.Result Unit ExecutionError × Vec U64)) : Prop :=
  (∃ d, run = ok (.Ok (), d) ∧ Holds s (t+1) d) ∨
  (∃ d, run = ok (.Err (.InvalidSchedulerState node), d) ∧ ¬Fits s (t+1))

variable {s : State} {t : Nat} {d q : Vec U64} {xs : Slice PacketDescriptor}

theorem refill_refines {d : Vec U64} (fixed : Fixed s q xs) (node : U64)
    (wrap : (t+1) % s.count = 0) (i : Usize) (h : Progress s t d i.val) :
    Refilled s t node (round_robin.refill_loop q d xs node q.len i) := by
  rw [round_robin.refill_loop]
  simp only [UScalar.lt_equiv]
  split
  case isFalse =>
    rename_i stop
    exact .inl ⟨d, rfl, h.done (by rw [← fixed.count]; omega)⟩
  case isTrue =>
    rename_i lt
    have inside := lt.trans_eq fixed.count
    have width : i.val < d.len.val := inside.trans_eq h.width.symm
    obtain ⟨j, add, step, _, _⟩ := cursor_step i q.len lt
    obtain ⟨o, search, found⟩ := head_refines xs q.len i lt
    rw [fixed.heads] at found
    rw [search, bind_ok]
    cases o with
    | none =>
      change s.head i.val = none at found
      have same : balance s (t+1) i.val = balance s t i.val := by simp [balance, found]
      simp only [add, bind_ok]
      exact refill_refines fixed node wrap j (by rw [step]; exact h.keep same)
    | some rank =>
      obtain ⟨x, pos, head⟩ := found
      obtain ⟨credit, get, amount⟩ := word d i width
      rw [h.atClass i.val inside, ite_eq_right (Nat.lt_irrefl _)] at amount
      have grantEq := after_wrap wrap head
      rw [grant, amount] at grantEq
      simp only [packet] at grantEq
      simp only [Vec.index_slice_index, get, bind_ok, Slice.index_usize, Slice.getElem?_Usize_eq,
        pos, add]
      split
      case isFalse =>
        rename_i enough
        change ¬ credit.val < x.size_bytes.val at enough
        simp only [enough, ↓reduceIte] at grantEq
        rw [← amount] at grantEq
        exact refill_refines fixed node wrap j (by rw [step]; exact h.keep grantEq)
      case isTrue =>
        rename_i short
        obtain ⟨quantum, read, value⟩ := word q i lt
        rw [fixed.quanta] at value
        change credit.val < x.size_bytes.val at short
        simp only [short, ↓reduceIte, value] at grantEq
        have check := U64.checked_add_bv_spec credit quantum
        cases sum : U64.checked_add credit quantum with
        | none =>
          rw [sum] at check
          change U64.max < credit.val + quantum.val at check
          rw [U64.max_eq] at check
          simp only [read, bind_ok, lift, sum, core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok]
          refine .inr ⟨d, rfl, ?_⟩
          intro fits
          have small := fits i.val inside
          omega
        | some more =>
          rw [sum] at check
          have paid : more.val = balance s (t+1) i.val := check.2.1.trans grantEq.symm
          simp only [read, bind_ok, lift, sum, core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry.branch, Vec.index_mut_slice_index,
            Vec.index_mut_usize, bind_tc_ok, uncurry, get]
          exact refill_refines fixed node wrap j (d := d.set i more)
            (by rw [step]; exact h.write inside paid)
termination_by q.len.val - i.val
decreasing_by all_goals omega

end RoundProof.Drr
