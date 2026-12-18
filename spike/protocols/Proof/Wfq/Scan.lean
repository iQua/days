import Proof.Wfq.Fluid
import Proof.Wfq.Iter

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar

def first (xs : List Class) : Option Rat := (xs.map Prod.fst).min?

def least : Option Rat → Option Rat → Option Rat
  | none, y => y
  | some x, none => some x
  | some x, some y => some (min x y)

theorem least_step (x : Rat) (old rest : Option Rat) :
    least (some (old.elim x (min x))) rest = least old (some (rest.elim x (min x))) := by
  cases old <;> cases rest <;> simp [least, min_comm, min_left_comm]

theorem first_cons (x : Class) (xs : List Class) :
    first (x :: xs) = some ((first xs).elim x.1 (min x.1)) := by
  exact List.min?_cons

/-- The complete inner scan includes exactly the classes still fluidly
    backlogged and takes the smallest such finish, independent of order. -/
theorem scan (it : Zip) (v : Rat) (weight : Nat) (old : Option Rat) :
    wfq_advance_virtual_time_loop0_loop0 it v weight old =
      ok (weight + total (active v (pairs it)), least old (first (active v (pairs it)))) := by
  generalize hp : pairs it = xs
  induction xs generalizing it weight old with
  | nil =>
    obtain ⟨item, rest, step, tail⟩ := next_zip it
    unfold zipNext at step
    cases item with
    | some p => simp [hp] at tail
    | none =>
      rw [wfq_advance_virtual_time_loop0_loop0, step]
      cases old <;> simp [active, total, least, first]
  | cons x xs ih =>
    obtain ⟨item, rest, step, tail⟩ := next_zip it
    unfold zipNext at step
    cases item with
    | none => simp [hp] at tail
    | some pair =>
      obtain ⟨f,w⟩ := pair
      simp [hp] at tail
      obtain ⟨rfl, same⟩ := tail
      rw [wfq_advance_virtual_time_loop0_loop0, step]
      simp only [bind_ok, ratio_gt]
      by_cases live : v < f
      · simp [live, num_bigint.biguint.BigUint.Insts.CoreOpsArithAddAssignU64.add_assign,
          earlier, ih rest _ _ same.symm, active, total_cons, first_cons, least_step, Nat.add_assoc]
      · simp [live, ih rest _ _ same.symm, active]

end WfqProof
