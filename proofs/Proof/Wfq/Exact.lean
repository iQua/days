import Proof.Wfq.Model
import Mathlib.Algebra.Ring.Rat

/-! Concrete realizations of both library contracts. In particular these
laws need no hypothesis asserting that every natural fits a finite heap
of machine words. The TCB concerns the library's arithmetic values under
successful allocation, not its representation or a capacity bound. -/
namespace WfqProof

open Aeneas Aeneas.Std Result RustTime.scalar alloc.vec

/-- Interpret the library's normalized results. Calls requiring a nonzero
divisor or a nonnegative difference are proved safe before use. -/
def encode (q : Rat) : Q := ⟨q.num.toNat, q.den⟩

theorem encode_eq {q : Rat} (h : 0 ≤ q) : rat (encode q) = q := by
  have nonnegative := Rat.num_nonneg.mpr h
  have eq : (q.num.toNat : Rat) = q.num := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg nonnegative]
  change (q.num.toNat : Rat) / q.den = q
  rw [eq, Rat.num_div_den]

private theorem represents {q : Rat} (h : 0 ≤ q) : Represents (ok (encode q)) q :=
  ⟨_, rfl, q.den_pos, encode_eq h⟩

def arithmetic : wfq.Arithmetic Unit Q Nat where
  zero := ok (encode 0)
  copy := ok
  repeated x n := ok (Vec.from (List.replicate n.val x) (by simp; scalar_tac))
  fill v x := ok (Slice.from (List.replicate v.val.length x) (by simp))
  copy_slice v := ok ⟨v⟩
  fraction x y d := ok (encode (((x.val * y.val : Nat) : Rat) / d.val))
  less x y := ok (decide (rat x < rat y))
  equal x y := ok (decide (rat x = rat y))
  add x y := ok (encode (rat x + rat y))
  sub x y := ok (encode (rat x - rat y))
  mul x n := ok (encode (rat x * n))
  div x n := ok (encode (rat x / n))
  natural n := ok n.val
  increase n w := ok (n + w.val)

theorem arithmetic_exact : Exact arithmetic where
  zero := represents le_rfl
  copy _ := rfl
  repeated _ _ := ⟨_, rfl, by simp⟩
  fill _ _ := ⟨_, rfl, Slice.from_val _ _⟩
  copy_slice _ := ⟨_, rfl, rfl⟩
  fraction _ _ _ _ := represents (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  less _ _ := rfl
  equal _ _ := rfl
  add _ _ := represents (add_nonneg (nonneg _) (nonneg _))
  sub _ _ le := represents (sub_nonneg.mpr le)
  mul _ _ := represents (mul_nonneg (nonneg _) (Nat.cast_nonneg _))
  div _ _ := represents (div_nonneg (nonneg _) (Nat.cast_nonneg _))
  natural _ := ⟨_, rfl, rfl⟩
  increase _ _ := ⟨_, rfl, rfl⟩

abbrev Entries := Nat → Option Q

def entries : wfq.Tags Entries Q where
  empty := ok (fun _ => none)
  read t id := ok (t id.val)
  store t id tag := ok (t id.val, fun i => if i = id.val then some tag else t i)
  erase t id := ok (t id.val, fun i => if i = id.val then none else t i)

theorem table_exact : Table entries id where
  empty := ⟨_, rfl, fun _ => rfl⟩
  read _ _ := rfl
  store _ _ _ := ⟨_, rfl, fun _ => rfl⟩
  erase _ _ := ⟨_, rfl, fun _ => rfl⟩

end WfqProof
