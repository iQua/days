import Proof.QueuePark.Decision

namespace QueueParkProof

open Aeneas Aeneas.Std Result
open RustQueuePark.image
open RustQueuePark.alloc.collections.btree.set (BTreeSet)

abbrev Rows := Aeneas.Std.Array (List Usize) 8#usize

def contents (rows : Rows) (priority : Nat) : List Nat :=
  ((rows.val[priority]?).getD []).map (·.val)

def Earlier (rows : Rows) (n : Nat) : Prop :=
  ∀ c x, x ∈ contents rows c → x < n

def append (rows : Rows) (priority : Nat) (pos : Usize) : Rows :=
  let row := (rows.val[priority]?).getD []
  Aeneas.Std.Array.from (rows.val.set priority (row ++ [pos]))
    (by rw [List.length_set, rows.property])

def advance (rows : Rows) (pos : Usize) (next : Rows → Result Rows) :
    Except Error (Option Nat) → Result Rows
  | .error e => fail e
  | .ok none => next rows
  | .ok (some priority) => next (append rows priority pos)

theorem contents_append (rows : Rows) (priority : Nat) (pos : Usize) (c : Nat)
    (valid : c < 8) :
    contents (append rows priority pos) c =
      contents rows c ++ (if priority = c then [pos.val] else []) := by
  have len : rows.val.length = 8 := rows.property
  simp only [contents, append, Aeneas.Std.Array.from_val, List.getElem?_set]
  by_cases same : priority = c
  · subst priority
    simp [len, valid]
  · simp [same]

theorem Earlier.append (rows : Rows) (priority : Nat) (pos : Usize)
    (prior : Earlier rows pos.val) : Earlier (QueueParkProof.append rows priority pos) (pos.val + 1) := by
  intro c x mem
  by_cases valid : c < 8
  · rw [contents_append rows priority pos c valid] at mem
    rcases List.mem_append.mp mem with old | new
    · exact Nat.lt_succ_of_lt (prior c x old)
    split at new
    · have eq := List.mem_singleton.mp new
      omega
    · contradiction
  · have len : (QueueParkProof.append rows priority pos).val.length = 8 :=
      (QueueParkProof.append rows priority pos).property
    simp [contents, List.getElem?_eq_none (show
      (QueueParkProof.append rows priority pos).val.length ≤ c by omega)] at mem

private theorem insert_last (xs : List Usize) (pos : Usize)
    (prior : ∀ x ∈ xs, x.val < pos.val) :
    BTreeSet.insert RustQueuePark.alloc.alloc.Global.Insts.CoreAllocAllocatorClone
      core.cmp.OrdUsize xs pos = ok (true, xs ++ [pos]) := by
  induction xs with
  | nil => rw [BTreeSet.insert]; rfl
  | cons x xs ih =>
    have lt := prior x (by simp)
    have rest := ih (fun y hy => prior y (List.mem_cons_of_mem _ hy))
    have cmp : core.cmp.OrdUsize.cmp pos x = ok .gt := by
      change ok (compare pos.val x.val) = _
      exact congrArg ok (Nat.compare_eq_gt.mpr lt)
    rw [BTreeSet.insert, cmp, bind_ok]
    simp only [rest, bind_ok, List.cons_append]
    rfl

theorem register (rows : Rows) (priority pos : Usize) (next : Rows → Result Rows)
    (prior : Earlier rows pos.val) :
    (do
      let (xs, back) ← rows.index_mut_usize priority
      let (_, row) ← BTreeSet.insert RustQueuePark.alloc.alloc.Global.Insts.CoreAllocAllocatorClone
        core.cmp.OrdUsize xs pos
      next (back row)) =
    (if priority.val < 8 then next (append rows priority.val pos) else fail .arrayOutOfBounds) := by
  have len : rows.val.length = 8 := rows.property
  simp only [Aeneas.Std.Array.index_mut_usize, Aeneas.Std.Array.index_usize,
    Aeneas.Std.Array.getElem?_Usize_eq]
  by_cases h : priority.val < rows.val.length
  · have hi : priority.val < 8 := len ▸ h
    have old : ∀ x ∈ rows.val[priority.val], x.val < pos.val := by
      intro x hx
      exact prior priority.val x.val (by
        simp only [contents, List.getElem?_eq_getElem h, Option.getD_some]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩)
    simp [insert_last _ pos old, hi, append, Aeneas.Std.Array.set]
  · have bad : ¬priority.val < 8 := by omega
    simp [bad]

end QueueParkProof
