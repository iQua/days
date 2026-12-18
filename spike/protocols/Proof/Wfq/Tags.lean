import Proof.Wfq.Representation

namespace WfqProof
open Aeneas.Std Result RustWfq

abbrev Tags := List (U64 × Rat)
abbrev Table := Std.HashMap Nat Rat

def Unique (xs : Tags) : Prop := (xs.map fun x => x.1.val).Nodup

def readTag (k : Nat) : Tags → Option Rat
  | [] => none
  | (i, v) :: xs => if i.val = k then some v else readTag k xs

def erased (k : Nat) (xs : Tags) : Tags := xs.filter fun x => x.1.val != k

def SameTags (xs : Tags) (ts : Table) : Prop := ∀ k, readTag k xs = ts.get? k

abbrev removeTag : Tags → U64 → Result (Option Rat × Tags) :=
  RustWfq.alloc.collections.btree.map.BTreeMap.remove
    alloc.alloc.Global.Insts.CoreAllocAllocatorClone
    (core.borrow.Borrow.Blanket event.PayloadId)
    event.PayloadId.Insts.CoreCmpOrd event.PayloadId.Insts.CoreCmpOrd

theorem remove_refines (xs : Tags) (k : U64) (uniq : Unique xs) :
    removeTag xs k = ok (readTag k.val xs, erased k.val xs) := by
  unfold removeTag RustWfq.alloc.collections.btree.map.BTreeMap.remove
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i, v⟩ := x
    rw [Unique, List.map_cons, List.nodup_cons] at uniq
    simp only [RustWfq.alloc.collections.btree.map.erase, core.borrow.Borrow.Blanket,
      core.borrow.Borrow.Blanket.borrow, event.PayloadId.Insts.CoreCmpOrd,
      event.PayloadId.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdU64.cmp,
      bind_ok, beq_iff_eq, Nat.compare_eq_eq, readTag]
    by_cases eq : i.val = k.val
    · have noMore : erased k.val xs = xs := by
        apply List.filter_eq_self.mpr
        intro a ha
        simp only [bne_iff_ne]
        intro clash
        exact uniq.1 (List.mem_map.mpr ⟨a, ha, clash.trans eq.symm⟩)
      simp [eq, erased]
      exact noMore.symm
    · have run := ih uniq.2
      simp [eq, erased, core.borrow.Borrow.Blanket, event.PayloadId.Insts.CoreCmpOrd] at run ⊢
      simp [run]

theorem unique_erased (k : Nat) (xs : Tags) (uniq : Unique xs) : Unique (erased k xs) := by
  exact List.Nodup.sublist (List.filter_sublist.map _) uniq

theorem read_erased (k i : Nat) (xs : Tags) :
    readTag i (erased k xs) = if k = i then none else readTag i xs := by
  induction xs with
  | nil => simp [erased, readTag]
  | cons x xs ih =>
    obtain ⟨j, v⟩ := x
    unfold erased at *
    by_cases eq : j.val = k
    · by_cases same : k = i
      · subst i
        simp [eq, ih]
      · simp [eq, same, ih, readTag]
    · by_cases same : k = i
      · subst i
        simp [eq, ih, readTag]
      · simp [eq, same, ih, readTag]

theorem same_erased (k : Nat) (xs : Tags) (ts : Table) (same : SameTags xs ts) :
    SameTags (erased k xs) (ts.erase k) := by
  intro i
  simp only [read_erased, Std.HashMap.get?_erase, beq_iff_eq, same i]

theorem miss_unchanged (k : Nat) (xs : Tags) (miss : readTag k xs = none) :
    erased k xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i, v⟩ := x
    by_cases eq : i.val = k
    · simp [readTag, eq] at miss
    · simp [readTag, eq] at miss
      have rest := ih miss
      simp [erased, eq] at rest ⊢
      exact rest

end WfqProof
