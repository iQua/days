import Proof.Endpoints.KeyRoce
import Proof.Endpoints.RankSpec
import Proof.Words

namespace RankProof

open Aeneas Aeneas.Std Result alloc.vec
open RustEndpoints.scenario.compile RustEndpoints.scenario.compile.roce_keys
open KeyProof (roceWords roce_cmp roce_eq roceWords_injective list_before)
open scoped Classical

private theorem intern_at (recorded : Vec RoceTrafficKey) (key : RoceTrafficKey)
    (room : key ∉ recorded.val → recorded.length < Usize.max)
    (i : Usize) (bound : i.val ≤ recorded.length)
    (seen : ∀ j : Nat, j < i.val → recorded.val[j]? ≠ some key) :
    ∃ slot out, intern_loop recorded key i = ok (slot, out) ∧
      RankSpec.Interned recorded.val key out.val slot.val := by
  rw [intern_loop.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val]
  by_cases lt : i.val < recorded.length
  · obtain ⟨_, read, rfl⟩ := Protocols.success (Vec.index_usize_spec recorded i lt)
    simp only [lt, ↓reduceIte, Vec.index_slice_index, read, bind_ok, roce_eq, decide_eq_true_eq]
    have at_i := List.getElem?_eq_getElem (l := recorded.val) lt
    by_cases found : recorded.val[i.val] = key
    · rw [ite_eq_left found]
      rw [found] at at_i
      exact ⟨i, recorded, rfl, at_i, fun _ _ h => h, fun _ => rfl,
        fun fresh => (fresh (List.mem_iff_getElem?.mpr ⟨_, at_i⟩)).elim⟩
    · obtain ⟨next, add, index⟩ := Protocols.success
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change next.val = i.val + 1 at index
      rw [ite_eq_right found, add, bind_ok]
      apply intern_at recorded key room next (by omega)
      intro j hj
      by_cases equal : j = i.val
      · simpa [equal, at_i] using found
      · exact seen j (by omega)
  · rw [ite_eq_right lt]
    have last : i.val = recorded.val.length := Nat.le_antisymm bound (Nat.ge_of_not_lt lt)
    have fresh : key ∉ recorded.val := by
      intro mem
      obtain ⟨j, at_j⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp at_j
      exact seen j (by omega) at_j
    obtain ⟨out, push, appended⟩ := Protocols.success (Vec.push_spec recorded key (room fresh))
    rw [push, bind_ok]
    refine ⟨i, out, rfl, ?_, ?_, fun h => (fresh h).elim, fun _ => appended⟩
    · rw [appended, last, List.getElem?_concat_length]
    · intro j k h
      obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp h
      rw [appended, List.getElem?_append_left hj, h]
termination_by recorded.length - i.val
decreasing_by omega

/-- Only a new key needs space for an additional vector element. -/
theorem intern_refines (recorded : Vec RoceTrafficKey) (key : RoceTrafficKey)
    (room : key ∉ recorded.val → recorded.length < Usize.max) :
    ∃ slot out, intern recorded key = ok (slot, out) ∧
      RankSpec.Interned recorded.val key out.val slot.val :=
  intern_at recorded key room 0#usize (Nat.zero_le _) (by simp)

/-- Order as observed by Rust's sort and binary search. -/
def NativeLE (a b : RoceTrafficKey) : Prop :=
  RoceTrafficKey.Insts.CoreCmpOrd.cmp a b = ok .lt ∨
  RoceTrafficKey.Insts.CoreCmpOrd.cmp a b = ok .eq

def NativeNe (a b : RoceTrafficKey) : Prop :=
  RoceTrafficKey.Insts.CoreCmpPartialEqRoceTrafficKey.eq a b = ok false

/-- Standard-library operations only. Dedup retains all values in a subsequence
without adjacent ties. Search need only find an equal comparison for a present key. -/
structure Library {T : Type} (ops : TableOps T) (state : T) : Prop where
  sort : ∀ xs : Slice RoceTrafficKey, ∃ ys, ops.sort state xs = ok ys ∧
    ys.val.Perm xs.val ∧ ys.val.Pairwise NativeLE
  dedup : ∀ xs : Vec RoceTrafficKey, xs.val.Pairwise NativeLE →
    ∃ ys, ops.dedup state xs = ok ys ∧ ys.val.Sublist xs.val ∧
      ys.val.IsChain NativeNe ∧ xs.val ⊆ ys.val
  search : ∀ (xs : Slice RoceTrafficKey) (k : RoceTrafficKey),
    xs.val.Pairwise NativeLE → k ∈ xs.val →
    ∃ j v, ops.search state xs k = ok (some j) ∧ xs.val[j.val]? = some v ∧
      RoceTrafficKey.Insts.CoreCmpOrd.cmp v k = ok .eq

private theorem strict_order {ys : List RoceTrafficKey}
    (ordered : ys.Pairwise NativeLE) (adjacent : ys.IsChain NativeNe) : KeyProof.Canonical ys := by
  unfold KeyProof.Canonical
  rw [← List.pairwise_map (R := fun a b => a < b), ← List.isChain_iff_pairwise,
    List.isChain_map, List.isChain_iff_getElem]
  intro i hi
  have ord := ordered.isChain.getElem i hi
  have ne := adjacent.getElem i hi
  simp only [NativeLE, roce_cmp, ok.injEq, list_before, Std.compare_eq_iff_eq] at ord
  simp only [NativeNe, roce_eq, ok.injEq, decide_eq_false_iff_not] at ne
  exact ord.resolve_right fun eq => ne (roceWords_injective eq)

private theorem dense_at {α : Type} {words : α → List Nat} {ys : List α}
    {i : Nat} {k : α} (ordered : ys.Pairwise (fun a b => words a < words b))
    (found : ys[i]? = some k) : i = RankSpec.denseRank words ys k := by
  unfold RankSpec.denseRank
  induction ys generalizing i with
  | nil => simp at found
  | cons a ys ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp ordered
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst a
      rw [List.filter_eq_nil_iff.mpr, List.length_nil]
      intro b hb
      simp only [decide_eq_true_eq]
      rcases List.mem_cons.mp hb with rfl | mem
      · exact List.lt_irrefl _
      · exact Std.Asymm.asymm _ _ (first b mem)
    | succ i =>
      rw [List.getElem?_cons_succ] at found
      have earlier := first k (List.mem_iff_getElem?.mpr ⟨i, found⟩)
      simp only [List.filter_cons, earlier, decide_true, ↓reduceIte, List.length_cons,
        ih rest found]


variable {T : Type} {ops : TableOps T} {state : T}

theorem deref_val {α : Type} (v : Vec α) : v.deref.val = v.val := by
  rw [Vec.deref, Slice.from_val]

private theorem ranks_at (lib : Library ops state)
    (recorded : Slice RoceTrafficKey) (sorted : Vec RoceTrafficKey)
    (ord : sorted.val.Pairwise NativeLE)
    (table : RankSpec.Canonical roceWords recorded.val sorted.val)
    (rank : Vec U64) (bound : rank.length ≤ recorded.length)
    (known : ∀ (i : Nat) k, i < rank.length → recorded.val[i]? = some k →
      ∃ j : Nat, (rank.val.map (·.val))[i]? = some j ∧ sorted.val[j]? = some k) :
    ∃ out, ranks_loop ops state recorded sorted rank = ok out ∧
      RankSpec.Ranking roceWords recorded.val sorted.val (out.val.map (·.val)) := by
  rw [ranks_loop.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val, Slice.len_val]
  by_cases lt : rank.length < recorded.length
  · have idx : rank.len.val < recorded.length := by rwa [Vec.len_val]
    obtain ⟨k, read, key⟩ := Protocols.success (Slice.index_usize_spec recorded rank.len idx)
    have found : recorded.val[rank.length]? = some k := by
      rw [← Vec.len_val, List.getElem?_eq_getElem idx, key]
    have mem := List.mem_iff_getElem?.mpr ⟨_, found⟩
    obtain ⟨j, v, search, slot, equal⟩ := lib.search sorted.deref k
      (by rwa [deref_val]) (by rw [deref_val]; exact (table.same k).mpr mem)
    simp only [roce_cmp, ok.injEq, Std.compare_eq_iff_eq] at equal
    rw [deref_val, roceWords_injective equal] at slot
    have cast := UScalar.cast_val_mod_pow_greater_numBits_eq .U64 j
      (by rcases System.Platform.numBits_eq with h|h <;> simp [UScalarTy.numBits, h])
    obtain ⟨next, push, appended⟩ := Protocols.success
      (Vec.push_spec rank (UScalar.cast .U64 j) (by scalar_tac))
    have len : next.length = rank.length + 1 := by
      change next.val.length = rank.val.length + 1
      simp [appended]
    simp only [lt, ↓reduceIte, read, bind_ok, search, core.option.Option.expect,
      ofOption, lift, push]
    apply ranks_at lib recorded sorted ord table next (by omega)
    intro i key hi at_i
    rw [appended, List.map_append, List.map_singleton, cast]
    by_cases old : i < rank.length
    · rw [List.getElem?_append_left (by simpa using old)]
      exact known i key old at_i
    · have eq : i = rank.length := by omega
      subst i
      rw [found, Option.some.injEq] at at_i
      subst key
      refine ⟨j.val, ?_, slot⟩
      have size : (rank.val.map (·.val)).length = rank.length := List.length_map _
      rw [← size, List.getElem?_concat_length]
  · have size : rank.length = recorded.length := Nat.le_antisymm bound (Nat.ge_of_not_lt lt)
    rw [ite_eq_right lt]
    refine ⟨rank, rfl, table, ?_, ?_⟩
    · rw [List.length_map]
      exact size
    · intro i k found
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp found
      obtain ⟨j, value, at_j⟩ := known i k (size.symm ▸ hi) found
      exact ⟨j, value, at_j, dense_at table.ordered at_j⟩
termination_by recorded.length - rank.length
decreasing_by omega

/-- Cloning the table preserves the optional PLB values inside the box. -/
private theorem clone_key (r : RoceTrafficKey) :
    RoceTrafficKey.Insts.CoreCloneClone.clone r = ok r := by
  have option (p : Option PlbKey) :
      RustEndpoints.core.option.Option.Insts.CoreCloneClone.clone PlbKey.Insts.CoreCloneClone p = ok p := by
    cases p <;> simp [RustEndpoints.core.option.Option.Insts.CoreCloneClone.clone,
      PlbKey.Insts.CoreCloneClone.clone, RustEndpoints.days_executor.plb.PlbConfig.Insts.CoreCloneClone.clone]
  have controller : RoceControlKey.Insts.CoreCloneClone.clone r.control = ok r.control := by
    cases r.control <;> simp [RoceControlKey.Insts.CoreCloneClone.clone, SwiftTrafficKey.Insts.CoreCloneClone.clone,
      DcqcnTrafficKey.Insts.CoreCloneClone.clone, HpccTrafficKey.Insts.CoreCloneClone.clone,
      nscc.NsccTrafficKey.Insts.CoreCloneClone.clone, FalconKey.Insts.CoreCloneClone.clone,
      falcon.FalconTrafficKey.Insts.CoreCloneClone.clone,
      RustEndpoints.days_executor.falcon.FalconConfig.Insts.CoreCloneClone.clone, option,
      core.clone.impls.CloneU64.clone, core.clone.impls.CloneU32.clone, core.clone.impls.CloneU8.clone, lift]
  simp [RoceTrafficKey.Insts.CoreCloneClone.clone, controller, RoceRecoveryKey.Insts.CoreCloneClone.clone,
    KeyFlag.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, lift]

/-- Build the table and all dense ranks, including repeated recorded keys. -/
theorem ranks_refines (lib : Library ops state) (recorded : Slice RoceTrafficKey) :
    ∃ sorted rank, ranks ops state recorded = ok (sorted, rank) ∧
      RankSpec.Ranking roceWords recorded.val sorted.val (rank.val.map (·.val)) := by
  obtain ⟨copy, copy_run, same⟩ := Protocols.success
    (alloc.slice.Slice.to_vec_spec RoceTrafficKey.Insts.CoreCloneClone recorded (fun k _ => clone_key k))
  obtain ⟨ordered, sort_run, perm, ord⟩ := lib.sort copy.slice
  obtain ⟨sorted, dedup_run, sub, adjacent, keeps⟩ := lib.dedup ⟨ordered⟩ ord
  have native := ord.sublist sub
  have table : RankSpec.Canonical roceWords recorded.val sorted.val := by
    refine ⟨strict_order native adjacent, fun k => ?_⟩
    rw [same, ← perm.mem_iff]
    exact ⟨fun h => sub.subset h, fun h => keeps h⟩
  obtain ⟨rank, run, spec⟩ := ranks_at lib recorded sorted native table
    (Vec.with_capacity U64 recorded.len) (Nat.zero_le _) (by
      intro i k hi
      exact (Nat.not_lt_zero i hi).elim)
  refine ⟨sorted, rank, ?_, spec⟩
  simp only [ranks, copy_run, bind_ok, Vec.deref_mut, lift, uncurry, sort_run, dedup_run, run]

end RankProof
