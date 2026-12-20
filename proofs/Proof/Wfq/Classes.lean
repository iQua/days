import Proof.Wfq.Frontier

/-! The class index remains in range on either supported pointer width.
The physical idle test reads counts, including the packet in service. -/

namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics
open alloc.vec

theorem cast_size (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have h : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with p | p <;> simp [p, U32.max_eq, U64.max_eq]
  have : U64.max + 1 = 2 ^ UScalarTy.U64.numBits := by simp [U64.max_eq]
  have bound : x.val ≤ Usize.max := by scalar_tac
  omega

theorem modulo (flow : FlowId) {n : Usize} (pos : 0 < n.val) :
    ∃ r, flow % UScalar.cast .U64 n = ok r ∧
      (UScalar.cast .Usize r).val = flow.val % n.val := by
  obtain ⟨r, run, val⟩ := Protocols.success (U64.rem_spec flow (y := UScalar.cast .U64 n)
    (by rw [cast_size]; omega))
  rw [cast_size] at val
  refine ⟨r, run, ?_⟩
  rw [← val]
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have size : 2 ^ UScalarTy.Usize.numBits = Usize.max + 1 := by
    have h1 : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.pow_pos (by decide)
    rw [Usize.max_def, Usize.numBits_def]
    omega
  have := Nat.mod_lt flow.val pos
  have bound : n.val ≤ Usize.max := by scalar_tac
  omega

theorem class_refines (flow : FlowId) {n : Usize} (pos : 0 < n.val) :
    ∃ i, scheduler_class flow n = ok (some i) ∧ i.val = flow.val % n.val ∧ i.val < n.val := by
  obtain ⟨r, run, val⟩ := modulo flow pos
  have nz : n ≠ 0#usize := by intro h; simp [h] at pos
  refine ⟨_, ?_, val, val.trans_lt (Nat.mod_lt _ pos)⟩
  simp [scheduler_class, nz, lift, run]

theorem index {α : Type} {v : Vec α} {i : Usize} {x : α}
    (eq : v.val[i.val]? = some x) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [Vec.index_slice_index]
  simp [Vec.index_usize, eq]

theorem index_mut {α : Type} {v : Vec α} {i : Usize} {x : α}
    (eq : v.val[i.val]? = some x) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, v.set i) := by
  rw [Vec.index_mut_slice_index]
  simp [Vec.index_mut_usize, Vec.index_usize, eq]

private theorem idle_loop (xs : Slice U64) (i : Usize) :
    wfq.idle_loop xs i = ok (((xs.val.drop i.val).map UScalar.val).all (· = 0)) := by
  rw [wfq.idle_loop.eq_def]
  simp only [UScalar.lt_equiv, Slice.len_val, Slice.length]
  split
  case isFalse =>
    rename_i h
    simp [List.drop_eq_nil_of_le (le_of_not_gt h)]
  case isTrue =>
    rename_i h
    have atI : xs.val[i.val]? = some xs.val[i.val] := List.getElem?_eq_getElem h
    simp only [read_slice atI, bind_ok, List.drop_eq_getElem_cons h, List.map_cons,
      List.all_cons, bne_iff_ne]
    by_cases zero : xs.val[i.val] = 0#u64
    · obtain ⟨j, add, inc⟩ := increment h
      have run := idle_loop xs j
      rw [inc] at run
      simpa [zero, add] using run
    · have nonzero : xs.val[i.val].val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      simp [zero, nonzero]
termination_by xs.val.length - i.val
decreasing_by omega

theorem idle_refines (xs : Vec U64) :
    wfq.idle xs.deref = ok ((xs.val.map UScalar.val).all (· = 0)) := by
  simpa [wfq.idle, Vec.deref] using idle_loop xs.deref 0#usize

variable {A T : Type} {a : wfq.Arithmetic A Q Nat} {table : wfq.Tags T Q} {get : Lookup T}

theorem initial_refines (ex : Exact a) (map : Table table get) (ws : Vec U64) :
    ∃ s, wfq.initial a table ws = ok s ∧
      port get s [] none = WfqSpec.fresh (ws.val.map UScalar.val) ∧
      (0 < ws.val.length → (∀ w ∈ ws.val, 0 < w.val) → Valid s) := by
  obtain ⟨z, zero, gz, zv⟩ := ex.zero
  obtain ⟨fs, make, fill⟩ := ex.repeated z ws.len
  obtain ⟨counts, init, all, _⟩ := Protocols.success
    (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 ws.len rfl)
  obtain ⟨t, empty, lookup⟩ := map.empty
  simp only [wfq.initial, zero, bind_ok, make, init, empty, ok.injEq, exists_eq_left']
  refine ⟨?_, ?_⟩
  · have noTags : tags get t = fun _ => none := by funext i; simp [tags, lookup]
    simp [port, weights, clock, WfqSpec.fresh, Wfq.initial, noTags, fill, all, zv]
  · intro classes positive
    refine ⟨classes, positive, ?_, ?_, gz, ?_⟩
    · simp [fill]
    · simp [all]
    · intro x hx
      have eq : x = z := (List.mem_replicate.mp (fill ▸ hx)).2
      exact eq ▸ gz

/-- Service demand is length in bits divided by the actual class weight. -/
theorem stamp_refines (ex : Exact a) {v prev : Q} (time : Good v) (old : Good prev)
    (bytes w : U64) (pos : 0 < w.val) :
    Represents (wfq.stamp a v prev bytes w)
      ((if rat v < rat prev then rat prev else rat v) + (((bytes.val * 8 : Nat) : Rat) / w.val)) := by
  obtain ⟨service, run, gs, sv⟩ := ex.fraction bytes 8#u64 w pos
  rw [wfq.stamp, run]
  simp only [bind_ok, ex.less time old, decide_eq_true_eq]
  split
  · rw [← show rat service = (((bytes.val * 8 : Nat) : Rat) / w.val) from sv]
    exact ex.add old gs
  · rw [← show rat service = (((bytes.val * 8 : Nat) : Rat) / w.val) from sv]
    exact ex.add time gs

end WfqProof
