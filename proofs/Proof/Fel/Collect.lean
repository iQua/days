import Proof.Fel.Pull

/-! # The export's loop over the occupied buckets, and its search for a repeated key

`into_sorted_with` reads the occupancy word bit by bit. It takes the largest bucket
first and reuses its buffer, then moves every other one behind it. -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

variable {H M : Type} {ops : Storage H M}

/-- `mask & (mask - 1)` clears the lowest set bit and no other. -/
theorem clear_lowest (n k : Nat) (hit : n.testBit k = true) (low : ∀ i < k, n.testBit i = false)
    (i : Nat) : (n &&& (n - 1)).testBit i = (n.testBit i && decide (i ≠ k)) := by
  have flat : n % 2^k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases h : j < k
    · simp [low j h]
    · simp [h]
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero flat
  have pos := Nat.two_pow_pos k
  have at' (j : Nat) : (2^k * m).testBit j = if j < k then false else m.testBit (j - k) := by
    have := Nat.testBit_two_pow_mul_add m pos j
    simpa using this
  have odd : m % 2 = 1 := by
    rw [at', ite_eq_right (Nat.lt_irrefl k), Nat.sub_self, Nat.testBit_zero] at hit
    exact of_decide_eq_true hit
  obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
  have less : 2^k * (2 * q + 1) - 1 = 2^k * (2 * q) + (2^k - 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [Nat.testBit_and, less, Nat.testBit_two_pow_mul_add _ (by omega : 2^k - 1 < 2^k), at']
  rcases Nat.lt_trichotomy i k with lt | rfl | gt
  · simp [lt]
  · simp [Nat.testBit_zero]
  · have ne : i ≠ k := by omega
    obtain ⟨j, eq⟩ : ∃ j, i - k = j + 1 := ⟨i - k - 1, by omega⟩
    simp [Nat.not_lt.mpr gt.le, ne, eq, Nat.testBit_succ, Nat.mul_div_right q (by decide : 0 < 2),
      show (2 * q + 1) / 2 = q by omega]

/-- The indices of the occupied buckets still to visit, in ascending order. -/
structure Todo (mask : U64) (todo : List Nat) : Prop where
  bits : ∀ i, i ∈ todo ↔ mask.bv.getLsbD i = true
  sorted : todo.Pairwise (· < ·)

theorem Todo.nil {mask : U64} (h : Todo mask []) : mask = 0#u64 := by
  apply (UScalar.eq_equiv_bv_eq mask 0#u64).mpr
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have no := mt (h.bits i).mpr (List.not_mem_nil)
  simpa using Bool.eq_false_iff.mpr no

/-- One step of the loop reads the head and leaves the tail. -/
theorem Todo.step (scan : BitScan ops) {mask : U64} {j : Nat} {todo : List Nat}
    (h : Todo mask (j :: todo)) :
    j < 64 ∧ mask ≠ 0#u64 ∧ ∃ n less, ops.trailing_zeros mask = ok n ∧
      (UScalar.cast .Usize n).val = j ∧ mask - 1#u64 = ok less ∧ Todo (mask &&& less) todo := by
  have set := (h.bits j).mp List.mem_cons_self
  have small := BitVec.lt_of_getLsbD set
  obtain ⟨first, tail⟩ := List.pairwise_cons.mp h.sorted
  have nz : mask ≠ 0#u64 := by
    rintro rfl
    simp at set
  have nonzero : mask.bv ≠ 0 := mt (UScalar.eq_equiv_bv_eq mask 0#u64).mpr nz
  obtain ⟨n, zeros, val⟩ := scan mask nz
  obtain ⟨here, least⟩ := ctz_first mask.bv nonzero
  have idx : n.val = j := by
    rw [val]
    refine Nat.le_antisymm (least j set) ?_
    rcases List.mem_cons.mp ((h.bits _).mpr here) with eq | mem
    · exact eq.ge
    · exact (first _ mem).le
  have cast : (UScalar.cast .Usize n).val = n.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .Usize n (by scalar_tac)
  have one : 1 ≤ mask.val := Nat.one_le_iff_ne_zero.mpr fun z => nz ((UScalar.eq_equiv ..).mpr z)
  obtain ⟨less, sub, eq⟩ := Protocols.success
    (U64.sub_spec (x := mask) (y := 1#u64) (by simpa using one))
  have minus : less.val = mask.val - 1 := by simp at eq; omega
  refine ⟨small, nz, n, less, zeros, cast.trans idx, sub, ⟨fun i => ?_, tail⟩⟩
  have bit : (mask &&& less).bv.getLsbD i = (mask.val &&& (mask.val - 1)).testBit i := by
    rw [← minus, ← UScalar.val_and]
    exact (BitVec.testBit_toNat _).symm
  have old (i : Nat) : mask.val.testBit i = mask.bv.getLsbD i := BitVec.testBit_toNat _
  rw [bit, clear_lowest mask.val j ((old j).trans set) (fun k lt => by
    rw [old]
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases List.mem_cons.mp ((h.bits k).mpr yes) with rfl | mem
    · exact Nat.lt_irrefl _ lt
    · exact Nat.lt_asymm lt (first k mem)), old, Bool.and_eq_true, decide_eq_true_eq, ← h.bits,
    List.mem_cons]
  constructor
  · intro mem
    exact ⟨.inr mem, (first i mem).ne'⟩
  · rintro ⟨rfl | mem, ne⟩
    · exact absurd rfl ne
    · exact mem

/-- The records of one bucket, in the order of its vector. -/
def records (a : Array (alloc.vec.Vec Raw) 64#usize) (i : Nat) : List Raw :=
  ((a.val[i]?).map fun v => v.val).getD []

theorem records_at (a : Array (alloc.vec.Vec Raw) 64#usize) {i : Nat} (h : i < a.val.length) :
    records a i = (a.val[i]).val := by
  simp [records, List.getElem?_eq_getElem h]

theorem records_buffer (m : Mark) (r : Radix H M) (i : Nat) :
    buffer m r i = (records r.buckets i).map (project m) := by
  unfold buffer records
  cases r.buckets.val[i]? <;> rfl

theorem records_set (a : Array (alloc.vec.Vec Raw) 64#usize) (b : Usize) (range : b.val < 64)
    (v : alloc.vec.Vec Raw) (i : Nat) :
    records (a.set b v) i = if i = b.val then v.val else records a i := by
  have bound : b.val < a.val.length := by simpa using range
  by_cases same : i = b.val
  · subst i
    simp [records, Array.set_val_eq, List.getElem?_set_self bound]
  · simp [records, Array.set_val_eq, List.getElem?_set_ne (Ne.symm same), same]

theorem append_ok (v w : alloc.vec.Vec Raw) (room : v.val.length + w.val.length ≤ Usize.max) :
    ∃ out, RustTime.alloc.vec.Vec.append alloc.alloc.Global v w =
      ok (out, alloc.vec.Vec.new Raw) ∧ out.val = v.val ++ w.val := by
  have fits : (v.val ++ w.val).length ≤ Usize.max := by simpa using room
  refine ⟨⟨Slice.from _ fits⟩, ?_, ?_⟩
  · simp only [RustTime.alloc.vec.Vec.append, sliceOf, dite_eq_left fits, bind_ok]
  · exact Slice.from_val _ fits

/-- The number of records in the listed buckets. -/
def remaining (a : Array (alloc.vec.Vec Raw) 64#usize) (todo : List Nat) : Nat :=
  (todo.flatMap (records a)).length

/-- The largest bucket so far, or 64 for none. -/
def Largest (a : Array (alloc.vec.Vec Raw) 64#usize) (all : List Nat) (b len : Usize) : Prop :=
  (b.val = 64 ∧ len.val = 0) ∨ (b.val < 64 ∧ b.val ∈ all ∧ len.val = (records a b.val).length)

theorem count_buckets (scan : BitScan ops) (a : Array (alloc.vec.Vec Raw) 64#usize)
    (all : List Nat) (todo : List Nat) :
    ∀ (mask : U64) (sum b len : Usize), Todo mask todo → (∀ i ∈ todo, i ∈ all) →
      sum.val + remaining a todo ≤ Usize.max → Largest a all b len → len.val ≤ sum.val →
      ∃ sum' b' len', fel.RadixFutureEvents.into_sorted_with_loop0 ops a sum b len mask =
          ok (sum', b', len') ∧
        sum'.val = sum.val + remaining a todo ∧ Largest a all b' len' ∧ len'.val ≤ sum'.val := by
  induction todo with
  | nil =>
    intro mask sum b len left _ _ largest le
    refine ⟨sum, b, len, ?_, by simp [remaining], largest, le⟩
    rw [fel.RadixFutureEvents.into_sorted_with_loop0.eq_1]
    simp [left.nil]
  | cons j todo ih =>
    intro mask sum b len left inside room largest le
    obtain ⟨small, nz, n, less, zeros, cast, sub, rest⟩ := left.step scan
    obtain ⟨k, named⟩ : ∃ k, UScalar.cast .Usize n = k := ⟨_, rfl⟩
    rw [named] at cast
    subst cast
    have bound : k.val < a.val.length := by simpa using small
    obtain ⟨w, get, eq⟩ := Protocols.success
      (Array.index_usize_spec a k (by simpa using small))
    have here : w.val = records a k.val := by rw [records_at a bound, eq]
    have size : (alloc.vec.Vec.len w).val = (records a k.val).length := by
      rw [← here]; exact alloc.vec.Vec.len_val w
    have split : remaining a (k.val :: todo) = (records a k.val).length + remaining a todo := by
      simp [remaining]
    obtain ⟨next, add, val⟩ := Protocols.success (Usize.add_spec (x := sum)
      (y := alloc.vec.Vec.len w) (by omega))
    have more := fun i mem => inside i (List.mem_cons_of_mem _ mem)
    rw [fel.RadixFutureEvents.into_sorted_with_loop0.eq_1]
    by_cases big : alloc.vec.Vec.len w > len
    · obtain ⟨s, b', l, run, done, large, le'⟩ := ih (mask &&& less) next k
        (alloc.vec.Vec.len w) rest more (by omega)
        (.inr ⟨small, inside _ List.mem_cons_self, size⟩) (by omega)
      refine ⟨s, b', l, ?_, by omega, large, le'⟩
      simp only [bne_iff_ne, ne_eq, nz, not_false_eq_true, ↓reduceIte, zeros, lift, bind_ok, named,
        sub, get, add, big]
      exact run
    · obtain ⟨s, b', l, run, done, large, le'⟩ := ih (mask &&& less) next b len rest more
        (by omega) largest (by omega)
      refine ⟨s, b', l, ?_, by omega, large, le'⟩
      simp only [bne_iff_ne, ne_eq, nz, not_false_eq_true, ↓reduceIte, zeros, lift, bind_ok, named,
        sub, get, add, big]
      exact run

/-- Moves every remaining bucket behind the vector, in the order of the word. -/
theorem append_buckets (scan : BitScan ops) (todo : List Nat) :
    ∀ (a : Array (alloc.vec.Vec Raw) 64#usize) (v : alloc.vec.Vec Raw) (mask : U64),
      Todo mask todo → v.val.length + remaining a todo ≤ Usize.max →
      ∃ out, fel.RadixFutureEvents.into_sorted_with_loop1 ops a v mask = ok out ∧
        out.val = v.val ++ todo.flatMap (records a) := by
  induction todo with
  | nil =>
    intro a v mask left _
    refine ⟨v, ?_, by simp⟩
    rw [fel.RadixFutureEvents.into_sorted_with_loop1.eq_1]
    simp [left.nil]
  | cons j todo ih =>
    intro a v mask left room
    obtain ⟨small, nz, n, less, zeros, cast, sub, rest⟩ := left.step scan
    obtain ⟨k, named⟩ : ∃ k, UScalar.cast .Usize n = k := ⟨_, rfl⟩
    rw [named] at cast
    subst cast
    have bound : k.val < a.val.length := by simpa using small
    obtain ⟨⟨_,_⟩, get, rfl, rfl⟩ := Protocols.success
      (Array.index_mut_usize_spec a k (by simpa using small))
    have here := records_at a bound
    have split : remaining a (k.val :: todo) = (records a k.val).length + remaining a todo := by
      simp [remaining]
    obtain ⟨w, join, joined⟩ := append_ok v (a.val[k.val]) (by rw [← here]; omega)
    have later : todo.flatMap (records (a.set k (alloc.vec.Vec.new Raw))) =
        todo.flatMap (records a) := by
      apply List.flatMap_congr
      intro i mem
      rw [records_set a k small,
        ite_eq_right ((List.pairwise_cons.mp left.sorted).1 i mem).ne']
    obtain ⟨out, run, eq⟩ := ih (a.set k (alloc.vec.Vec.new Raw)) w _ rest
      (by rw [remaining, later, joined, List.length_append, ← here]; unfold remaining at split room; omega)
    refine ⟨out, ?_, ?_⟩
    · rw [fel.RadixFutureEvents.into_sorted_with_loop1.eq_1]
      simp only [bne_iff_ne, ne_eq, nz, not_false_eq_true, ↓reduceIte, zeros, lift, bind_ok, named,
        sub, get, detach, uncurry]
      erw [join]
      simp only [bind_ok, uncurry]
      exact run
    · rw [eq, later, joined, ← here]
      simp

abbrev Sorter (T : Type) := core.ops.function.FnOnce T (alloc.vec.Vec Raw) (alloc.vec.Vec Raw)

/-- The library sort: the same records, with keys that never decrease. -/
def Sorts {T : Type} (sort : Sorter T) (env : T) : Prop :=
  ∀ v : alloc.vec.Vec Raw, ∃ out, sort.call_once env v = ok out ∧ out.val.Perm v.val ∧
    out.val.Pairwise fun a b => key a.key ≤ key b.key

/-- No two neighbours are equal, so the search ends with the whole list. -/
private theorem search_loop (v : alloc.vec.Vec Raw)
    (distinct : v.val.Pairwise fun a b => key a.key ≠ key b.key) (n : Nat) :
    ∀ next : Usize, v.val.length - next.val = n → 1 ≤ next.val →
      fel.sorted_loop v next = ok (.Ok v) := by
  induction n with
  | zero =>
    intro next left _
    have done : ¬ next < alloc.vec.Vec.len v := by
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega
    rw [fel.sorted_loop.eq_1, ite_eq_right done]
  | succ n ih =>
    intro next left one
    have inside : next.val < v.val.length := by omega
    have guard : next < alloc.vec.Vec.len v := by
      simpa only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length] using inside
    have cap := v.property
    obtain ⟨before, sub, eq⟩ := Protocols.success
      (Usize.sub_spec (x := next) (y := 1#usize) (by simpa using one))
    have prior : before.val = next.val - 1 := by simp at eq; omega
    obtain ⟨_, left', rfl⟩ := Protocols.success
      (alloc.vec.Vec.index_usize_spec v before (by simp; omega))
    obtain ⟨_, right', rfl⟩ := Protocols.success (alloc.vec.Vec.index_usize_spec v next inside)
    have ne := List.pairwise_iff_getElem.mp distinct before.val next.val (by omega) inside (by omega)
    obtain ⟨later, step, val⟩ := Protocols.success
      (Usize.add_spec (x := next) (y := 1#usize) (by simp; omega))
    have inc : later.val = next.val + 1 := by simpa using val
    rw [fel.sorted_loop.eq_1]
    simp [guard, sub, left', right', key_eq_refines, ne, step, ih later (by omega) (by omega)]

/-- Sorting distinct keys gives a strictly ordered export, and the search accepts it. -/
theorem sorted {T : Type} {sort : Sorter T} {env : T}
    (order : Sorts sort env) (v : alloc.vec.Vec Raw) (distinct : (keys v.val).Nodup) :
    ∃ out, fel.sorted sort v env = ok (.Ok out) ∧ out.val.Perm v.val ∧
      out.val.Pairwise fun a b => key a.key ≤ key b.key := by
  obtain ⟨out, run, perm, le⟩ := order v
  have apart : out.val.Pairwise fun a b => key a.key ≠ key b.key :=
    List.pairwise_map.mp ((perm.map fun a : Raw => key a.key).nodup_iff.mpr distinct)
  refine ⟨out, ?_, perm, le⟩
  simp only [fel.sorted, run, bind_ok]
  exact search_loop out apart _ 1#usize rfl le_rfl

end FelProof.Live
