import Proof.Endpoints.Funs
import Proof.Endpoints.Stride
import Proof.Words

namespace EndpointProof

open Aeneas Aeneas.Std Result alloc.vec RustEndpoints.topos.build.endpoints EndpointSpec

def names (ids : List Usize) : List Nat := ids.map (·.val)

def members (pairs : Vec (Usize × Usize)) : List Pair :=
  pairs.val.map fun p => (p.1.val, p.2.val)

private theorem read_host (order : Vec Usize) (i : Usize) (h : i.val < order.length) :
    order.index_usize i = ok order.val[i.val] := by
  obtain ⟨_, run, rfl⟩ := Protocols.success (Vec.index_usize_spec order i h)
  exact run

/-- A cursor one half-turn ahead advances modulo the full population. -/
private theorem advance (hosts target : Usize) (i : Nat)
    (pos : 0 < hosts.val) (atTarget : target.val = (i + hosts.val / 2) % hosts.val) :
    ∃ next, target + 1#usize = ok next ∧
      (if next = hosts then 0#usize else next).val =
        (i + 1 + hosts.val / 2) % hosts.val := by
  have lt : target.val < hosts.val := atTarget ▸ Nat.mod_lt _ pos
  obtain ⟨next, add, val⟩ := Protocols.success (Usize.add_spec (x := target) (y := 1#usize)
    (by scalar_tac))
  change next.val = target.val + 1 at val
  refine ⟨next, add, ?_⟩
  rw [Nat.add_right_comm i 1, ← Nat.mod_add_mod, ← atTarget, ← val]
  split
  · subst next
    rw [Nat.mod_self]
    rfl
  · rename_i ne
    rw [UScalar.eq_equiv] at ne
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem stride_loop (k n : Usize) (order : Vec Usize)
    (pairs : Vec (Usize × Usize)) (target : Usize)
    (size : order.length = n.val) (enough : k.val ≤ n.val)
    (upto : pairs.length ≤ k.val)
    (built : members pairs = stride (names order.val) pairs.length)
    (cursor : target.val = (pairs.length + n.val / 2) % n.val) :
    ∃ out, sample_loop0 k n order pairs target = ok out ∧
      members out = stride (names order.val) k.val := by
  rw [sample_loop0.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val]
  by_cases h : pairs.length < k.val
  · have src : pairs.len.val < order.length := by rw [Vec.len_val]; omega
    have dst : target.val < order.length := by rw [cursor, size]; exact Nat.mod_lt _ (by omega)
    obtain ⟨a, push, pa⟩ := Protocols.success (Vec.push_spec pairs
      (order.val[pairs.len.val], order.val[target.val]) (by
        have := order.len_ineq
        unfold Vec.length at *
        omega))
    obtain ⟨next, add, update⟩ := advance n target pairs.length (by omega) cursor
    have len : a.length = pairs.length + 1 := by simp [pa]
    have extend : members a = stride (names order.val) a.length := by
      have okIndex : pairs.length < (names order.val).length := by
        rw [names, List.length_map]
        exact (Vec.len_val pairs) ▸ src
      rw [len, stride_succ okIndex, ← built]
      simp only [members, pa, List.map_append, List.map_singleton, names, List.getElem_map,
        List.length_map, Vec.len_val, cursor, ← size, Vec.length]
    obtain ⟨out, run, done⟩ := stride_loop k n order a
      (if next = n then 0#usize else next) size enough (by omega) extend (by rw [len, update])
    refine ⟨out, ?_, done⟩
    simp only [h, ↓reduceIte, Vec.index_slice_index, read_host _ _ src, read_host _ _ dst,
      bind_ok, push, add]
    split <;> rename_i branch <;> simpa only [branch, ↓reduceIte] using run
  · exact ⟨pairs, by simp [h], by rw [built, show pairs.length = k.val by omega]⟩
termination_by k.val - pairs.length
decreasing_by omega

variable {State : Type} (draws : Draws State)

/-- For every permitted shuffle, the shipped sampler returns the exact stride prefix and
the state left by that shuffle. This includes a request for zero members. -/
theorem distinct_sources (ids : Slice Usize) (k : Usize) (s t : State) (order : Slice Usize)
    (unique : (names ids.val).Nodup) (two : 2 ≤ ids.length) (enough : k.val ≤ ids.length)
    (shuffle : draws.shuffle_hosts s ids = ok (t, order))
    (permutation : (names order.val).Perm (names ids.val)) :
    ∃ out, sample draws ids true s k = ok (.Ok out, t) ∧
      Distinct (names ids.val) (names order.val) k.val (members out) := by
  have size : order.length = ids.length := by
    simpa only [names, List.length_map] using permutation.length_eq
  obtain ⟨copy, copy_run, same⟩ := Protocols.success
    (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize ids (by intros; rfl))
  obtain ⟨half, div, half_val⟩ := Protocols.success
    (Usize.div_spec ids.len (y := 2#usize) (by decide))
  change half.val = ids.length / 2 at half_val
  obtain ⟨out, run, pattern⟩ := stride_loop k ids.len ⟨order⟩
    (Vec.with_capacity _ k) half size enough (Nat.zero_le _) rfl (by
      change half.val = (0 + ids.length / 2) % ids.length
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), half_val])
  refine ⟨out, ?_, ?_⟩
  · have h : ¬ids.len < 2#usize := fun lt => (Nat.not_lt.mpr two) ((UScalar.lt_equiv _ _).mp lt)
    have bound : ¬k > ids.len := fun lt => (Nat.not_lt.mpr enough) ((UScalar.lt_equiv _ _).mp lt)
    simp only [sample, h, bound, ↓reduceIte, copy_run, bind_ok, Vec.deref_mut,
      lift, uncurry, ← same, div, shuffle, run]
  · rw [pattern]
    apply distinct_stride unique permutation
    · simpa only [names, List.length_map] using two
    · simpa only [names, List.length_map] using enough

/-- An observed call to the two-index vendor operation, including its successor state. -/
def draw (s : State) (n i j : Nat) (t : State) : Prop :=
  ∃ size a b : Usize, size.val = n ∧ a.val = i ∧ b.val = j ∧
    draws.sample_pair s size = ok ((a, b), t)

/-- The vendor can return any two distinct positions in the input. -/
def pairContract (n : Usize) : Prop :=
  ∀ s, ∃ i j t, draws.sample_pair s n = ok ((i, j), t) ∧
    i.val < n.val ∧ j.val < n.val ∧ i.val ≠ j.val

private theorem read_id (ids : Slice Usize) (i : Usize) (h : i.val < ids.length) :
    ids.index_usize i = ok ids.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private theorem independent_loop (ids : Slice Usize) (k : Usize)
    (unique : (names ids.val).Nodup) (calls : pairContract draws ids.len)
    (s : State) (pairs : Vec (Usize × Usize)) :
    ∃ t out suffix,
      sample_loop1 draws ids s k ids.len pairs = ok (t, out) ∧
      members out = members pairs ++ suffix ∧
      Batch (names ids.val) (k.val - pairs.length) suffix ∧
      Samples (draw draws) (names ids.val) s suffix t := by
  rw [sample_loop1.eq_def]
  simp only [UScalar.lt_equiv, Vec.len_val]
  by_cases h : pairs.length < k.val
  · obtain ⟨i, j, t, call, hi, hj, ne⟩ := calls s
    rw [Slice.len_val] at hi hj
    have room : pairs.length < Usize.max := Nat.lt_of_lt_of_le h (by scalar_tac)
    obtain ⟨a, push, pa⟩ := Protocols.success (Vec.push_spec pairs
      (ids.val[i.val], ids.val[j.val]) room)
    have len : a.length = pairs.length + 1 := by simp [pa]
    obtain ⟨u, out, tail, run, contents, batch, rest⟩ :=
      independent_loop ids k unique calls t a
    have ix : (names ids.val)[i.val]? = some ids.val[i.val].val := by
      simp only [names, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have jx : (names ids.val)[j.val]? = some ids.val[j.val].val := by
      simp only [names, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some]
    refine ⟨u, out, (ids.val[i.val].val, ids.val[j.val].val) :: tail, ?_, ?_, ⟨?_, ?_⟩,
      .next ⟨ids.len, i, j, by simp [names], rfl, rfl, call⟩ ix jx rest⟩
    · simp only [h, ↓reduceIte, call, bind_ok, uncurry, read_id _ _ hi, read_id _ _ hj,
        push, run]
    · rw [contents]
      simp [members, pa]
    · rw [List.length_cons, batch.count]
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | mem
      · refine ⟨List.mem_iff_getElem?.mpr ⟨i.val, ix⟩, List.mem_iff_getElem?.mpr ⟨j.val, jx⟩, ?_⟩
        obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp ix
        obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp jx
        exact fun eq => ne (unique.getElem_inj.mp (ei.trans (eq.trans ej.symm)))
      · exact batch.valid p mem
  · exact ⟨s, pairs, [], by simp [h], by simp,
      ⟨by simp [Nat.sub_eq_zero_of_le (Nat.ge_of_not_lt h)], by simp⟩, .empty⟩
termination_by k.val - pairs.length
decreasing_by omega

/-- One draw per member, with no upper bound on reuse across *different* pairs. -/
theorem independent_pairs (ids : Slice Usize) (k : Usize) (s : State)
    (unique : (names ids.val).Nodup) (two : 2 ≤ ids.length) (calls : pairContract draws ids.len) :
    ∃ out t, sample draws ids false s k = ok (.Ok out, t) ∧
      Batch (names ids.val) k.val (members out) ∧
      Samples (draw draws) (names ids.val) s (members out) t := by
  obtain ⟨t, out, suffix, run, contents, batch, rest⟩ :=
    independent_loop draws ids k unique calls s (Vec.with_capacity _ k)
  change members out = suffix at contents
  refine ⟨out, t, ?_, contents.symm ▸ batch, contents.symm ▸ rest⟩
  have small : ¬ids.len < 2#usize := fun lt => (Nat.not_lt.mpr two) ((UScalar.lt_equiv _ _).mp lt)
  simp only [sample, small, ↓reduceIte, Bool.false_eq_true, run, bind_ok, uncurry]

def reason (n k : Usize) : Rejection → SampleError
  | .tooFewHosts => .TooFewHosts
  | .tooManySources => .TooManySources k n

/-- Both errors leave the generator untouched, regardless of vendor behavior. -/
theorem sample_refuses (ids : Slice Usize) (distinct : Bool) (k : Usize) (s : State)
    (why : Rejection) (rejected : refusal ids.length k.val distinct = some why) :
    sample draws ids distinct s k = ok (.Err (reason ids.len k why), s) := by
  unfold refusal at rejected
  split at rejected
  · rename_i small
    cases rejected
    have h : ids.len < 2#usize := (UScalar.lt_equiv _ _).mpr small
    simp only [sample, h, ↓reduceIte, reason]
  · rename_i two
    split at rejected
    · rename_i tooMany
      cases rejected
      obtain ⟨rfl, gt⟩ := Bool.and_eq_true_iff.mp tooMany
      have h : ¬ids.len < 2#usize := fun lt => two ((UScalar.lt_equiv _ _).mp lt)
      have bound : k > ids.len := (UScalar.lt_equiv _ _).mpr (of_decide_eq_true gt)
      simp only [sample, h, bound, ↓reduceIte, reason]
    · contradiction

/-- The complete decision on a configured host population. No seed or distribution
assumption enters the proof. The final state is tied to the actual calls in order. -/
theorem sample_refines (ids : Slice Usize) (distinct : Bool) (k : Usize) (s : State)
    (unique : (names ids.val).Nodup)
    (shuffle : distinct = true → 2 ≤ ids.length → k.val ≤ ids.length →
      ∃ t order, draws.shuffle_hosts s ids = ok (t, order) ∧
        (names order.val).Perm (names ids.val))
    (calls : distinct = false → 2 ≤ ids.length → pairContract draws ids.len) :
    match refusal ids.length k.val distinct with
    | some why => sample draws ids distinct s k = ok (.Err (reason ids.len k why), s)
    | none => ∃ out t, sample draws ids distinct s k = ok (.Ok out, t) ∧
        Batch (names ids.val) k.val (members out) ∧
        if distinct then ∃ order, draws.shuffle_hosts s ids = ok (t, order) ∧
          Distinct (names ids.val) (names order.val) k.val (members out)
        else Samples (draw draws) (names ids.val) s (members out) t := by
  cases h : refusal ids.length k.val distinct with
  | some why => exact sample_refuses draws ids distinct k s why h
  | none =>
    have two : 2 ≤ ids.length := by
      by_contra tooFew
      simp [refusal, Nat.lt_of_not_ge tooFew] at h
    cases distinct with
    | false => exact independent_pairs draws ids k s unique two (calls rfl two)
    | true =>
      have enough : k.val ≤ ids.length := by
        by_contra tooMany
        simp [refusal, Nat.not_lt.mpr two, Nat.lt_of_not_ge tooMany] at h
      obtain ⟨t, order, call, perm⟩ := shuffle rfl two enough
      obtain ⟨out, run, done⟩ := distinct_sources draws ids k s t order unique two enough call perm
      exact ⟨out, t, run, done.toBatch, order, call, done⟩

end EndpointProof
