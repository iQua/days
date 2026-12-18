import Proof.Pfc.Ring

namespace PfcControl.Switch

open Aeneas Aeneas.Std Result RustTime.scalar.pfc

/-- In increasing order, the keys below the target form a prefix. -/
private theorem below_iff (xs : List U64) (key : U64)
    (sorted : xs.Pairwise (fun x y => x.val < y.val))
    (i : Nat) (hi : i < xs.length) :
    xs[i].val < key.val ↔ i < (xs.filter (fun x => x.val < key.val)).length := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    by_cases lt : x.val < key.val
    · cases i with
      | zero => simp [lt]
      | succ i =>
        have bound : i < xs.length := by simpa using hi
        simpa [List.filter_cons, lt] using ih rest i bound
    · have none : ∀ y ∈ x :: xs, ¬ y.val < key.val := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | mem
        · exact lt
        · exact fun h => lt ((first y mem).trans h)
      have empty : (x :: xs).filter (fun y => y.val < key.val) = [] := by
        simpa only [List.filter_eq_nil_iff, decide_eq_true_eq] using none
      rw [empty]
      exact iff_of_false (none _ (List.getElem_mem hi)) (Nat.not_lt_zero _)

/-- The count stays between the bounds while their difference strictly decreases. -/
private theorem rank_loop (left right : Slice U64) (key : U64)
    (sorted : (left.val ++ right.val).Pairwise (fun x y => x.val < y.val))
    (fits : (left.val ++ right.val).length ≤ Usize.max)
    (lo hi : Usize) (limit : hi.val ≤ (left.val ++ right.val).length)
    (lower : lo.val ≤ ((left.val ++ right.val).filter (fun x => x.val < key.val)).length)
    (upper : ((left.val ++ right.val).filter (fun x => x.val < key.val)).length ≤ hi.val) :
    ∃ n, Keys.rank_loop left right key lo hi = ok n ∧
      n.val = ((left.val ++ right.val).filter (fun x => x.val < key.val)).length := by
  rw [Keys.rank_loop.eq_def]
  simp only [UScalar.lt_equiv]
  split
  case isFalse => exact ⟨lo, rfl, by omega⟩
  case isTrue lt =>
    obtain ⟨diff, sub, diff_eq, _⟩ := Protocols.success (Usize.sub_spec (x := hi) (y := lo) lt.le)
    obtain ⟨half, div, half_eq⟩ :=
      Protocols.success (Usize.div_spec diff (y := 2#usize) (by decide))
    change half.val = diff.val / 2 at half_eq
    obtain ⟨mid, add, mid_eq⟩ :=
      Protocols.success (Usize.add_spec (x := lo) (y := half) (by omega))
    have bound : mid.val < (left.val ++ right.val).length := by omega
    have test := below_iff _ key sorted mid.val bound
    simp only [sub, bind_ok, div, add, at_refines core.marker.CopyU64 left right mid bound, test]
    split
    · obtain ⟨next, inc, next_eq⟩ := Protocols.success
        (Usize.add_spec (x := mid) (y := 1#usize) (by change mid.val + 1 ≤ Usize.max; omega))
      change next.val = mid.val + 1 at next_eq
      simp only [inc, bind_ok]
      exact rank_loop left right key sorted fits next hi limit (by omega) upper
    · exact rank_loop left right key sorted fits lo mid bound.le lower (by omega)
termination_by hi.val - lo.val
decreasing_by all_goals omega

theorem rank_refines (s : Keys) (key : U64)
    (sorted : (keys s).Pairwise (fun x y => x.val < y.val))
    (fits : (keys s).length ≤ Usize.max) :
    ∃ n, Keys.rank s key = ok n ∧ n.val = ((keys s).filter (fun x => x.val < key.val)).length := by
  obtain ⟨left, right⟩ := s
  simp only [keys] at *
  obtain ⟨hi, add, eq⟩ := Protocols.success
    (Usize.add_spec (x := left.len) (y := right.len)
      (by simpa only [List.length_append, Slice.len_val, Slice.length] using fits))
  rw [Slice.len_val, Slice.len_val, Slice.length, Slice.length, ← List.length_append] at eq
  have run : Keys.rank (left, right) key = Keys.rank_loop left right key 0#usize hi := by
    change (do
      let n ← left.len + right.len
      Keys.rank_loop left right key 0#usize n) = _
    simp only [add, bind_tc_ok]
  rw [run]
  exact rank_loop left right key sorted fits 0#usize hi eq.le (Nat.zero_le _) (by
    rw [eq]
    exact List.length_filter_le _ _)

/-- The accumulated position plus the size of the unvisited lanes bounds every
remaining addition, even when all their keys precede the target. -/
private theorem sum_remaining (lanes : Aeneas.Std.Array Keys 8#usize) (key : U64)
    (sorted : ∀ s ∈ lanes.val, (keys s).Pairwise (fun x y => x.val < y.val))
    (pos i : Usize)
    (room : pos.val + ((lanes.val.drop i.val).flatMap keys).length ≤ Usize.max) :
    ∃ n, first_position_loop1 lanes key pos i = ok n ∧
      n.val = pos.val + (((lanes.val.drop i.val).flatMap keys).filter
        (fun x => x.val < key.val)).length := by
  have size : lanes.val.length = 8 := Array.length_eq lanes
  rw [first_position_loop1.eq_def]
  simp only [UScalar.lt_equiv, show (8#usize).val = 8 from rfl]
  split
  case isFalse =>
    refine ⟨pos, rfl, ?_⟩
    simp [List.drop_eq_nil_of_le (show lanes.val.length ≤ i.val by omega)]
  case isTrue =>
    have inBounds : i.val < lanes.val.length := by omega
    rw [List.drop_eq_getElem_cons inBounds, List.flatMap_cons, List.length_append] at room
    obtain ⟨_, lookup, rfl⟩ := Protocols.success (Array.index_usize_spec lanes i inBounds)
    obtain ⟨count, rank, count_eq⟩ := rank_refines _ key
      (sorted _ (List.getElem_mem inBounds)) (by omega)
    have le := List.length_filter_le (fun x : U64 => x.val < key.val) (keys lanes.val[i.val])
    obtain ⟨pos', add, pos_eq⟩ :=
      Protocols.success (Usize.add_spec (x := pos) (y := count) (by omega))
    obtain ⟨next, inc, next_eq⟩ :=
      Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    change next.val = i.val + 1 at next_eq
    obtain ⟨n, run, eq⟩ := sum_remaining lanes key sorted pos' next (by rw [next_eq]; omega)
    refine ⟨n, ?_, ?_⟩
    · simp only [lane, lookup, bind_ok, rank, add, inc, run]
    · rw [eq, next_eq, pos_eq, count_eq, List.drop_eq_getElem_cons inBounds,
        List.flatMap_cons, List.filter_append, List.length_append, Nat.add_assoc]
termination_by lanes.val.length - i.val
decreasing_by omega

theorem rank_sum (lanes : Aeneas.Std.Array Keys 8#usize) (key : U64)
    (sorted : ∀ s ∈ lanes.val, (keys s).Pairwise (fun x y => x.val < y.val))
    (fits : (lanes.val.flatMap keys).length ≤ Usize.max) :
    ∃ n, first_position_loop1 lanes key 0#usize 0#usize = ok n ∧
      n.val = ((lanes.val.flatMap keys).filter (fun x => x.val < key.val)).length := by
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.zero_add] using
    sum_remaining lanes key sorted 0#usize 0#usize (by simpa using fits)

end PfcControl.Switch
