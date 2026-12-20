import Proof.Time.Funs
import Proof.Tcp.Merge
import Proof.Words

/-! The shipped receive merge `scalar::tcp_receive_range` computes `Merge.merge` on every
receiver and segment, so on every canonical receiver it is `TcpStream.Receive` (RFC 9293
§3.10.7.4), and it keeps validation's receiver domain. -/

namespace TcpProof

open Aeneas Aeneas.Std Result RustTime TcpStream Merge

abbrev R := image.TcpReceiveRange

/-- A held range as two natural numbers. -/
def pr (x : R) : Range := (x.start.val, x.end.val)

/-- The receiver's held ranges. -/
def heldOf (v : alloc.vec.Vec R) : List Range := v.val.map pr

theorem heldOf_drop (v : alloc.vec.Vec R) (i : ℕ) : (heldOf v).drop i = (v.val.drop i).map pr := by
  simp [heldOf, List.map_drop]

private theorem drop_cons {L : List R} {i : ℕ} (h : i < L.length) :
    L.drop i = L[i] :: L.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]

/-- Loop 0 keeps the held ranges ending before the segment. -/
theorem loop0_spec (ranges : alloc.vec.Vec R) (start : U64) :
    ∀ (n : ℕ) (kept : alloc.vec.Vec R) (i : Usize), ranges.val.length - i.val = n →
      i.val ≤ ranges.val.length → kept.val.length + (ranges.val.length - i.val) < Usize.max →
      ∃ kept' j, scalar.tcp_receive_range_loop0 ranges start kept i = ok (kept', j) ∧
        heldOf kept' = heldOf kept ++ (cut start.val ((ranges.val.drop i.val).map pr)).1 ∧
        (ranges.val.drop j.val).map pr = (cut start.val ((ranges.val.drop i.val).map pr)).2 ∧
        i.val ≤ j.val ∧ j.val ≤ ranges.val.length ∧
        kept'.val.length ≤ kept.val.length + (j.val - i.val) := by
  intro n
  induction n with
  | zero =>
    intro kept i hn hi hk
    have hi' : i.val = ranges.val.length := by omega
    rw [scalar.tcp_receive_range_loop0]
    simp only [alloc.vec.Vec.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, hi', lt_self_iff_false,
      ↓reduceIte]
    refine ⟨kept, i, rfl, ?_, ?_, by omega, by omega, by omega⟩ <;> simp [hi', cut]
  | succ n ih =>
    intro kept i hn hi hk
    have lt : i.val < ranges.val.length := by omega
    rw [scalar.tcp_receive_range_loop0]
    simp only [alloc.vec.Vec.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte,
      Aeneas.Std.alloc.vec.Vec.index_slice_index]
    obtain ⟨x, get, xv⟩ := Protocols.success (Aeneas.Std.alloc.vec.Vec.index_usize_spec ranges i lt)
    simp only [get, bind_ok]
    have dropi : (ranges.val.drop i.val).map pr = pr x :: (ranges.val.drop (i.val + 1)).map pr := by
      rw [drop_cons lt, xv]; rfl
    split
    · rename_i before
      obtain ⟨kept1, push, kv⟩ := Protocols.success (Aeneas.Std.alloc.vec.Vec.push_spec kept x (by omega))
      obtain ⟨i1, inc, iv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [push, inc, bind_ok]
      have iv' : i1.val = i.val + 1 := by simpa using iv
      obtain ⟨kept', j, run, hk', hj, ij, jle, klen⟩ :=
        ih kept1 i1 (by omega) (by omega) (by simp [kv]; omega)
      have b' : x.end.val < start.val := by simpa using before
      refine ⟨kept', j, run, ?_, ?_, by omega, jle, by simp [kv] at klen; omega⟩
      · rw [hk', dropi, iv']; simp [cut, pr, b', heldOf, kv]
      · rw [hj, dropi, iv']; simp [cut, pr, b']
    · rename_i after
      have a' : ¬x.end.val < start.val := by simpa using after
      refine ⟨kept, i, rfl, ?_, ?_, le_refl _, hi, by omega⟩
      · rw [dropi]; simp [cut, pr, a']
      · rw [dropi]; simp [cut, pr, a']

/-- Loop 1 joins the held ranges that overlap or touch the segment. -/
theorem loop1_spec (ranges : alloc.vec.Vec R) :
    ∀ (n : ℕ) (i : Usize) (low high : U64), ranges.val.length - i.val = n →
      i.val ≤ ranges.val.length →
      ∃ j low' high', scalar.tcp_receive_range_loop1 ranges i low high = ok (j, low', high') ∧
        (low'.val, high'.val, (ranges.val.drop j.val).map pr) =
          absorb low.val high.val ((ranges.val.drop i.val).map pr) ∧
        i.val ≤ j.val ∧ j.val ≤ ranges.val.length := by
  intro n
  induction n with
  | zero =>
    intro i low high hn hi
    have hi' : i.val = ranges.val.length := by omega
    rw [scalar.tcp_receive_range_loop1]
    simp only [alloc.vec.Vec.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, hi', lt_self_iff_false,
      ↓reduceIte]
    refine ⟨i, low, high, rfl, ?_, by omega, by omega⟩
    simp [hi', absorb]
  | succ n ih =>
    intro i low high hn hi
    have lt : i.val < ranges.val.length := by omega
    rw [scalar.tcp_receive_range_loop1]
    simp only [alloc.vec.Vec.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte,
      Aeneas.Std.alloc.vec.Vec.index_slice_index]
    obtain ⟨x, get, xv⟩ := Protocols.success (Aeneas.Std.alloc.vec.Vec.index_usize_spec ranges i lt)
    simp only [get, bind_ok]
    have dropi : (ranges.val.drop i.val).map pr = pr x :: (ranges.val.drop (i.val + 1)).map pr := by
      rw [drop_cons lt, xv]; rfl
    split
    · rename_i joins
      obtain ⟨i1, inc, iv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [lift, inc, bind_ok]
      have iv' : i1.val = i.val + 1 := by simpa using iv
      obtain ⟨j, low', high', run, eq, ij, jle⟩ :=
        ih i1 (core.cmp.impls.OrdU64.min low x.start) (core.cmp.impls.OrdU64.max high x.end)
          (by omega) (by omega)
      have j' : x.start.val ≤ high.val := by simpa using joins
      refine ⟨j, low', high', run, ?_, by omega, jle⟩
      rw [eq, dropi, iv']
      simp [absorb, pr, j', core.cmp.impls.OrdU64.min_val, core.cmp.impls.OrdU64.max_val]
    · rename_i stops
      have s' : ¬x.start.val ≤ high.val := by simpa using stops
      refine ⟨i, low, high, rfl, ?_, le_refl _, hi⟩
      rw [dropi]; simp [absorb, pr, s']

/-- Loop 2 keeps the remaining held ranges. -/
theorem loop2_spec (ranges : alloc.vec.Vec R) :
    ∀ (n : ℕ) (kept : alloc.vec.Vec R) (i : Usize), ranges.val.length - i.val = n →
      i.val ≤ ranges.val.length → kept.val.length + (ranges.val.length - i.val) ≤ Usize.max →
      ∃ kept', scalar.tcp_receive_range_loop2 ranges kept i = ok kept' ∧
        heldOf kept' = heldOf kept ++ (ranges.val.drop i.val).map pr := by
  intro n
  induction n with
  | zero =>
    intro kept i hn hi hk
    have hi' : i.val = ranges.val.length := by omega
    rw [scalar.tcp_receive_range_loop2]
    simp only [alloc.vec.Vec.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, hi', lt_self_iff_false,
      ↓reduceIte]
    exact ⟨kept, rfl, by simp⟩
  | succ n ih =>
    intro kept i hn hi hk
    have lt : i.val < ranges.val.length := by omega
    rw [scalar.tcp_receive_range_loop2]
    simp only [alloc.vec.Vec.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq, lt, ↓reduceIte,
      Aeneas.Std.alloc.vec.Vec.index_slice_index]
    obtain ⟨x, get, xv⟩ := Protocols.success (Aeneas.Std.alloc.vec.Vec.index_usize_spec ranges i lt)
    have dropi : (ranges.val.drop i.val).map pr = pr x :: (ranges.val.drop (i.val + 1)).map pr := by
      rw [drop_cons lt, xv]; rfl
    obtain ⟨kept1, push, kv⟩ := Protocols.success (Aeneas.Std.alloc.vec.Vec.push_spec kept x (by omega))
    obtain ⟨i1, inc, iv⟩ := Protocols.success (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i1.val = i.val + 1 := by simpa using iv
    simp only [get, push, inc, bind_ok]
    obtain ⟨kept', run, eq⟩ := ih kept1 i1 (by omega) (by omega) (by simp [kv]; omega)
    refine ⟨kept', run, ?_⟩
    rw [eq, dropi, iv']; simp [heldOf, kv]

/-- `scalar::tcp_receive_range` is `Merge.merge` on every receiver whose held ranges fit a
vector with room for one more (any vector of 16-byte ranges in memory does). -/
theorem receive_eq (rx : image.TcpReceiverState) (start stop : U64)
    (small : rx.out_of_order.val.length < Usize.max) :
    ∃ rx', scalar.tcp_receive_range rx start stop = ok rx' ∧
      rx'.flow = rx.flow ∧ rx'.ack_size_bytes = rx.ack_size_bytes ∧
      (rx'.next_expected_sequence.val, heldOf rx'.out_of_order) =
        merge rx.next_expected_sequence.val (heldOf rx.out_of_order) start.val stop.val := by
  unfold scalar.tcp_receive_range merge
  by_cases e1 : stop ≤ start
  · have e1' : stop.val ≤ start.val := by simpa using e1
    rw [if_pos e1, if_pos (Or.inl e1')]; exact ⟨rx, rfl, rfl, rfl, rfl⟩
  by_cases e2 : stop ≤ rx.next_expected_sequence
  · have e2' : stop.val ≤ rx.next_expected_sequence.val := by simpa using e2
    rw [if_neg e1, if_pos e2, if_pos (Or.inr e2')]; exact ⟨rx, rfl, rfl, rfl, rfl⟩
  have e1' : ¬stop.val ≤ start.val := by simpa using e1
  have e2' : ¬stop.val ≤ rx.next_expected_sequence.val := by simpa using e2
  rw [if_neg e1, if_neg e2, if_neg (by omega)]
  set ranges := rx.out_of_order
  obtain ⟨kept, idx, run0, hk, hrest, -, ile, klen⟩ :=
    loop0_spec ranges start _ (alloc.vec.Vec.new R) 0#usize rfl (by simp) (by simp; omega)
  have z : (0#usize).val = 0 := rfl
  simp only [z, Nat.sub_zero, List.drop_zero] at hk hrest klen
  have hk' : heldOf kept = (cut start.val (heldOf ranges)).1 := by
    rw [hk]; simp [heldOf]
  have hrest' : (ranges.val.drop idx.val).map pr = (cut start.val (heldOf ranges)).2 := by
    rw [hrest]; rfl
  obtain ⟨j, low, high, run1, habs, ij, jle⟩ := loop1_spec ranges _ idx start stop rfl ile
  rw [hrest'] at habs
  simp only [run0, run1, bind_ok, uncurry]
  have klen' : kept.val.length ≤ idx.val := by simpa using klen
  have hlow : (absorb start.val stop.val (cut start.val (heldOf ranges)).2).1 = low.val := by
    rw [← habs]
  have hhigh : (absorb start.val stop.val (cut start.val (heldOf ranges)).2).2.1 = high.val := by
    rw [← habs]
  have hrest2 : (absorb start.val stop.val (cut start.val (heldOf ranges)).2).2.2 =
      (ranges.val.drop j.val).map pr := by rw [← habs]
  simp only [hlow, hhigh, hrest2]
  by_cases lowF : low ≤ rx.next_expected_sequence
  · have lowF' : low.val ≤ rx.next_expected_sequence.val := by simpa using lowF
    rw [if_pos lowF, if_pos lowF']
    simp only [bind_ok, uncurry]
    obtain ⟨kept3, run2, h3⟩ := loop2_spec ranges _ kept j rfl jle (by omega)
    simp only [run2, bind_ok]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    show (high.val, heldOf kept3) = _
    rw [h3, hk']
  · have lowF' : ¬low.val ≤ rx.next_expected_sequence.val := by simpa using lowF
    rw [if_neg lowF, if_neg lowF']
    obtain ⟨kept2, push, kv⟩ := Protocols.success (Aeneas.Std.alloc.vec.Vec.push_spec kept
      ({ start := low, «end» := high } : R) (by omega))
    simp only [push, bind_ok, uncurry]
    obtain ⟨kept3, run2, h3⟩ := loop2_spec ranges _ kept2 j rfl jle (by simp [kv]; omega)
    simp only [run2, bind_ok]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    show (rx.next_expected_sequence.val, heldOf kept3) = _
    have k2 : heldOf kept2 = heldOf kept ++ [(low.val, high.val)] := by simp [heldOf, kv, pr]
    rw [h3, k2, hk']
    simp

/-- RFC 9293 §3.10.7.4: on every canonical receiver and every segment `[start, stop)`, the
shipped merge holds exactly the old bytes and the segment's, in canonical form, with the
frontier at the first byte not received. -/
theorem receive_refines (rx : image.TcpReceiverState) (start stop : U64)
    (can : Canonical rx.next_expected_sequence.val (heldOf rx.out_of_order))
    (small : rx.out_of_order.val.length < Usize.max) :
    ∃ rx', scalar.tcp_receive_range rx start stop = ok rx' ∧
      rx'.flow = rx.flow ∧ rx'.ack_size_bytes = rx.ack_size_bytes ∧
      Receive rx.next_expected_sequence.val (heldOf rx.out_of_order) start.val stop.val
        rx'.next_expected_sequence.val (heldOf rx'.out_of_order) := by
  obtain ⟨rx', run, f, a, eq⟩ := receive_eq rx start stop small
  refine ⟨rx', run, f, a, ?_⟩
  have := merge_receive _ _ start.val stop.val can
  rw [← eq] at this
  exact this

/-- A segment within the flow's bytes keeps the receiver in validation's domain. -/
theorem receive_admitted (rx : image.TcpReceiverState) (start stop : U64) (total : ℕ)
    (adm : ReceiverAdmitted total rx.next_expected_sequence.val (heldOf rx.out_of_order))
    (fits : stop.val ≤ total) (small : rx.out_of_order.val.length < Usize.max) :
    ∃ rx', scalar.tcp_receive_range rx start stop = ok rx' ∧
      ReceiverAdmitted total rx'.next_expected_sequence.val (heldOf rx'.out_of_order) := by
  obtain ⟨rx', run, -, -, eq⟩ := receive_eq rx start stop small
  refine ⟨rx', run, ?_⟩
  have := merge_admitted start.val stop.val adm fits
  rw [← eq] at this
  exact this

end TcpProof
