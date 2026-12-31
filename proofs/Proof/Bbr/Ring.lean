import Proof.Bbr.Packets

/-!
# The store of the records

The number of slots is a power of two, so slot `i` modulo that number belongs to one packet of the window only, and doubling
copies each record to where it is looked for afterwards.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime

set_option linter.unusedSimpArgs false

def zeroPacket : bbr.packets.Packet := ⟨0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64⟩

/-- What the store finds for packet `i`. -/
def view (ps : bbr.packets.Packets) (i : ℕ) : bbr.packets.Packet :=
  ps.slots.val.getD (i % ps.slots.val.length) zeroPacket

/-- There are `2^k` slots. -/
structure Slots (ps : bbr.packets.Packets) (k : ℕ) : Prop where
  count : ps.slots.val.length = 2 ^ k
  least : 3 ≤ k
  most : k ≤ 31

/-- The packets `first..last` have each a slot of their own. -/
def Ring (ps : bbr.packets.Packets) (first last : ℕ) : Prop :=
  (ps.slots.val.length = 0 ∧ last ≤ first) ∨ ∃ k, Slots ps k ∧ last - first ≤ 2 ^ k

theorem Slots.bounds {ps k} (h : Slots ps k) : 0 < 2 ^ k ∧ 2 ^ k ≤ 2147483648 :=
  ⟨Nat.two_pow_pos k, Nat.pow_le_pow_right (by decide) h.most⟩

theorem usize_big : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

theorem count_word (v : alloc.vec.Vec bbr.packets.Packet) (small : v.val.length ≤ 2147483648) :
    (UScalar.cast .U64 (alloc.vec.Vec.len v)).val = v.val.length := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · exact alloc.vec.Vec.len_val v
  · rw [alloc.vec.Vec.len_val]
    show v.val.length < 2 ^ 64
    omega

variable {ps : bbr.packets.Packets} {k first last : ℕ}

theorem slot_eq (h : Slots ps k) (index : U64) : ∃ z, bbr.packets.Packets.slot ps index = ok z ∧ z.val = index.val % ps.slots.val.length := by
  obtain ⟨positive, most⟩ := h.bounds
  have count := count_word ps.slots (by rw [h.count]; exact most)
  have one : (1#u64 : U64).val = 1 := rfl
  obtain ⟨m, run, value⟩ := sub64 (x := UScalar.cast .U64 (alloc.vec.Vec.len ps.slots)) (y := 1#u64)
    (by rw [count, h.count, one]; omega)
  have low : (index &&& m).val = index.val % ps.slots.val.length := by
    rw [UScalar.val_and, value, count, h.count, one, Nat.and_two_pow_sub_one_eq_mod]
  have less : (index &&& m).val < 2 ^ k := by rw [low, h.count]; exact Nat.mod_lt _ positive
  refine ⟨UScalar.cast .Usize (index &&& m), ?_, ?_⟩
  · unfold bbr.packets.Packets.slot
    simp only [lift, bind_ok, run]
  · rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ ?_, low]
    have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
      refine Nat.pow_le_pow_right (by decide) ?_
      have := System.Platform.numBits_eq
      simp only [UScalarTy.numBits]; omega
    omega

theorem get_eq (h : Slots ps k) (index : U64) : bbr.packets.Packets.get ps index = ok (view ps index.val) := by
  obtain ⟨z, run, value⟩ := slot_eq h index
  have less : z.val < ps.slots.val.length := by
    rw [value]; exact Nat.mod_lt _ (by rw [h.count]; exact h.bounds.1)
  obtain ⟨x, run', at'⟩ := Protocols.success (alloc.vec.Vec.index_usize_spec ps.slots z less)
  unfold bbr.packets.Packets.get
  rw [run, bind_ok, alloc.vec.Vec.index_slice_index, run', at']
  unfold view
  rw [← value, List.getD_eq_getElem _ _ less]

/-- One slot changes. -/
theorem update_view (z : Usize) (p : bbr.packets.Packet) {index : ℕ} (h : Slots ps k) (value : z.val = index % ps.slots.val.length) :
    Slots ⟨ps.slots.set z p⟩ k ∧ ∀ j, view ⟨ps.slots.set z p⟩ j =
      if j % ps.slots.val.length = index % ps.slots.val.length then p else view ps j := by
  have same : (ps.slots.set z p).val = ps.slots.val.set z.val p := by simp
  have length : (ps.slots.set z p).val.length = ps.slots.val.length := by rw [same, List.length_set]
  refine ⟨⟨length.trans h.count, h.least, h.most⟩, fun j => ?_⟩
  have less : j % ps.slots.val.length < ps.slots.val.length := Nat.mod_lt _ (by rw [h.count]; exact h.bounds.1)
  unfold view
  show (ps.slots.set z p).val.getD (j % (ps.slots.set z p).val.length) zeroPacket = _
  rw [length, same, value, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact less), List.getElem_set,
    List.getD_eq_getElem _ _ less]
  by_cases e : index % ps.slots.val.length = j % ps.slots.val.length
  · rw [ite_eq_left e, ite_eq_left e.symm]
  · rw [ite_eq_right e, ite_eq_right (fun x => e x.symm)]

/-- `packet` is written for packet `index`. -/
def Written (ps ps' : bbr.packets.Packets) (index : ℕ) (packet : bbr.packets.Packet) : Prop :=
  ps'.slots.val.length = ps.slots.val.length ∧
    ∀ j, view ps' j = if j % ps.slots.val.length = index % ps.slots.val.length then packet else view ps j

theorem set_eq (h : Slots ps k) (index : U64) (p : bbr.packets.Packet) :
    ∃ q, bbr.packets.Packets.set ps index p = ok q ∧ Slots q k ∧ Written ps q index.val p := by
  obtain ⟨z, run, value⟩ := slot_eq h index
  have less : z.val < ps.slots.val.length := by
    rw [value]; exact Nat.mod_lt _ (by rw [h.count]; exact h.bounds.1)
  obtain ⟨⟨x, back⟩, run', at', back'⟩ := Protocols.success (alloc.vec.Vec.index_mut_usize_spec ps.slots z less)
  obtain ⟨slots, views⟩ := update_view z p h value
  refine ⟨_, ?_, slots, slots.count.trans h.count.symm, views⟩
  unfold bbr.packets.Packets.set
  rw [run, bind_ok, alloc.vec.Vec.index_mut_slice_index, run', bind_ok, uncurry_apply_pair]
  rw [back']

theorem mark_eq (h : Slots ps k) (index : U64) (mask : U64) (g : bbr.packets.Packets → U64 → Result bbr.packets.Packets)
    (text : ∀ ps index, g ps index = do
      let slot ← bbr.packets.Packets.slot ps index
      let (p, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice bbr.packets.Packet) ps.slots slot
      let i ← lift (p.word ||| mask)
      let v := index_mut_back { p with word := i }
      ok { slots := v }) :
    ∃ q, g ps index = ok q ∧ Slots q k ∧
      Written ps q index.val { view ps index.val with word := (view ps index.val).word ||| mask } := by
  obtain ⟨z, run, value⟩ := slot_eq h index
  have less : z.val < ps.slots.val.length := by
    rw [value]; exact Nat.mod_lt _ (by rw [h.count]; exact h.bounds.1)
  obtain ⟨⟨x, back⟩, run', at', back'⟩ := Protocols.success (alloc.vec.Vec.index_mut_usize_spec ps.slots z less)
  have found : x = view ps index.val := by
    unfold view
    rw [at', ← value, List.getD_eq_getElem _ _ less]
  obtain ⟨slots, views⟩ := update_view z { x with word := x.word ||| mask } h value
  rw [← found]
  refine ⟨_, ?_, slots, slots.count.trans h.count.symm, views⟩
  rw [text, run, bind_ok, alloc.vec.Vec.index_mut_slice_index, run', bind_ok, uncurry_apply_pair]
  simp only [lift, bind_ok]
  rw [back']

theorem set_delivered_eq (h : Slots ps k) (index : U64) : ∃ q, bbr.packets.Packets.set_delivered ps index = ok q ∧ Slots q k ∧
    Written ps q index.val { view ps index.val with word := (view ps index.val).word ||| bbr.packets.DELIVERED } :=
  mark_eq h index _ _ fun _ _ => rfl

theorem set_lost_eq (h : Slots ps k) (index : U64) : ∃ q, bbr.packets.Packets.set_lost ps index = ok q ∧ Slots q k ∧
    Written ps q index.val { view ps index.val with word := (view ps index.val).word ||| bbr.packets.LOST } :=
  mark_eq h index _ _ fun _ _ => rfl

/-- Two packets of the window never share a slot. -/
theorem same_slot {i j m : ℕ} (hi : first ≤ i) (hi' : i < last) (hj : first ≤ j) (hj' : j < last) (room : last - first ≤ m) :
    i % m = j % m ↔ i = j := by
  constructor
  · intro e
    rcases Nat.le_total i j with le | le
    · have := (Nat.modEq_iff_dvd' le).mp e
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
    · have := (Nat.modEq_iff_dvd' le).mp e.symm
      have := Nat.eq_zero_of_dvd_of_lt this (by omega)
      omega
  · intro e; rw [e]

/-! ## More slots -/

theorem double_loop_spec (n : ℕ) (small : n ≤ 1073741824) («end» : Usize) (hend : «end».val = n) :
    ∀ (m : ℕ) (v : alloc.vec.Vec bbr.packets.Packet) (index : Usize), m = n - index.val → index.val ≤ n →
      v.val.length = n + index.val →
      bbr.packets.Packets.double_loop v «end» index ⦃ r => r.val = v.val ++ (v.val.take n).drop index.val ⦄ := by
  have big := usize_big
  intro m
  induction m with
  | zero =>
    intro v index hm hi length
    unfold bbr.packets.Packets.double_loop
    have done : ¬ index < «end» := by rw [UScalar.lt_equiv]; omega
    rw [ite_eq_right done, WP.spec_ok, List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.append_nil]
  | succ m ih =>
    intro v index hm hi length
    have go : index < «end» := by rw [UScalar.lt_equiv]; omega
    have less : index.val < v.val.length := by omega
    obtain ⟨x, r1, v1⟩ := Protocols.success (alloc.vec.Vec.index_usize_spec v index less)
    obtain ⟨w, r2, v2⟩ := Protocols.success (alloc.vec.Vec.push_spec v x (by omega))
    obtain ⟨i, r3, v3⟩ := Protocols.success (Usize.add_spec (x := index) (y := 1#usize) (by simp; omega))
    have v3 : i.val = index.val + 1 := v3
    unfold bbr.packets.Packets.double_loop
    rw [ite_eq_left go, alloc.vec.Vec.index_slice_index, r1, bind_ok, r2, bind_ok, r3, bind_ok]
    refine WP.spec_mono (ih w i (by omega) (by omega) (by rw [v2, List.length_append]; simp; omega)) fun r hr => ?_
    have inside : index.val < (v.val.take n).length := by rw [List.length_take]; omega
    rw [hr, v2, List.drop_eq_getElem_cons inside, List.getElem_take, ← v1, v3, List.append_assoc,
      List.take_append_of_le_length (by omega)]
    rfl

theorem double_eq (h : Slots ps k) (small : k < 31) : ∃ q, bbr.packets.Packets.double ps = ok q ∧ Slots q (k + 1) ∧
    ∀ i, view q i = view ps i := by
  have le : 2 ^ k ≤ 1073741824 := Nat.pow_le_pow_right (by decide) (show k ≤ 30 by omega)
  obtain ⟨positive, _⟩ := h.bounds
  have count := h.count
  obtain ⟨v, run, value⟩ := Protocols.success (double_loop_spec (2 ^ k) le (alloc.vec.Vec.len ps.slots)
    (by rw [alloc.vec.Vec.len_val]; exact count) (2 ^ k) ps.slots 0#usize (by simp) (by simp) (by simp; exact count))
  have value : v.val = ps.slots.val ++ ps.slots.val := by
    rw [value]
    show _ ++ (List.take (2 ^ k) ps.slots.val).drop 0 = _
    rw [List.drop_zero, List.take_of_length_le (by omega)]
  have twice : v.val.length = 2 ^ (k + 1) := by rw [value, List.length_append, count, Nat.pow_succ]; omega
  refine ⟨⟨v⟩, ?_, ⟨twice, by have := h.least; omega, by omega⟩, fun i => ?_⟩
  · unfold bbr.packets.Packets.double
    dsimp only
    rw [run, bind_ok]
  · unfold view
    show v.val.getD (i % v.val.length) zeroPacket = _
    have half : i % 2 ^ (k + 1) % 2 ^ k = i % 2 ^ k := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ k))
    have less : i % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have less' : i % 2 ^ k < 2 ^ k := Nat.mod_lt _ positive
    rw [twice, value, count]
    by_cases low : i % 2 ^ (k + 1) < 2 ^ k
    · rw [List.getD_append _ _ _ _ (by rw [count]; exact low), ← half, Nat.mod_eq_of_lt low]
    · rw [List.getD_append_right _ _ _ _ (by rw [count]; omega), count, ← half]
      congr 1
      rw [Nat.pow_succ] at less low ⊢
      generalize i % (2 ^ k * 2) = x at less low ⊢
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem grow_loop0_spec : ∀ (m : ℕ) (ps : bbr.packets.Packets), m = 8 - ps.slots.val.length → ps.slots.val.length ≤ 8 →
    bbr.packets.Packets.grow_loop0 ps ⦃ v => v.val.length = 8 ⦄ := by
  have big := usize_big
  have fewest : bbr.packets.FEWEST_SLOTS.val = 8 := by simp [bbr.packets.FEWEST_SLOTS]
  intro m
  induction m with
  | zero =>
    intro ps hm le
    have done : ¬ alloc.vec.Vec.len ps.slots < bbr.packets.FEWEST_SLOTS := by
      rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, fewest]; show ¬ ps.slots.val.length < 8; omega
    unfold bbr.packets.Packets.grow_loop0
    dsimp only
    rw [ite_eq_right done, WP.spec_ok]; omega
  | succ m ih =>
    intro ps hm le
    have go : alloc.vec.Vec.len ps.slots < bbr.packets.FEWEST_SLOTS := by
      rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, fewest]; show ps.slots.val.length < 8; omega
    unfold bbr.packets.Packets.grow_loop0
    dsimp only
    rw [ite_eq_left go]
    unfold bbr.packets.Packet.Insts.CoreDefaultDefault.default
    rw [bind_ok]
    refine WP.spec_bind (alloc.vec.Vec.push_spec ps.slots _ (by omega)) fun v hv => ?_
    have length : v.val.length = ps.slots.val.length + 1 := by rw [hv, List.length_append]; rfl
    exact ih ⟨v⟩ (by show m = 8 - v.val.length; omega) (by show v.val.length ≤ 8; omega)

theorem grow_loop1_spec (count : U64) (most : count.val ≤ 1073741824) : ∀ (m : ℕ) (ps : bbr.packets.Packets) (k : ℕ),
    m = 30 - k → k ≤ 30 → Slots ps k → bbr.packets.Packets.grow_loop1 ps count ⦃ v => ∃ k', Slots ⟨v⟩ k' ∧ count.val ≤ 2 ^ k' ∧
      ∀ i, view ⟨v⟩ i = view ps i ⦄ := by
  intro m
  induction m with
  | zero =>
    intro ps k hm le h
    have value := count_word ps.slots (by rw [h.count]; exact h.bounds.2)
    have e : k = 30 := by omega
    have done : ¬ UScalar.cast .U64 (alloc.vec.Vec.len ps.slots) < count := by
      rw [lt_word, value, h.count, e]; show ¬ 1073741824 < count.val; omega
    unfold bbr.packets.Packets.grow_loop1
    simp only [lift, bind_ok]
    rw [ite_eq_right done, WP.spec_ok]
    exact ⟨k, h, by rw [e]; exact most, fun _ => rfl⟩
  | succ m ih =>
    intro ps k hm le h
    have value := count_word ps.slots (by rw [h.count]; exact h.bounds.2)
    unfold bbr.packets.Packets.grow_loop1
    simp only [lift, bind_ok]
    by_cases go : UScalar.cast .U64 (alloc.vec.Vec.len ps.slots) < count
    · rw [ite_eq_left go]
      obtain ⟨q, run, slots, same⟩ := double_eq h (by omega)
      rw [run, bind_ok]
      refine WP.spec_mono (ih q (k + 1) (by omega) (by omega) slots) fun v hv => ?_
      obtain ⟨k', slots', enough, same'⟩ := hv
      exact ⟨k', slots', enough, fun i => (same' i).trans (same i)⟩
    · rw [ite_eq_right go, WP.spec_ok]
      rw [lt_word, value, h.count] at go
      exact ⟨k, h, by omega, fun _ => rfl⟩

/-- After `reserve` there is a slot for each packet of the window and the next one, and the store finds the same packets. -/
theorem reserve_eq (ring : Ring ps first last) (count : U64) (most : count.val ≤ 1073741824) (some' : 0 < count.val) :
    ∃ q, bbr.packets.Packets.reserve ps count = ok q ∧ ∃ k, Slots q k ∧ count.val ≤ 2 ^ k ∧ last - first ≤ 2 ^ k ∧
      ((∀ i, view q i = view ps i) ∨ last ≤ first) := by
  have small : ps.slots.val.length ≤ 2147483648 := by
    rcases ring with ⟨zero, _⟩ | ⟨k, h, _⟩
    · omega
    · rw [h.count]; exact h.bounds.2
  have value := count_word ps.slots small
  unfold bbr.packets.Packets.reserve
  simp only [lift, bind_ok]
  by_cases go : count > UScalar.cast .U64 (alloc.vec.Vec.len ps.slots)
  · rw [ite_eq_left go]
    rw [gt_word, value] at go
    unfold bbr.packets.Packets.grow
    rcases ring with ⟨zero, empty⟩ | ⟨k, h, window⟩
    · obtain ⟨v, run, length⟩ := Protocols.success (grow_loop0_spec _ ps rfl (by omega))
      obtain ⟨w, run', k, slots, enough, _⟩ := Protocols.success (grow_loop1_spec count most _ ⟨v⟩ 3 rfl (by decide) ⟨length, by decide, by decide⟩)
      exact ⟨⟨w⟩, by rw [run, bind_ok, run', bind_ok], k, slots, enough, by omega, .inr empty⟩
    · have full : ps.slots.val.length ≥ 8 := by rw [h.count]; exact Nat.pow_le_pow_right (show 0 < 2 by decide) h.least
      have less : 2 ^ k < 2 ^ 30 := by rw [← h.count]; omega
      have less := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp less
      have still : bbr.packets.Packets.grow_loop0 ps = ok ps.slots := by
        have fewest : bbr.packets.FEWEST_SLOTS.val = 8 := by simp [bbr.packets.FEWEST_SLOTS]
        have done : ¬ alloc.vec.Vec.len ps.slots < bbr.packets.FEWEST_SLOTS := by
          rw [UScalar.lt_equiv, alloc.vec.Vec.len_val, fewest]; show ¬ ps.slots.val.length < 8; omega
        unfold bbr.packets.Packets.grow_loop0
        dsimp only
        rw [ite_eq_right done]
      obtain ⟨w, run', k', slots, enough, same⟩ := Protocols.success (grow_loop1_spec count most _ ps k rfl (by omega) h)
      exact ⟨⟨w⟩, by rw [still, bind_ok, run', bind_ok], k', slots, enough, by rw [h.count] at go; omega, .inl same⟩
  · rw [ite_eq_right go]
    rw [gt_word, value] at go
    rcases ring with ⟨zero, _⟩ | ⟨k, h, window⟩
    · omega
    · exact ⟨ps, rfl, k, h, by rw [← h.count]; omega, window, .inl fun _ => rfl⟩

end BbrProof
