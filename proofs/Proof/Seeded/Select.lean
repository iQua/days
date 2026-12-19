import Proof.Seeded.Mass

/-! One draw without replacement: lifting the draw into the cumulative weights
and recording the removed interval. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

/-- The first `cs.length` slots hold the chosen experts' intervals, by increasing expert. -/
structure Chosen (ws : List Nat) (buf : List (U64 × U64)) (cs : List Nat) : Prop where
  sorted : cs.Pairwise (· < ·)
  bound : ∀ c ∈ cs, c < ws.length
  fits : cs.length ≤ buf.length
  start : ∀ i (h : i < cs.length), (buf[i]!).1.val = pre ws cs[i]
  width : ∀ i (h : i < cs.length), (buf[i]!).2.val = ws[cs[i]]!

/-- A strictly increasing list splits at any value. -/
theorem split_at (cs : List Nat) (sorted : cs.Pairwise (· < ·)) (v : Nat) :
    ∃ k, k ≤ cs.length ∧ (∀ i (h : i < cs.length), i < k → cs[i] < v) ∧
      (∀ i (h : i < cs.length), k ≤ i → v ≤ cs[i]) := by
  induction cs with
  | nil => exact ⟨0, by simp, by simp, by simp⟩
  | cons c rest ih =>
    rw [List.pairwise_cons] at sorted
    by_cases hc : c < v
    · obtain ⟨k, hk, lo, hi⟩ := ih sorted.2
      refine ⟨k + 1, by simp; omega, ?_, ?_⟩
      · intro i h hik
        cases i with
        | zero => simpa using hc
        | succ i => simpa using lo i (by simpa using h) (by omega)
      · intro i h hki
        cases i with
        | zero => omega
        | succ i => simpa using hi i (by simpa using h) (by omega)
    · refine ⟨0, by simp, by simp, ?_⟩
      intro i h _
      cases i with
      | zero => simp; omega
      | succ i =>
        have := sorted.1 (rest[i]'(by simpa using h)) (List.getElem_mem _)
        simp; omega

private theorem take_sum_succ (ws cs : List Nat) (j : Nat) (h : j < cs.length) :
    ((cs.take (j + 1)).map (ws[·]!)).sum = ((cs.take j).map (ws[·]!)).sum + ws[cs[j]]! := by
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem h]
  simp

private theorem take_sum_le (ws cs : List Nat) {a b : Nat} (h : a ≤ b) :
    ((cs.take a).map (ws[·]!)).sum ≤ ((cs.take b).map (ws[·]!)).sum := by
  have := List.take_append_drop a (cs.take b)
  rw [List.take_take, Nat.min_eq_left h] at this
  conv => rhs; rw [← this]
  simp

theorem u64_max : (U64.max : Nat) = word - 1 := by rw [U64.max_eq]; rfl

/-- `restore` skips exactly the chosen intervals below the target expert. -/
theorem restore_from (ws : List Nat) (buf : Slice (U64 × U64)) (cs : List Nat)
    (hc : Chosen ws buf.val cs) (hu : buf.length = cs.length)
    (u e k : Nat) (hold : Holds ws cs u e) (he : e < ws.length) (htot : ws.sum < word)
    (hk : k ≤ cs.length) (lo : ∀ i (h : i < cs.length), i < k → cs[i] < e)
    (hi : ∀ i (h : i < cs.length), k ≤ i → e ≤ cs[i])
    (point : U64) (position : Usize) (hj : position.val ≤ k)
    (hp : point.val = u + ((cs.take position.val).map (ws[·]!)).sum) :
    ∃ p q, seeded_matrix.restore_loop buf point position = ok (p, q) ∧
      p.val = u + ((cs.take k).map (ws[·]!)).sum ∧ q.val = k := by
  have below_e : chosenBelow ws cs e = ((cs.take k).map (ws[·]!)).sum :=
    chosenBelow_take ws cs hc.sorted k e hk (fun i h => lo i (by omega) h) hi
  have split_e := pre_split ws cs (show e ≤ ws.length by omega)
  have next_e := pre_succ ws he
  have tot := pre_le_sum ws (e + 1)
  have below := hold.2.1
  have above := hold.2.2
  by_cases hlt : position.val < cs.length
  · have hpu : position < Slice.len buf := by scalar_tac
    have hb : position.val < buf.length := by scalar_tac
    obtain ⟨entry, read, hentry⟩ := success (Slice.index_usize_spec buf position hb)
    have hstart := hc.start position.val hlt
    have hwidth := hc.width position.val hlt
    rcases entry with ⟨st, wt⟩
    have hbang : buf.val[position.val]! = (st, wt) := by
      rw [getElem!_pos buf.val position.val hb, hentry]
    have hst : st.val = pre ws cs[position.val] := by rw [← hstart, hbang]
    have hwt : wt.val = ws[cs[position.val]]! := by rw [← hwidth, hbang]
    by_cases hjk : position.val < k
    · -- A chosen interval below the target: skip it.
      have lt := lo position.val hlt hjk
      have below_c : chosenBelow ws cs cs[position.val] =
          ((cs.take position.val).map (ws[·]!)).sum := by
        apply chosenBelow_take ws cs hc.sorted position.val _ (by omega)
        · intro i hi'
          exact List.pairwise_iff_getElem.mp hc.sorted i position.val (by omega) hlt hi'
        · intro i hi' hji
          rcases Nat.lt_or_eq_of_le hji with lt' | eq
          · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hc.sorted _ i hlt hi' lt')
          · simp [eq]
      have split_c := pre_split ws cs (show cs[position.val] ≤ ws.length by
        have := hc.bound _ (List.getElem_mem hlt); omega)
      have mono := massBelow_mono ws cs (Nat.le_of_lt lt)
      have notlt : ¬ point < st := by
        intro h
        have : point.val < st.val := h
        omega
      have step : seeded_matrix.restore_loop buf point position = (do
          let point1 ← point + wt
          let position1 ← position + 1#usize
          seeded_matrix.restore_loop buf point1 position1) := by
        rw [seeded_matrix.restore_loop.eq_def]
        simp only [hpu, ↓reduceIte, read, bind_ok]
        show (if point < st then _ else _) = _
        simp only [notlt, ↓reduceIte]
      rw [step]
      have more := take_sum_succ ws cs position.val hlt
      have prefix_le := take_sum_le ws cs (show position.val + 1 ≤ k by omega)
      obtain ⟨point1, add, hp1⟩ := success (U64.add_spec (x := point) (y := wt) (by
        rw [hp, hwt, u64_max]; omega))
      obtain ⟨position1, add1, hpos1⟩ := success (Usize.add_spec (x := position) (y := 1#usize)
        (by scalar_tac))
      rw [add, bind_ok, add1, bind_ok]
      have hpos1' : position1.val = position.val + 1 := by rw [hpos1]; simp
      exact restore_from ws buf cs hc hu u e k hold he htot hk lo hi point1 position1
        (by omega) (by rw [hp1, hpos1', more, hp, hwt]; omega)
    · -- The first chosen interval above the target: stop.
      have hjk' : position.val = k := by omega
      have ge := hi position.val hlt (by omega)
      have ne : e ≠ cs[position.val] := fun h => hold.1 (h ▸ List.getElem_mem hlt)
      have mono := pre_mono ws (show e + 1 ≤ cs[position.val] by omega)
      have lt : point < st := by
        show point.val < st.val
        have e1 : ((cs.take position.val).map (ws[·]!)).sum = ((cs.take k).map (ws[·]!)).sum := by
          rw [hjk']
        rw [hst, hp, e1]
        omega
      have step : seeded_matrix.restore_loop buf point position = ok (point, position) := by
        rw [seeded_matrix.restore_loop.eq_def]
        simp only [hpu, ↓reduceIte, read, bind_ok]
        show (if point < st then _ else _) = _
        simp only [lt, ↓reduceIte]
      exact ⟨point, position, step, by rw [hp, hjk'], hjk'⟩
  · have hjk : position.val = k := by omega
    have : ¬ position < Slice.len buf := by scalar_tac
    rw [seeded_matrix.restore_loop.eq_def]
    simp only [this, ↓reduceIte]
    exact ⟨point, position, rfl, by rw [hp, hjk], hjk⟩
termination_by k - position.val
decreasing_by omega

theorem bang_set_ne {α} [Inhabited α] (l : List α) {i j : Nat} (x : α) (h : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  simp [h]

theorem bang_set_self {α} [Inhabited α] (l : List α) {i : Nat} (x : α) (h : i < l.length) :
    (l.set i x)[i]! = x := by
  simp [h]

theorem vec_index (v : alloc.vec.Vec U64) (i : Usize) (h : i.val < v.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v i = ok (v.val[i.val]) := by
  simp [alloc.vec.Vec.index, core.slice.index.Usize.index, Slice.index_usize, alloc.vec.Vec.val,
    List.getElem?_eq_getElem (show i.val < v.slice.val.length from h)]

/-- The shift loop moves the first `index` slots of the tail one place right. -/
theorem shift_loop (tail : Slice (U64 × U64)) (index : Usize) (hi : index.val < tail.length) :
    ∃ out, seeded_matrix.insert_interval_loop tail index = ok out ∧
      out.length = tail.length ∧
      ∀ j, out.val[j]! = if 0 < j ∧ j ≤ index.val then tail.val[j - 1]! else tail.val[j]! := by
  rw [seeded_matrix.insert_interval_loop.eq_def]
  by_cases h : index > 0#usize
  · simp only [h, ↓reduceIte]
    obtain ⟨i, sub, hiv⟩ := success (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
    have hiv' : i.val = index.val - 1 := by rw [hiv.1]; simp
    obtain ⟨p, read, hpv⟩ := success (Slice.index_usize_spec tail i (by scalar_tac))
    obtain ⟨s1, upd, hs1⟩ := success (Slice.update_spec tail index p hi)
    have hlen : s1.length = tail.length := by rw [hs1]; simp
    obtain ⟨out, run, olen, oval⟩ := shift_loop s1 i (by scalar_tac)
    refine ⟨out, ?_, by rw [olen, hlen], ?_⟩
    · rw [sub, bind_ok, read, bind_ok, upd, bind_ok, run]
    · intro j
      rw [oval j, hs1]
      simp only [Slice.set_val_eq]
      have hpos : 0 < index.val := by scalar_tac
      by_cases hj : j = index.val
      · subst hj
        have : ¬ (0 < index.val ∧ index.val ≤ i.val) := by omega
        simp only [this, ↓reduceIte, bang_set_self _ _ hi]
        have : 0 < index.val ∧ index.val ≤ index.val := by omega
        simp only [this, and_self, ↓reduceIte, hpv]
        rw [getElem!_pos tail.val (index.val - 1) (by scalar_tac)]
        simp only [hiv']
      · by_cases hr : 0 < j ∧ j ≤ i.val
        · have : 0 < j ∧ j ≤ index.val := by omega
          simp only [hr, this, and_self, ↓reduceIte]
          rw [bang_set_ne _ _ (by omega)]
        · have : ¬ (0 < j ∧ j ≤ index.val) := by omega
          simp only [hr, this, ↓reduceIte]
          rw [bang_set_ne _ _ (Ne.symm hj)]
  · simp only [h, ↓reduceIte]
    refine ⟨tail, rfl, rfl, ?_⟩
    intro j
    have : ¬ (0 < j ∧ j ≤ index.val) := by scalar_tac
    simp [this]
termination_by index.val
decreasing_by scalar_tac

theorem mem_take_lt (cs : List Nat) {k e x : Nat}
    (lo : ∀ i (h : i < cs.length), i < k → cs[i] < e) (hx : x ∈ cs.take k) : x < e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact lo i (by omega) (by omega)

theorem mem_drop_gt (cs : List Nat) {k e x : Nat}
    (hi : ∀ i (h : i < cs.length), k ≤ i → e < cs[i]) (hx : x ∈ cs.drop k) : e < x := by
  obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_drop] at hi'
  simp only [List.getElem_drop]
  exact hi (k + i) (by omega) (by omega)

/-- Entries of the list with `e` inserted at `k`. -/
theorem ins_get (cs : List Nat) (e k j : Nat) (hk : k ≤ cs.length) (hj : j < cs.length + 1) :
    (cs.take k ++ e :: cs.drop k)[j]'(by simp; omega) =
      if j < k then cs[j]! else if j = k then e else cs[j - 1]! := by
  by_cases h1 : j < k
  · rw [List.getElem_append_left (by simp; omega)]
    simp [h1, getElem!_pos cs j (by omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_take, Nat.min_eq_left hk, h1, ↓reduceIte]
    by_cases h2 : j = k
    · subst h2; simp
    · simp only [h2, ↓reduceIte]
      obtain ⟨d, hd⟩ : ∃ d, j - k = d + 1 := ⟨j - k - 1, by omega⟩
      rw [← getElem!_pos (e :: cs.drop k) (j - k) (by simp; omega), hd]
      have : j - 1 = k + d := by omega
      simp [this]

theorem chosen_insert (ws : List Nat) (buf out : List (U64 × U64)) (cs : List Nat)
    (hc : Chosen ws buf cs) (e k : Nat) (st wt : U64) (he : e < ws.length) (hk : k ≤ cs.length)
    (lo : ∀ i (h : i < cs.length), i < k → cs[i] < e)
    (hi : ∀ i (h : i < cs.length), k ≤ i → e < cs[i]) (room : cs.length < buf.length)
    (olen : out.length = buf.length)
    (oval : ∀ j, out[j]! =
      if j = k then (st, wt) else if k < j ∧ j ≤ cs.length then buf[j - 1]! else buf[j]!)
    (hst : st.val = pre ws e) (hwt : wt.val = ws[e]!) :
    Chosen ws out (cs.take k ++ e :: cs.drop k) := by
  have len : (cs.take k ++ e :: cs.drop k).length = cs.length + 1 := by simp; omega
  constructor
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hc.sorted.sublist (List.take_sublist _ _),
      ⟨fun x hx => mem_drop_gt cs hi hx, hc.sorted.sublist (List.drop_sublist _ _)⟩, ?_⟩
    intro x hx y hy
    have := mem_take_lt cs lo hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact this
    · exact Nat.lt_trans this (mem_drop_gt cs hi hy)
  · intro c hc'
    rcases List.mem_append.mp hc' with h | h
    · exact hc.bound c (List.mem_of_mem_take h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact he
      · exact hc.bound c (List.mem_of_mem_drop h)
  · rw [len, olen]; omega
  · intro j hj
    rw [ins_get cs e k j hk (by omega), oval j]
    by_cases h1 : j < k
    · have : j ≠ k := by omega
      have : ¬ (k < j ∧ j ≤ cs.length) := by omega
      simp only [↓reduceIte, *]
      rw [getElem!_pos cs j (by omega)]
      exact hc.start j (by omega)
    · by_cases h2 : j = k
      · simp only [h2, Nat.lt_irrefl, ↓reduceIte]
        exact hst
      · have : k < j ∧ j ≤ cs.length := by simp at hj; omega
        simp only [h1, h2, this, and_self, ↓reduceIte]
        rw [getElem!_pos cs (j - 1) (by omega)]
        exact hc.start (j - 1) (by omega)
  · intro j hj
    rw [ins_get cs e k j hk (by omega), oval j]
    by_cases h1 : j < k
    · have : j ≠ k := by omega
      have : ¬ (k < j ∧ j ≤ cs.length) := by omega
      simp only [↓reduceIte, *]
      rw [getElem!_pos cs j (by omega)]
      exact hc.width j (by omega)
    · by_cases h2 : j = k
      · simp only [h2, Nat.lt_irrefl, ↓reduceIte]
        exact hwt
      · have : k < j ∧ j ≤ cs.length := by simp at hj; omega
        simp only [h1, h2, this, and_self, ↓reduceIte]
        rw [getElem!_pos cs (j - 1) (by omega)]
        exact hc.width (j - 1) (by omega)

theorem deref_eq {α} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := by
  apply Slice.eq_iff _ _ |>.mpr; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

theorem deref_mut_eq {α} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.deref_mut v = (v.slice, fun s => ⟨s⟩) := by
  simp [alloc.vec.Vec.deref_mut]

/-- Inserting an interval at `position` within the first `used + 1` slots. -/
theorem insert_refines (chosen : Slice (U64 × U64)) (used position : Usize) (iv : U64 × U64)
    (hp : position.val ≤ used.val) (hu : used.val < chosen.length) :
    ∃ out, seeded_matrix.insert_interval chosen used position iv = ok out ∧
      out.length = chosen.length ∧
      ∀ j, out.val[j]! = if j = position.val then iv
        else if position.val < j ∧ j ≤ used.val then chosen.val[j - 1]! else chosen.val[j]! := by
  obtain ⟨i, add, hi⟩ := success (Usize.add_spec (x := used) (y := 1#usize) (by scalar_tac))
  have hi' : i.val = used.val + 1 := by rw [hi]; simp
  obtain ⟨⟨tail, back⟩, sub, htail, htlen, hback⟩ := success
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := position, «end» := i } chosen (by scalar_tac) (by scalar_tac))
  simp only at htail htlen hback
  obtain ⟨last, dec, hlast⟩ := success (Usize.sub_spec (x := Slice.len tail) (y := 1#usize)
    (by simp; scalar_tac))
  have hlast' : last.val = used.val - position.val := by rw [hlast.1]; simp; scalar_tac
  obtain ⟨mid, run, mlen, mval⟩ := shift_loop tail last (by scalar_tac)
  obtain ⟨tail2, upd, ht2⟩ := success (Slice.update_spec mid 0#usize iv (by scalar_tac))
  have t2len : tail2.length = used.val + 1 - position.val := by
    rw [ht2]; simp [mlen]; scalar_tac
  refine ⟨back tail2, ?_, ?_, ?_⟩
  · simp only [seeded_matrix.insert_interval, add, bind_ok, Slice.index_mut_SliceIndexRangeUsizeSliceInst,
      sub, uncurry_apply_pair, dec, run, upd]
  · rw [hback]; simp
  · intro j
    rw [hback]
    simp only [Slice.setSlice!_val]
    by_cases hin : position.val ≤ j ∧ j < used.val + 1
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨hin.1, by
        have : tail2.val.length = used.val + 1 - position.val := t2len
        omega, by scalar_tac⟩]
      rw [ht2, Slice.set_val_eq]
      by_cases hj : j = position.val
      · subst hj
        simp only [Nat.sub_self, ↓reduceIte]
        exact bang_set_self _ _ (by simp [mlen]; scalar_tac)
      · have hk : j - position.val ≠ 0 := by omega
        simp only [hj, ↓reduceIte]
        rw [bang_set_ne _ _ (by simp; omega), mval]
        have h1 : 0 < j - position.val ∧ j - position.val ≤ last.val := by omega
        have h2 : position.val < j ∧ j ≤ used.val := by omega
        simp only [h1, h2, and_self, ↓reduceIte, htail]
        rw [List.getElem!_slice _ _ _ _ ⟨by scalar_tac, by omega⟩]
        congr 1
        omega
    · rw [List.getElem!_setSlice!_same _ _ _ _ (by
        have : tail2.val.length = used.val + 1 - position.val := t2len
        omega)]
      have h1 : j ≠ position.val := by omega
      have h2 : ¬ (position.val < j ∧ j ≤ used.val) := by omega
      simp only [h1, h2, ↓reduceIte]

/-- The contract of the binary search, proved in `Search.lean`. -/
def Searches : Prop :=
  ∀ (cum : Slice U64) (p : U64),
    (∀ i j, i ≤ j → j < cum.length → cum.val[i]!.val ≤ cum.val[j]!.val) →
    ∃ x, seeded_matrix.expert_at cum p = ok x ∧ x.val ≤ cum.length ∧
      (∀ e, e < x.val → cum.val[e]!.val ≤ p.val) ∧
      (∀ e, x.val ≤ e → e < cum.length → p.val < cum.val[e]!.val)

theorem cumulative_get (ws : List Nat) (cum : List U64) (hcum : vals cum = cumulative ws)
    {e : Nat} (he : e < ws.length) : cum[e]!.val = pre ws (e + 1) := by
  have hl : cum.length = ws.length := by
    have := congrArg List.length hcum
    simpa [vals, cumulative] using this
  have := congrArg (·[e]?) hcum
  simp only [vals, cumulative, List.getElem?_map, List.getElem?_range he,
    List.getElem?_eq_getElem (show e < cum.length by omega), Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos cum e (by omega)]
  exact this

/-- One draw without replacement: the extracted `select` picks the specified expert. -/
theorem select_refines (search : Searches) (ws : List Nat) (cum : alloc.vec.Vec U64)
    (hcum : vals cum.val = cumulative ws) (htot : ws.sum < word)
    (total : U64) (per_rank : Usize) (buf : alloc.vec.Vec (U64 × U64)) (cs ch : List Nat)
    (hc : Chosen ws buf.val cs) (mem : ∀ z, z ∈ ch ↔ z ∈ cs) (room : cs.length < buf.length)
    (seed i : Nat) (x : U64) (hx : At seed i x) (used : Usize) (hused : used.val = cs.length)
    (remaining : U64) (hrem : remaining.val = SeededSpec.remaining ws ch) (pos : 0 < remaining.val) :
    ∃ e weight buf' y,
      seeded_matrix.Sampler.select { cumulative := cum, total, chosen := buf, per_rank } x used
          remaining = ok ((e, weight), { cumulative := cum, total, chosen := buf', per_rank }, y) ∧
      pick ws ch (draw seed (i + 1) remaining.val) = some e.val ∧ e.val ∉ ch ∧
      e.val < ws.length ∧ weight.val = ws[e.val]! ∧ At seed (i + 1) y ∧
      buf'.length = buf.length ∧
      ∃ cs', Chosen ws buf'.val cs' ∧ (∀ z, z ∈ cs' ↔ z ∈ cs ∨ z = e.val) ∧
        cs'.length = cs.length + 1 := by
  have hlen : cum.length = ws.length := by
    have := congrArg List.length hcum
    simpa [vals, cumulative] using this
  obtain ⟨u, y, run_below, hu, hy⟩ := below_at hx remaining pos
  have ulow : u.val < SeededSpec.remaining ws cs := by
    have : SeededSpec.remaining ws cs = SeededSpec.remaining ws ch := by
      unfold SeededSpec.remaining
      exact (massBelow_congr ws mem _).symm
    rw [this, ← hrem, hu, draw]
    exact Nat.mod_lt _ pos
  obtain ⟨e, he, hold⟩ := holds_exists ulow
  obtain ⟨k, hk, lo, hi⟩ := split_at cs hc.sorted e
  have hi' : ∀ j (h : j < cs.length), k ≤ j → e < cs[j] := by
    intro j h hkj
    have := hi j h hkj
    have : e ≠ cs[j] := fun eq => hold.1 (eq ▸ List.getElem_mem h)
    omega
  -- Lift the draw past the chosen intervals below the target.
  have hfits := hc.fits
  obtain ⟨pfx, take_pfx, hpfx, hpfxlen⟩ := success
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := used } buf.slice
      (by show used.val ≤ buf.val.length; omega))
  simp only at hpfx hpfxlen
  have take_get : ∀ i, i < cs.length → (buf.val.take cs.length)[i]! = buf.val[i]! := by
    intro i h
    simp [getElem!_def, h]
  have hcpfx : Chosen ws pfx.val cs := by
    have htake : pfx.val = buf.val.take cs.length := by
      rw [hpfx, ← hused]; simp [List.slice]; rfl
    rw [htake]
    refine ⟨hc.sorted, hc.bound, by simp; exact hc.fits, ?_, ?_⟩
    · intro i h
      rw [take_get i h]
      exact hc.start i h
    · intro i h
      rw [take_get i h]
      exact hc.width i h
  obtain ⟨p, q, run_restore, hp, hq⟩ := restore_from ws pfx cs hcpfx (by rw [hpfxlen, hused])
    u.val e k hold he htot hk lo hi u 0#usize (by simp) (by simp)
  have below_e : chosenBelow ws cs e = ((cs.take k).map (ws[·]!)).sum :=
    chosenBelow_take ws cs hc.sorted k e hk (fun j h => lo j (by omega) h) hi
  have split_e := pre_split ws cs (show e ≤ ws.length by omega)
  have next_e := pre_succ ws he
  have tot := pre_le_sum ws (e + 1)
  have hold1 := hold.2.1
  have hold2 := hold.2.2
  -- The search finds the target.
  have dlen : cum.slice.length = ws.length := hlen
  have dget : ∀ j, j < ws.length → cum.slice.val[j]!.val = pre ws (j + 1) := by
    intro j hj
    exact cumulative_get ws cum.val hcum hj
  have mono : ∀ a b, a ≤ b → b < cum.slice.length →
      cum.slice.val[a]!.val ≤ cum.slice.val[b]!.val := by
    intro a b hab hb
    rw [dget a (by omega), dget b (by omega)]
    exact pre_mono ws (by omega)
  obtain ⟨xe, run_search, xle, xlo, xhi⟩ := search cum.slice p mono
  have hxe : xe.val = e := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · have := xhi (e - 1) (by omega) (by rw [dlen]; omega)
      rw [dget (e - 1) (by omega), show e - 1 + 1 = e by omega] at this
      omega
    · have := xlo e lt
      rw [dget e he] at this
      omega
  -- The start and width of the target's interval.
  have hstart : ∃ st, (if xe = 0#usize then ok 0#u64 else do
      let i1 ← xe - 1#usize
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) cum i1) = ok st ∧
      st.val = pre ws e := by
    by_cases hz : xe = 0#usize
    · have : e = 0 := by rw [← hxe, hz]; rfl
      subst this
      exact ⟨0#u64, by simp [hz], by simp [pre]⟩
    · have hz' : xe.val ≠ 0 := fun h => hz (by scalar_tac)
      obtain ⟨i1, sub, hi1⟩ := success (Usize.sub_spec (x := xe) (y := 1#usize) (by scalar_tac))
      have hi1v : i1.val = e - 1 := by rw [hi1.1, hxe]; simp
      refine ⟨cum.val[i1.val]'(by scalar_tac), ?_, ?_⟩
      · simp only [hz, ↓reduceIte, sub, bind_ok]
        exact vec_index cum i1 (by scalar_tac)
      · have := dget (e - 1) (by omega)
        rw [show e - 1 + 1 = e by omega] at this
        rw [← getElem!_pos cum.val i1.val (by scalar_tac), hi1v]
        exact this
  obtain ⟨st, run_start, hst⟩ := hstart
  have hend : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) cum xe =
      ok (cum.val[xe.val]'(by scalar_tac)) := vec_index cum xe (by scalar_tac)
  have hendv : (cum.val[xe.val]'(by scalar_tac)).val = pre ws (e + 1) := by
    have := dget e he
    rw [← getElem!_pos cum.val xe.val (by scalar_tac), hxe]
    exact this
  obtain ⟨wt, run_sub, hwt⟩ := success (U64.sub_spec (x := cum.val[xe.val]'(by scalar_tac))
    (y := st) (by rw [hendv, hst]; exact pre_mono ws (by omega)))
  have hwtv : wt.val = ws[e]! := by rw [hwt.1, hendv, hst, next_e]; omega
  obtain ⟨out, run_insert, olen, oval⟩ := insert_refines buf.slice used q (st, wt)
    (by rw [hq, hused]; exact hk) (by rw [hused]; exact room)
  refine ⟨xe, wt, ⟨out⟩, y, ?_, ?_, ?_, ?_, ?_, hy, olen, ?_⟩
  · simp only [seeded_matrix.Sampler.select, deref_eq, deref_mut_eq, run_below, bind_ok,
      seeded_matrix.restore, lift, uncurry_apply_pair, Slice.index_SliceIndexRangeToUsizeSliceInst,
      take_pfx, run_restore, run_search]
    rw [run_start, bind_ok, hend, bind_ok, run_sub, bind_ok, run_insert, bind_ok]
  · rw [← hu, hxe]
    apply pick_eq he
    refine ⟨fun h => hold.1 ((mem e).mp h), ?_, ?_⟩
    · rw [massBelow_congr ws mem]; exact hold.2.1
    · rw [massBelow_congr ws mem]; exact hold.2.2
  · rw [hxe]; exact fun h => hold.1 ((mem e).mp h)
  · rw [hxe]; exact he
  · rw [hxe]; exact hwtv
  · refine ⟨cs.take k ++ e :: cs.drop k, ?_, ?_, by simp; omega⟩
    · apply chosen_insert ws buf.val out.val cs hc e k st wt he hk lo hi' room olen _ hst hwtv
      intro j
      rw [oval j, hq, hused]
      rfl
    · intro z
      rw [hxe]
      constructor
      · intro hz
        rcases List.mem_append.mp hz with h | h
        · exact Or.inl (List.mem_of_mem_take h)
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr h
          · exact Or.inl (List.mem_of_mem_drop h)
      · rintro (h | h)
        · rw [← List.take_append_drop k cs] at h
          rcases List.mem_append.mp h with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        · subst h; simp

end SeededProof
