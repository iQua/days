import Proof.Spray.Path

/-!
# Feedback-aware spraying refinement (`is_saturated`, `feedback_expire`, `feedback_penalize`,
# `feedback_select`, `feedback_fifo_valid`)

Connects the O(1) two-array doubly-linked penalty FIFO in `days_executor::spray`
to the abstract `SpraySpec` feedback state (`blockedUntil`, `blockedCount`,
`onMarkedFeedback`, `selectFeedback`, `fifoValid`).
-/

namespace SprayProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.spray SpraySpec

theorem u8_to_u64_val (x : U8) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  scalar_tac

theorem none_ev_val : spray.NONE_EV.val = U32.max := by
  unfold spray.NONE_EV core.num.U32.MAX; rw [U32.max_eq]; rfl

theorem max_entropy_val : spray.MAX_ENTROPY_COUNT.val = maxEntropyCount := by
  unfold spray.MAX_ENTROPY_COUNT maxEntropyCount; simp

theorem u32_max_val : U32.max = 4294967295 := U32.max_eq

theorem ne_none_ev_of_lt_max {x : U32} (h : x.val < U32.max) : x ≠ spray.NONE_EV := by
  intro heq
  have := congrArg UScalar.val heq
  rw [none_ev_val] at this
  omega

theorem eq_none_ev_iff (x : U32) : x = spray.NONE_EV ↔ x.val = U32.max := by
  constructor
  · intro h; rw [h, none_ev_val]
  · intro h; exact (UScalar.eq_equiv _ _).mpr (by rw [none_ev_val]; exact h)

/-- `spray::is_saturated` refines `SpraySpec.isSaturated` (UE 1.0.2 §3.6.16.4). -/
theorem is_saturated_refines (entropy_count : U32) (saturated_pct : U8) (blocked_count : U32)
    (hE : entropy_count.val ≤ maxEntropyCount) (hB : blocked_count.val ≤ maxEntropyCount) :
    ∃ b, spray.is_saturated entropy_count saturated_pct blocked_count = ok b ∧
      b = SpraySpec.isSaturated entropy_count.val saturated_pct.val blocked_count.val := by
  unfold spray.is_saturated SpraySpec.isSaturated
  have h1 := u32_to_u64_val blocked_count
  have h2 := u32_to_u64_val entropy_count
  have h3 := u8_to_u64_val saturated_pct
  have hpct : saturated_pct.val < 256 := by
    have := saturated_pct.hBounds; simp only [UScalarTy.U8_numBits_eq] at this; omega
  have hmax : maxEntropyCount = 65536 := rfl
  have hu64 : U64.max = 18446744073709551615 := U64.max_eq
  obtain ⟨lhs, hlhs, vlhs⟩ := success (U64.mul_spec (x := UScalar.cast .U64 blocked_count)
    (y := 100#u64) (by rw [h1, show (100#u64).val = 100 by simp]; omega))
  obtain ⟨rhs, hrhs, vrhs⟩ := success (U64.mul_spec (x := UScalar.cast .U64 entropy_count)
    (y := UScalar.cast .U64 saturated_pct) (by
      rw [h2, h3]
      have : entropy_count.val * saturated_pct.val ≤ 65536 * 256 :=
        Nat.mul_le_mul (by omega) (by omega)
      omega))
  refine ⟨decide (lhs >= rhs), ?_, ?_⟩
  · simp only [lift, bind_ok, hlhs, hrhs]
  · change decide (lhs.val ≥ rhs.val) =
      decide (blocked_count.val * 100 ≥ entropy_count.val * saturated_pct.val)
    rw [vlhs, vrhs, h1, h2, h3, show (100#u64).val = 100 by simp]

private theorem nodup_len_le {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd.2 hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem fifo_len_le_E {E : Nat} {q : List FifoEntry} (hv : fifoValid E q) :
    q.length ≤ E := by
  have hle := nodup_len_le hv.2.1 (l₂ := List.range E) (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hv.1 e he).1)
  simp only [List.length_map, List.length_range] at hle
  exact hle

private theorem vec_set_len {α : Type} (v : alloc.vec.Vec α) (i : Usize) (y : α) :
    (v.set i y).length = v.length := by
  simp only [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq, List.length_set]

private theorem vec_set_get {α : Type} (v : alloc.vec.Vec α) (i : Usize) (y : α)
    (j : Nat) (hj : j < (v.set i y).length) :
    (v.set i y).val[j]'hj =
      if i.val = j then y else v.val[j]'(by rw [vec_set_len] at hj; exact hj) := by
  have hj' : j < v.val.length := by simpa [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq] using hj
  simp only [alloc.vec.Vec.set_val_eq]
  by_cases h : i.val = j
  · subst h; simp
  · simp [h, List.getElem_set_ne (by omega : i.val ≠ j)]

private theorem rbind_ok {α β : Type} (x : α) (f : α → Result β) :
    Bind.bind (ok x) f = f x := by simp

private theorem vec_set_get_u32 {α : Type} (v : alloc.vec.Vec α) (i : U32) (y : α)
    (j : Nat) (hj : j < (v.set (UScalar.cast .Usize i) y).length)
    (hj_v : j < v.length := by rw [vec_set_len] at hj; exact hj) :
    (v.set (UScalar.cast .Usize i) y).val[j]'hj = if i.val = j then y else v.val[j]'hj_v := by
  have h := vec_set_get v (UScalar.cast .Usize i) y j hj
  simp only [u32_to_usize_val] at h
  exact h

private theorem vec_index_mut_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize)
    (hi : i.val < v.length) :
    ∃ x back, alloc.vec.Vec.index_mut_usize v i = ok (x, back) ∧
      x = v.val[i.val]'hi ∧
      ∀ y, back y = v.set i y := by
  obtain ⟨⟨x, back⟩, hx, xv, hv⟩ := success (alloc.vec.Vec.index_mut_usize_spec v i hi)
  exact ⟨x, back, hx, xv, fun y => congrFun hv y⟩

private theorem fifoLookup_cons_eq (e : FifoEntry) (q : List FifoEntry) (ev : Nat) :
    fifoLookup (e :: q) ev = if e.ev = ev then e.untilNs else fifoLookup q ev := by
  unfold fifoLookup; by_cases h : e.ev = ev <;> simp [h]

private theorem fifoLookup_zero_of_not_mem {q : List FifoEntry} {ev : Nat}
    (h : ev ∉ q.map (·.ev)) : fifoLookup q ev = 0 := by
  induction q with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [fifoLookup_cons_eq]; simp only [Ne.symm h.1, ↓reduceIte]; exact ih h.2

private theorem fifoLookup_mem_eq {q : List FifoEntry} {e : FifoEntry}
    (hnd : (q.map (·.ev)).Nodup) (hm : e ∈ q) : fifoLookup q e.ev = e.untilNs := by
  induction q with
  | nil => cases hm
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hrest
    · rw [fifoLookup_cons_eq]; simp
    · have hne : a.ev ≠ e.ev := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨e, hrest, rfl⟩)
      rw [fifoLookup_cons_eq]; simp only [hne, ↓reduceIte]; exact ih hnd.2 hrest

private theorem mem_of_fifoLookup_ne_zero {q : List FifoEntry} {ev : Nat}
    (h : fifoLookup q ev ≠ 0) : ∃ (i : Nat) (hi : i < q.length), (q[i]'hi).ev = ev := by
  induction q with
  | nil => simp [fifoLookup] at h
  | cons a rest ih =>
    rw [fifoLookup_cons_eq] at h
    by_cases ha : a.ev = ev
    · exact ⟨0, by simp, ha⟩
    · simp only [ha, ↓reduceIte] at h
      obtain ⟨i, hi, hev⟩ := ih h
      exact ⟨i + 1, by simp; omega, hev⟩

private theorem ev_ne_of_idx_ne {q : List FifoEntry} (hnd : (q.map (·.ev)).Nodup)
    {i j : Nat} (hi : i < q.length) (hj : j < q.length) (hne : i ≠ j) :
    (q[i]'hi).ev ≠ (q[j]'hj).ev := by
  intro heq
  have hi' : i < (q.map (·.ev)).length := by simp [hi]
  have hj' : j < (q.map (·.ev)).length := by simp [hj]
  have heq' : (q.map (·.ev))[i]'hi' = (q.map (·.ev))[j]'hj' := by simpa using heq
  exact hne (congrArg Fin.val
    ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq'))

private theorem mem_fifoExpire_subset {now : Nat} {q : List FifoEntry} {e : FifoEntry}
    (he : e ∈ fifoExpire now q) : e ∈ q := by
  induction q with
  | nil => simp [fifoExpire] at he
  | cons a r ih =>
    simp only [fifoExpire, List.dropWhile_cons] at he
    split at he
    · exact List.mem_cons_of_mem _ (ih he)
    · exact he

/-- Pointer-structure invariant for the two-array doubly-linked list `(prev, next, head, tail, count)`
representing `q : List FifoEntry`. -/
structure ConcreteLinksInv (E : Nat)
    (prev next : alloc.vec.Vec U32) (head tail count : U32)
    (q : List FifoEntry) : Prop where
  e_pos : 1 ≤ E
  e_bound : E ≤ maxEntropyCount
  len_prev : prev.length = E
  len_next : next.length = E
  valid : fifoValid E q
  count_eq : count.val = q.length
  empty_ends : q = [] → head = spray.NONE_EV ∧ tail = spray.NONE_EV
  nonempty_ends : ∀ (h : q ≠ []),
    head.val = (q[0]'(List.length_pos_of_ne_nil h)).ev ∧
    tail.val = (q[q.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) (by omega))).ev
  links_in : ∀ i (hi : i < q.length)
      (hp : (q[i]'hi).ev < prev.length)
      (hn : (q[i]'hi).ev < next.length),
    (prev.val[(q[i]'hi).ev]'hp).val =
      (if _h0 : i = 0 then U32.max else (q[i - 1]'(by omega)).ev) ∧
    (next.val[(q[i]'hi).ev]'hn).val =
      (if _hl : i + 1 = q.length then U32.max else (q[i + 1]'(by omega)).ev)
  links_out : ∀ ev (hp : ev < prev.length) (hn : ev < next.length),
    ev ∉ q.map (·.ev) →
      (prev.val[ev]'hp).val = U32.max ∧
      (next.val[ev]'hn).val = U32.max

/-- Full concrete FIFO invariant for `SprayFeedbackState` representing `q : List FifoEntry`. -/
structure ConcreteFifoInv (E : Nat) (fb : spray.SprayFeedbackState) (q : List FifoEntry) : Prop where
  links : ConcreteLinksInv E fb.fifo_prev fb.fifo_next fb.fifo_head fb.fifo_tail fb.fifo_count q
  len_until : fb.blocked_until.length = E
  until_eq : ∀ ev (h : ev < fb.blocked_until.length),
    (fb.blocked_until.val[ev]'h).val = fifoLookup q ev

private theorem pop_head_preserves {E : Nat}
    {v : alloc.vec.Vec U64} {prev next : alloc.vec.Vec U32}
    {head tail count count' : U32} {e : FifoEntry} {rest : List FifoEntry}
    (hL : ConcreteLinksInv E prev next head tail count (e :: rest))
    (hlen_v : v.length = E)
    (huntil : ∀ ev (h : ev < v.length), (v.val[ev]'h).val = fifoLookup (e :: rest) ev)
    (hcnt' : count'.val = rest.length) :
    let head_u : Usize := UScalar.cast .Usize head
    have hhead_ev : head.val = e.ev := (hL.nonempty_ends (by simp)).1
    have hhead_lt : head_u.val < E := by
      rw [u32_to_usize_val, hhead_ev]; exact (hL.valid.1 e (List.mem_cons_self ..)).1
    let nxt := next.val[head_u.val]'(by change head_u.val < next.length; rw [hL.len_next]; exact hhead_lt)
    let v' := v.set head_u 0#u64
    let prev1 := prev.set head_u spray.NONE_EV
    let next' := next.set head_u spray.NONE_EV
    let prev' := if nxt = spray.NONE_EV then prev1
                 else prev1.set (UScalar.cast .Usize nxt) spray.NONE_EV
    let tail' := if nxt = spray.NONE_EV then spray.NONE_EV else tail
    ConcreteLinksInv E prev' next' nxt tail' count' rest ∧
    v'.length = E ∧
    (∀ ev (h : ev < v'.length), (v'.val[ev]'h).val = fifoLookup rest ev) := by
  have hhead_ev : head.val = e.ev := (hL.nonempty_ends (by simp)).1
  have hu_head : (UScalar.cast .Usize head).val = e.ev := by rw [u32_to_usize_val, hhead_ev]
  have he_lt : e.ev < E := (hL.valid.1 e (List.mem_cons_self ..)).1
  have hE_lt_max : E < U32.max := by have := hL.e_bound; rw [u32_max_val]; unfold maxEntropyCount at this; omega
  have hnot_in : e.ev ∉ rest.map (·.ev) := (List.nodup_cons.mp hL.valid.2.1).1
  have hv_rest : fifoValid E rest :=
    ⟨fun x hx => hL.valid.1 x (List.mem_cons_of_mem _ hx),
     (List.nodup_cons.mp hL.valid.2.1).2,
     (List.pairwise_cons.mp hL.valid.2.2).2⟩
  have hlink0 := hL.links_in 0 (by simp) (by rw [hL.len_prev]; exact he_lt) (by rw [hL.len_next]; exact he_lt)
  dsimp only
  set head_u : Usize := UScalar.cast .Usize head
  set nxt := next.val[head_u.val]'(by change head_u.val < next.length; rw [hL.len_next, hu_head]; exact he_lt)
  have hnxt_val : nxt.val = if h : rest = [] then U32.max else (rest[0]'(List.length_pos_of_ne_nil h)).ev := by
    have h2 := hlink0.2
    simp only [List.getElem_cons_zero, List.length_cons] at h2
    have hnxt_eq : nxt = next.val[e.ev]'(by change e.ev < next.length; rw [hL.len_next]; exact he_lt) := by
      simp only [nxt, hu_head]
    rw [hnxt_eq, h2]
    cases rest with
    | nil => simp
    | cons r rs => simp
  have huntil_out : ∀ ev (h : ev < (v.set head_u 0#u64).length),
      ((v.set head_u 0#u64).val[ev]'h).val = fifoLookup rest ev := by
    intro ev h
    rw [vec_set_get v head_u 0#u64 ev h, hu_head]
    by_cases heq : e.ev = ev
    · subst heq; simp [fifoLookup_zero_of_not_mem hnot_in]
    · simp only [heq, ↓reduceIte]
      have h0 := huntil ev (by rw [vec_set_len] at h; exact h)
      rw [fifoLookup_cons_eq] at h0
      simp only [heq, ↓reduceIte] at h0
      exact h0
  refine ⟨?_, by rw [vec_set_len, hlen_v], huntil_out⟩
  cases hrest : rest with
  | nil =>
    have hnxt_none : nxt = spray.NONE_EV := (eq_none_ev_iff nxt).mpr (by rw [hnxt_val, hrest]; simp)
    simp only [hnxt_none, ↓reduceIte]
    refine ⟨hL.e_pos, hL.e_bound, by rw [vec_set_len, hL.len_prev], by rw [vec_set_len, hL.len_next],
      by simpa [hrest] using hv_rest, by simpa [hrest] using hcnt', fun _ => ⟨rfl, rfl⟩,
      fun h => absurd rfl h, fun i hi => by simp at hi, ?_⟩
    intro ev hp hn _
    rw [vec_set_get _ _ _ _ hp, vec_set_get _ _ _ _ hn, hu_head]
    by_cases heq : e.ev = ev
    · simp [heq, none_ev_val]
    · simp only [heq, ↓reduceIte]
      have hnot_er : ev ∉ (e :: []).map (·.ev) := by simp [Ne.symm heq]
      rw [hrest] at hL
      exact hL.links_out ev (by rw [vec_set_len] at hp; exact hp) (by rw [vec_set_len] at hn; exact hn) hnot_er
  | cons r rs =>
    have hr_lt : r.ev < E := (hv_rest.1 r (by rw [hrest]; exact List.mem_cons_self ..)).1
    have hnxt_r : nxt.val = r.ev := by rw [hnxt_val, hrest]; simp
    have hnxt_ne : nxt ≠ spray.NONE_EV := ne_none_ev_of_lt_max (by omega)
    have hu_nxt : (UScalar.cast .Usize nxt).val = r.ev := by rw [u32_to_usize_val, hnxt_r]
    simp only [hnxt_ne, ↓reduceIte]
    refine ⟨hL.e_pos, hL.e_bound,
      by rw [vec_set_len, vec_set_len, hL.len_prev],
      by rw [vec_set_len, hL.len_next],
      by simpa [hrest] using hv_rest,
      by simpa [hrest] using hcnt',
      fun h => by simp at h, ?_, ?_, ?_⟩
    · intro _
      refine ⟨by simpa using hnxt_r, ?_⟩
      have htail := (hL.nonempty_ends (by simp)).2
      simp only [hrest, List.length_cons] at htail ⊢
      simpa using htail
    · intro i hi hp hn
      have hi1 : i + 1 < (e :: r :: rs).length := by simp at hi ⊢; omega
      have hev_eq : ((e :: r :: rs)[i + 1]'hi1).ev = ((r :: rs)[i]'hi).ev := rfl
      have hne_e : e.ev ≠ ((r :: rs)[i]'hi).ev := by
        intro heq
        have hmem : ((r :: rs)[i]'hi) ∈ rest := by rw [hrest]; exact List.getElem_mem hi
        exact hnot_in (heq ▸ List.mem_map.mpr ⟨_, hmem, rfl⟩)
      have hlin := hL.links_in (i + 1) (by simpa [hrest] using hi1)
        (by rw [vec_set_len, vec_set_len] at hp; simpa [hrest] using hp)
        (by rw [vec_set_len] at hn; simpa [hrest] using hn)
      rw [vec_set_get _ _ _ _ hp, vec_set_get _ _ _ _ hn, hu_nxt, hu_head]
      constructor
      · by_cases hi0 : i = 0
        · subst hi0; simp [none_ev_val]
        · have hne_r : r.ev ≠ ((r :: rs)[i]'hi).ev := by
            have := ev_ne_of_idx_ne (by simpa [hrest] using hv_rest.2.1)
              (i := 0) (j := i) (by simp) hi (by omega)
            simpa using this
          simp only [hne_r, ↓reduceIte]
          rw [vec_set_get _ _ _ _ (by rw [vec_set_len] at hp; exact hp), hu_head]
          simp only [hne_e, ↓reduceIte]
          have h1 := hlin.1
          simp only [hrest, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel] at h1
          simp only [hi0, ↓reduceDIte]
          have hprev_eq : (e :: r :: rs)[i]'(by omega) = (r :: rs)[i - 1]'(by omega) := by
            cases i with
            | zero => contradiction
            | succ m => rfl
          simpa [hprev_eq] using h1
      · simp only [hne_e, ↓reduceIte]
        have h2 := hlin.2
        simp only [hrest, List.length_cons, Nat.add_right_cancel_iff] at h2 ⊢
        simpa using h2
    · intro ev hp hn hnot
      rw [vec_set_get _ _ _ _ hp, vec_set_get _ _ _ _ hn, hu_nxt, hu_head]
      have hne_r : r.ev ≠ ev := fun h => hnot (h ▸ List.mem_cons_self ..)
      simp only [hne_r, ↓reduceIte]
      rw [vec_set_get _ _ _ _ (by rw [vec_set_len] at hp; exact hp), hu_head]
      by_cases heq : e.ev = ev
      · simp [heq, none_ev_val]
      · simp only [heq, ↓reduceIte]
        have hnot_full : ev ∉ (e :: rest).map (·.ev) := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨Ne.symm heq, by rwa [hrest]⟩
        exact hL.links_out ev
          (by rw [vec_set_len, vec_set_len] at hp; exact hp)
          (by rw [vec_set_len] at hn; exact hn) hnot_full

private theorem feedback_expire_loop_refines (E : Nat) (now : U64) (n : Usize) (hn : n.val = E) :
    ∀ (q : List FifoEntry) (v : alloc.vec.Vec U64) (prev next : alloc.vec.Vec U32)
      (head tail count : U32) (guard : Usize),
      ConcreteLinksInv E prev next head tail count q →
      v.length = E →
      (∀ ev (h : ev < v.length), (v.val[ev]'h).val = fifoLookup q ev) →
      guard.val + q.length ≤ E →
      ∃ v' prev' next' head' tail' count',
        spray.feedback_expire_loop v prev next head tail count now n guard =
          ok (v', prev', next', head', tail', count') ∧
        ConcreteLinksInv E prev' next' head' tail' count' (fifoExpire now.val q) ∧
        v'.length = E ∧
        (∀ ev (h : ev < v'.length), (v'.val[ev]'h).val = fifoLookup (fifoExpire now.val q) ev) := by
  intro q
  induction q with
  | nil =>
    intro v prev next head tail count guard hL hlen huntil _
    rw [spray.feedback_expire_loop.eq_def]
    have hhead : head = spray.NONE_EV := (hL.empty_ends rfl).1
    have hne_f : (head != spray.NONE_EV) = false := by simp [hhead]
    refine ⟨v, prev, next, head, tail, count, by simp [hne_f], hL, hlen, huntil⟩
  | cons e rest ih =>
    intro v prev next head tail count guard hL hlen huntil hguard
    rw [spray.feedback_expire_loop.eq_def]
    have hhead_ev : head.val = e.ev := (hL.nonempty_ends (by simp)).1
    have he_lt : e.ev < E := (hL.valid.1 e (List.mem_cons_self ..)).1
    have hE_lt_max : E < U32.max := by have := hL.e_bound; rw [u32_max_val]; unfold maxEntropyCount at this; omega
    have hhead_ne : (head != spray.NONE_EV) = true := by
      simp [bne_iff_ne, ne_none_ev_of_lt_max (x := head) (by omega)]
    have hguard_lt : guard < n := by
      change guard.val < n.val; simp only [List.length_cons] at hguard; omega
    have hu_head : (UScalar.cast .Usize head).val = e.ev := by rw [u32_to_usize_val, hhead_ev]
    have hhead_not_ge : ¬ UScalar.cast .Usize head >= n := by
      intro hge; have : (UScalar.cast .Usize head).val ≥ n.val := hge; omega
    have hhead_v_lt : (UScalar.cast .Usize head).val < v.length := by rw [hlen, hu_head]; exact he_lt
    obtain ⟨u_val, hu_val, vu_val⟩ := success (alloc.vec.Vec.index_usize_spec v (UScalar.cast .Usize head) hhead_v_lt)
    have hu_val_eq : u_val.val = e.untilNs := by
      rw [vu_val]
      have h1 := huntil (UScalar.cast .Usize head).val hhead_v_lt
      rw [h1, hu_head, fifoLookup_cons_eq]
      simp
    unfold fifoExpire
    simp only [List.dropWhile_cons]
    by_cases hgt : e.untilNs > now.val
    · have hgt' : u_val > now := by change now.val < u_val.val; omega
      have hdec_f : decide (e.untilNs ≤ now.val) = false := by simp; omega
      refine ⟨v, prev, next, head, tail, count, ?_, ?_, hlen, ?_⟩
      · simp only [hhead_ne, ↓reduceIte, hguard_lt, lift, bind_ok, hhead_not_ge,
          alloc.vec.Vec.index_slice_index, hu_val, hgt']
      · simpa [hdec_f] using hL
      · simpa [hdec_f] using huntil
    · have hle : e.untilNs ≤ now.val := by omega
      have hnot_gt : ¬ u_val > now := by intro h; have : now.val < u_val.val := h; omega
      have hdec_t : decide (e.untilNs ≤ now.val) = true := by simp [hle]
      simp only [hdec_t, ↓reduceIte]
      have hhead_p_lt : (UScalar.cast .Usize head).val < prev.length := by rw [hL.len_prev, hu_head]; exact he_lt
      have hhead_n_lt : (UScalar.cast .Usize head).val < next.length := by rw [hL.len_next, hu_head]; exact he_lt
      obtain ⟨nxt, hnxt, vnxt⟩ := success (alloc.vec.Vec.index_usize_spec next (UScalar.cast .Usize head) hhead_n_lt)
      obtain ⟨_, b_v, hm_v, _, hbv⟩ := vec_index_mut_ok v (UScalar.cast .Usize head) hhead_v_lt
      obtain ⟨_, b_p, hm_p, _, hbp⟩ := vec_index_mut_ok prev (UScalar.cast .Usize head) hhead_p_lt
      obtain ⟨_, b_n, hm_n, _, hbn⟩ := vec_index_mut_ok next (UScalar.cast .Usize head) hhead_n_lt
      have hcnt_pos : count > 0#u32 := by
        change (0#u32).val < count.val; rw [hL.count_eq]; simp
      obtain ⟨cnt1, hcnt1, vcnt1, _⟩ := success (U32.sub_spec (x := count) (y := 1#u32) (by
        rw [hL.count_eq]; simp))
      have vcnt1' : cnt1.val = rest.length := by
        rw [vcnt1, hL.count_eq, show (1#u32).val = 1 by simp]; simp
      have hpop := pop_head_preserves hL hlen huntil vcnt1'
      dsimp only at hpop
      have hg_max : guard.val + 1 ≤ Usize.max := by
        simp only [List.length_cons] at hguard
        have hn_le : n.val ≤ Usize.max := by scalar_tac
        omega
      obtain ⟨g1, hg1, vg1⟩ := success (Usize.add_spec (x := guard) (y := 1#usize) (by
        rw [show (1#usize).val = 1 by simp]; exact hg_max))
      have vg1' : g1.val = guard.val + 1 := by rw [vg1, show (1#usize).val = 1 by simp]
      by_cases hnxt_none : nxt = spray.NONE_EV
      · rw [← vnxt] at hpop
        simp only [hnxt_none, ↓reduceIte] at hpop
        obtain ⟨v', p', n', hd', tl', ct', hrec, hL', hlen', huntil'⟩ :=
          ih _ _ _ spray.NONE_EV spray.NONE_EV cnt1 g1 hpop.1 hpop.2.1 hpop.2.2
            (by simp only [List.length_cons] at hguard; omega)
        refine ⟨v', p', n', hd', tl', ct', ?_, hL', hlen', huntil'⟩
        simp only [hhead_ne, ↓reduceIte, hguard_lt, lift, bind_ok, hhead_not_ge,
          alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
          hu_val, hnot_gt, hnxt, hm_v, hm_p, hm_n, hnxt_none,
          hcnt_pos, hcnt1, hg1]
        change spray.feedback_expire_loop (b_v 0#u64) (b_p spray.NONE_EV) (b_n spray.NONE_EV)
          spray.NONE_EV spray.NONE_EV cnt1 now n g1 = _
        rw [hbv, hbp, hbn]; exact hrec
      · have hnxt_lt_E : nxt.val < E := by
          have hlink0 := hL.links_in 0 (by simp) (by rw [hL.len_prev]; exact he_lt) (by rw [hL.len_next]; exact he_lt)
          have h2 := hlink0.2
          simp only [List.getElem_cons_zero, List.length_cons] at h2
          have hnxt_eq : nxt = next.val[e.ev]'(by change e.ev < next.length; rw [hL.len_next]; exact he_lt) := by
            rw [vnxt]; simp only [hu_head]
          have hnxt_val_ne : nxt.val ≠ U32.max := fun h => hnxt_none ((eq_none_ev_iff nxt).mpr h)
          rw [hnxt_eq, h2] at hnxt_val_ne ⊢
          cases hrest : rest with
          | nil =>
            simp only [hrest, List.length_nil, Nat.zero_add, ↓reduceDIte] at hnxt_val_ne
            exact absurd rfl hnxt_val_ne
          | cons r rs =>
            simp only [List.length_cons, List.getElem_cons_succ, List.getElem_cons_zero]
            exact (hL.valid.1 r (by rw [hrest]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
        have hnxt_lt_n : UScalar.cast .Usize nxt < n := by
          change (UScalar.cast .Usize nxt).val < n.val; rw [u32_to_usize_val, hn]; exact hnxt_lt_E
        have hnxt_p_lt : (UScalar.cast .Usize nxt).val < (prev.set (UScalar.cast .Usize head) spray.NONE_EV).length := by
          rw [vec_set_len, hL.len_prev, u32_to_usize_val]; exact hnxt_lt_E
        obtain ⟨_, b_p2, hm_p2, _, hbp2⟩ :=
          vec_index_mut_ok (prev.set (UScalar.cast .Usize head) spray.NONE_EV) (UScalar.cast .Usize nxt) hnxt_p_lt
        rw [← vnxt] at hpop
        simp only [hnxt_none, ↓reduceIte] at hpop
        obtain ⟨v', p', n', hd', tl', ct', hrec, hL', hlen', huntil'⟩ :=
          ih _ _ _ nxt tail cnt1 g1 hpop.1 hpop.2.1 hpop.2.2
            (by simp only [List.length_cons] at hguard; omega)
        refine ⟨v', p', n', hd', tl', ct', ?_, hL', hlen', huntil'⟩
        simp only [hhead_ne, ↓reduceIte, hguard_lt, lift, bind_ok, hhead_not_ge,
          alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
          hu_val, hnot_gt, hnxt, hm_v, hm_p, hm_n, hnxt_none, hnxt_lt_n,
          hcnt_pos, hcnt1, hg1]
        change (do
          let (v3, v4, v5, i4) ← (do
            let (v6, v7, v8) ← (do
              let (_, b) ← (b_p spray.NONE_EV).index_mut_usize (UScalar.cast .Usize nxt)
              ok (b_v 0#u64, b spray.NONE_EV, b_n spray.NONE_EV))
            ok (v6, v7, v8, tail))
          spray.feedback_expire_loop v3 v4 v5 nxt i4 cnt1 now n g1) = _
        rw [hbp, hm_p2]; simp only [rbind_ok]
        rw [hbv, hbn, hbp2]; exact hrec

/-- `spray::feedback_expire` refines `SpraySpec.fifoExpire` and preserves `ConcreteFifoInv`. -/
theorem feedback_expire_refines {E : Nat} {fb : spray.SprayFeedbackState} {q : List FifoEntry}
    (hinv : ConcreteFifoInv E fb q) (now : U64) :
    ∃ fb',
      spray.feedback_expire fb now = ok fb' ∧
      fb'.cursor = fb.cursor ∧
      ConcreteFifoInv E fb' (fifoExpire now.val q) := by
  have hn : (alloc.vec.Vec.len fb.blocked_until).val = E := hinv.len_until
  have hguard : (0#usize).val + q.length ≤ E := by
    rw [show (0#usize).val = 0 by simp, Nat.zero_add]; exact fifo_len_le_E hinv.links.valid
  obtain ⟨v', p', n', hd', tl', ct', hrun, hL', hlen', huntil'⟩ :=
    feedback_expire_loop_refines E now (alloc.vec.Vec.len fb.blocked_until) hn
      q fb.blocked_until fb.fifo_prev fb.fifo_next fb.fifo_head fb.fifo_tail fb.fifo_count
      0#usize hinv.links hinv.len_until hinv.until_eq hguard
  let fb' : spray.SprayFeedbackState := {
    cursor := fb.cursor, blocked_until := v', fifo_prev := p', fifo_next := n',
    fifo_head := hd', fifo_tail := tl', fifo_count := ct' }
  refine ⟨fb', by unfold spray.feedback_expire; simp only [hrun, bind_ok]; rfl, rfl, ⟨hL', hlen', huntil'⟩⟩

private theorem concrete_unlink {E : Nat}
    {prev next : alloc.vec.Vec U32} {head tail count count1 : U32} {q : List FifoEntry}
    (hL : ConcreteLinksInv E prev next head tail count q)
    {ev : U32} {idx : Nat} (hi : idx < q.length) (hev : (q[idx]'hi).ev = ev.val)
    (hcnt1 : count1.val = q.length - 1) :
    let ev_u : Usize := UScalar.cast .Usize ev
    have hev_lt : ev_u.val < E := by
      rw [u32_to_usize_val, ← hev]; exact (hL.valid.1 _ (List.getElem_mem hi)).1
    let p := prev.val[ev_u.val]'(by change ev_u.val < prev.length; rw [hL.len_prev]; exact hev_lt)
    let n := next.val[ev_u.val]'(by change ev_u.val < next.length; rw [hL.len_next]; exact hev_lt)
    let next1 := if p = spray.NONE_EV then next else next.set (UScalar.cast .Usize p) n
    let head1 := if p = spray.NONE_EV then n else head
    let prev1 := if n = spray.NONE_EV then prev else prev.set (UScalar.cast .Usize n) p
    let tail1 := if n = spray.NONE_EV then p else tail
    let prev2 := prev1.set ev_u spray.NONE_EV
    let next2 := next1.set ev_u spray.NONE_EV
    let q2 := q.eraseIdx idx
    ConcreteLinksInv E prev2 next2 head1 tail1 count1 q2 ∧
    q2 = q.filter (fun e => e.ev != ev.val) ∧
    ev.val ∉ q2.map (·.ev) := by
  have hev_lt_E : ev.val < E := by rw [← hev]; exact (hL.valid.1 _ (List.getElem_mem hi)).1
  have hE_lt_max : E < U32.max := by have := hL.e_bound; rw [u32_max_val]; unfold maxEntropyCount at this; omega
  have hu_ev : (UScalar.cast .Usize ev).val = ev.val := u32_to_usize_val ev
  have hlink_i := hL.links_in idx hi (by rw [hL.len_prev, hev]; exact hev_lt_E) (by rw [hL.len_next, hev]; exact hev_lt_E)
  dsimp only
  set ev_u : Usize := UScalar.cast .Usize ev
  set p := prev.val[ev_u.val]'(by change ev_u.val < prev.length; rw [hL.len_prev, hu_ev]; exact hev_lt_E)
  set n := next.val[ev_u.val]'(by change ev_u.val < next.length; rw [hL.len_next, hu_ev]; exact hev_lt_E)
  have hp_val : p.val = if h0 : idx = 0 then U32.max else (q[idx - 1]'(by omega)).ev := by
    have : p = prev.val[(q[idx]'hi).ev]'(by change (q[idx]'hi).ev < prev.length; rw [hL.len_prev, hev]; exact hev_lt_E) := by
      simp only [p, hu_ev, hev]
    rw [this]; exact hlink_i.1
  have hn_val : n.val = if hl : idx + 1 = q.length then U32.max else (q[idx + 1]'(by omega)).ev := by
    have : n = next.val[(q[idx]'hi).ev]'(by change (q[idx]'hi).ev < next.length; rw [hL.len_next, hev]; exact hev_lt_E) := by
      simp only [n, hu_ev, hev]
    rw [this]; exact hlink_i.2
  have hp_none_iff : p = spray.NONE_EV ↔ idx = 0 := by
    rw [eq_none_ev_iff, hp_val]
    split
    · rename_i h0; simp [h0]
    · rename_i h0
      have hlt : (q[idx - 1]'(by omega)).ev < E := (hL.valid.1 _ (List.getElem_mem _)).1
      constructor <;> intro h <;> omega
  have hn_none_iff : n = spray.NONE_EV ↔ idx + 1 = q.length := by
    rw [eq_none_ev_iff, hn_val]
    split
    · rename_i hl; simp [hl]
    · rename_i hl
      have hlt : (q[idx + 1]'(by omega)).ev < E := (hL.valid.1 _ (List.getElem_mem _)).1
      constructor <;> intro h <;> omega
  set q2 := q.eraseIdx idx
  have hq2_len : q2.length = q.length - 1 := by simp [q2, List.length_eraseIdx, hi]
  have hq2_len' : (q.eraseIdx idx).length = q.length - 1 := hq2_len
  have hq2_sub : q2.Sublist q := List.eraseIdx_sublist q idx
  have hq2_valid : fifoValid E q2 :=
    ⟨fun x hx => hL.valid.1 x (hq2_sub.subset hx),
     List.Nodup.sublist (hq2_sub.map _) hL.valid.2.1,
     List.Pairwise.sublist (hq2_sub.map _) hL.valid.2.2⟩
  have hq2_not_ev : ev.val ∉ q2.map (·.ev) := by
    intro hm
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rw [List.getElem_eraseIdx] at heq
    split at heq
    · rename_i hlt
      exact ev_ne_of_idx_ne hL.valid.2.1 (by omega) hi (by omega) (heq.trans hev.symm)
    · rename_i hge
      exact ev_ne_of_idx_ne hL.valid.2.1 (by omega) hi (by omega) (heq.trans hev.symm)
  have hq2_filter : q2 = q.filter (fun e => e.ev != ev.val) := by
    have hsplit : q = q.take idx ++ [q[idx]'hi] ++ q.drop (idx + 1) := by
      have h1 := (List.take_append_drop idx q).symm
      rw [List.drop_eq_getElem_cons hi] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1
    have herase : q2 = q.take idx ++ q.drop (idx + 1) := by
      simp [q2, List.eraseIdx_eq_take_drop_succ]
    have hfilt_left : (q.take idx).filter (fun e => e.ev != ev.val) = q.take idx := by
      apply List.filter_eq_self.mpr
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hj_lt : j < idx := by simp at hj; omega
      simp only [List.getElem_take, bne_iff_ne, ne_eq]
      exact fun heq => ev_ne_of_idx_ne hL.valid.2.1 (by omega) hi (by omega) (heq.trans hev.symm)
    have hfilt_right : (q.drop (idx + 1)).filter (fun e => e.ev != ev.val) = q.drop (idx + 1) := by
      apply List.filter_eq_self.mpr
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      simp only [List.getElem_drop, bne_iff_ne, ne_eq]
      exact fun heq => ev_ne_of_idx_ne hL.valid.2.1 (by simp at hj; omega) hi (by omega) (heq.trans hev.symm)
    conv_rhs => rw [hsplit]
    rw [List.filter_append, List.filter_append, hfilt_left, hfilt_right]
    simp [herase, hev]
  set next1 := if p = spray.NONE_EV then next else next.set (UScalar.cast .Usize p) n
  set head1 := if p = spray.NONE_EV then n else head
  set prev1 := if n = spray.NONE_EV then prev else prev.set (UScalar.cast .Usize n) p
  set tail1 := if n = spray.NONE_EV then p else tail
  have hlen_p1 : prev1.length = E := by
    dsimp only [prev1]; split <;> [exact hL.len_prev; rw [vec_set_len, hL.len_prev]]
  have hlen_n1 : next1.length = E := by
    dsimp only [next1]; split <;> [exact hL.len_next; rw [vec_set_len, hL.len_next]]
  refine ⟨⟨hL.e_pos, hL.e_bound, by rw [vec_set_len, hlen_p1], by rw [vec_set_len, hlen_n1],
    hq2_valid, by rw [hcnt1]; exact hq2_len.symm, ?_, ?_, ?_, ?_⟩, hq2_filter, hq2_not_ev⟩
  · intro hnil
    have hq2_zero : q2.length = 0 := by rw [hnil]; rfl
    have hq_len1 : q.length = 1 := by omega
    have hi0 : idx = 0 := by omega
    have hil : idx + 1 = q.length := by omega
    have hpn : p = spray.NONE_EV := hp_none_iff.mpr hi0
    have hnn : n = spray.NONE_EV := hn_none_iff.mpr hil
    simp [head1, tail1, hpn, hnn]
  · intro hne
    have hq2_pos : 0 < q2.length := List.length_pos_of_ne_nil hne
    constructor
    · dsimp only [head1]
      split
      · rename_i hpn
        have hi0 : idx = 0 := hp_none_iff.mp hpn
        have hnl : idx + 1 ≠ q.length := by omega
        have hn_eq : n.val = (q[1]'(by omega)).ev := by
          rw [hn_val]; simp only [hi0, show ¬ (0 + 1 = q.length) by omega, ↓reduceDIte]
        rw [hn_eq]
        simp [q2, hi0]
      · rename_i hpn
        have hi0 : idx ≠ 0 := fun h => hpn (hp_none_iff.mpr h)
        have hh := (hL.nonempty_ends (by intro h; simp [h] at hi)).1
        rw [hh]
        simp [q2, List.getElem_eraseIdx, show 0 < idx by omega]
    · dsimp only [tail1]
      split
      · rename_i hnn
        have hil : idx + 1 = q.length := hn_none_iff.mp hnn
        have hi0 : idx ≠ 0 := by omega
        have hp_eq : p.val = (q[idx - 1]'(by omega)).ev := by rw [hp_val]; simp [hi0]
        rw [hp_eq]
        have hlt : q2.length - 1 < idx := by omega
        simp only [q2, List.getElem_eraseIdx, hlt, ↓reduceDIte]
        have hidx_eq : (q.eraseIdx idx).length - 1 = idx - 1 := by omega
        simp only [hidx_eq]
      · rename_i hnn
        have hil : idx + 1 ≠ q.length := fun h => hnn (hn_none_iff.mpr h)
        have ht := (hL.nonempty_ends (by intro h; simp [h] at hi)).2
        rw [ht]
        have hge : ¬ q2.length - 1 < idx := by omega
        simp only [q2, List.getElem_eraseIdx, hge, ↓reduceDIte]
        have hidx_eq : (q.eraseIdx idx).length - 1 + 1 = q.length - 1 := by omega
        simp only [hidx_eq]
  · intro j hj hp_j hn_j
    let k := if j < idx then j else j + 1
    have hk_lt : k < q.length := by dsimp [k]; split <;> omega
    have hk_ne : k ≠ idx := by dsimp [k]; split <;> omega
    have hqj : q2[j]'hj = q[k]'hk_lt := by
      dsimp only [q2, k]; rw [List.getElem_eraseIdx]; split <;> simp [*]
    have hev_ne : ev.val ≠ (q2[j]'hj).ev := by
      rw [hqj, ← hev]; exact ev_ne_of_idx_ne hL.valid.2.1 hi hk_lt (Ne.symm hk_ne)
    have hlk := hL.links_in k hk_lt
      (by rw [hL.len_prev, ← hqj]; exact (hq2_valid.1 _ (List.getElem_mem hj)).1)
      (by rw [hL.len_next, ← hqj]; exact (hq2_valid.1 _ (List.getElem_mem hj)).1)
    rw [vec_set_get _ _ _ _ hp_j, vec_set_get _ _ _ _ hn_j, hu_ev]
    simp only [hev_ne, ↓reduceIte]
    constructor
    · dsimp only [prev1]
      split
      · rename_i hnn
        have hil : idx + 1 = q.length := hn_none_iff.mp hnn
        have hj_lt : j < idx := by omega
        have hk_eq : k = j := by simp [k, hj_lt]
        have h1 := hlk.1
        simp only [← hqj] at h1
        rw [h1]
        by_cases hj0 : j = 0
        · simp [hj0, hk_eq]
        · simp only [hj0, hk_eq, ↓reduceDIte]
          have hjm : j - 1 < idx := by omega
          simp [q2, List.getElem_eraseIdx, hjm]
      · rename_i hnn
        have hil : idx + 1 ≠ q.length := fun h => hnn (hn_none_iff.mpr h)
        have hn_eq : n.val = (q[idx + 1]'(by omega)).ev := by rw [hn_val]; simp [hil]
        rw [vec_set_get_u32 prev n p (q2[j]'hj).ev
          (by rw [vec_set_len] at hp_j; simpa [prev1, hnn] using hp_j)
          (by rw [vec_set_len, hlen_p1] at hp_j; rw [hL.len_prev]; exact hp_j), hn_eq]
        by_cases hkeq : idx + 1 = k
        · have hj_eq : j = idx := by dsimp [k] at hkeq; split at hkeq <;> omega
          have heq_ev : (q[idx + 1]'(by omega)).ev = (q2[j]'hj).ev := by rw [hqj]; simp only [hkeq]
          simp only [heq_ev, ↓reduceIte, hp_val]
          by_cases hi0 : idx = 0
          · simp [hi0, hj_eq]
          · simp only [hi0, hj_eq, ↓reduceDIte]
            have hlt' : idx - 1 < idx := by omega
            simp [q2, List.getElem_eraseIdx, hlt']
        · have hne_ev : (q[idx + 1]'(by omega)).ev ≠ (q2[j]'hj).ev := by
            rw [hqj]; exact ev_ne_of_idx_ne hL.valid.2.1 (by omega) hk_lt hkeq
          simp only [hne_ev, ↓reduceIte]
          have h1 := hlk.1
          simp only [← hqj] at h1
          rw [h1]
          by_cases hj0 : j = 0
          · have hk0 : k = 0 := by
              dsimp only [k] at hkeq ⊢; subst hj0
              by_cases h0 : 0 < idx
              · simp only [h0, ↓reduceIte] at hkeq ⊢
              · simp only [h0, ↓reduceIte] at hkeq ⊢; omega
            simp [hj0, hk0]
          · have hk0 : k ≠ 0 := by dsimp [k]; split <;> omega
            simp only [hj0, hk0, ↓reduceDIte]
            dsimp only [k] at hkeq ⊢
            by_cases hlt : j < idx
            · simp only [hlt, ↓reduceIte] at hkeq ⊢
              have hjm : j - 1 < idx := by omega
              simp [q2, List.getElem_eraseIdx, hjm]
            · simp only [hlt, ↓reduceIte] at hkeq ⊢
              have hjm : ¬ j - 1 < idx := by omega
              simp only [q2, List.getElem_eraseIdx, hjm, ↓reduceDIte]
              have hidx_eq : j + 1 - 1 = j - 1 + 1 := by omega
              simp only [hidx_eq]
    · dsimp only [next1]
      split
      · rename_i hpn
        have hi0 : idx = 0 := hp_none_iff.mp hpn
        have hk_eq : k = j + 1 := by simp [k, hi0]
        have h2 := hlk.2
        simp only [← hqj] at h2
        rw [h2]
        by_cases hjl : j + 1 = q2.length
        · have hkl : k + 1 = q.length := by omega
          simp [hjl, hkl]
        · have hkl : k + 1 ≠ q.length := by omega
          simp only [hjl, hkl, ↓reduceDIte]
          simp only [q2, List.getElem_eraseIdx, hi0, Nat.not_lt_zero, ↓reduceDIte]
          have hidx_eq : k + 1 = j + 1 + 1 := by omega
          simp only [hidx_eq]
      · rename_i hpn
        have hi0 : idx ≠ 0 := fun h => hpn (hp_none_iff.mpr h)
        have hp_eq : p.val = (q[idx - 1]'(by omega)).ev := by rw [hp_val]; simp [hi0]
        rw [vec_set_get_u32 next p n (q2[j]'hj).ev
          (by rw [vec_set_len] at hn_j; simpa [next1, hpn] using hn_j)
          (by rw [vec_set_len, hlen_n1] at hn_j; rw [hL.len_next]; exact hn_j), hp_eq]
        by_cases hkeq : idx - 1 = k
        · have hj_eq : j = idx - 1 := by dsimp [k] at hkeq; split at hkeq <;> omega
          have heq_ev : (q[idx - 1]'(by omega)).ev = (q2[j]'hj).ev := by rw [hqj]; simp only [hkeq]
          simp only [heq_ev, ↓reduceIte, hn_val]
          by_cases hil : idx + 1 = q.length
          · have hjl : j + 1 = q2.length := by omega
            simp [hil, hjl]
          · have hjl : j + 1 ≠ q2.length := by omega
            simp only [hil, hjl, ↓reduceDIte]
            have hge' : ¬ j + 1 < idx := by omega
            simp only [q2, List.getElem_eraseIdx, hge', ↓reduceDIte]
            have hidx_eq : idx + 1 = j + 1 + 1 := by omega
            simp only [hidx_eq]
        · have hne_ev : (q[idx - 1]'(by omega)).ev ≠ (q2[j]'hj).ev := by
            rw [hqj]; exact ev_ne_of_idx_ne hL.valid.2.1 (by omega) hk_lt hkeq
          simp only [hne_ev, ↓reduceIte]
          have h2 := hlk.2
          simp only [← hqj] at h2
          rw [h2]
          by_cases hjl : j + 1 = q2.length
          · have hkl : k + 1 = q.length := by
              dsimp only [k] at hkeq ⊢
              by_cases hlt : j < idx <;> simp only [hlt, ↓reduceIte] at hkeq ⊢ <;> omega
            simp [hjl, hkl]
          · have hkl : k + 1 ≠ q.length := by
              dsimp only [k] at hkeq ⊢
              by_cases hlt : j < idx <;> simp only [hlt, ↓reduceIte] at hkeq ⊢ <;> omega
            simp only [hjl, hkl, ↓reduceDIte]
            dsimp only [k] at hkeq ⊢
            by_cases hlt : j < idx
            · simp only [hlt, ↓reduceIte] at hkeq ⊢
              have hjp : j + 1 < idx := by omega
              simp [q2, List.getElem_eraseIdx, hjp]
            · simp only [hlt, ↓reduceIte] at hkeq ⊢
              have hjp : ¬ j + 1 < idx := by omega
              simp only [q2, List.getElem_eraseIdx, hjp, ↓reduceDIte]
  · intro x hp_x hn_x hnot_q2
    rw [vec_set_get _ _ _ _ hp_x, vec_set_get _ _ _ _ hn_x, hu_ev]
    by_cases hxeq : ev.val = x
    · simp [hxeq, none_ev_val]
    · simp only [hxeq, ↓reduceIte]
      have hnot_q : x ∉ q.map (·.ev) := by
        intro hm
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        have hmem_f : e ∈ q.filter (fun y => y.ev != ev.val) :=
          List.mem_filter.mpr ⟨he, by simp [Ne.symm hxeq]⟩
        rw [← hq2_filter] at hmem_f
        exact hnot_q2 (List.mem_map.mpr ⟨e, hmem_f, rfl⟩)
      have hout := hL.links_out x (by rw [vec_set_len, hlen_p1] at hp_x; rw [hL.len_prev]; exact hp_x)
        (by rw [vec_set_len, hlen_n1] at hn_x; rw [hL.len_next]; exact hn_x) hnot_q
      constructor
      · dsimp only [prev1]
        split
        · exact hout.1
        · rename_i hnn
          have hil : idx + 1 ≠ q.length := fun h => hnn (hn_none_iff.mpr h)
          have hn_eq : n.val = (q[idx + 1]'(by omega)).ev := by rw [hn_val]; simp [hil]
          have hne_nx : n.val ≠ x := fun h =>
            hnot_q (h ▸ hn_eq ▸ List.mem_map.mpr ⟨q[idx + 1]'(by omega), List.getElem_mem _, rfl⟩)
          rw [vec_set_get_u32 prev n p x
            (by rw [vec_set_len] at hp_x; simpa [prev1, hnn] using hp_x)
            (by rw [vec_set_len, hlen_p1] at hp_x; rw [hL.len_prev]; exact hp_x)]
          simp only [hne_nx, ↓reduceIte, hout.1]
      · dsimp only [next1]
        split
        · exact hout.2
        · rename_i hpn
          have hi0 : idx ≠ 0 := fun h => hpn (hp_none_iff.mpr h)
          have hp_eq : p.val = (q[idx - 1]'(by omega)).ev := by rw [hp_val]; simp [hi0]
          have hne_px : p.val ≠ x := fun h =>
            hnot_q (h ▸ hp_eq ▸ List.mem_map.mpr ⟨q[idx - 1]'(by omega), List.getElem_mem _, rfl⟩)
          rw [vec_set_get_u32 next p n x
            (by rw [vec_set_len] at hn_x; simpa [next1, hpn] using hn_x)
            (by rw [vec_set_len, hlen_n1] at hn_x; rw [hL.len_next]; exact hn_x)]
          simp only [hne_px, ↓reduceIte, hout.2]

private theorem concrete_push_tail {E : Nat}
    {prev next : alloc.vec.Vec U32} {head tail count count' : U32} {q : List FifoEntry}
    (hL : ConcreteLinksInv E prev next head tail count q)
    {ev : U32} {untilNs : Nat}
    (hev : ev.val < E) (hnot : ev.val ∉ q.map (·.ev))
    (hpos : 0 < untilNs) (hmono : ∀ e ∈ q, e.untilNs ≤ untilNs)
    (hcnt' : count'.val = q.length + 1) :
    let ev_u : Usize := UScalar.cast .Usize ev
    let prev' := prev.set ev_u tail
    let next1 := next.set ev_u spray.NONE_EV
    let next' := if tail = spray.NONE_EV then next1 else next1.set (UScalar.cast .Usize tail) ev
    let head' := if tail = spray.NONE_EV then ev else head
    let q' := q ++ [{ ev := ev.val, untilNs := untilNs }]
    ConcreteLinksInv E prev' next' head' ev count' q' := by
  have hu_ev : (UScalar.cast .Usize ev).val = ev.val := u32_to_usize_val ev
  have hE_lt_max : E < U32.max := by have := hL.e_bound; rw [u32_max_val]; unfold maxEntropyCount at this; omega
  let q' := q ++ [{ ev := ev.val, untilNs := untilNs }]
  have hv' : fifoValid E q' := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; rcases List.mem_append.mp he with h1 | h2
      · exact hL.valid.1 e h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hev, hpos⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hL.valid.2.1, by simp, ?_⟩
      intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot ha
    · rw [List.map_append, List.map_singleton, List.pairwise_append]
      refine ⟨hL.valid.2.2, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha; exact hmono e he
  dsimp only
  cases hq : q with
  | nil =>
    have ht_none : tail = spray.NONE_EV := (hL.empty_ends hq).2
    simp only [ht_none, ↓reduceIte]
    refine ⟨hL.e_pos, hL.e_bound, by rw [vec_set_len, hL.len_prev], by rw [vec_set_len, hL.len_next],
      by simpa [q', hq] using hv', by simpa [hq] using hcnt',
      fun h => by simp at h, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · intro i hi hp hn
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rw [vec_set_get _ _ _ _ hp, vec_set_get _ _ _ _ hn, hu_ev]
      simp [none_ev_val]
    · intro x hp hn hnot'
      have hne : ev.val ≠ x := fun h => hnot' (by simp [h])
      rw [vec_set_get _ _ _ _ hp, vec_set_get _ _ _ _ hn, hu_ev]
      simp only [hne, ↓reduceIte]
      rw [hq] at hL
      exact hL.links_out x (by rw [vec_set_len] at hp; exact hp) (by rw [vec_set_len] at hn; exact hn) (by simp)
  | cons a rest =>
    have hne_nil : q ≠ [] := by rw [hq]; simp
    have ht_val : tail.val = (q[q.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_nil) (by omega))).ev :=
      (hL.nonempty_ends hne_nil).2
    have ht_lt : tail.val < E := by
      rw [ht_val]; exact (hL.valid.1 _ (List.getElem_mem _)).1
    have ht_ne : tail ≠ spray.NONE_EV := ne_none_ev_of_lt_max (by omega)
    have hu_t : (UScalar.cast .Usize tail).val = tail.val := u32_to_usize_val tail
    simp only [ht_ne, ↓reduceIte]
    refine ⟨hL.e_pos, hL.e_bound,
      by rw [vec_set_len, hL.len_prev],
      by rw [vec_set_len, vec_set_len, hL.len_next],
      by simpa [q', hq] using hv',
      by simpa [hq] using hcnt',
      fun h => by simp at h, ?_, ?_, ?_⟩
    · intro _
      constructor
      · have hh := (hL.nonempty_ends hne_nil).1
        simp only [hq] at hh ⊢; exact hh
      · simp [List.getElem_append_right]
    · intro i hi hp hn
      have hlen_q' : (a :: rest ++ ([{ ev := ev.val, untilNs := untilNs }] : List FifoEntry)).length = (a :: rest).length + 1 := by simp
      by_cases hil : i = (a :: rest).length
      · subst hil
        have hel : (a :: rest ++ ([{ ev := ev.val, untilNs := untilNs }] : List FifoEntry))[(a :: rest).length]'hi =
            { ev := ev.val, untilNs := untilNs } := by simp
        rw [vec_set_get _ _ _ _ hp, vec_set_get _ _ _ _ hn, hu_ev, hu_t]
        have hne_te : tail.val ≠ ev.val := fun h => by
          rw [ht_val] at h
          exact hnot (h ▸ List.mem_map.mpr ⟨q[q.length - 1]'_, List.getElem_mem _, rfl⟩)
        simp only [hel, ↓reduceIte, hne_te]
        rw [vec_set_get _ _ _ _ (by rw [vec_set_len, hel] at hn; exact hn), hu_ev]
        simp only [↓reduceIte, none_ev_val, List.length_append, List.length_cons, List.length_nil,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        refine ⟨?_, by simp⟩
        simp only [hq, List.length_cons, Nat.add_sub_cancel] at ht_val ⊢
        rw [ht_val, List.getElem_append_left (by simp)]
      · have hi_q : i < (a :: rest).length := by omega
        have hel : (a :: rest ++ ([{ ev := ev.val, untilNs := untilNs }] : List FifoEntry))[i]'hi = (a :: rest)[i]'hi_q :=
          List.getElem_append_left hi_q
        have hne_ev : ev.val ≠ ((a :: rest)[i]'hi_q).ev := fun h =>
          hnot (by rw [hq]; exact h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hi_q, rfl⟩)
        have hi_q' : i < q.length := by rw [hq]; exact hi_q
        have hli := hL.links_in i hi_q'
          (by rw [hL.len_prev]; exact (hL.valid.1 _ (List.getElem_mem hi_q')).1)
          (by rw [hL.len_next]; exact (hL.valid.1 _ (List.getElem_mem hi_q')).1)
        rw [vec_set_get _ _ _ _ hp, vec_set_get _ _ _ _ hn, hu_ev, hu_t]
        simp only [hel, hne_ev, ↓reduceIte]
        constructor
        · simp only [hq] at hli
          rw [hli.1]
          by_cases hi0 : i = 0
          · simp [hi0]
          · simp only [hi0, ↓reduceDIte, List.getElem_append_left (by omega : i - 1 < (a :: rest).length)]
        · by_cases hlast : i + 1 = (a :: rest).length
          · have hteq : tail.val = ((a :: rest)[i]'hi_q).ev := by
              simp only [hq] at ht_val; rw [ht_val]
              have hidx_eq : (a :: rest).length - 1 = i := by omega
              simp only [hidx_eq]
            simp only [hteq, ↓reduceIte]
            have hne_len : i + 1 ≠ (a :: rest ++ ([{ ev := ev.val, untilNs := untilNs }] : List FifoEntry)).length := by omega
            simp only [hne_len, ↓reduceDIte]
            simp [hlast]
          · have htne : tail.val ≠ ((a :: rest)[i]'hi_q).ev := by
              simp only [hq] at ht_val; rw [ht_val]
              exact ev_ne_of_idx_ne (by simpa [hq] using hL.valid.2.1) (by simp) hi_q (by omega)
            simp only [htne, ↓reduceIte]
            rw [vec_set_get _ _ _ _ (by rw [vec_set_len, hel] at hn; exact hn), hu_ev]
            simp only [hne_ev, ↓reduceIte]
            simp only [hq] at hli
            rw [hli.2]
            have hne_len : i + 1 ≠ (a :: rest ++ ([{ ev := ev.val, untilNs := untilNs }] : List FifoEntry)).length := by omega
            simp only [hlast, hne_len, ↓reduceDIte, List.getElem_append_left (by omega : i + 1 < (a :: rest).length)]
    · intro x hp hn hnot'
      have hne_ev : ev.val ≠ x := fun h => hnot' (by simp [h])
      have hnot_q : x ∉ q.map (·.ev) := fun h => hnot' (by rw [List.map_append, List.mem_append]; left; rwa [← hq])
      have hne_t : tail.val ≠ x := fun h =>
        hnot_q (h ▸ ht_val ▸ List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
      rw [vec_set_get _ _ _ _ hp, vec_set_get _ _ _ _ hn, hu_ev, hu_t]
      simp only [hne_ev, hne_t, ↓reduceIte]
      rw [vec_set_get _ _ _ _ (by rw [vec_set_len] at hn; exact hn), hu_ev]
      simp only [hne_ev, ↓reduceIte]
      exact hL.links_out x (by rw [vec_set_len] at hp; exact hp)
        (by rw [vec_set_len, vec_set_len] at hn; exact hn) hnot_q

/-- `spray::feedback_penalize` refines `SpraySpec.onMarkedFeedback` and preserves `ConcreteFifoInv`. -/
theorem feedback_penalize_refines {E : Nat} {fb : spray.SprayFeedbackState} {q : List FifoEntry}
    (hinv : ConcreteFifoInv E fb q) (hold_ns now : U64) (ev : U32)
    (hmono : ∀ e ∈ q, e.untilNs ≤ now.val + hold_ns.val) :
    let st : FeedbackState := { sendOrdinal := 0, cursor := fb.cursor.val, blockedUntil := fifoLookup q }
    match SpraySpec.onMarkedFeedback E hold_ns.val now.val ev.val st with
    | none => spray.feedback_penalize fb hold_ns now ev = ok (false, fb)
    | some st' =>
        ∃ fb' q',
          spray.feedback_penalize fb hold_ns now ev = ok (true, fb') ∧
          fb'.cursor = fb.cursor ∧
          ConcreteFifoInv E fb' q' ∧
          (∀ x, fifoLookup q' x = st'.blockedUntil x) ∧
          (∀ e ∈ q', e.untilNs ≤ now.val + hold_ns.val) := by
  have hlen_u : (alloc.vec.Vec.len fb.blocked_until).val = E := hinv.len_until
  have hlen_p : (alloc.vec.Vec.len fb.fifo_prev).val = E := hinv.links.len_prev
  have hlen_n : (alloc.vec.Vec.len fb.fifo_next).val = E := hinv.links.len_next
  have hpeq : (alloc.vec.Vec.len fb.fifo_prev != alloc.vec.Vec.len fb.blocked_until) = false := by
    have : alloc.vec.Vec.len fb.fifo_prev = alloc.vec.Vec.len fb.blocked_until :=
      (UScalar.eq_equiv _ _).mpr (by rw [hlen_p, hlen_u])
    simp [this]
  have hneq : (alloc.vec.Vec.len fb.fifo_next != alloc.vec.Vec.len fb.blocked_until) = false := by
    have : alloc.vec.Vec.len fb.fifo_next = alloc.vec.Vec.len fb.blocked_until :=
      (UScalar.eq_equiv _ _).mpr (by rw [hlen_n, hlen_u])
    simp [this]
  have hu_ev := u32_to_usize_val ev
  unfold SpraySpec.onMarkedFeedback
  dsimp only
  by_cases hhold0 : hold_ns.val = 0
  · have hh0' : hold_ns = 0#u64 := (UScalar.eq_equiv _ _).mpr hhold0
    have hbad : (decide (ev.val ≥ E) || decide (hold_ns.val = 0) || decide (now.val + hold_ns.val ≥ SeededSpec.word)) = true := by
      simp [hhold0]
    simp only [hbad, ↓reduceIte]
    unfold spray.feedback_penalize; simp [lift, bind_ok, hh0']
  · have hh0' : hold_ns ≠ 0#u64 := fun h => hhold0 (congrArg UScalar.val h)
    by_cases hev_ge : ev.val ≥ E
    · have hev_ge' : fb.blocked_until.val.length ≤ ev.val := by
        change fb.blocked_until.length ≤ _; rw [hinv.len_until]; exact hev_ge
      have hbad : (decide (ev.val ≥ E) || decide (hold_ns.val = 0) || decide (now.val + hold_ns.val ≥ SeededSpec.word)) = true := by
        simp [hev_ge]
      simp only [hbad, ↓reduceIte]
      unfold spray.feedback_penalize; simp [lift, bind_ok, hh0', hu_ev, hev_ge']
    · have hev_lt : ev.val < E := by omega
      have hev_not_ge : ¬ UScalar.cast .Usize ev >= alloc.vec.Vec.len fb.blocked_until := by
        intro h; have : (alloc.vec.Vec.len fb.blocked_until).val ≤ (UScalar.cast .Usize ev).val := h
        rw [hlen_u, hu_ev] at this; omega
      by_cases hovf : now.val + hold_ns.val ≥ SeededSpec.word
      · have hnone := (checked_add_u64_spec now hold_ns).2 hovf
        have hbad : (decide (ev.val ≥ E) || decide (hold_ns.val = 0) || decide (now.val + hold_ns.val ≥ SeededSpec.word)) = true := by
          simp [hovf]
        simp only [hbad, ↓reduceIte]
        unfold spray.feedback_penalize
        simp [lift, bind_ok, hh0', hpeq, hneq, hnone]
      · have hlt_w : now.val + hold_ns.val < SeededSpec.word := by omega
        obtain ⟨until_u, huntil_u, vuntil⟩ := (checked_add_u64_spec now hold_ns).1 hlt_w
        have hgood : (decide (ev.val ≥ E) || decide (hold_ns.val = 0) || decide (now.val + hold_ns.val ≥ SeededSpec.word)) = false := by
          simp [Nat.not_le.mpr hev_lt, hhold0, Nat.not_le.mpr hlt_w]
        simp only [hgood, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨fb1, hfb1, hcur1, hinv1⟩ := feedback_expire_refines hinv now
        let q1 := fifoExpire now.val q
        have hmono1 : ∀ e ∈ q1, e.untilNs ≤ now.val + hold_ns.val :=
          fun e he => hmono e (mem_fifoExpire_subset he)
        have hev_u1 : (UScalar.cast .Usize ev).val < fb1.blocked_until.length := by rw [hinv1.len_until, hu_ev]; exact hev_lt
        obtain ⟨old, hold, vold⟩ := success (alloc.vec.Vec.index_usize_spec fb1.blocked_until (UScalar.cast .Usize ev) hev_u1)
        have vold_eq : old.val = fifoLookup q1 ev.val := by
          rw [vold]; have h1 := hinv1.until_eq (UScalar.cast .Usize ev).val hev_u1; rw [h1, hu_ev]
        have hexp_eq : ∀ x, fifoLookup q1 x = expirePenalties now.val (fifoLookup q) x :=
          fun x => fifoExpire_lookup (ev := x) hinv.links.valid
        by_cases hold0 : old.val = 0
        · have hold0' : (old != 0#u64) = false := by
            have : old = 0#u64 := (UScalar.eq_equiv _ _).mpr hold0; simp [this]
          have hnot_q1 : ev.val ∉ q1.map (·.ev) := by
            intro hm
            obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
            have hlk := fifoLookup_mem_eq hinv1.links.valid.2.1 he
            have hpos := (hinv1.links.valid.1 e he).2
            rw [heq, ← vold_eq, hold0] at hlk; omega
          have hev_p1 : (UScalar.cast .Usize ev).val < fb1.fifo_prev.length := by rw [hinv1.links.len_prev, hu_ev]; exact hev_lt
          have hev_n1 : (UScalar.cast .Usize ev).val < fb1.fifo_next.length := by rw [hinv1.links.len_next, hu_ev]; exact hev_lt
          obtain ⟨_, b_u, hm_u, _, hbu⟩ := vec_index_mut_ok fb1.blocked_until (UScalar.cast .Usize ev) hev_u1
          obtain ⟨_, b_p, hm_p, _, hbp⟩ := vec_index_mut_ok fb1.fifo_prev (UScalar.cast .Usize ev) hev_p1
          obtain ⟨_, b_n, hm_n, _, hbn⟩ := vec_index_mut_ok fb1.fifo_next (UScalar.cast .Usize ev) hev_n1
          have hcnt_lt : fb1.fifo_count.val + 1 ≤ U32.max := by
            have := fifo_len_le_E hinv1.links.valid; have := hinv1.links.e_bound
            rw [hinv1.links.count_eq, u32_max_val]; unfold maxEntropyCount at this; omega
          obtain ⟨cnt', hcnt', vcnt'⟩ := success (U32.add_spec (x := fb1.fifo_count) (y := 1#u32) (by
            rw [show (1#u32).val = 1 by simp]; exact hcnt_lt))
          have vcnt'_eq : cnt'.val = q1.length + 1 := by
            rw [vcnt', hinv1.links.count_eq, show (1#u32).val = 1 by simp]
          have hpush := concrete_push_tail hinv1.links hev_lt hnot_q1 (by omega : 0 < until_u.val)
            (by intro e he; rw [vuntil]; exact hmono1 e he) vcnt'_eq
          dsimp only at hpush
          let q' := q1 ++ [{ ev := ev.val, untilNs := until_u.val }]
          have hq'_pen : q' = fifoPenalize now.val hold_ns.val ev.val q := by
            unfold fifoPenalize
            have hfilt : q1.filter (fun e => e.ev != ev.val) = q1 := by
              apply List.filter_eq_self.mpr; intro e he
              simp only [bne_iff_ne, ne_eq]
              intro heq; exact hnot_q1 (heq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
            have hmax : max (fifoLookup q1 ev.val) (now.val + hold_ns.val) = until_u.val := by
              rw [← vold_eq, hold0, Nat.zero_max, vuntil]
            simp only [q', q1, hfilt, hmax]
          have huntil' : ∀ x (hx : x < (fb1.blocked_until.set (UScalar.cast .Usize ev) until_u).length),
              ((fb1.blocked_until.set (UScalar.cast .Usize ev) until_u).val[x]'hx).val = fifoLookup q' x := by
            intro x hx
            rw [vec_set_get _ _ _ _ hx, hu_ev, hq'_pen, fifoPenalize_lookup hinv.links.valid]
            by_cases hxeq : ev.val = x
            · subst hxeq
              simp only [↓reduceIte, ← hexp_eq, ← vold_eq, hold0, Nat.zero_max, vuntil]
            · simp only [hxeq, Ne.symm hxeq, ↓reduceIte, ← hexp_eq]
              exact hinv1.until_eq x (by rw [vec_set_len] at hx; exact hx)
          by_cases ht_none : fb1.fifo_tail = spray.NONE_EV
          · let fb_res : spray.SprayFeedbackState := {
              cursor := fb1.cursor,
              blocked_until := fb1.blocked_until.set (UScalar.cast .Usize ev) until_u,
              fifo_prev := fb1.fifo_prev.set (UScalar.cast .Usize ev) fb1.fifo_tail,
              fifo_next := fb1.fifo_next.set (UScalar.cast .Usize ev) spray.NONE_EV,
              fifo_head := ev, fifo_tail := ev, fifo_count := cnt' }
            refine ⟨fb_res, q', ?_, hcur1, ?_, ?_, ?_⟩
            · unfold spray.feedback_penalize
              simp only [lift, bind_ok, hh0', hev_not_ge, hpeq, hneq, Bool.false_eq_true, ↓reduceIte,
                huntil_u, hfb1, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
                hold, hold0', hm_u, hm_p, hm_n, ht_none, hcnt']
              change ok (true, spray.SprayFeedbackState.mk
                fb1.cursor (b_u until_u) (b_p spray.NONE_EV) (b_n spray.NONE_EV) ev ev cnt') = _
              simp only [fb_res, ht_none, hbu, hbp, hbn]
            · exact ⟨by simpa [fb_res, q', q1, ht_none] using hpush, by rw [vec_set_len, hinv1.len_until], huntil'⟩
            · intro x; rw [hq'_pen, fifoPenalize_lookup hinv.links.valid]
            · intro e he; rcases List.mem_append.mp he with h1 | h2
              · exact hmono1 e h1
              · simp only [List.mem_singleton] at h2; subst h2; dsimp only; omega
          · have ht_lt : fb1.fifo_tail.val < E := by
              cases hq1 : q1 with
              | nil => exact absurd (hinv1.links.empty_ends hq1).2 ht_none
              | cons _ _ =>
                have ht := (hinv1.links.nonempty_ends (by change q1 ≠ []; rw [hq1]; simp)).2
                rw [ht]; exact (hinv1.links.valid.1 _ (List.getElem_mem _)).1
            have ht_n1 : (UScalar.cast .Usize fb1.fifo_tail).val < (fb1.fifo_next.set (UScalar.cast .Usize ev) spray.NONE_EV).length := by
              rw [vec_set_len, hinv1.links.len_next, u32_to_usize_val]; exact ht_lt
            obtain ⟨_, b_nt, hm_nt, _, hbnt⟩ := vec_index_mut_ok
              (fb1.fifo_next.set (UScalar.cast .Usize ev) spray.NONE_EV) (UScalar.cast .Usize fb1.fifo_tail) ht_n1
            let fb_res : spray.SprayFeedbackState := {
              cursor := fb1.cursor,
              blocked_until := fb1.blocked_until.set (UScalar.cast .Usize ev) until_u,
              fifo_prev := fb1.fifo_prev.set (UScalar.cast .Usize ev) fb1.fifo_tail,
              fifo_next := (fb1.fifo_next.set (UScalar.cast .Usize ev) spray.NONE_EV).set (UScalar.cast .Usize fb1.fifo_tail) ev,
              fifo_head := fb1.fifo_head, fifo_tail := ev, fifo_count := cnt' }
            refine ⟨fb_res, q', ?_, hcur1, ?_, ?_, ?_⟩
            · unfold spray.feedback_penalize
              simp only [lift, bind_ok, hh0', hev_not_ge, hpeq, hneq, Bool.false_eq_true, ↓reduceIte,
                huntil_u, hfb1, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
                hold, hold0', hm_u, hm_p, hm_n, ht_none, hcnt']
              change (do
                let (v, v1, v2, i2) ← (do
                  let (_, b) ← (b_n spray.NONE_EV).index_mut_usize (UScalar.cast .Usize fb1.fifo_tail)
                  ok (b_u until_u, b_p fb1.fifo_tail, b ev, fb1.fifo_head))
                ok (true, spray.SprayFeedbackState.mk fb1.cursor v v1 v2 i2 ev cnt')) = _
              rw [hbn, hm_nt]; simp only [rbind_ok]
              rw [hbu, hbp, hbnt]
            · exact ⟨by simpa [fb_res, q', q1, ht_none] using hpush, by rw [vec_set_len, hinv1.len_until], huntil'⟩
            · intro x; rw [hq'_pen, fifoPenalize_lookup hinv.links.valid]
            · intro e he; rcases List.mem_append.mp he with h1 | h2
              · exact hmono1 e h1
              · simp only [List.mem_singleton] at h2; subst h2; dsimp only; omega
        · have hold_ne : (old != 0#u64) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro h; exact hold0 ((congrArg UScalar.val h).trans (show (0#u64).val = 0 by simp))
          by_cases hge : old.val ≥ until_u.val
          · have hge' : old >= until_u := hge
            refine ⟨fb1, q1, ?_, hcur1, hinv1, ?_, hmono1⟩
            · unfold spray.feedback_penalize
              simp only [lift, bind_ok, hh0', hev_not_ge, hpeq, hneq, Bool.false_eq_true, ↓reduceIte,
                huntil_u, hfb1, alloc.vec.Vec.index_slice_index, hold, hold_ne, hge']
            · intro x
              by_cases hxeq : x = ev.val
              · subst hxeq; simp only [↓reduceIte, ← hexp_eq, ← vold_eq]; omega
              · simp only [hxeq, ↓reduceIte, hexp_eq]
          · have hlt_u : old.val < until_u.val := by omega
            have hnot_ge : ¬ old >= until_u := fun h => by have : until_u.val ≤ old.val := h; omega
            obtain ⟨idx, hidx, hidx_ev⟩ := mem_of_fifoLookup_ne_zero (by rw [← vold_eq]; exact hold0)
            have hev_p1 : (UScalar.cast .Usize ev).val < fb1.fifo_prev.length := by rw [hinv1.links.len_prev, hu_ev]; exact hev_lt
            have hev_n1 : (UScalar.cast .Usize ev).val < fb1.fifo_next.length := by rw [hinv1.links.len_next, hu_ev]; exact hev_lt
            obtain ⟨p, hp, vp⟩ := success (alloc.vec.Vec.index_usize_spec fb1.fifo_prev (UScalar.cast .Usize ev) hev_p1)
            obtain ⟨n, hn, vn⟩ := success (alloc.vec.Vec.index_usize_spec fb1.fifo_next (UScalar.cast .Usize ev) hev_n1)
            have hcnt_sub : 1 ≤ fb1.fifo_count.val := by
              rw [hinv1.links.count_eq]; change 1 ≤ q1.length; omega
            obtain ⟨cnt_m1, hcnt_m1, vcnt_m1, _⟩ := success (U32.sub_spec (x := fb1.fifo_count) (y := 1#u32) (by
              rw [show (1#u32).val = 1 by simp]; exact hcnt_sub))
            have vcnt_m1' : cnt_m1.val = q1.length - 1 := by
              rw [vcnt_m1, hinv1.links.count_eq, show (1#u32).val = 1 by simp]
            obtain ⟨hunl, hq2_filt, hq2_not⟩ := concrete_unlink hinv1.links hidx hidx_ev vcnt_m1'
            set q2 := q1.eraseIdx idx
            have hmono2 : ∀ e ∈ q2, e.untilNs ≤ until_u.val := by
              intro e he
              have he1 : e ∈ q1 := (List.eraseIdx_sublist q1 idx).subset he
              rw [vuntil]; exact hmono1 e he1
            let next1 := if p = spray.NONE_EV then fb1.fifo_next else fb1.fifo_next.set (UScalar.cast .Usize p) n
            let head1 := if p = spray.NONE_EV then n else fb1.fifo_head
            let prev1 := if n = spray.NONE_EV then fb1.fifo_prev else fb1.fifo_prev.set (UScalar.cast .Usize n) p
            let tail1 := if n = spray.NONE_EV then p else fb1.fifo_tail
            have hrun_p : (if p = spray.NONE_EV then ok (fb1.fifo_next, n) else do
                let (_, back) ← fb1.fifo_next.index_mut_usize (UScalar.cast .Usize p)
                ok (back n, fb1.fifo_head)) = ok (next1, head1) := by
              dsimp only [next1, head1]
              by_cases hpn : p = spray.NONE_EV
              · simp [hpn]
              · have hp_lt : p.val < fb1.fifo_next.length := by
                  have hlk := hinv1.links.links_in idx hidx (by rw [hinv1.links.len_prev, hidx_ev]; exact hev_lt)
                    (by rw [hinv1.links.len_next, hidx_ev]; exact hev_lt)
                  have hp_eq : p.val = if _h0 : idx = 0 then U32.max else (q1[idx - 1]'(by omega)).ev := by
                    dsimp only [q1] at hidx_ev ⊢; rw [vp]; simpa only [hu_ev, hidx_ev] using hlk.1
                  have hp_val_ne : p.val ≠ U32.max := fun h => hpn ((eq_none_ev_iff p).mpr h)
                  by_cases h0 : idx = 0
                  · simp only [h0, ↓reduceDIte] at hp_eq; exact absurd hp_eq hp_val_ne
                  · simp only [h0, ↓reduceDIte] at hp_eq
                    rw [hp_eq, hinv1.links.len_next]; exact (hinv1.links.valid.1 _ (List.getElem_mem _)).1
                obtain ⟨_, bp', hmp', _, hbp'⟩ := vec_index_mut_ok fb1.fifo_next (UScalar.cast .Usize p)
                  (by rw [u32_to_usize_val]; exact hp_lt)
                simp only [hpn, ↓reduceIte, hmp', bind_ok]
                change ok (bp' n, fb1.fifo_head) = _
                rw [hbp']
            have hrun_n : (if n = spray.NONE_EV then ok (fb1.fifo_prev, p) else do
                let (_, back) ← fb1.fifo_prev.index_mut_usize (UScalar.cast .Usize n)
                ok (back p, fb1.fifo_tail)) = ok (prev1, tail1) := by
              dsimp only [prev1, tail1]
              by_cases hnn : n = spray.NONE_EV
              · simp [hnn]
              · have hn_lt : n.val < fb1.fifo_prev.length := by
                  have hlk := hinv1.links.links_in idx hidx (by rw [hinv1.links.len_prev, hidx_ev]; exact hev_lt)
                    (by rw [hinv1.links.len_next, hidx_ev]; exact hev_lt)
                  have hn_eq : n.val = if _hl : idx + 1 = q1.length then U32.max else (q1[idx + 1]'(by omega)).ev := by
                    dsimp only [q1] at hidx_ev ⊢; rw [vn]; simpa only [hu_ev, hidx_ev] using hlk.2
                  have hn_val_ne : n.val ≠ U32.max := fun h => hnn ((eq_none_ev_iff n).mpr h)
                  by_cases hl : idx + 1 = q1.length
                  · simp only [hl, ↓reduceDIte] at hn_eq; exact absurd hn_eq hn_val_ne
                  · simp only [hl, ↓reduceDIte] at hn_eq
                    rw [hn_eq, hinv1.links.len_prev]; exact (hinv1.links.valid.1 _ (List.getElem_mem _)).1
                obtain ⟨_, bn', hmn', _, hbn'⟩ := vec_index_mut_ok fb1.fifo_prev (UScalar.cast .Usize n)
                  (by rw [u32_to_usize_val]; exact hn_lt)
                simp only [hnn, ↓reduceIte, hmn', bind_ok]
                change ok (bn' p, fb1.fifo_tail) = _
                rw [hbn']
            have hunl' : ConcreteLinksInv E (prev1.set (UScalar.cast .Usize ev) spray.NONE_EV)
                (next1.set (UScalar.cast .Usize ev) spray.NONE_EV) head1 tail1 cnt_m1 q2 := by
              simpa [prev1, next1, head1, tail1, vp, vn] using hunl
            have hcnt_p1_le : cnt_m1.val + 1 ≤ U32.max := by
              have := fifo_len_le_E hinv1.links.valid; have := hinv1.links.e_bound
              rw [vcnt_m1, hinv1.links.count_eq, u32_max_val]; unfold maxEntropyCount at this; omega
            obtain ⟨cnt_f, hcnt_f, vcnt_f⟩ := success (U32.add_spec (x := cnt_m1) (y := 1#u32) (by
              rw [show (1#u32).val = 1 by simp]; exact hcnt_p1_le))
            have vcnt_f' : cnt_f.val = q2.length + 1 := by
              rw [vcnt_f, vcnt_m1', show (1#u32).val = 1 by simp]; simp [q2, List.length_eraseIdx, hidx]
            have hpush := concrete_push_tail hunl' hev_lt hq2_not (by omega : 0 < until_u.val) hmono2 vcnt_f'
            dsimp only at hpush
            have hlen_p1 : prev1.length = E := by
              dsimp only [prev1]; split <;> [exact hinv1.links.len_prev; rw [vec_set_len, hinv1.links.len_prev]]
            have hlen_n1 : next1.length = E := by
              dsimp only [next1]; split <;> [exact hinv1.links.len_next; rw [vec_set_len, hinv1.links.len_next]]
            obtain ⟨_, bp1, hmp1, _, hbp1⟩ := vec_index_mut_ok prev1 (UScalar.cast .Usize ev) (by rw [hlen_p1, hu_ev]; exact hev_lt)
            obtain ⟨_, bn1, hmn1, _, hbn1⟩ := vec_index_mut_ok next1 (UScalar.cast .Usize ev) (by rw [hlen_n1, hu_ev]; exact hev_lt)
            obtain ⟨_, bu1, hmu1, _, hbu1⟩ := vec_index_mut_ok fb1.blocked_until (UScalar.cast .Usize ev) hev_u1
            obtain ⟨_, bp2, hmp2, _, hbp2⟩ := vec_index_mut_ok (prev1.set (UScalar.cast .Usize ev) spray.NONE_EV)
              (UScalar.cast .Usize ev) (by rw [vec_set_len, hlen_p1, hu_ev]; exact hev_lt)
            obtain ⟨_, bn2, hmn2, _, hbn2⟩ := vec_index_mut_ok (next1.set (UScalar.cast .Usize ev) spray.NONE_EV)
              (UScalar.cast .Usize ev) (by rw [vec_set_len, hlen_n1, hu_ev]; exact hev_lt)
            let q' := q2 ++ [{ ev := ev.val, untilNs := until_u.val }]
            have hq'_pen : q' = fifoPenalize now.val hold_ns.val ev.val q := by
              unfold fifoPenalize
              have hmax : max (fifoLookup q1 ev.val) (now.val + hold_ns.val) = until_u.val := by
                rw [← vold_eq, vuntil]; omega
              simp only [q', q2, hq2_filt, q1, hmax]
            have huntil' : ∀ x (hx : x < (fb1.blocked_until.set (UScalar.cast .Usize ev) until_u).length),
                ((fb1.blocked_until.set (UScalar.cast .Usize ev) until_u).val[x]'hx).val = fifoLookup q' x := by
              intro x hx
              rw [vec_set_get _ _ _ _ hx, hu_ev, hq'_pen, fifoPenalize_lookup hinv.links.valid]
              by_cases hxeq : ev.val = x
              · subst hxeq; simp only [↓reduceIte, ← hexp_eq, ← vold_eq, vuntil]; omega
              · simp only [hxeq, Ne.symm hxeq, ↓reduceIte, ← hexp_eq]
                exact hinv1.until_eq x (by rw [vec_set_len] at hx; exact hx)
            by_cases ht1_none : tail1 = spray.NONE_EV
            · let fb_res : spray.SprayFeedbackState := {
                cursor := fb1.cursor,
                blocked_until := fb1.blocked_until.set (UScalar.cast .Usize ev) until_u,
                fifo_prev := (prev1.set (UScalar.cast .Usize ev) spray.NONE_EV).set (UScalar.cast .Usize ev) tail1,
                fifo_next := (next1.set (UScalar.cast .Usize ev) spray.NONE_EV).set (UScalar.cast .Usize ev) spray.NONE_EV,
                fifo_head := ev, fifo_tail := ev, fifo_count := cnt_f }
              refine ⟨fb_res, q', ?_, hcur1, ?_, ?_, ?_⟩
              · unfold spray.feedback_penalize
                simp only [lift, bind_ok, hh0', hev_not_ge, hpeq, hneq, Bool.false_eq_true, ↓reduceIte,
                  huntil_u, hfb1, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
                  hold, hold_ne, hnot_ge, hp, hn, hrun_p, hrun_n]
                change (do
                  let (_, b1) ← prev1.index_mut_usize (UScalar.cast .Usize ev)
                  let (_, b2) ← next1.index_mut_usize (UScalar.cast .Usize ev)
                  let i3 ← fb1.fifo_count - 1#u32
                  let (_, b3) ← fb1.blocked_until.index_mut_usize (UScalar.cast .Usize ev)
                  let (_, b4) ← (b1 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize ev)
                  let (_, b5) ← (b2 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize ev)
                  let (v4, v5, v6, i4) ←
                    (if tail1 = spray.NONE_EV then ok (b3 until_u, b4 tail1, b5 spray.NONE_EV, ev)
                     else do
                       let (_, b6) ← (b5 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize tail1)
                       ok (b3 until_u, b4 tail1, b6 ev, head1))
                  let i5 ← i3 + 1#u32
                  ok (true, spray.SprayFeedbackState.mk fb1.cursor v4 v5 v6 i4 ev i5)) = _
                rw [hmp1]; simp only [rbind_ok]
                rw [hmn1]; simp only [rbind_ok]
                rw [hcnt_m1]; simp only [rbind_ok]
                rw [hmu1]; simp only [rbind_ok]
                change (do let (_, b4) ← (bp1 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize ev); _) = _
                rw [hbp1, hmp2]; simp only [rbind_ok]
                change (do let (_, b5) ← (bn1 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize ev); _) = _
                rw [hbn1, hmn2]; simp only [rbind_ok]
                change (do
                  let (v4, v5, v6, i4) ←
                    (if tail1 = spray.NONE_EV then ok (bu1 until_u, bp2 tail1, bn2 spray.NONE_EV, ev)
                     else do
                       let (_, b6) ← (bn2 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize tail1)
                       ok (bu1 until_u, bp2 tail1, b6 ev, head1))
                  let i5 ← cnt_m1 + 1#u32
                  ok (true, spray.SprayFeedbackState.mk fb1.cursor v4 v5 v6 i4 ev i5)) = _
                simp only [ht1_none, ↓reduceIte, rbind_ok]
                rw [hcnt_f]; simp only [rbind_ok, fb_res, ht1_none, hbu1, hbp2, hbn2]
              · exact ⟨by simpa [fb_res, q', ht1_none] using hpush, by rw [vec_set_len, hinv1.len_until], huntil'⟩
              · intro x; rw [hq'_pen, fifoPenalize_lookup hinv.links.valid]
              · intro e he; rcases List.mem_append.mp he with h1 | h2
                · rw [← vuntil]; exact hmono2 e h1
                · simp only [List.mem_singleton] at h2; subst h2; dsimp only; omega
            · have ht1_lt : tail1.val < E := by
                cases hq2 : q2 with
                | nil => exact absurd (hunl'.empty_ends hq2).2 ht1_none
                | cons _ _ =>
                  have ht := (hunl'.nonempty_ends (by rw [hq2]; simp)).2
                  rw [ht]; exact (hunl'.valid.1 _ (List.getElem_mem _)).1
              have ht1_n : (UScalar.cast .Usize tail1).val <
                  ((next1.set (UScalar.cast .Usize ev) spray.NONE_EV).set (UScalar.cast .Usize ev) spray.NONE_EV).length := by
                rw [vec_set_len, vec_set_len, hlen_n1, u32_to_usize_val]; exact ht1_lt
              obtain ⟨_, b_nt1, hm_nt1, _, hbnt1⟩ := vec_index_mut_ok
                ((next1.set (UScalar.cast .Usize ev) spray.NONE_EV).set (UScalar.cast .Usize ev) spray.NONE_EV)
                (UScalar.cast .Usize tail1) ht1_n
              let fb_res : spray.SprayFeedbackState := {
                cursor := fb1.cursor,
                blocked_until := fb1.blocked_until.set (UScalar.cast .Usize ev) until_u,
                fifo_prev := (prev1.set (UScalar.cast .Usize ev) spray.NONE_EV).set (UScalar.cast .Usize ev) tail1,
                fifo_next := ((next1.set (UScalar.cast .Usize ev) spray.NONE_EV).set (UScalar.cast .Usize ev) spray.NONE_EV).set (UScalar.cast .Usize tail1) ev,
                fifo_head := head1, fifo_tail := ev, fifo_count := cnt_f }
              refine ⟨fb_res, q', ?_, hcur1, ?_, ?_, ?_⟩
              · unfold spray.feedback_penalize
                simp only [lift, bind_ok, hh0', hev_not_ge, hpeq, hneq, Bool.false_eq_true, ↓reduceIte,
                  huntil_u, hfb1, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
                  hold, hold_ne, hnot_ge, hp, hn, hrun_p, hrun_n]
                change (do
                  let (_, b1) ← prev1.index_mut_usize (UScalar.cast .Usize ev)
                  let (_, b2) ← next1.index_mut_usize (UScalar.cast .Usize ev)
                  let i3 ← fb1.fifo_count - 1#u32
                  let (_, b3) ← fb1.blocked_until.index_mut_usize (UScalar.cast .Usize ev)
                  let (_, b4) ← (b1 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize ev)
                  let (_, b5) ← (b2 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize ev)
                  let (v4, v5, v6, i4) ←
                    (if tail1 = spray.NONE_EV then ok (b3 until_u, b4 tail1, b5 spray.NONE_EV, ev)
                     else do
                       let (_, b6) ← (b5 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize tail1)
                       ok (b3 until_u, b4 tail1, b6 ev, head1))
                  let i5 ← i3 + 1#u32
                  ok (true, spray.SprayFeedbackState.mk fb1.cursor v4 v5 v6 i4 ev i5)) = _
                rw [hmp1]; simp only [rbind_ok]
                rw [hmn1]; simp only [rbind_ok]
                rw [hcnt_m1]; simp only [rbind_ok]
                rw [hmu1]; simp only [rbind_ok]
                change (do let (_, b4) ← (bp1 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize ev); _) = _
                rw [hbp1, hmp2]; simp only [rbind_ok]
                change (do let (_, b5) ← (bn1 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize ev); _) = _
                rw [hbn1, hmn2]; simp only [rbind_ok]
                change (do
                  let (v4, v5, v6, i4) ←
                    (if tail1 = spray.NONE_EV then ok (bu1 until_u, bp2 tail1, bn2 spray.NONE_EV, ev)
                     else do
                       let (_, b6) ← (bn2 spray.NONE_EV).index_mut_usize (UScalar.cast .Usize tail1)
                       ok (bu1 until_u, bp2 tail1, b6 ev, head1))
                  let i5 ← cnt_m1 + 1#u32
                  ok (true, spray.SprayFeedbackState.mk fb1.cursor v4 v5 v6 i4 ev i5)) = _
                simp only [ht1_none, ↓reduceIte, hbn2, hm_nt1, bind_ok]
                change (do
                  let __x ← ok (bu1 until_u, bp2 tail1, b_nt1 ev, head1)
                  let i5 ← cnt_m1 + 1#u32
                  ok (true, spray.SprayFeedbackState.mk fb1.cursor __x.1 __x.2.1 __x.2.2.1 __x.2.2.2 ev i5)) = _
                simp only [rbind_ok, hcnt_f, fb_res, hbu1, hbp2, hbnt1]
              · exact ⟨by simpa [fb_res, q', ht1_none] using hpush, by rw [vec_set_len, hinv1.len_until], huntil'⟩
              · intro x; rw [hq'_pen, fifoPenalize_lookup hinv.links.valid]
              · intro e he; rcases List.mem_append.mp he with h1 | h2
                · rw [← vuntil]; exact hmono2 e h1
                · simp only [List.mem_singleton] at h2; subst h2; dsimp only; omega

/-- `spray::feedback_select` refines `SpraySpec.selectFeedback` (UE 1.0.2 §3.6.16.4),
preserving both `ConcreteFifoInv` and `CacheValid`. -/
theorem feedback_select_refines {E : Nat} {fb : spray.SprayFeedbackState} {q : List FifoEntry}
    (seed key : U64) (E_u32 : U32) (saturated_pct : U8) (now send_ordinal : U64)
    (cache : SprayEpochCache)
    (hE_eq : E_u32.val = E)
    (hinv : ConcreteFifoInv E fb q)
    (hcv : CacheValid seed.val key.val E cache) :
    let st : FeedbackState := { sendOrdinal := send_ordinal.val, cursor := fb.cursor.val, blockedUntil := fifoLookup q }
    ∃ res fb' cache',
      spray.feedback_select seed key E_u32 saturated_pct now send_ordinal fb cache =
        ok (res, fb', cache') ∧
      CacheValid seed.val key.val E cache' ∧
      match SpraySpec.selectFeedback seed.val key.val E saturated_pct.val now.val st with
      | none => res = none
      | some (ev_spec, st') =>
          ∃ ev next_j,
            res = some (ev, next_j) ∧
            ev.val = ev_spec ∧
            next_j.val = st'.sendOrdinal ∧
            fb'.cursor.val = st'.cursor ∧
            ConcreteFifoInv E fb' (fifoExpire now.val q) ∧
            (∀ x, fifoLookup (fifoExpire now.val q) x = st'.blockedUntil x) := by
  have hE1 : 1 ≤ E := hinv.links.e_pos
  have hE_ne0 : E_u32 ≠ 0#u32 := fun h => by have := congrArg UScalar.val h; simp at this; omega
  have hlen_eq : (alloc.vec.Vec.len fb.blocked_until != UScalar.cast .Usize E_u32) = false := by
    have : alloc.vec.Vec.len fb.blocked_until = UScalar.cast .Usize E_u32 :=
      (UScalar.eq_equiv _ _).mpr (by rw [u32_to_usize_val, hE_eq]; exact hinv.len_until)
    simp [this]
  unfold spray.feedback_select SpraySpec.selectFeedback
  dsimp only
  by_cases hpct0 : saturated_pct.val = 0
  · have hp0' : saturated_pct = 0#u8 := (UScalar.eq_equiv _ _).mpr hpct0
    have hbad : (decide (E = 0) || decide (saturated_pct.val = 0) ||
        decide (saturated_pct.val > 100) || decide (send_ordinal.val + 1 ≥ SeededSpec.word)) = true := by
      simp [hpct0]
    refine ⟨none, fb, cache, by simp [hE_ne0, hp0'], hcv, by simp [hbad]⟩
  · have hp0' : saturated_pct ≠ 0#u8 := fun h => hpct0 (congrArg UScalar.val h)
    by_cases hpct_gt : saturated_pct.val > 100
    · have hp_gt' : saturated_pct > 100#u8 := by change (100#u8).val < saturated_pct.val; simp; omega
      have hbad : (decide (E = 0) || decide (saturated_pct.val = 0) ||
          decide (saturated_pct.val > 100) || decide (send_ordinal.val + 1 ≥ SeededSpec.word)) = true := by
        simp [hpct_gt]
      refine ⟨none, fb, cache, by simp [hE_ne0, hp0', hp_gt'], hcv, by simp [hbad]⟩
    · have hp_not_gt : ¬ saturated_pct > 100#u8 := by
        intro h; have : (100#u8).val < saturated_pct.val := h; simp at this; omega
      by_cases hj_ovf : send_ordinal.val + 1 ≥ SeededSpec.word
      · have hnone := (checked_add_u64_spec send_ordinal 1#u64).2 hj_ovf
        have hbad : (decide (E = 0) || decide (saturated_pct.val = 0) ||
            decide (saturated_pct.val > 100) || decide (send_ordinal.val + 1 ≥ SeededSpec.word)) = true := by
          simp [hj_ovf]
        refine ⟨none, fb, cache, by simp [lift, bind_ok, hE_ne0, hp0', hp_not_gt, hnone], hcv, by simp [hbad]⟩
      · have hj_lt : send_ordinal.val + 1 < SeededSpec.word := by omega
        obtain ⟨next_j, hnext_j, vnext_j⟩ := (checked_add_u64_spec send_ordinal 1#u64).1 hj_lt
        have hgood : (decide (E = 0) || decide (saturated_pct.val = 0) ||
            decide (saturated_pct.val > 100) || decide (send_ordinal.val + 1 ≥ SeededSpec.word)) = false := by
          simp [show E ≠ 0 by omega, hpct0, hpct_gt, Nat.not_le.mpr hj_lt]
        obtain ⟨fb1, hfb1, hcur1, hinv1⟩ := feedback_expire_refines hinv now
        have he64_ne : (UScalar.cast .U64 E_u32).val ≠ 0 := by rw [u32_to_u64_val, hE_eq]; omega
        obtain ⟨epoch, hepoch, vepoch⟩ := success (U64.div_spec fb1.cursor (y := UScalar.cast .U64 E_u32) he64_ne)
        obtain ⟨rem, hrem, vrem⟩ := success (U64.rem_spec fb1.cursor (y := UScalar.cast .U64 E_u32) he64_ne)
        have hrem_lt : rem.val < E := by rw [vrem, u32_to_u64_val, hE_eq]; exact Nat.mod_lt _ (by omega)
        have hrem_u32 : rem.val < 2 ^ 32 := by
          have := hinv.links.e_bound; unfold maxEntropyCount at this; omega
        let start_i : U32 := UScalar.cast .U32 rem
        have hstart_val : start_i.val = fb.cursor.val % E := by
          dsimp only [start_i]; rw [u64_to_u32_val hrem_u32, vrem, u32_to_u64_val, hE_eq, hcur1]
        have vepoch' : epoch.val = fb.cursor.val / E := by rw [vepoch, u32_to_u64_val, hE_eq, hcur1]
        obtain ⟨offset, desc, cache1, hcep, hpeq, hoff_lt, hcv1⟩ :=
          cached_epoch_params_refines seed key E_u32 epoch cache (by rw [hE_eq]; exact hcv)
        rw [hE_eq] at hpeq hoff_lt hcv1
        have hcnt_le_max : fb1.fifo_count.val ≤ maxEntropyCount := by
          rw [hinv1.links.count_eq]
          exact Nat.le_trans (fifo_len_le_E hinv1.links.valid) hinv1.links.e_bound
        obtain ⟨sat, hsat, vsat⟩ := is_saturated_refines E_u32 saturated_pct fb1.fifo_count
          (by rw [hE_eq]; exact hinv.links.e_bound) hcnt_le_max
        have hbc_eq : fb1.fifo_count.val = blockedCount E now.val (expirePenalties now.val (fifoLookup q)) := by
          rw [hinv1.links.count_eq]
          have h1 := fifo_length_eq_blockedCount hinv1.links.valid (fifoExpire_gt hinv.links.valid)
          rw [h1]
          unfold blockedCount activePenalized
          congr 1; apply List.filter_congr
          intro ev _; rw [fifoExpire_lookup (ev := ev) hinv.links.valid]
        have vsat' : sat = SpraySpec.isSaturated E saturated_pct.val
            (blockedCount E now.val (expirePenalties now.val (fifoLookup q))) := by
          rw [vsat, hE_eq, hbc_eq]
        have hb_eq : offset.val = (epochParams seed.val key.val E (fb.cursor.val / E)).1 := by
          rw [← vepoch']; exact congrArg Prod.fst hpeq
        have hd_eq : desc = (epochParams seed.val key.val E (fb.cursor.val / E)).2 := by
          rw [← vepoch']; exact congrArg Prod.snd hpeq
        by_cases hsat_t : sat = true
        · rw [hsat_t] at vsat'
          by_cases hc_ovf : fb.cursor.val + 1 ≥ SeededSpec.word
          · have hc_none := (checked_add_u64_spec fb1.cursor 1#u64).2 (by rw [hcur1]; exact hc_ovf)
            refine ⟨none, fb1, cache1, ?_, hcv1, ?_⟩
            · simp only [hE_ne0, hp0', hp_not_gt, hlen_eq, Bool.false_eq_true, ↓reduceIte,
                lift, bind_ok, hnext_j, hfb1, hepoch, hrem, hcep]
              change (do
                let b ← spray.is_saturated E_u32 saturated_pct fb1.fifo_count
                if b = true then
                  match U64.checked_add fb1.cursor 1#u64 with
                  | none => ok (none, fb1, cache1)
                  | some next_cursor => do
                      let ev ← spray.permute_in_epoch E_u32 offset desc start_i
                      ok (some (ev, next_j), { fb1 with cursor := next_cursor }, cache1)
                else _) = _
              simp only [hsat, hsat_t, rbind_ok, ↓reduceIte, hc_none]
            · simp [hgood, ← vsat', hc_ovf]
          · have hc_lt : fb.cursor.val + 1 < SeededSpec.word := by omega
            obtain ⟨nc, hnc, vnc⟩ := (checked_add_u64_spec fb1.cursor 1#u64).1 (by rw [hcur1]; exact hc_lt)
            obtain ⟨ev, hev, vev⟩ := permute_in_epoch_refines E_u32 offset desc start_i
              (by rw [hE_eq]; exact hE1) (by rw [hE_eq]; exact hoff_lt hE1)
              (by rw [hE_eq, hstart_val]; exact Nat.mod_lt _ (by omega))
            let fb_res : spray.SprayFeedbackState := { fb1 with cursor := nc }
            refine ⟨some (ev, next_j), fb_res, cache1, ?_, hcv1, ?_⟩
            · simp only [hE_ne0, hp0', hp_not_gt, hlen_eq, Bool.false_eq_true, ↓reduceIte,
                lift, bind_ok, hnext_j, hfb1, hepoch, hrem, hcep]
              change (do
                let b ← spray.is_saturated E_u32 saturated_pct fb1.fifo_count
                if b = true then
                  match U64.checked_add fb1.cursor 1#u64 with
                  | none => ok (none, fb1, cache1)
                  | some next_cursor => do
                      let ev ← spray.permute_in_epoch E_u32 offset desc start_i
                      ok (some (ev, next_j), { fb1 with cursor := next_cursor }, cache1)
                else _) = _
              simp only [hsat, hsat_t, rbind_ok, ↓reduceIte, hnc, hev]; rfl
            · simp only [hgood, Bool.false_eq_true, ↓reduceIte, ← vsat', Nat.not_le.mpr hc_lt]
              refine ⟨ev, next_j, rfl, ?_, by rw [vnext_j]; rfl, by rw [vnc, hcur1]; rfl,
                ⟨hinv1.links, hinv1.len_until, hinv1.until_eq⟩,
                fun x => fifoExpire_lookup (ev := x) hinv.links.valid⟩
              rw [vev, hE_eq, hb_eq, hd_eq, hstart_val]
        · have hsat_f : sat = false := by cases sat <;> simp_all
          rw [hsat_f] at vsat'
          have hzero_iff : ∀ ev (hev : ev < fb1.blocked_until.length),
              (fb1.blocked_until.val[ev]'hev).val = 0 ↔
              expirePenalties now.val (fifoLookup q) ev ≤ now.val := by
            intro ev hev
            rw [hinv1.until_eq ev hev, ← fifoExpire_lookup (ev := ev) hinv.links.valid]
            constructor
            · intro hz; rw [hz]; exact Nat.zero_le _
            · intro hle
              by_cases hm : ∃ e ∈ fifoExpire now.val q, e.ev = ev
              · obtain ⟨e, he, hxe⟩ := hm
                subst hxe
                rw [fifoLookup_mem_eq hinv1.links.valid.2.1 he] at hle
                have hgt := fifoExpire_gt hinv.links.valid e he
                omega
              · have hnot : ev ∉ (fifoExpire now.val q).map (·.ev) := fun h => by
                  obtain ⟨e, he, hxe⟩ := List.mem_map.mp h; exact hm ⟨e, he, hxe⟩
                exact fifoLookup_zero_of_not_mem hnot
          -- Loop induction kept directly inside `feedback_select_refines` so mutation `feedback_skip`
          -- fails inside this theorem.
          have hloop : ∀ (fuel : Nat) (step idx : U32),
              step.val + fuel = E →
              idx.val = (fb.cursor.val % E + step.val) % E →
              ∃ found,
                spray.feedback_select_loop E_u32 fb1.blocked_until offset desc step idx none = ok found ∧
                found.map (fun p => (p.1.val, p.2.val)) =
                  SpraySpec.findEligibleAux E offset.val desc (fb.cursor.val % E) now.val
                    (expirePenalties now.val (fifoLookup q)) fuel step.val := by
            intro fuel
            induction fuel with
            | zero =>
              intro step idx hsum _
              rw [spray.feedback_select_loop.eq_def]
              have hge : ¬ step < E_u32 := by intro h; have : step.val < E_u32.val := h; omega
              refine ⟨none, by simp [core.option.Option.is_none, hge], rfl⟩
            | succ n ih =>
              intro step idx hsum hidx
              rw [spray.feedback_select_loop.eq_def]
              have hstep_lt : step.val < E := by omega
              have hstep_lt' : step < E_u32 := by change step.val < E_u32.val; omega
              have hidx_lt : idx.val < E := by rw [hidx]; exact Nat.mod_lt _ (by omega)
              obtain ⟨ev, hev, vev⟩ := permute_in_epoch_refines E_u32 offset desc idx
                (by rw [hE_eq]; exact hE1) (by rw [hE_eq]; exact hoff_lt hE1) (by rw [hE_eq]; exact hidx_lt)
              have hev_lt : ev.val < E := by rw [vev, hE_eq]; exact permuteInEpoch_lt hE1
              have hu_ev_lt : (UScalar.cast .Usize ev).val < fb1.blocked_until.length := by
                rw [hinv1.len_until, u32_to_usize_val]; exact hev_lt
              obtain ⟨uval, huval, vuval⟩ := success (alloc.vec.Vec.index_usize_spec fb1.blocked_until (UScalar.cast .Usize ev) hu_ev_lt)
              have hvev' : ev.val = permuteInEpoch E offset.val desc ((fb.cursor.val % E + step.val) % E) := by
                rw [vev, hE_eq, hidx]
              unfold SpraySpec.findEligibleAux; dsimp only
              by_cases hu0 : uval.val = 0
              · have hu0' : uval = 0#u64 := (UScalar.eq_equiv _ _).mpr hu0
                have helig : expirePenalties now.val (fifoLookup q) ev.val ≤ now.val := by
                  have h := (hzero_iff ev.val (by rw [hinv1.len_until]; exact hev_lt)).mp (by
                    rw [← hu0, vuval]; simp only [u32_to_usize_val])
                  exact h
                have hbase : spray.feedback_select_loop E_u32 fb1.blocked_until offset desc step idx (some (ev, step)) =
                    ok (some (ev, step)) := by
                  rw [spray.feedback_select_loop.eq_def]; simp [core.option.Option.is_none]
                refine ⟨some (ev, step), ?_, ?_⟩
                · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hstep_lt', hev, lift, bind_ok,
                    alloc.vec.Vec.index_slice_index, huval, hu0', hbase]
                · rw [← hvev']; simp [helig]
              · have hu0' : uval ≠ 0#u64 := fun h => hu0 (congrArg UScalar.val h)
                have hnot_elig : ¬ expirePenalties now.val (fifoLookup q) ev.val ≤ now.val := by
                  intro hle
                  have hz := (hzero_iff ev.val (by rw [hinv1.len_until]; exact hev_lt)).mpr hle
                  apply hu0; rw [vuval]; simpa only [u32_to_usize_val] using hz
                have hE_lt_max : E < U32.max := by
                  have := hinv.links.e_bound; rw [u32_max_val]; unfold maxEntropyCount at this; omega
                obtain ⟨step1, hstep1, vstep1⟩ := success (U32.add_spec (x := step) (y := 1#u32) (by
                  rw [show (1#u32).val = 1 by simp]; omega))
                obtain ⟨idx1, hidx1, vidx1⟩ := success (U32.add_spec (x := idx) (y := 1#u32) (by
                  rw [show (1#u32).val = 1 by simp]; omega))
                have vstep1' : step1.val = step.val + 1 := by rw [vstep1, show (1#u32).val = 1 by simp]
                have vidx1' : idx1.val = idx.val + 1 := by rw [vidx1, show (1#u32).val = 1 by simp]
                have hmod_step : (fb.cursor.val % E + (step.val + 1)) % E = (idx.val + 1) % E := by
                  conv_lhs => rw [← Nat.add_assoc, Nat.add_mod, ← hidx, ← Nat.mod_eq_of_lt hidx_lt, ← Nat.add_mod]
                by_cases hwrap : idx1.val = E
                · have hwrap' : idx1 = E_u32 := (UScalar.eq_equiv _ _).mpr (by omega)
                  have hidx_next : (0#u32).val = (fb.cursor.val % E + step1.val) % E := by
                    rw [vstep1', hmod_step, ← vidx1', hwrap, Nat.mod_self]; simp
                  obtain ⟨found, hrec, hmap⟩ := ih step1 0#u32 (by omega) hidx_next
                  refine ⟨found, ?_, ?_⟩
                  · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hstep_lt', hev, lift, bind_ok,
                      alloc.vec.Vec.index_slice_index, huval, hu0', hstep1, hidx1, hwrap', hrec]
                  · rw [← hvev']; simp only [hnot_elig, ↓reduceIte]; rw [← vstep1']; exact hmap
                · have hwrap' : idx1 ≠ E_u32 := fun h => hwrap (by rw [← hE_eq]; exact congrArg UScalar.val h)
                  have hidx_next : idx1.val = (fb.cursor.val % E + step1.val) % E := by
                    rw [vstep1', hmod_step, ← vidx1', Nat.mod_eq_of_lt (by omega)]
                  obtain ⟨found, hrec, hmap⟩ := ih step1 idx1 (by omega) hidx_next
                  refine ⟨found, ?_, ?_⟩
                  · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, hstep_lt', hev, lift, bind_ok,
                      alloc.vec.Vec.index_slice_index, huval, hu0', hstep1, hidx1, hwrap', hrec]
                  · rw [← hvev']; simp only [hnot_elig, ↓reduceIte]; rw [← vstep1']; exact hmap
          obtain ⟨found, hfound, hmap⟩ := hloop E 0#u32 start_i (by simp)
            (by rw [hstart_val, show (0#u32).val = 0 by simp, Nat.add_zero, Nat.mod_mod])
          have hspec_find : found.map (fun p => (p.1.val, p.2.val)) =
              SpraySpec.findEligibleAux E (epochParams seed.val key.val E (fb.cursor.val / E)).1
                (epochParams seed.val key.val E (fb.cursor.val / E)).2 (fb.cursor.val % E) now.val
                (expirePenalties now.val (fifoLookup q)) E 0 := by
            rw [← hb_eq, ← hd_eq]; exact hmap
          cases hfk : found with
          | none =>
            rw [hfk] at hfound hspec_find
            refine ⟨none, fb1, cache1, ?_, hcv1, ?_⟩
            · simp only [hE_ne0, hp0', hp_not_gt, hlen_eq, Bool.false_eq_true, ↓reduceIte,
                lift, bind_ok, hnext_j, hfb1, hepoch, hrem, hcep]
              change (do
                let b ← spray.is_saturated E_u32 saturated_pct fb1.fifo_count
                if b = true then _ else do
                  let found ← spray.feedback_select_loop E_u32 fb1.blocked_until offset desc 0#u32 start_i none
                  match found with
                  | none => ok (none, fb1, cache1)
                  | some q => do
                      let advance ← UScalar.cast .U64 q.2 + 1#u64
                      match U64.checked_add fb1.cursor advance with
                      | none => ok (none, fb1, cache1)
                      | some next_cursor => ok (some (q.1, next_j), { fb1 with cursor := next_cursor }, cache1)) = _
              simp only [hsat, hsat_f, rbind_ok, Bool.false_eq_true, ↓reduceIte, hfound]
            · simp only [hgood, Bool.false_eq_true, ↓reduceIte, ← vsat', ← hspec_find, Option.map_none]
          | some p =>
            rw [hfk] at hfound hspec_find
            have hadv_le : (UScalar.cast .U64 p.2).val + 1 ≤ U64.max := by
              have := u32_to_u64_val p.2; have hb := p.2.hBounds
              simp only [UScalarTy.U32_numBits_eq] at hb; rw [U64.max_eq]; omega
            obtain ⟨adv, hadv, vadv⟩ := success (U64.add_spec (x := UScalar.cast .U64 p.2) (y := 1#u64) (by
              rw [show (1#u64).val = 1 by simp]; exact hadv_le))
            have vadv' : adv.val = p.2.val + 1 := by
              rw [vadv, u32_to_u64_val, show (1#u64).val = 1 by simp]
            by_cases hc_ovf : fb.cursor.val + p.2.val + 1 ≥ SeededSpec.word
            · have hc_none := (checked_add_u64_spec fb1.cursor adv).2 (by rw [hcur1, vadv']; omega)
              refine ⟨none, fb1, cache1, ?_, hcv1, ?_⟩
              · simp only [hE_ne0, hp0', hp_not_gt, hlen_eq, Bool.false_eq_true, ↓reduceIte,
                  lift, bind_ok, hnext_j, hfb1, hepoch, hrem, hcep]
                change (do
                  let b ← spray.is_saturated E_u32 saturated_pct fb1.fifo_count
                  if b = true then _ else do
                    let found ← spray.feedback_select_loop E_u32 fb1.blocked_until offset desc 0#u32 start_i none
                    match found with
                    | none => ok (none, fb1, cache1)
                    | some q => do
                        let advance ← UScalar.cast .U64 q.2 + 1#u64
                        match U64.checked_add fb1.cursor advance with
                        | none => ok (none, fb1, cache1)
                        | some next_cursor => ok (some (q.1, next_j), { fb1 with cursor := next_cursor }, cache1)) = _
                simp only [hsat, hsat_f, rbind_ok, Bool.false_eq_true, ↓reduceIte, hfound, hadv, hc_none]
              · simp only [hgood, Bool.false_eq_true, ↓reduceIte, ← vsat', ← hspec_find, Option.map_some]
                simp [hc_ovf]
            · have hc_lt : fb.cursor.val + p.2.val + 1 < SeededSpec.word := by omega
              obtain ⟨nc, hnc, vnc⟩ := (checked_add_u64_spec fb1.cursor adv).1 (by rw [hcur1, vadv']; omega)
              let fb_res : spray.SprayFeedbackState := { fb1 with cursor := nc }
              refine ⟨some (p.1, next_j), fb_res, cache1, ?_, hcv1, ?_⟩
              · simp only [hE_ne0, hp0', hp_not_gt, hlen_eq, Bool.false_eq_true, ↓reduceIte,
                  lift, bind_ok, hnext_j, hfb1, hepoch, hrem, hcep]
                change (do
                  let b ← spray.is_saturated E_u32 saturated_pct fb1.fifo_count
                  if b = true then _ else do
                    let found ← spray.feedback_select_loop E_u32 fb1.blocked_until offset desc 0#u32 start_i none
                    match found with
                    | none => ok (none, fb1, cache1)
                    | some q => do
                        let advance ← UScalar.cast .U64 q.2 + 1#u64
                        match U64.checked_add fb1.cursor advance with
                        | none => ok (none, fb1, cache1)
                        | some next_cursor => ok (some (q.1, next_j), { fb1 with cursor := next_cursor }, cache1)) = _
                simp only [hsat, hsat_f, rbind_ok, Bool.false_eq_true, ↓reduceIte, hfound, hadv, hnc]; rfl
              · simp only [hgood, Bool.false_eq_true, ↓reduceIte, ← vsat', ← hspec_find, Option.map_some,
                  Nat.not_le.mpr hc_lt]
                refine ⟨p.1, next_j, rfl, rfl, by rw [vnext_j]; rfl, by rw [vnc, hcur1, vadv']; omega,
                  ⟨hinv1.links, hinv1.len_until, hinv1.until_eq⟩,
                  fun x => fifoExpire_lookup (ev := x) hinv.links.valid⟩

private theorem fifo_valid_loop0_false
    (v : alloc.vec.Vec U64) (v1 v2 : alloc.vec.Vec U32) (cnt : U32) (n : Usize) (max_u : U64)
    (visited : alloc.vec.Vec Bool) (walked prev cur : U32) (last_u : U64) :
    spray.feedback_fifo_valid_loop0 v v1 v2 cnt n max_u visited walked prev cur last_u false =
      ok (visited, walked, prev, false) := by
  rw [spray.feedback_fifo_valid_loop0.eq_def]; rfl

private theorem fifo_valid_loop1_false
    (v : alloc.vec.Vec U64) (v1 v2 : alloc.vec.Vec U32) (n : Usize)
    (visited : alloc.vec.Vec Bool) (i : Usize) :
    spray.feedback_fifo_valid_loop1 v v1 v2 n visited false i = ok false := by
  rw [spray.feedback_fifo_valid_loop1.eq_def]; rfl

private structure WalkInv (E : Nat) (v : alloc.vec.Vec U64) (v1 v2 : alloc.vec.Vec U32)
    (head : U32) (max_u : U64) (visited : alloc.vec.Vec Bool)
    (walked prev cur : U32) (last_u : U64) (acc : List FifoEntry) : Prop where
  vis_len : visited.length = E
  acc_len : acc.length = walked.val
  acc_bd : ∀ e ∈ acc, e.ev < E ∧ 0 < e.untilNs ∧ e.untilNs ≤ max_u.val
  acc_nd : (acc.map (·.ev)).Nodup
  acc_pw : (acc.map (·.untilNs)).Pairwise (· ≤ ·)
  acc_vis : ∀ x (hx : x < visited.length), visited.val[x]'hx = true ↔ x ∈ acc.map (·.ev)
  acc_empty : acc = [] → cur = head ∧ prev = spray.NONE_EV ∧ last_u.val = 0
  acc_ne : ∀ (hne : acc ≠ []),
    head.val = (acc[0]'(List.length_pos_of_ne_nil hne)).ev ∧
    prev.val = (acc[acc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).ev ∧
    last_u.val = (acc[acc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).untilNs ∧
    ∀ (hn_last : (acc[acc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).ev < v2.length),
      v2.val[(acc[acc.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega))).ev]'hn_last = cur
  acc_prev : ∀ idx (hi : idx < acc.length) (hp : (acc[idx]'hi).ev < v1.length),
    (v1.val[(acc[idx]'hi).ev]'hp).val =
      (if _h0 : idx = 0 then U32.max else (acc[idx - 1]'(by omega)).ev)
  acc_next : ∀ idx (hi : idx + 1 < acc.length) (hn' : (acc[idx]'(by omega)).ev < v2.length),
    (v2.val[(acc[idx]'(by omega)).ev]'hn').val = (acc[idx + 1]'hi).ev
  acc_until : ∀ e (_he : e ∈ acc) (hu : e.ev < v.length),
    (v.val[e.ev]'hu).val = e.untilNs

private theorem pairwise_append_singleton {α : Type} {R : α → α → Prop}
    {l : List α} {x : α} (hpw : l.Pairwise R) (hrel : ∀ a ∈ l, R a x) :
    (l ++ [x]).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact hrel a ha⟩

private theorem fifo_valid_loop0_sound
    {E : Nat} (v : alloc.vec.Vec U64) (v1 v2 : alloc.vec.Vec U32)
    (cnt head : U32) (n : Usize) (max_u : U64)
    (hEb : E ≤ maxEntropyCount) (hn : n.val = E) (hcnt_le : cnt.val ≤ E)
    (hv_len : v.length = E) (hv1_len : v1.length = E) (hv2_len : v2.length = E) :
    ∀ (fuel : Nat) (visited : alloc.vec.Vec Bool) (walked prev cur : U32) (last_u : U64)
      (acc : List FifoEntry),
      walked.val + fuel = cnt.val →
      WalkInv E v v1 v2 head max_u visited walked prev cur last_u acc →
      ∃ vis_end w_end p_end ok_end,
        spray.feedback_fifo_valid_loop0 v v1 v2 cnt n max_u visited walked prev cur last_u true =
          ok (vis_end, w_end, p_end, ok_end) ∧
        (ok_end = true →
          ∃ q lu_end, WalkInv E v v1 v2 head max_u vis_end w_end p_end spray.NONE_EV lu_end q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro visited walked prev cur last_u acc hfuel hW
    rw [spray.feedback_fifo_valid_loop0.eq_def]
    by_cases hcur : cur = spray.NONE_EV
    · have hne_f : (cur != spray.NONE_EV) = false := by simp [hcur]
      exact ⟨visited, walked, prev, true, by simp [hne_f], fun _ => ⟨acc, last_u, hcur ▸ hW⟩⟩
    · have hne_t : (cur != spray.NONE_EV) = true := by simp [bne_iff_ne, hcur]
      have hge : walked >= cnt := by change cnt.val ≤ walked.val; omega
      exact ⟨visited, walked, prev, false, by simp [hne_t, hge, fifo_valid_loop0_false], fun h => nomatch h⟩
  | succ k ih =>
    intro visited walked prev cur last_u acc hfuel hW
    rw [spray.feedback_fifo_valid_loop0.eq_def]
    by_cases hcur : cur = spray.NONE_EV
    · have hne_f : (cur != spray.NONE_EV) = false := by simp [hcur]
      exact ⟨visited, walked, prev, true, by simp [hne_f], fun _ => ⟨acc, last_u, hcur ▸ hW⟩⟩
    · have hne_t : (cur != spray.NONE_EV) = true := by simp [bne_iff_ne, hcur]
      have hnot_ge : ¬ walked >= cnt := by intro h; have : cnt.val ≤ walked.val := h; omega
      have hu_cur : (UScalar.cast .Usize cur).val = cur.val := u32_to_usize_val cur
      by_cases hidx_ge : UScalar.cast .Usize cur >= n
      · exact ⟨visited, walked, prev, false,
          by simp only [↓reduceIte, hne_t, hnot_ge, lift, bind_ok, hidx_ge, fifo_valid_loop0_false],
          fun h => nomatch h⟩
      · have hcur_lt : cur.val < E := by
          have : ¬ n.val ≤ (UScalar.cast .Usize cur).val := hidx_ge
          rw [hu_cur, hn] at this; omega
        have hvis_lt : (UScalar.cast .Usize cur).val < visited.length := by rw [hW.vis_len, hu_cur]; exact hcur_lt
        have hv1_lt : (UScalar.cast .Usize cur).val < v1.length := by rw [hv1_len, hu_cur]; exact hcur_lt
        have hv_lt : (UScalar.cast .Usize cur).val < v.length := by rw [hv_len, hu_cur]; exact hcur_lt
        have hv2_lt : (UScalar.cast .Usize cur).val < v2.length := by rw [hv2_len, hu_cur]; exact hcur_lt
        obtain ⟨bvis, hbvis, vbvis⟩ := success (alloc.vec.Vec.index_usize_spec visited (UScalar.cast .Usize cur) hvis_lt)
        by_cases hbv_t : bvis = true
        · exact ⟨visited, walked, prev, false,
            by simp only [↓reduceIte, hne_t, hnot_ge, lift, bind_ok, hidx_ge, alloc.vec.Vec.index_slice_index,
              hbvis, hbv_t, fifo_valid_loop0_false], fun h => nomatch h⟩
        · have hbv_f : bvis = false := by cases bvis <;> simp_all
          have hnot_in : cur.val ∉ acc.map (·.ev) := by
            intro hm
            have ht := (hW.acc_vis cur.val (by rw [hW.vis_len]; exact hcur_lt)).mpr hm
            have : bvis = true := by rw [vbvis]; simpa only [hu_cur] using ht
            rw [hbv_f] at this; cases this
          obtain ⟨p_cur, hp_cur, vp_cur⟩ := success (alloc.vec.Vec.index_usize_spec v1 (UScalar.cast .Usize cur) hv1_lt)
          by_cases hp_ne : (p_cur != prev) = true
          · exact ⟨visited, walked, prev, false,
              by simp only [↓reduceIte, hne_t, hnot_ge, lift, bind_ok, hidx_ge, alloc.vec.Vec.index_slice_index,
                hbvis, hbv_f, Bool.false_eq_true, hp_cur, hp_ne, fifo_valid_loop0_false], fun h => nomatch h⟩
          · have hp_eq : p_cur = prev := by
              have : (p_cur != prev) = false := by cases h : (p_cur != prev) <;> simp_all
              exact of_decide_eq_true (by simpa [bne] using this)
            obtain ⟨u_cur, hu_cur_ok, vu_cur⟩ := success (alloc.vec.Vec.index_usize_spec v (UScalar.cast .Usize cur) hv_lt)
            by_cases hu0 : u_cur = 0#u64
            · exact ⟨visited, walked, prev, false,
                by simp only [↓reduceIte, hne_t, hnot_ge, lift, bind_ok, hidx_ge, alloc.vec.Vec.index_slice_index,
                  hbvis, hbv_f, Bool.false_eq_true, hp_cur, hp_ne, hu_cur_ok, hu0, fifo_valid_loop0_false],
                fun h => nomatch h⟩
            · have hu_pos : 0 < u_cur.val := by
                by_cases hz : u_cur.val = 0
                · exact absurd ((UScalar.eq_equiv _ _).mpr hz) hu0
                · omega
              by_cases hu_lt : u_cur < last_u
              · exact ⟨visited, walked, prev, false,
                  by simp only [↓reduceIte, hne_t, hnot_ge, lift, bind_ok, hidx_ge, alloc.vec.Vec.index_slice_index,
                    hbvis, hbv_f, Bool.false_eq_true, hp_cur, hp_ne, hu_cur_ok, hu0, hu_lt, fifo_valid_loop0_false],
                  fun h => nomatch h⟩
              · have hu_ge : last_u.val ≤ u_cur.val := by
                  have : ¬ u_cur.val < last_u.val := hu_lt; omega
                by_cases hu_gt : u_cur > max_u
                · exact ⟨visited, walked, prev, false,
                    by simp only [↓reduceIte, hne_t, hnot_ge, lift, bind_ok, hidx_ge, alloc.vec.Vec.index_slice_index,
                      hbvis, hbv_f, Bool.false_eq_true, hp_cur, hp_ne, hu_cur_ok, hu0, hu_lt, hu_gt, fifo_valid_loop0_false],
                    fun h => nomatch h⟩
                · have hu_le : u_cur.val ≤ max_u.val := by
                    have : ¬ max_u.val < u_cur.val := hu_gt; omega
                  obtain ⟨_, b_vis, hm_vis, _, hb_vis⟩ := vec_index_mut_ok visited (UScalar.cast .Usize cur) hvis_lt
                  obtain ⟨cur1, hcur1, vcur1⟩ := success (alloc.vec.Vec.index_usize_spec v2 (UScalar.cast .Usize cur) hv2_lt)
                  have hw_max : walked.val + 1 ≤ U32.max := by
                    rw [u32_max_val]; unfold maxEntropyCount at hEb; omega
                  obtain ⟨w1, hw1, vw1⟩ := success (U32.add_spec (x := walked) (y := 1#u32) (by
                    rw [show (1#u32).val = 1 by simp]; exact hw_max))
                  have vw1' : w1.val = walked.val + 1 := by rw [vw1, show (1#u32).val = 1 by simp]
                  let e_new : FifoEntry := { ev := cur.val, untilNs := u_cur.val }
                  let acc1 := acc ++ [e_new]
                  have hW1 : WalkInv E v v1 v2 head max_u (visited.set (UScalar.cast .Usize cur) true) w1 cur cur1 u_cur acc1 := by
                    refine ⟨by rw [vec_set_len, hW.vis_len], by simp [acc1, hW.acc_len, vw1'], ?_, ?_, ?_, ?_,
                      by intro h; simp [acc1] at h, ?_, ?_, ?_, ?_⟩
                    · intro e he
                      rcases List.mem_append.mp he with h1 | h2
                      · exact hW.acc_bd e h1
                      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hcur_lt, hu_pos, hu_le⟩
                    · rw [List.map_append, List.map_singleton, List.nodup_append]
                      refine ⟨hW.acc_nd, by simp, fun a ha b hb => by
                        simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot_in ha⟩
                    · rw [List.map_append, List.map_singleton]
                      apply pairwise_append_singleton hW.acc_pw
                      intro a ha
                      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
                      have hle_last : e.untilNs ≤ last_u.val := by
                        cases hacc : acc with
                        | nil => rw [hacc] at he; cases he
                        | cons a0 r0 =>
                          have hne_a : acc ≠ [] := by rw [hacc]; simp
                          have hl := (hW.acc_ne hne_a).2.2.1
                          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
                          by_cases hjl : j = acc.length - 1
                          · rw [hl]; subst hjl; exact Nat.le_refl _
                          · have hlt_j : j < acc.length - 1 := by omega
                            have hpw := (List.pairwise_iff_getElem.mp hW.acc_pw) j (acc.length - 1)
                              (by simp [hj]) (by simp; omega) hlt_j
                            simp only [List.getElem_map] at hpw
                            omega
                      exact Nat.le_trans hle_last hu_ge
                    · intro x hx
                      rw [vec_set_get_u32 visited cur true x hx (by rw [vec_set_len] at hx; exact hx)]
                      by_cases hxeq : cur.val = x
                      · subst hxeq; simp [acc1, e_new]
                      · simp only [hxeq, ↓reduceIte, acc1, List.map_append, List.map_singleton,
                          List.mem_append, List.mem_singleton, e_new, Ne.symm hxeq, or_false]
                        exact hW.acc_vis x (by rw [vec_set_len] at hx; exact hx)
                    · intro _
                      refine ⟨?_, by simp [acc1, e_new], by simp [acc1, e_new], ?_⟩
                      · cases hacc : acc with
                        | nil =>
                          have he0 := (hW.acc_empty hacc).1
                          simp only [acc1, hacc, List.nil_append, List.getElem_cons_zero, e_new, he0]
                        | cons a0 r0 =>
                          have hh := (hW.acc_ne (by rw [hacc]; simp)).1
                          simp only [acc1, hacc, List.cons_append, List.getElem_cons_zero] at hh ⊢
                          exact hh
                      · intro hn_last
                        have heq_l : (acc1[acc1.length - 1]'(by simp [acc1])).ev = cur.val := by simp [acc1, e_new]
                        rw [vcur1]; simp only [heq_l, hu_cur]
                    · intro idx hi hp
                      by_cases hil : idx = acc.length
                      · subst hil
                        have hel : (acc1[acc.length]'hi).ev = cur.val := by simp [acc1, e_new]
                        have hp_val : (v1.val[(acc1[acc.length]'hi).ev]'hp).val = prev.val := by
                          rw [← hp_eq, vp_cur]; simp only [hel, hu_cur]
                        rw [hp_val]
                        by_cases ha0 : acc.length = 0
                        · have hnil : acc = [] := List.eq_nil_of_length_eq_zero ha0
                          simp only [ha0, ↓reduceDIte, (hW.acc_empty hnil).2.1, none_ev_val]
                        · have hne : acc ≠ [] := fun h => ha0 (by simp [h])
                          simp only [ha0, ↓reduceDIte, (hW.acc_ne hne).2.1]
                          have hlt_p : acc.length - 1 < acc.length := by omega
                          simp only [acc1, List.getElem_append_left hlt_p]
                      · have hi_a : idx < acc.length := by simp [acc1] at hi; omega
                        have hel : acc1[idx]'hi = acc[idx]'hi_a := List.getElem_append_left hi_a
                        have hprev := hW.acc_prev idx hi_a (by rw [← hel]; exact hp)
                        simp only [hel, hprev]
                        by_cases hi0 : idx = 0
                        · simp [hi0]
                        · simp only [hi0, ↓reduceDIte, acc1, List.getElem_append_left (by omega : idx - 1 < acc.length)]
                    · intro idx hi hn'
                      by_cases hil : idx + 1 = acc.length
                      · have hi_a : idx < acc.length := by omega
                        have hne : acc ≠ [] := fun h => by simp [h] at hi_a
                        have hel : acc1[idx]'(by omega) = acc[idx]'hi_a := List.getElem_append_left hi_a
                        have hel1 : (acc1[idx + 1]'hi).ev = cur.val := by simp [acc1, hil, e_new]
                        have hlast_eq : idx = acc.length - 1 := by omega
                        have hnx := (hW.acc_ne hne).2.2.2
                          (by rw [hv2_len]; exact (hW.acc_bd _ (List.getElem_mem _)).1)
                        have hel' : acc1[idx]'(by omega) = acc[acc.length - 1]'(by omega) := by
                          rw [hel]; simp only [hlast_eq]
                        have : (v2.val[(acc1[idx]'(by omega)).ev]'hn').val = cur.val := by
                          simpa only [hel'] using congrArg UScalar.val hnx
                        rw [this, hel1]
                      · have hi1 : idx + 1 < acc.length := by simp [acc1] at hi; omega
                        have hel : acc1[idx]'(by omega) = acc[idx]'(by omega) := List.getElem_append_left (by omega)
                        have hel1 : acc1[idx + 1]'hi = acc[idx + 1]'hi1 := List.getElem_append_left hi1
                        simpa only [hel, hel1] using hW.acc_next idx hi1 (by rw [← hel]; exact hn')
                    · intro e he hu
                      rcases List.mem_append.mp he with h1 | h2
                      · exact hW.acc_until e h1 hu
                      · simp only [List.mem_singleton] at h2; subst h2
                        have : (v.val[cur.val]'hu).val = u_cur.val := by
                          rw [vu_cur]; simp only [hu_cur]
                        exact this
                  obtain ⟨vis_end, w_end, p_end, ok_end, hrec, hsound⟩ :=
                    ih (visited.set (UScalar.cast .Usize cur) true) w1 cur cur1 u_cur acc1 (by omega) hW1
                  refine ⟨vis_end, w_end, p_end, ok_end, ?_, hsound⟩
                  simp only [↓reduceIte, hne_t, hnot_ge, lift, bind_ok, hidx_ge,
                    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
                    hbvis, hbv_f, Bool.false_eq_true, hp_cur, hp_ne, hu_cur_ok, hu0, hu_lt, hu_gt,
                    hm_vis, hcur1, hw1]
                  change spray.feedback_fifo_valid_loop0 v v1 v2 cnt n max_u (b_vis true) w1 cur cur1 u_cur true = _
                  rw [hb_vis]; exact hrec

private theorem fifo_valid_loop1_sound
    {E : Nat} (v : alloc.vec.Vec U64) (v1 v2 : alloc.vec.Vec U32)
    (n : Usize) (visited : alloc.vec.Vec Bool)
    (hn : n.val = E) (hv_len : v.length = E) (hv1_len : v1.length = E)
    (hv2_len : v2.length = E) (hvis_len : visited.length = E) :
    ∀ (rem : Nat) (i : Usize),
      i.val + rem = E →
      spray.feedback_fifo_valid_loop1 v v1 v2 n visited true i = ok true →
      ∀ x (hx : x < E), i.val ≤ x →
        visited.val[x]'(by change x < visited.length; rw [hvis_len]; exact hx) = false →
        (v.val[x]'(by change x < v.length; rw [hv_len]; exact hx)).val = 0 ∧
        (v1.val[x]'(by change x < v1.length; rw [hv1_len]; exact hx)).val = U32.max ∧
        (v2.val[x]'(by change x < v2.length; rw [hv2_len]; exact hx)).val = U32.max := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum _ x hx hle _; omega
  | succ k ih =>
    intro i hsum hrun x hx hle hvis_f
    rw [spray.feedback_fifo_valid_loop1.eq_def] at hrun
    have hi_lt : i.val < E := by omega
    have hi_lt_n : i < n := by change i.val < n.val; omega
    have hi_vis : i.val < visited.length := by rw [hvis_len]; exact hi_lt
    have hi_v : i.val < v.length := by rw [hv_len]; exact hi_lt
    have hi_v1 : i.val < v1.length := by rw [hv1_len]; exact hi_lt
    have hi_v2 : i.val < v2.length := by rw [hv2_len]; exact hi_lt
    obtain ⟨b, hb, vb⟩ := success (alloc.vec.Vec.index_usize_spec visited i hi_vis)
    simp only [↓reduceIte, hi_lt_n, alloc.vec.Vec.index_slice_index, hb, bind_ok] at hrun
    have hi_max : i.val + 1 ≤ Usize.max := by
      have hn_le : n.val ≤ Usize.max := by scalar_tac
      omega
    obtain ⟨i1, hi1, vi1⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by
      rw [show (1#usize).val = 1 by simp]; exact hi_max))
    have vi1' : i1.val = i.val + 1 := by rw [vi1, show (1#usize).val = 1 by simp]
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte, hi1, bind_ok] at hrun
      have hne_ix : x ≠ i.val := by
        intro heq; subst heq; rw [← vb] at hvis_f; rw [hbt] at hvis_f; cases hvis_f
      exact ih i1 (by omega) hrun x hx (by omega) hvis_f
    · have hbf : b = false := by cases b <;> simp_all
      obtain ⟨u_i, hu_i, vu_i⟩ := success (alloc.vec.Vec.index_usize_spec v i hi_v)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hu_i, bind_ok] at hrun
      by_cases hu_ne : (u_i != 0#u64) = true
      · simp only [hu_ne, ↓reduceIte, fifo_valid_loop1_false, Result.ok.injEq, Bool.false_eq_true] at hrun
      · have hu_eq0 : u_i.val = 0 := by
          have : (u_i != 0#u64) = false := by cases h : (u_i != 0#u64) <;> simp_all
          have heq : u_i = 0#u64 := of_decide_eq_true (by simpa [bne] using this)
          rw [heq]; simp
        obtain ⟨p_i, hp_i, vp_i⟩ := success (alloc.vec.Vec.index_usize_spec v1 i hi_v1)
        simp only [hu_ne, hp_i, bind_ok] at hrun
        by_cases hp_ne : (p_i != spray.NONE_EV) = true
        · simp only [hp_ne, ↓reduceIte, fifo_valid_loop1_false, Result.ok.injEq, Bool.false_eq_true] at hrun
        · have hp_eq : p_i.val = U32.max := by
            have : (p_i != spray.NONE_EV) = false := by cases h : (p_i != spray.NONE_EV) <;> simp_all
            have heq : p_i = spray.NONE_EV := of_decide_eq_true (by simpa [bne] using this)
            rw [heq, none_ev_val]
          obtain ⟨n_i, hn_i, vn_i⟩ := success (alloc.vec.Vec.index_usize_spec v2 i hi_v2)
          simp only [hp_ne, hn_i, bind_ok] at hrun
          by_cases hn_ne : (n_i != spray.NONE_EV) = true
          · simp only [hn_ne, ↓reduceIte, fifo_valid_loop1_false, Result.ok.injEq, Bool.false_eq_true] at hrun
          · have hn_eq : n_i.val = U32.max := by
              have : (n_i != spray.NONE_EV) = false := by cases h : (n_i != spray.NONE_EV) <;> simp_all
              have heq : n_i = spray.NONE_EV := of_decide_eq_true (by simpa [bne] using this)
              rw [heq, none_ev_val]
            simp only [hn_ne, hi1, bind_ok] at hrun
            by_cases hxeq : x = i.val
            · subst hxeq; exact ⟨by rw [← vu_i]; exact hu_eq0, by rw [← vp_i]; exact hp_eq, by rw [← vn_i]; exact hn_eq⟩
            · exact ih i1 (by omega) hrun x hx (by omega) hvis_f

private def maxAllowedUntil (opt : Option U64) (hold_ns : U64) : U64 :=
  match opt with
  | none => core.num.U64.MAX
  | some t => (U64.checked_add t hold_ns).getD core.num.U64.MAX

private theorem maxAllowedUntil_eval (opt : Option U64) (hold_ns : U64) :
    (match opt with
      | none => ok core.num.U64.MAX
      | some t => match U64.checked_add t hold_ns with
          | none => ok core.num.U64.MAX | some v => ok v) =
      ok (maxAllowedUntil opt hold_ns) := by
  cases opt with
  | none => rfl
  | some t =>
    dsimp only [maxAllowedUntil]
    cases U64.checked_add t hold_ns <;> rfl

/-- Soundness of `spray::feedback_fifo_valid`: an admitted concrete feedback state
satisfies `ConcreteFifoInv` for some canonical `q : List FifoEntry`, and when
`min_pending_time_ns = some t` without overflow every penalty deadline satisfies
`e.untilNs ≤ t + hold_ns` (closing the checkpoint-cut FIFO admission loop). -/
theorem feedback_fifo_valid_sound (fb : spray.SprayFeedbackState)
    (entropy_count : U32) (hold_ns : U64) (min_pending_time_ns : Option U64)
    (hE_bound : entropy_count.val ≤ maxEntropyCount)
    (h : spray.feedback_fifo_valid fb entropy_count hold_ns min_pending_time_ns = ok true) :
    ∃ q : List FifoEntry,
      ConcreteFifoInv entropy_count.val fb q ∧
      (∀ t, min_pending_time_ns = some t → t.val + hold_ns.val < SeededSpec.word →
        ∀ e ∈ q, e.untilNs ≤ t.val + hold_ns.val) := by
  let max_u : U64 := maxAllowedUntil min_pending_time_ns hold_ns
  unfold spray.feedback_fifo_valid at h
  simp only [lift, bind_ok] at h
  set n : Usize := UScalar.cast .Usize entropy_count
  have hn : n.val = entropy_count.val := u32_to_usize_val entropy_count
  by_cases hE0 : entropy_count = 0#u32
  · simp [hE0] at h
  · have hE1 : 1 ≤ entropy_count.val := by
      by_cases hz : entropy_count.val = 0
      · exact absurd ((UScalar.eq_equiv _ _).mpr hz) hE0
      · omega
    simp only [hE0, ↓reduceIte] at h
    by_cases hh0 : hold_ns = 0#u64
    · simp [hh0] at h
    · simp only [hh0, ↓reduceIte] at h
      by_cases hlu : (alloc.vec.Vec.len fb.blocked_until != n) = true
      · simp [hlu] at h
      · have hlen_u : fb.blocked_until.length = entropy_count.val := by
          have : (alloc.vec.Vec.len fb.blocked_until != n) = false := by
            cases h' : (alloc.vec.Vec.len fb.blocked_until != n) <;> simp_all
          have heq : alloc.vec.Vec.len fb.blocked_until = n := of_decide_eq_true (by simpa [bne] using this)
          have hv := congrArg UScalar.val heq; rw [hn] at hv; exact hv
        simp only [hlu, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlp : (alloc.vec.Vec.len fb.fifo_prev != n) = true
        · simp [hlp] at h
        · have hlen_p : fb.fifo_prev.length = entropy_count.val := by
            have : (alloc.vec.Vec.len fb.fifo_prev != n) = false := by
              cases h' : (alloc.vec.Vec.len fb.fifo_prev != n) <;> simp_all
            have heq : alloc.vec.Vec.len fb.fifo_prev = n := of_decide_eq_true (by simpa [bne] using this)
            have hv := congrArg UScalar.val heq; rw [hn] at hv; exact hv
          simp only [hlp, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hln : (alloc.vec.Vec.len fb.fifo_next != n) = true
          · simp [hln] at h
          · have hlen_n : fb.fifo_next.length = entropy_count.val := by
              have : (alloc.vec.Vec.len fb.fifo_next != n) = false := by
                cases h' : (alloc.vec.Vec.len fb.fifo_next != n) <;> simp_all
              have heq : alloc.vec.Vec.len fb.fifo_next = n := of_decide_eq_true (by simpa [bne] using this)
              have hv := congrArg UScalar.val heq; rw [hn] at hv; exact hv
            simp only [hln, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hcnt_gt : fb.fifo_count > entropy_count
            · simp [hcnt_gt] at h
            · have hcnt_le : fb.fifo_count.val ≤ entropy_count.val := by
                have : ¬ entropy_count.val < fb.fifo_count.val := hcnt_gt; omega
              simp only [hcnt_gt, ↓reduceIte] at h
              have h2 : (do
                  let visited ← alloc.vec.from_elem_global core.clone.CloneBool false n
                  let (visited1, walked, prev, ok1) ←
                    spray.feedback_fifo_valid_loop0 fb.blocked_until fb.fifo_prev fb.fifo_next fb.fifo_count n
                      max_u visited 0#u32 spray.NONE_EV fb.fifo_head 0#u64 true
                  if ok1 = true then
                    if (walked != fb.fifo_count) = true then ok false
                    else if (prev != fb.fifo_tail) = true then ok false
                    else spray.feedback_fifo_valid_loop1 fb.blocked_until fb.fifo_prev fb.fifo_next n visited1 ok1 0#usize
                  else ok false) = ok true := by
                cases hmp : min_pending_time_ns with
                | none =>
                  have hm : max_u = core.num.U64.MAX := by simp only [max_u, maxAllowedUntil, hmp]
                  rw [hm]; rw [hmp] at h; simpa only [bind_ok] using h
                | some t =>
                  rw [hmp] at h; dsimp only at h
                  cases hca : U64.checked_add t hold_ns with
                  | none =>
                    have hm : max_u = core.num.U64.MAX := by simp only [max_u, maxAllowedUntil, hmp, hca, Option.getD_none]
                    rw [hm]; rw [hca] at h; simpa only [bind_ok] using h
                  | some v =>
                    have hm : max_u = v := by simp only [max_u, maxAllowedUntil, hmp, hca, Option.getD_some]
                    rw [hm]; rw [hca] at h; simpa only [bind_ok] using h
              obtain ⟨visited0, hvis0, hv0_val, hv0_len⟩ :=
                success (alloc.vec.from_elem_global_spec core.clone.CloneBool false n rfl)
              rw [hvis0, bind_ok] at h2
              have hW0 : WalkInv entropy_count.val fb.blocked_until fb.fifo_prev fb.fifo_next
                  fb.fifo_head max_u visited0 0#u32 spray.NONE_EV fb.fifo_head 0#u64 [] := by
                refine ⟨by rw [hv0_len, hn], by simp, (fun _ he => nomatch he), List.nodup_nil,
                  List.Pairwise.nil, ?_, (fun _ => ⟨rfl, rfl, by simp⟩), (fun hne => absurd rfl hne),
                  (fun _ hi => by simp at hi), (fun _ hi => by simp at hi), (fun _ he => nomatch he)⟩
                intro x hx
                have hrep : visited0.val[x]'hx = false := by
                  simp only [hv0_val, List.getElem_replicate]
                simp [hrep]
              obtain ⟨vis1, walked, prev_end, ok1, hloop0, hsound0⟩ :=
                fifo_valid_loop0_sound fb.blocked_until fb.fifo_prev fb.fifo_next
                  fb.fifo_count fb.fifo_head n max_u hE_bound hn hcnt_le hlen_u hlen_p hlen_n
                  fb.fifo_count.val visited0 0#u32 spray.NONE_EV fb.fifo_head 0#u64 [] (by simp) hW0
              rw [hloop0, bind_ok] at h2
              cases ok1 with
              | false =>
                change ok false = ok true at h2
                simp only [Result.ok.injEq, Bool.false_eq_true] at h2
              | true =>
                change (if (walked != fb.fifo_count) = true then ok false
                  else if (prev_end != fb.fifo_tail) = true then ok false
                  else spray.feedback_fifo_valid_loop1 fb.blocked_until fb.fifo_prev fb.fifo_next n vis1 true 0#usize) = ok true at h2
                by_cases hw_ne : (walked != fb.fifo_count) = true
                · simp [hw_ne] at h2
                · have hw_eq : walked = fb.fifo_count := by
                    have : (walked != fb.fifo_count) = false := by cases h' : (walked != fb.fifo_count) <;> simp_all
                    exact of_decide_eq_true (by simpa [bne] using this)
                  simp only [hw_ne, Bool.false_eq_true, ↓reduceIte] at h2
                  by_cases hp_ne : (prev_end != fb.fifo_tail) = true
                  · simp [hp_ne] at h2
                  · have hp_eq : prev_end = fb.fifo_tail := by
                      have : (prev_end != fb.fifo_tail) = false := by cases h' : (prev_end != fb.fifo_tail) <;> simp_all
                      exact of_decide_eq_true (by simpa [bne] using this)
                    simp only [hp_ne, Bool.false_eq_true, ↓reduceIte] at h2
                    obtain ⟨q, lu, hW⟩ := hsound0 rfl
                    have hloop1 := fifo_valid_loop1_sound fb.blocked_until fb.fifo_prev fb.fifo_next
                      n vis1 hn hlen_u hlen_p hlen_n hW.vis_len entropy_count.val 0#usize (by simp) h2
                    refine ⟨q, ⟨⟨hE1, hE_bound, hlen_p, hlen_n,
                      ⟨fun e he => ⟨(hW.acc_bd e he).1, (hW.acc_bd e he).2.1⟩, hW.acc_nd, hW.acc_pw⟩,
                      by rw [← hw_eq, hW.acc_len], ?_, ?_, ?_, ?_⟩, hlen_u, ?_⟩, ?_⟩
                    · intro hnil
                      have he := hW.acc_empty hnil
                      exact ⟨he.1.symm, hp_eq ▸ he.2.1⟩
                    · intro hne
                      have hn' := hW.acc_ne hne
                      exact ⟨hn'.1, hp_eq ▸ hn'.2.1⟩
                    · intro idx hi hp hn'
                      refine ⟨hW.acc_prev idx hi hp, ?_⟩
                      by_cases hlast : idx + 1 = q.length
                      · simp only [hlast, ↓reduceDIte]
                        have hne : q ≠ [] := fun h' => by simp [h'] at hi
                        have hidx_l : idx = q.length - 1 := by omega
                        have hnx := (hW.acc_ne hne).2.2.2
                          (by rw [hlen_n]; exact (hW.acc_bd _ (List.getElem_mem _)).1)
                        simpa only [hidx_l, none_ev_val] using congrArg UScalar.val hnx
                      · simp only [hlast, ↓reduceDIte]
                        exact hW.acc_next idx (by omega) hn'
                    · intro ev hp hn' hnot
                      have hev_lt : ev < entropy_count.val := by rw [← hlen_p]; exact hp
                      have hvis_f : vis1.val[ev]'(by change ev < vis1.length; rw [hW.vis_len]; exact hev_lt) = false := by
                        cases h' : vis1.val[ev]'(by change ev < vis1.length; rw [hW.vis_len]; exact hev_lt) with
                        | false => rfl
                        | true => exact absurd ((hW.acc_vis ev _).mp h') hnot
                      have hout := hloop1 ev hev_lt (Nat.zero_le _) hvis_f
                      exact ⟨hout.2.1, hout.2.2⟩
                    · intro ev hu
                      have hev_lt : ev < entropy_count.val := by rw [← hlen_u]; exact hu
                      by_cases hmem : ev ∈ q.map (·.ev)
                      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
                        rw [fifoLookup_mem_eq hW.acc_nd he]
                        exact hW.acc_until e he hu
                      · rw [fifoLookup_zero_of_not_mem hmem]
                        have hvis_f : vis1.val[ev]'(by change ev < vis1.length; rw [hW.vis_len]; exact hev_lt) = false := by
                          cases h' : vis1.val[ev]'(by change ev < vis1.length; rw [hW.vis_len]; exact hev_lt) with
                          | false => rfl
                          | true => exact absurd ((hW.acc_vis ev _).mp h') hmem
                        exact (hloop1 ev hev_lt (Nat.zero_le _) hvis_f).1
                    · intro t ht hlt_w e he
                      have hle_m := (hW.acc_bd e he).2.2
                      obtain ⟨v_add, hv_add, vv_add⟩ := (checked_add_u64_spec t hold_ns).1 hlt_w
                      have hmax_eq : max_u = v_add := by simp only [max_u, maxAllowedUntil, ht, hv_add, Option.getD_some]
                      rw [hmax_eq, vv_add] at hle_m
                      exact hle_m

end SprayProof
