import Proof.Seeded.Setup
import Proof.Seeded.Rows
import Proof.Seeded.Weigh
import Proof.Seeded.Search
import Proof.Seeded.Project
import Proof.Seeded.Admit

/-! The dispatch counts of the seeded matrix, for every input and reservation outcome. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

theorem searches : Searches := fun cum p mono => expert_at_refines cum p mono

theorem usize_checked_mul (x y : Usize) :
    (Usize.max < x.val * y.val ∧ Usize.checked_mul x y = none) ∨
      (x.val * y.val ≤ Usize.max ∧ ∃ z, Usize.checked_mul x y = some z ∧ z.val = x.val * y.val) := by
  have h := Usize.checked_mul_bv_spec x y
  revert h
  cases Usize.checked_mul x y with
  | none => intro h; left; exact ⟨h, rfl⟩
  | some z => intro h; right; exact ⟨h.1, z, rfl, h.2.1⟩

@[simp] theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

@[simp] theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

@[simp] theorem refuse {T : Type} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame seeded_matrix.Refused) (.Err ()) = ok (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

@[simp] theorem ok_or_some {T E : Type} (v : T) (e : E) :
    core.option.Option.ok_or (some v) e = ok (.Ok v) := rfl

@[simp] theorem ok_or_none {T E : Type} (e : E) :
    core.option.Option.ok_or (none : Option T) e = ok (.Err e) := rfl

/-- A reservation either refuses or returns an empty vector. -/
theorem reserve_words {T : Type} {R : seeded_matrix.Reserve T} {r : T} (hR : Reserves R r)
    (len : Usize) : R.words r len = ok (.Err ()) ∨ ∃ v, R.words r len = ok (.Ok v) ∧ v.length = 0 := by
  obtain ⟨res, run, empty⟩ := hR.1 len
  cases res with
  | Err e => left; cases e; exact run
  | Ok v => right; exact ⟨v, run, empty v rfl⟩

theorem reserve_intervals {T : Type} {R : seeded_matrix.Reserve T} {r : T} (hR : Reserves R r)
    (len : Usize) :
    R.intervals r len = ok (.Err ()) ∨ ∃ v, R.intervals r len = ok (.Ok v) ∧ v.length = 0 := by
  obtain ⟨res, run, empty⟩ := hR.2 len
  cases res with
  | Err e => left; cases e; exact run
  | Ok v => right; exact ⟨v, run, empty v rfl⟩

theorem Unbounded.reserves {T : Type} {R : seeded_matrix.Reserve T} {r : T} (h : Unbounded R r) :
    Reserves R r :=
  ⟨fun len => by
    obtain ⟨v, run, e⟩ := h.1 len
    exact ⟨_, run, fun w hw => by cases hw; exact e⟩,
   fun len => by
    obtain ⟨v, run, e⟩ := h.2 len
    exact ⟨_, run, fun w hw => by cases hw; exact e⟩⟩

theorem Unbounded.words {T : Type} {R : seeded_matrix.Reserve T} {r : T} (h : Unbounded R r)
    (len : Usize) : R.words r len ≠ ok (.Err ()) := by
  obtain ⟨v, run, _⟩ := h.1 len
  rw [run]; simp

theorem Unbounded.intervals {T : Type} {R : seeded_matrix.Reserve T} {r : T} (h : Unbounded R r)
    (len : Usize) : R.intervals r len ≠ ok (.Err ()) := by
  obtain ⟨v, run, _⟩ := h.2 len
  rw [run]; simp

theorem u64_eq_zero {x : U64} (h : x.val = 0) : x = 0#u64 := by
  rw [UScalar.eq_equiv]; simpa using h

theorem u64_ne_zero {x : U64} (h : x.val ≠ 0) : x ≠ 0#u64 := by
  intro e; apply h; rw [e]; rfl

theorem cast_usize (x : U64) (h : x.val ≤ Usize.max) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, setup_usize_pow]
  exact Nat.mod_eq_of_lt (by omega)

/-- The specification's copies of a source, in the stream-seed form of the loop. -/
theorem copies_eq (p : Params) (ws : List Nat) :
    copies p ws = fun s => copiesOf ws p.tokens p.topk (mix (key p ^^^ (s + 1))) := rfl

theorem agrees_err (o : Option (List Nat)) : Agrees (.Err ()) o := by
  cases o <;> trivial

theorem exact_err_none : Exact (.Err ()) none := trivial

@[simp] theorem params_seed (p : seeded_matrix.SeededAllToAll) : (params p).seed = p.seed.val := rfl
@[simp] theorem params_experts' (p : seeded_matrix.SeededAllToAll) :
    (params p).experts = p.experts.val := rfl
@[simp] theorem params_topk' (p : seeded_matrix.SeededAllToAll) : (params p).topk = p.topk.val := rfl
@[simp] theorem params_tokens' (p : seeded_matrix.SeededAllToAll) :
    (params p).tokens = p.tokens.val := rfl
@[simp] theorem params_skew' (p : seeded_matrix.SeededAllToAll) :
    (params p).skew = skewOf p.skew := rfl

/-- The specification once the dimensions and copies are representable. -/
theorem dispatch_ready (index : Nat) (p : Params) (n : Nat) (h1 : admissible p n = true)
    (h2 : p.tokens * p.topk < word) (h3 : n ≤ index) (h4 : p.experts ≤ index)
    (h5 : n * n ≤ index) :
    dispatch index p n =
      if p.tokens = 0 ∨ p.topk = 0 then some (List.replicate (n * n) 0)
      else if word ≤ (weights p).sum then none
      else ((List.range n).mapM (copies p (weights p))).bind fun rows =>
        some ((List.range (n * n)).map fun i =>
          rows[i / n]!.countP fun e => e / (p.experts / n) == i % n) := by
  unfold dispatch
  have c : (!admissible p n || decide (word ≤ p.tokens * p.topk) || decide (index < n) ||
      decide (index < p.experts) || decide (index < n * n)) = false := by
    simp [h1, Nat.not_le.mpr h2, Nat.not_lt.mpr h3, Nat.not_lt.mpr h4, Nat.not_lt.mpr h5]
  rw [if_neg (by rw [c]; simp)]
  by_cases h : p.tokens = 0 ∨ p.topk = 0
  · rw [if_pos (by simpa using h), if_pos h]
  · rw [if_neg (by simpa using h), if_neg h]
    rfl

/-- The dispatch counts agree with the specification for every reservation outcome,
and equal it when every reservation succeeds. -/
theorem dispatch_refines {T : Type} (R : seeded_matrix.Reserve T) (r : T) (hR : Reserves R r)
    (self : seeded_matrix.SeededAllToAll) (ranks : U64) :
    ∃ res, seeded_matrix.SeededAllToAll.dispatch_counts R self ranks r = ok res ∧
      Agrees res (dispatch Usize.max (params self) ranks.val) ∧
      (Unbounded R r → Exact res (dispatch Usize.max (params self) ranks.val)) := by
  obtain ⟨b, hb, hbv⟩ := samples_refines self ranks
  unfold seeded_matrix.SeededAllToAll.dispatch_counts
  rw [hb, bind_ok]
  by_cases hadm : admissible (params self) ranks.val = true
  swap
  · have hf : b = false := by rw [hbv]; simpa using hadm
    have hspec : dispatch Usize.max (params self) ranks.val = none := by
      unfold dispatch; simp [hadm]
    refine ⟨.Err (), by simp [hf], agrees_err _, fun _ => by rw [hspec]; exact exact_err_none⟩
  have hbt : b = true := by rw [hbv, hadm]
  simp only [hbt, ↓reduceIte]
  rcases checked_mul_word self.tokens self.topk with ⟨big, hnone⟩ | ⟨small, c, hsome, hc⟩
  · have hspec : dispatch Usize.max (params self) ranks.val = none := by
      unfold dispatch; simp [big]
    refine ⟨.Err (), by simp [lift, hnone], agrees_err _, fun _ => by rw [hspec]; exact exact_err_none⟩
  simp only [lift, hsome, bind_ok, ok_or_some, branch_ok]
  by_cases hnfit : ranks.val ≤ Usize.max
  swap
  · have hspec : dispatch Usize.max (params self) ranks.val = none := by
      unfold dispatch; simp [show Usize.max < ranks.val by omega]
    refine ⟨.Err (), by simp [(index_refines ranks).2 (by omega)], agrees_err _,
      fun _ => by rw [hspec]; exact exact_err_none⟩
  obtain ⟨nU, hidx, hnU⟩ := (index_refines ranks).1 hnfit
  simp only [hidx, bind_ok, branch_ok]
  by_cases hefit : self.experts.val ≤ Usize.max
  swap
  · have hspec : dispatch Usize.max (params self) ranks.val = none := by
      unfold dispatch; simp [show Usize.max < self.experts.val by omega]
    refine ⟨.Err (), by simp [(index_refines self.experts).2 (by omega)], agrees_err _,
      fun _ => by rw [hspec]; exact exact_err_none⟩
  obtain ⟨eU, hidx2, heU⟩ := (index_refines self.experts).1 hefit
  simp only [hidx2, bind_ok, branch_ok]
  rcases usize_checked_mul nU nU with ⟨big2, hnone2⟩ | ⟨small2, pairs, hpairs, hpv⟩
  · have hspec : dispatch Usize.max (params self) ranks.val = none := by
      unfold dispatch; simp [show Usize.max < ranks.val * ranks.val by rw [← hnU]; exact big2]
    refine ⟨.Err (), by simp [hnone2], agrees_err _,
      fun _ => by rw [hspec]; exact exact_err_none⟩
  simp only [hpairs, bind_ok, ok_or_some, branch_ok]
  rcases reserve_words hR pairs with herr | ⟨v, hv, hvl⟩
  · refine ⟨.Err (), by simp [herr], agrees_err _, fun h => absurd herr (h.words pairs)⟩
  obtain ⟨zeros, hres, hzl, hz⟩ := resize_zeros v pairs hvl
  simp only [hv, bind_ok, branch_ok, hres]
  have hzeros : vals zeros.val = List.replicate (ranks.val * ranks.val) 0 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp [vals]; rw [← hnU]; exact hzl.trans hpv, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hz y hy
  have hsmall : ¬ (word ≤ self.tokens.val * self.topk.val) := by omega
  have hready := dispatch_ready Usize.max (params self) ranks.val hadm small hnfit hefit
    (by rw [← hnU]; exact small2)
  by_cases hempty : self.tokens.val = 0 ∨ self.topk.val = 0
  · have hspec : dispatch Usize.max (params self) ranks.val =
        some (List.replicate (ranks.val * ranks.val) 0) := by
      rw [hready, if_pos (by simpa using hempty)]
    refine ⟨.Ok zeros, ?_, hspec ▸ hzeros, fun _ => hspec ▸ hzeros⟩
    rcases hempty with h | h
    · simp only [u64_eq_zero h, ↓reduceIte]
    · by_cases h' : self.tokens = 0#u64
      · simp only [h', ↓reduceIte]
      · simp only [h', u64_eq_zero h, ↓reduceIte]
  have htok : self.tokens.val ≠ 0 := fun h => hempty (Or.inl h)
  have htopk : self.topk.val ≠ 0 := fun h => hempty (Or.inr h)
  have hspec_tail : dispatch Usize.max (params self) ranks.val =
      if word ≤ (weights (params self)).sum then none
      else ((List.range ranks.val).mapM (copies (params self) (weights (params self)))).bind
        fun rows => some ((List.range (ranks.val * ranks.val)).map fun i =>
          rows[i / ranks.val]!.countP fun e => e / (self.experts.val / ranks.val) == i % ranks.val) := by
    rw [hready, if_neg (by simpa using hempty)]
    rfl
  simp only [u64_ne_zero htok, u64_ne_zero htopk, ↓reduceIte]
  -- The matrix key.
  obtain ⟨a1, h1, v1⟩ := mix_refines self.seed
  obtain ⟨a2, h2, v2⟩ := mix_refines (a1 ^^^ self.matrix)
  obtain ⟨a3, h3, v3⟩ := mix_refines (a2 ^^^ self.group)
  have hkey : a3.val = key (params self) := by
    rw [v3, UScalar.val_xor, v2, UScalar.val_xor, v1]; rfl
  simp only [h1, bind_ok, h2, h3]
  -- The interval buffer of `topk` slots.
  have hadm' := hadm
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, bne_iff_ne, ne_eq, decide_eq_false_iff_not] at hadm'
  have hkle : self.topk.val ≤ self.experts.val := by simpa using hadm'.1.1.2
  have hcastk := cast_usize self.topk (by omega)
  rcases reserve_intervals hR (UScalar.cast .Usize self.topk) with herr | ⟨v5, hv5, hv5l⟩
  · refine ⟨.Err (), by simp [herr], agrees_err _, fun h => absurd herr (h.intervals _)⟩
  obtain ⟨buf, hbuf, hbufl⟩ := resize_pairs v5 (UScalar.cast .Usize self.topk) hv5l
  simp only [hv5, bind_ok, branch_ok, hbuf]
  -- One reservation of `experts` words serves the cumulative weights and the order.
  rcases reserve_words hR eU with herr | ⟨v7, hv7, hv7l⟩
  · refine ⟨.Err (), by simp [herr], agrees_err _, fun h => absurd herr (h.words _)⟩
  simp only [hv7, bind_ok, branch_ok]
  -- The popularity order: the experts, then Algorithm P.
  have hv7vals : vals v7.val = List.range (0#u64 : U64).val := by
    have : v7.val = [] := List.eq_nil_of_length_eq_zero hv7l
    simp [this, vals]
  obtain ⟨order, hloop0, horder⟩ := push_range self.experts v7 0#u64 hv7vals (by simp) hefit
  simp only [hloop0, bind_ok, deref_mut_eq, uncurry_apply_pair]
  obtain ⟨i5, hmix5, hi5⟩ := mix_refines (a3 ^^^ 1346720333#u64)
  have hperm : i5.val = permutationSeed (params self) := by
    rw [hi5, UScalar.val_xor, hkey]; rfl
  obtain ⟨s1, y, hshuf, hs1⟩ := shuffle_refines (permutationSeed (params self)) order.slice i5
    (by rw [← hperm]; exact at_start i5)
  simp only [hmix5, bind_ok, hshuf, uncurry_apply_pair, deref_eq]
  have hpop : vals s1.val = popularity (params self) := by
    rw [hs1]
    show SeededSpec.shuffle _ (vals order.val) = _
    rw [horder]
    rfl
  have bounded : ∀ x ∈ s1.val, x.val + 1 < word := by
    intro x hx
    have hm : x.val ∈ popularity (params self) := by
      rw [← hpop]; exact List.mem_map_of_mem hx
    have := (shuffle_perm _ _).subset hm
    rw [List.mem_range] at this
    have : self.experts.val < 2 ^ 64 := by
      have := self.experts.hmax
      simpa [UScalarTy.U64_numBits_eq] using this
    simp only [params_experts'] at *
    unfold word
    omega
  obtain ⟨res7, cumv, hweigh, herr7, hok7⟩ := weigh_refines self s1 v7 hv7l bounded
  have hws : (vals s1.val).map (weight (skewOf self.skew)) = weights (params self) := by
    rw [hpop]; rfl
  simp only [hweigh, bind_ok, uncurry_apply_pair]
  by_cases hw : word ≤ (weights (params self)).sum
  · have hres7 : res7 = .Err () := herr7 (by rw [hws]; exact hw)
    have hspec : dispatch Usize.max (params self) ranks.val = none := by
      rw [hspec_tail, if_pos hw]
    refine ⟨.Err (), by simp [hres7], agrees_err _, fun _ => by rw [hspec]; exact exact_err_none⟩
  obtain ⟨total, hres7, htotal, hcum⟩ := hok7 (by rw [hws]; omega)
  simp only [hres7, branch_ok]
  -- Experts per rank.
  have hnpos : 0 < ranks.val := hadm'.1.1.1.1
  have hepos : 0 < self.experts.val := hadm'.1.1.1.2
  have hmod : self.experts.val % ranks.val = 0 := hadm'.1.2
  obtain ⟨i6, hdiv, hi6⟩ := success (U64.div_spec self.experts (y := ranks) (by omega))
  have hper := cast_usize i6 (by rw [hi6]; exact Nat.le_trans (Nat.div_le_self _ _) hefit)
  have hperv : (UScalar.cast .Usize i6).val = self.experts.val / ranks.val := by rw [hper, hi6]
  have hpos : 0 < (UScalar.cast .Usize i6).val := by
    rw [hperv]; apply Nat.div_pos _ hnpos
    exact Nat.le_of_dvd hepos (Nat.dvd_of_mod_eq_zero hmod)
  have hwlen : (weights (params self)).length = self.experts.val := by
    simp [weights, popularity, shuffle_length]
  have hn : ∀ e, e < (weights (params self)).length →
      e / (UScalar.cast .Usize i6).val < nU.val := by
    intro e he
    rw [hwlen] at he
    rw [hperv, hnU, Nat.div_lt_iff_lt_mul (by rw [← hperv]; exact hpos)]
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
    exact he
  have hcum' : vals cumv.val = cumulative (weights (params self)) := by rw [hcum, hws]
  have htot' : (weights (params self)).sum < word := by omega
  have htotal' : total.val = (weights (params self)).sum := by rw [htotal, hws]
  have hpositive : buf.length ≤ positiveCount (weights (params self)) := by
    rw [hbufl, hcastk]
    exact positive_weights (params self) ranks.val hadm htok
  obtain ⟨rows, counts, hall, loop, hfinal⟩ :=
    sources_loop searches (weights (params self)) cumv hcum' htot' total htotal'
      (UScalar.cast .Usize i6) hpos nU hn buf hpositive self.tokens
      (by rw [hbufl, hcastk]; exact small) a3 zeros (by rw [hzl, hpv]) 0#usize (by simp) []
      (by simp) (by rw [hzeros, ← hnU]; simp [filled])
  have hrows : rows.length = ranks.val := by
    rw [mapM_length _ _ _ hall, List.length_range, hnU]
  have hall' : (List.range ranks.val).mapM (copies (params self) (weights (params self))) =
      some rows := by
    rw [copies_eq, ← hnU, ← hall, hbufl, hcastk, ← hkey]
    rfl
  have hspec : dispatch Usize.max (params self) ranks.val = some (filled nU.val
      (UScalar.cast .Usize i6).val rows) := by
    rw [hspec_tail, if_neg hw, hall', Option.bind_some, hperv, hnU]
    congr 1
    unfold filled
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have : i / ranks.val < rows.length := by
      rw [hrows, Nat.div_lt_iff_lt_mul hnpos]; exact hi
    rw [if_pos this]
  refine ⟨.Ok counts, ?_, ?_, fun _ => ?_⟩
  · simp only [hdiv, bind_ok, loop]
  · rw [hspec]; exact hfinal
  · rw [hspec]; exact hfinal

end SeededProof
