import Proof.Seeded.Source
import Proof.Seeded.Shuffle

/-! The dispatch counts, one source row at a time. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

/-- The count matrix with the first `rows.length` source rows drawn. -/
def filled (n per : Nat) (rows : List (List Nat)) : List Nat :=
  (List.range (n * n)).map fun i =>
    if i / n < rows.length then rows[i / n]!.countP (fun e => e / per == i % n) else 0

theorem filled_length (n per : Nat) (rows : List (List Nat)) : (filled n per rows).length = n * n := by
  simp [filled]

theorem filled_get (n per : Nat) (rows : List (List Nat)) {i : Nat} (hi : i < n * n) :
    (filled n per rows)[i]! =
      if i / n < rows.length then rows[i / n]!.countP (fun e => e / per == i % n) else 0 := by
  rw [getElem!_pos _ _ (by rw [filled_length]; exact hi)]
  simp [filled]

theorem bang_ext (a b : List Nat) (h : a.length = b.length) (hab : ∀ i, i < a.length → a[i]! = b[i]!) :
    a = b := by
  apply List.ext_getElem h
  intro i h1 h2
  have := hab i h1
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

theorem tally_filled (n per : Nat) (rows : List (List Nat)) (hr : rows.length < n)
    (flat : List Nat) (hin : ∀ e ∈ flat, e / per < n) :
    tally (rows.length * n) per (filled n per rows) flat = filled n per (rows ++ [flat]) := by
  have hrow : rows.length * n + n ≤ (filled n per rows).length := by
    rw [filled_length, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  apply bang_ext
  · rw [tally_length, filled_length, filled_length]
  · intro j hj
    rw [tally_length, filled_length] at hj
    rw [tally_get (rows.length * n) per n _ flat hrow hin j, filled_get n per rows hj,
      filled_get n per _ hj]
    have hnpos : 0 < n := by omega
    have hdiv := Nat.div_add_mod j n
    have hmod := Nat.mod_lt j hnpos
    rcases Nat.lt_trichotomy (j / n) rows.length with lt | eq | gt
    · have : ¬ (rows.length * n ≤ j ∧ j < rows.length * n + n) := by
        intro ⟨h1, _⟩
        have := Nat.div_le_div_right (c := n) h1
        rw [Nat.mul_div_cancel _ hnpos] at this
        omega
      simp only [lt, ↓reduceIte, this, Nat.add_zero, List.length_append, List.length_singleton,
        show j / n < rows.length + 1 by omega]
      rw [getElem!_pos (rows ++ [flat]) (j / n) (by simp; omega), getElem!_pos rows (j / n) lt,
        List.getElem_append_left lt]
    · have hin' : rows.length * n ≤ j ∧ j < rows.length * n + n := by
        constructor
        · rw [← eq, Nat.mul_comm]; exact Nat.mul_div_le j n
        · rw [← eq]; rw [Nat.mul_comm]; omega
      have hsub : j - rows.length * n = j % n := by
        rw [← eq, Nat.mul_comm]; omega
      simp only [eq, Nat.lt_irrefl, ↓reduceIte, hin', and_self, Nat.zero_add, List.length_append,
        List.length_singleton, Nat.lt_succ_self, hsub]
      rw [getElem!_pos (rows ++ [flat]) rows.length (by simp)]
      simp
    · have : ¬ (rows.length * n ≤ j ∧ j < rows.length * n + n) := by
        intro ⟨_, h2⟩
        have : j / n < rows.length + 1 := by
          rw [Nat.div_lt_iff_lt_mul hnpos, Nat.succ_mul]; exact h2
        omega
      have h2 : ¬ j / n < rows.length := by omega
      have h3 : ¬ j / n < (rows ++ [flat]).length := by simp; omega
      simp only [h2, h3, ↓reduceIte, this, Nat.add_zero]

/-- The copies of one source in the specification, by its stream seed. -/
def copiesOf (ws : List Nat) (tokens topk seed : Nat) : Option (List Nat) :=
  ((List.range tokens).mapM fun t => tokenDraws ws seed (t * topk) topk []).map List.flatten

theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; simp
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some bs =>
        simp only [hx, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨z, hz, hz'⟩ := mapM_some f l bs hl y hy
          exact ⟨z, List.mem_cons_of_mem _ hz, hz'⟩

theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | x :: l, r, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hx, hl] at h
      | some bs =>
        simp only [hx, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        simp [mapM_length f l bs hl]

theorem copiesOf_mem (ws : List Nat) (tokens topk seed : Nat) {flat : List Nat}
    (h : copiesOf ws tokens topk seed = some flat) : ∀ e ∈ flat, e < ws.length := by
  unfold copiesOf at h
  cases hm : (List.range tokens).mapM fun t => tokenDraws ws seed (t * topk) topk [] with
  | none => rw [hm] at h; simp at h
  | some draws =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    intro e he
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.mp he
    obtain ⟨t, -, ht⟩ := mapM_some _ _ _ hm l hl
    rcases tokenDraws_length ws seed _ _ _ _ ht e hel with h' | h'
    · simp at h'
    · exact h'

/-- Rows from `source` on: each source draws its tokens on its own stream. -/
theorem sources_loop (search : Searches) (ws : List Nat) (cum : alloc.vec.Vec U64)
    (hcum : vals cum.val = cumulative ws) (htot : ws.sum < word) (total : U64)
    (htotal : total.val = ws.sum)
    (per : Usize) (hper : 0 < per.val) (n : Usize) (hn : ∀ e, e < ws.length → e / per.val < n.val)
    (buf : alloc.vec.Vec (U64 × U64)) (positive : buf.length ≤ positiveCount ws)
    (tokens : U64) (hcap : tokens.val * buf.length < word)
    (key : U64) (counts : alloc.vec.Vec U64) (hlen : counts.length = n.val * n.val)
    (source : Usize) (hs : source.val ≤ n.val) (rows : List (List Nat))
    (hrows : (List.range source.val).mapM
      (fun s => copiesOf ws tokens.val buf.length (mix (key.val ^^^ (s + 1)))) = some rows)
    (hcounts : vals counts.val = filled n.val per.val rows) :
    ∃ rows' counts',
      (List.range n.val).mapM
        (fun s => copiesOf ws tokens.val buf.length (mix (key.val ^^^ (s + 1)))) = some rows' ∧
      seeded_matrix.SeededAllToAll.dispatch_counts_loop1 tokens n counts key
        { cumulative := cum, total, chosen := buf, per_rank := per } source = ok counts' ∧
      vals counts'.val = filled n.val per.val rows' := by
  have hrl : rows.length = source.val := by
    rw [mapM_length _ _ _ hrows, List.length_range]
  have nword := usize_lt_word n
  have cmax : n.val * n.val ≤ Usize.max := by
    rw [← hlen]; exact counts.property
  rw [seeded_matrix.SeededAllToAll.dispatch_counts_loop1.eq_def]
  by_cases more : source.val < n.val
  · have hlt : source < n := by scalar_tac
    simp only [hlt, ↓reduceIte]
    -- The source's stream seed.
    have hcast : (UScalar.cast .U64 source).val = source.val := by
      rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
      have := usize_lt_word source
      simpa [UScalarTy.U64_numBits_eq] using this
    obtain ⟨i2, add2, hi2⟩ := success (U64.add_spec (x := UScalar.cast .U64 source) (y := 1#u64)
      (by rw [hcast, U64.max_eq]; simp; omega))
    obtain ⟨i4, mixed, hi4⟩ := mix_refines (key ^^^ i2)
    have hseed : i4.val = mix (key.val ^^^ (source.val + 1)) := by
      rw [hi4, UScalar.val_xor, hi2, hcast]; rfl
    obtain ⟨i5, mul5, hi5⟩ := success (Usize.mul_spec (x := source) (y := n) (by
      have := Nat.mul_le_mul_right n.val (Nat.le_of_lt more)
      omega))
    have hi5' : i5.val = source.val * n.val := hi5
    have hrow : i5.val + n.val ≤ counts.slice.length := by
      show i5.val + n.val ≤ counts.length
      rw [hi5', hlen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ more
    obtain ⟨draws, buf', y, counts', hdraws, run, blen, hcounts'⟩ :=
      source_loop search ws cum hcum htot total htotal per hper n.val hn
        (mix (key.val ^^^ (source.val + 1))) buf positive tokens (tokens.val * buf.length) hcap
        (Nat.le_refl _) 0#u64 (by simp) i4 (by rw [← hseed]; simpa using at_start i4)
        counts.slice i5 hrow (by
          intro t ht
          have z : (vals counts.val)[i5.val + t]! = 0 := by
            have hlt' : i5.val + t < n.val * n.val := by
              rw [hi5']
              have := Nat.mul_le_mul_right n.val (Nat.succ_le_of_lt more)
              rw [Nat.succ_mul] at this
              omega
            rw [hcounts, filled_get _ _ _ hlt']
            have : ¬ (i5.val + t) / n.val < rows.length := by
              rw [hrl, hi5', Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt ht]
              omega
            simp [this]
          show (vals counts.val)[i5.val + t]! ≤ _
          rw [z]
          exact Nat.zero_le _)
    have hflat : copiesOf ws tokens.val buf.length (mix (key.val ^^^ (source.val + 1))) =
        some draws.flatten := by
      unfold copiesOf
      have z : (0#u64 : U64).val = 0 := by simp
      rw [z, Nat.sub_zero] at hdraws
      rw [List.range_eq_range', hdraws]
      rfl
    obtain ⟨source1, add1, hs1⟩ := success (Usize.add_spec (x := source) (y := 1#usize)
      (by scalar_tac))
    have hs1' : source1.val = source.val + 1 := by rw [hs1]; simp
    have hin : ∀ e ∈ draws.flatten, e / per.val < n.val := by
      intro e he
      exact hn e (copiesOf_mem ws _ _ _ hflat e he)
    obtain ⟨rows', counts'', hall, loop, hfinal⟩ :=
      sources_loop search ws cum hcum htot total htotal per hper n hn buf' (blen ▸ positive)
        tokens (blen ▸ hcap) key ⟨counts'⟩ (by
          have := congrArg List.length hcounts'
          rw [tally_length, vals_len, vals_len] at this
          show counts'.val.length = _
          rw [this]; exact hlen)
        source1 (by omega) (rows ++ [draws.flatten]) (by
          rw [hs1', List.range_succ, List.mapM_append]
          simp only [blen]
          rw [hrows]
          simp only [List.mapM_cons, List.mapM_nil, hflat]
          rfl) (by
          show vals counts'.val = _
          rw [hcounts', ← tally_filled n.val per.val rows (by omega) _ hin, hi5', hrl]
          congr 1)
    refine ⟨rows', counts'', by simpa only [blen] using hall, ?_, hfinal⟩
    simp only [lift, bind_ok, add2, mixed, deref_mut_eq, uncurry_apply_pair, mul5,
      seeded_matrix.Sampler.route_source, run, add1]
    exact loop
  · have hdone : source.val = n.val := by omega
    have hlt : ¬ source < n := by scalar_tac
    simp only [hlt, ↓reduceIte]
    exact ⟨rows, counts, by rw [← hdone]; exact hrows, rfl, hcounts⟩
termination_by n.val - source.val
decreasing_by all_goals simp_wf; scalar_tac

end SeededProof
