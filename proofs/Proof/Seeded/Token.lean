import Proof.Seeded.Select

/-! The draws of one token: `topk` distinct experts, each counted into the source's row. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

/-- Experts with positive weight. -/
def positiveCount (ws : List Nat) : Nat :=
  ((List.range ws.length).filter fun e => 0 < ws[e]!).length

theorem chosenBelow_append (ws ch : List Nat) {e : Nat} (he : e ∉ ch) (j : Nat) :
    chosenBelow ws (ch ++ [e]) j = chosenBelow ws ch j + if e < j then ws[e]! else 0 := by
  induction j with
  | zero => simp [chosenBelow]
  | succ j ih =>
    rw [chosenBelow_succ, chosenBelow_succ, ih]
    by_cases h : j = e
    · subst h; simp [he]
    · simp only [List.mem_append, List.mem_singleton, h, or_false]
      split_ifs <;> omega

theorem remaining_append (ws ch : List Nat) {e : Nat} (he : e ∉ ch) (lt : e < ws.length) :
    remaining ws (ch ++ [e]) + ws[e]! = remaining ws ch := by
  have a := remaining_split ws ch
  have b := remaining_split ws (ch ++ [e])
  rw [chosenBelow_append ws ch he, if_pos lt] at b
  omega

theorem remaining_pos (ws ch : List Nat) (_nodup : ch.Nodup) (lt : ch.length < positiveCount ws) :
    0 < remaining ws ch := by
  by_contra h
  have zero : remaining ws ch = 0 := by omega
  rw [remaining, massBelow_eq, List.sum_eq_zero_iff] at zero
  have sub : ((List.range ws.length).filter fun e => 0 < ws[e]!) ⊆ ch := by
    intro e he
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at he
    by_contra hn
    have := zero ws[e]! (List.mem_map.mpr ⟨e, by simp [he.1, hn], rfl⟩)
    omega
  have := ((List.nodup_range.filter _).subperm sub).length_le
  unfold positiveCount at lt
  omega

/-- Count each drawn expert in its rank's column of the row starting at `row`. -/
def tally (row per : Nat) (c : List Nat) (es : List Nat) : List Nat :=
  es.foldl (fun c e => c.set (row + e / per) (c[row + e / per]! + 1)) c

theorem tokenDraws_succ (ws : List Nat) (seed first k : Nat) (ch : List Nat) :
    tokenDraws ws seed first (k + 1) ch =
      (pick ws ch (draw seed (first + ch.length + 1) (remaining ws ch))).bind
        fun e => tokenDraws ws seed first k (ch ++ [e]) := rfl

theorem bang_vals (l : List U64) (j : Nat) (h : j < l.length) : (vals l)[j]! = (l[j]!).val := by
  rw [getElem!_pos (vals l) j (by simp [vals]; exact h), getElem!_pos l j h]
  simp [vals]

/-- One token: the extracted loop makes the specified draws and counts them. -/
theorem token_loop (search : Searches) (ws : List Nat) (cum : alloc.vec.Vec U64)
    (hcum : vals cum.val = cumulative ws) (htot : ws.sum < word) (total : U64)
    (per : Usize) (hper : 0 < per.val) (n : Nat) (hn : ∀ e, e < ws.length → e / per.val < n)
    (seed first : Nat) (buf : alloc.vec.Vec (U64 × U64))
    (positive : buf.length ≤ positiveCount ws)
    (cs ch : List Nat) (hc : Chosen ws buf.val cs) (mem : ∀ z, z ∈ ch ↔ z ∈ cs)
    (hlen : cs.length = ch.length) (nodup : ch.Nodup) (hle : ch.length ≤ buf.length)
    (x : U64) (hx : At seed (first + ch.length) x)
    (counts : Slice U64) (row : Usize) (hrow : row.val + n ≤ counts.length)
    (cap : Nat) (hcap : cap < word)
    (room : ∀ t, t < n → (vals counts.val)[row.val + t]! + (buf.length - ch.length) ≤ cap)
    (rem : U64) (hrem : rem.val = remaining ws ch) (used : Usize) (hused : used.val = ch.length) :
    ∃ new buf' y counts',
      tokenDraws ws seed first (buf.length - ch.length) ch = some (ch ++ new) ∧
      seeded_matrix.Sampler.route_token_loop cum total buf per x counts row rem used =
        ok (cum, total, buf', per, y, counts') ∧
      At seed (first + buf.length) y ∧ buf'.length = buf.length ∧
      vals counts'.val = tally row.val per.val (vals counts.val) new := by
  rw [seeded_matrix.Sampler.route_token_loop.eq_def]
  by_cases more : ch.length < buf.length
  · have hlt : used < alloc.vec.Vec.len buf := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hlt, ↓reduceIte]
    have pos : 0 < rem.val := by
      rw [hrem]; exact remaining_pos ws ch nodup (by omega)
    obtain ⟨e, weight, buf', y, run, hpick, notin, he, hw, hy, blen, cs', hc', mem', len'⟩ :=
      select_refines search ws cum hcum htot total per buf cs ch hc mem (by omega) seed
        (first + ch.length) x hx used (by omega) rem hrem pos
    have rest := remaining_append ws ch notin he
    obtain ⟨rem2, sub, hrem2⟩ := success (U64.sub_spec (x := rem) (y := weight) (by
      rw [hrem, hw]; omega))
    obtain ⟨i2, div, hi2⟩ := success (Usize.div_spec e (y := per) (by omega))
    have hlt2 : i2.val < n := by rw [hi2]; exact hn e.val he
    obtain ⟨i3, add, hi3⟩ := success (Usize.add_spec (x := row) (y := i2) (by scalar_tac))
    obtain ⟨i4, read, hi4⟩ := success (Slice.index_usize_spec counts i3 (by scalar_tac))
    have bound4 : i4.val + 1 ≤ cap := by
      have := room i2.val hlt2
      rw [bang_vals _ _ (by scalar_tac), ← hi3] at this
      rw [hi4, ← getElem!_pos counts.val i3.val (by scalar_tac)]
      omega
    obtain ⟨i5, add5, hi5⟩ := success (U64.add_spec (x := i4) (y := 1#u64) (by
      rw [u64_max]; simp; omega))
    obtain ⟨s, upd, hs⟩ := success (Slice.update_spec counts i3 i5 (by scalar_tac))
    obtain ⟨used1, add1, hused1⟩ := success (Usize.add_spec (x := used) (y := 1#usize)
      (by scalar_tac))
    have slen : s.length = counts.length := by rw [hs]; simp
    have idx : row.val + e.val / per.val = i3.val := by rw [hi3, hi2]
    have hi3lt : i3.val < counts.val.length := by
      have : i3.val < counts.length := by rw [hi3]; omega
      exact this
    have vlen : (vals counts.val).length = counts.val.length := by simp [vals]
    have svals : vals s.val = (vals counts.val).set (row.val + e.val / per.val)
        ((vals counts.val)[row.val + e.val / per.val]! + 1) := by
      rw [hs, Slice.set_val_eq, idx]
      simp only [vals, List.map_set]
      congr 1
      have hb := bang_vals counts.val i3.val hi3lt
      simp only [vals] at hb
      rw [hb, hi5, getElem!_pos counts.val i3.val hi3lt, ← hi4]
      simp
    obtain ⟨new, buf'', y', counts', draws, loop, hy', blen', hcounts⟩ :=
      token_loop search ws cum hcum htot total per hper n hn seed first buf' (blen ▸ positive)
        cs' (ch ++ [e.val]) hc' (by intro z; rw [mem' z, ← mem z]; simp) (by simp; omega)
        (List.nodup_append.mpr ⟨nodup, List.nodup_singleton _, by
          intro a ha b hb
          rw [List.mem_singleton] at hb
          subst hb
          exact fun h => notin (h ▸ ha)⟩)
        (by simp [blen]; omega) y (by simpa [Nat.add_assoc] using hy)
        s row (by omega) cap hcap
        (by
          intro t ht
          rw [svals]
          by_cases hte : row.val + t = row.val + e.val / per.val
          · rw [hte, bang_set_self _ _ (by rw [vlen, idx]; exact hi3lt)]
            have := room t ht
            rw [hte] at this
            rw [blen, List.length_append, List.length_singleton]
            omega
          · rw [bang_set_ne _ _ (Ne.symm hte)]
            have := room t ht
            rw [blen, List.length_append, List.length_singleton]
            omega)
        rem2 (by rw [hrem2.1, hrem, hw]; omega) used1 (by rw [hused1]; simp [hused])
    refine ⟨e.val :: new, buf'', y', counts', ?_, ?_, by rw [← blen]; exact hy', by rw [blen', blen], ?_⟩
    · have hk : buf.length - ch.length = (buf'.length - (ch ++ [e.val]).length) + 1 := by
        rw [blen, List.length_append, List.length_singleton]; omega
      rw [hk, tokenDraws_succ, ← hrem, hpick, Option.bind_some, draws]
      simp
    · simp only [run, bind_ok, sub, div, add, read, add5, upd, add1, uncurry_apply_pair]
      exact loop
    · rw [hcounts, svals]
      rfl
  · have hdone : ch.length = buf.length := by omega
    have hlt : ¬ used < alloc.vec.Vec.len buf := by
      simp only [alloc.vec.Vec.len]; scalar_tac
    simp only [hlt, ↓reduceIte]
    refine ⟨[], buf, x, counts, ?_, rfl, by rw [← hdone]; exact hx, rfl, rfl⟩
    rw [hdone, Nat.sub_self]
    simp [tokenDraws]
termination_by buf.length - ch.length
decreasing_by all_goals simp_wf; simp only [alloc.vec.Vec.length] at *; omega

end SeededProof
