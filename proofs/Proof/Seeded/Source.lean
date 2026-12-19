import Proof.Seeded.Token

/-! Every token of one source, on that source's stream. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

theorem tally_cons (row per : Nat) (c : List Nat) (e : Nat) (es : List Nat) :
    tally row per c (e :: es) =
      tally row per (c.set (row + e / per) (c[row + e / per]! + 1)) es := rfl

theorem tally_append (row per : Nat) (c : List Nat) (a b : List Nat) :
    tally row per c (a ++ b) = tally row per (tally row per c a) b := by
  simp [tally, List.foldl_append]

theorem tally_length (row per : Nat) (c es : List Nat) : (tally row per c es).length = c.length := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih => rw [tally_cons, ih]; simp

/-- Inside the row, each entry gains the draws of its rank; elsewhere nothing changes. -/
theorem tally_get (row per n : Nat) (c es : List Nat) (hrow : row + n ≤ c.length)
    (hes : ∀ e ∈ es, e / per < n) (j : Nat) :
    (tally row per c es)[j]! =
      c[j]! + if row ≤ j ∧ j < row + n then es.countP (fun e => e / per == j - row) else 0 := by
  induction es generalizing c with
  | nil => simp [tally]
  | cons e es ih =>
    rw [tally_cons, ih _ (by simp; omega) (fun x hx => hes x (List.mem_cons_of_mem _ hx))]
    have he : e / per < n := hes e (by simp)
    by_cases hj : j = row + e / per
    · subst hj
      rw [bang_set_self _ _ (by omega)]
      have : row ≤ row + e / per ∧ row + e / per < row + n :=
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left he _⟩
      simp only [this, and_self, ↓reduceIte, List.countP_cons, Nat.add_sub_cancel_left, beq_self_eq_true]
      omega
    · rw [bang_set_ne _ _ (Ne.symm hj)]
      split
      · have : (e / per == j - row) = false := by
          simp only [beq_eq_false_iff_ne]; omega
        simp [this]
      · rfl

theorem tally_le (row per n : Nat) (c es : List Nat) (hrow : row + n ≤ c.length)
    (hes : ∀ e ∈ es, e / per < n) (j : Nat) : (tally row per c es)[j]! ≤ c[j]! + es.length := by
  rw [tally_get row per n c es hrow hes]
  split
  · have := List.countP_le_length (p := fun e => e / per == j - row) (l := es)
    omega
  · omega

theorem remaining_nil (ws : List Nat) : remaining ws [] = ws.sum := by
  have := remaining_split ws []
  simp [chosenBelow] at this
  omega

theorem tokenDraws_len (ws : List Nat) (seed first : Nat) :
    ∀ k ch r, tokenDraws ws seed first k ch = some r → r.length = ch.length + k := by
  intro k
  induction k with
  | zero => intro ch r h; simp [tokenDraws] at h; subst h; rfl
  | succ k ih =>
    intro ch r h
    rw [tokenDraws_succ] at h
    cases hp : pick ws ch (draw seed (first + ch.length + 1) (remaining ws ch)) with
    | none => rw [hp] at h; simp at h
    | some x =>
      rw [hp, Option.bind_some] at h
      rw [ih _ _ h]
      simp; omega

theorem tokenDraws_length (ws : List Nat) (seed first : Nat) :
    ∀ k ch r, tokenDraws ws seed first k ch = some r → ∀ e ∈ r, e ∈ ch ∨ e < ws.length := by
  intro k
  induction k with
  | zero => intro ch r h; simp [tokenDraws] at h; subst h; intro e he; exact Or.inl he
  | succ k ih =>
    intro ch r h e he
    rw [tokenDraws_succ] at h
    cases hp : pick ws ch (draw seed (first + ch.length + 1) (remaining ws ch)) with
    | none => rw [hp] at h; simp at h
    | some x =>
      rw [hp, Option.bind_some] at h
      rcases ih _ _ h e he with h' | h'
      · rcases List.mem_append.mp h' with h'' | h''
        · exact Or.inl h''
        · rw [List.mem_singleton] at h''
          subst h''
          right
          unfold pick at hp
          have := List.mem_of_find?_eq_some hp
          simpa using this
      · exact Or.inr h'

/-- One token from the full weights, with an empty interval buffer. -/
theorem token_refines (search : Searches) (ws : List Nat) (cum : alloc.vec.Vec U64)
    (hcum : vals cum.val = cumulative ws) (htot : ws.sum < word) (total : U64)
    (htotal : total.val = ws.sum)
    (per : Usize) (hper : 0 < per.val) (n : Nat) (hn : ∀ e, e < ws.length → e / per.val < n)
    (seed first : Nat) (buf : alloc.vec.Vec (U64 × U64))
    (positive : buf.length ≤ positiveCount ws)
    (x : U64) (hx : At seed first x)
    (counts : Slice U64) (row : Usize) (hrow : row.val + n ≤ counts.length)
    (cap : Nat) (hcap : cap < word)
    (room : ∀ t, t < n → (vals counts.val)[row.val + t]! + buf.length ≤ cap) :
    ∃ draws buf' y counts',
      tokenDraws ws seed first buf.length [] = some draws ∧ draws.length = buf.length ∧
      seeded_matrix.Sampler.route_token { cumulative := cum, total, chosen := buf, per_rank := per }
        x counts row = ok ({ cumulative := cum, total, chosen := buf', per_rank := per }, y, counts') ∧
      At seed (first + buf.length) y ∧ buf'.length = buf.length ∧
      vals counts'.val = tally row.val per.val (vals counts.val) draws := by
  have hc : Chosen ws buf.val [] := ⟨List.Pairwise.nil, by simp, by simp, by simp, by simp⟩
  obtain ⟨new, buf', y, counts', draws, loop, hy, blen, hcounts⟩ :=
    token_loop search ws cum hcum htot total per hper n hn seed first buf positive [] []
      hc (by simp) rfl List.nodup_nil (by simp) x (by simpa using hx) counts row hrow cap hcap
      (by simpa using room) total (by rw [htotal, remaining_nil]) 0#usize rfl
  refine ⟨new, buf', y, counts', by simpa using draws, ?_, ?_, hy, blen, hcounts⟩
  · have := tokenDraws_len ws seed first _ _ _ draws
    simpa using this
  · simp only [seeded_matrix.Sampler.route_token, loop, bind_ok, uncurry_apply_pair]

theorem vals_len (l : List U64) : (vals l).length = l.length := by simp [vals]

/-- The tokens of one source from `token` on. -/
theorem source_loop (search : Searches) (ws : List Nat) (cum : alloc.vec.Vec U64)
    (hcum : vals cum.val = cumulative ws) (htot : ws.sum < word) (total : U64)
    (htotal : total.val = ws.sum)
    (per : Usize) (hper : 0 < per.val) (n : Nat) (hn : ∀ e, e < ws.length → e / per.val < n)
    (seed : Nat) (buf : alloc.vec.Vec (U64 × U64))
    (positive : buf.length ≤ positiveCount ws)
    (tokens : U64) (cap : Nat) (hcap : cap < word) (hcapv : tokens.val * buf.length ≤ cap)
    (token : U64) (htoken : token.val ≤ tokens.val)
    (x : U64) (hx : At seed (token.val * buf.length) x)
    (counts : Slice U64) (row : Usize) (hrow : row.val + n ≤ counts.length)
    (bound : ∀ t, t < n → (vals counts.val)[row.val + t]! ≤ token.val * buf.length) :
    ∃ draws buf' y counts',
      (List.range' token.val (tokens.val - token.val)).mapM
        (fun t => tokenDraws ws seed (t * buf.length) buf.length []) = some draws ∧
      seeded_matrix.Sampler.route_source_loop
          { cumulative := cum, total, chosen := buf, per_rank := per } x tokens counts row token =
        ok ({ cumulative := cum, total, chosen := buf', per_rank := per }, y, counts') ∧
      buf'.length = buf.length ∧
      vals counts'.val = tally row.val per.val (vals counts.val) draws.flatten := by
  rw [seeded_matrix.Sampler.route_source_loop.eq_def]
  by_cases more : token.val < tokens.val
  · have hlt : token < tokens := by scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨draws, buf', y, counts', hdraws, dlen, run, hy, blen, hcounts⟩ :=
      token_refines search ws cum hcum htot total htotal per hper n hn seed
        (token.val * buf.length) buf positive x hx counts row hrow cap hcap (by
          intro t ht
          have := bound t ht
          have : (token.val + 1) * buf.length ≤ tokens.val * buf.length :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega)
    have inside : ∀ e ∈ draws, e / per.val < n := by
      intro e he
      rcases tokenDraws_length ws seed _ _ _ _ hdraws e he with h | h
      · simp at h
      · exact hn e h
    have clen : counts'.length = counts.length := by
      have := congrArg List.length hcounts
      rw [tally_length, vals_len, vals_len] at this
      exact this
    obtain ⟨token1, add, ht1⟩ := success (U64.add_spec (x := token) (y := 1#u64) (by scalar_tac))
    have ht1' : token1.val = token.val + 1 := by rw [ht1]; simp
    obtain ⟨rest, buf'', y', counts'', hrest, loop, blen', hfinal⟩ :=
      source_loop search ws cum hcum htot total htotal per hper n hn seed buf' (blen ▸ positive)
        tokens cap hcap (blen ▸ hcapv) token1 (by omega) y
        (by rw [ht1', blen, Nat.add_mul, Nat.one_mul]; exact hy) counts' row (by omega) (by
          intro t ht
          have := tally_le row.val per.val n (vals counts.val) draws (by rw [vals_len]; exact hrow)
            inside (row.val + t)
          rw [← hcounts, dlen] at this
          have := bound t ht
          rw [ht1', blen, Nat.add_mul, Nat.one_mul]
          omega)
    refine ⟨draws :: rest, buf'', y', counts'', ?_, ?_, by rw [blen', blen], ?_⟩
    · have hr : List.range' token.val (tokens.val - token.val) =
          token.val :: List.range' token1.val (tokens.val - token1.val) := by
        rw [ht1']
        have : tokens.val - token.val = (tokens.val - (token.val + 1)) + 1 := by omega
        rw [this, List.range'_succ]
      simp only [blen] at hrest
      rw [hr, List.mapM_cons, hdraws, hrest]
      rfl
    · simp only [run, bind_ok, add, uncurry_apply_pair]
      exact loop
    · rw [hfinal, hcounts, List.flatten_cons, tally_append]
  · have hdone : token.val = tokens.val := by omega
    have hlt : ¬ token < tokens := by scalar_tac
    simp only [hlt, ↓reduceIte]
    refine ⟨[], buf, x, counts, ?_, rfl, rfl, by simp [tally]⟩
    rw [hdone, Nat.sub_self]
    rfl
termination_by tokens.val - token.val
decreasing_by all_goals simp_wf; scalar_tac

end SeededProof
