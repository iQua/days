import LeanGuard.Days.Collective.SeededMatrix
import Proof.Seeded.Facts
import Proof.Seeded.Setup
import Proof.Shortest.GuardStep
import Batteries.Tactic.OpenPrivate

/-!
# The seeded byte matrix of the collective checker

`LeanGuard/Days/Collective/SeededMatrix.lean` rebuilds the pair bytes of a seeded all-to-all from
its certificate row. `bytes_eq` states that it returns `SeededSpec.bytes` for every matrix of fewer
than `2 ^ 24` experts.

Both draw without replacement by inversion. The specification sums the weights of the experts that
remain. The checker keeps the cumulative weights of all experts and a list of the intervals already
drawn. It shifts a draw past those intervals (`restore_eq`) and then searches the cumulative weights
(`partition_eq`).
-/

namespace SeededGuard

open SeededSpec SeededProof
open private restoreDraw insertInterval from LeanGuard.Days.Collective.SeededMatrix

/-- The specification's parameters of a certificate row. -/
def paramsOf (p : LeanGuard.Days.Collective.SeededMatrix.Params) : Params where
  seed := p.seed
  matrix := p.matrix
  group := p.group
  transpose := p.transpose
  experts := p.experts
  topk := p.topk
  tokens := p.tokens
  bytesPerCopy := p.bytesPerCopy
  skew := match p.skew with
    | .uniform => .uniform
    | .zipf1 => .zipf1

/-! ## Loops -/

/-- Continue after a value with property `R`. -/
private theorem after {α β : Type} {Q : β → Prop} {R : α → Prop} {x : Id α} {k : α → Id β}
    (hx : R x) (h : ∀ a, R a → Q (k a)) : Q (x >>= k) := h x hx

/-- The loop body continues with a state that satisfies `J`. -/
private def Goes {σ : Type} (J : σ → Prop) (b : Id (ForInStep σ)) : Prop :=
  ∃ s', b = ForInStep.yield s' ∧ J s'

/-- The loop body continues with `J`, or it stops with `E`. -/
private def Exits {σ : Type} (J E : σ → Prop) (b : Id (ForInStep σ)) : Prop :=
  (∃ s', b = ForInStep.yield s' ∧ J s') ∨ ∃ s', b = ForInStep.done s' ∧ E s'

/-- An invariant of a loop that always continues. -/
private theorem list_inv {σ : Type} (I : Nat → σ → Prop) (f : Nat → σ → Id (ForInStep σ)) :
    ∀ (k i : Nat) (s : σ), I i s →
      (∀ j, i ≤ j → j < i + k → ∀ s, I j s → ∃ s', f j s = ForInStep.yield s' ∧ I (j + 1) s') →
      I (i + k) (forIn (m := Id) (List.range' i k) s f)
  | 0, _, _, h, _ => h
  | k + 1, i, s, h, hs => by
    obtain ⟨s', he, h'⟩ := hs i (Nat.le_refl i) (by omega) s h
    have := list_inv I f k (i + 1) s' h' fun j h1 h2 => hs j (by omega) (by omega)
    rw [List.range'_succ, List.forIn_cons, he, show i + (k + 1) = i + 1 + k by omega]
    exact this

private theorem range_inv {σ : Type} (I : Nat → σ → Prop) {f : Nat → σ → Id (ForInStep σ)} {n : Nat}
    {s : σ} (h0 : I 0 s)
    (hs : ∀ i, i < n → ∀ s, I i s → ∃ s', f i s = ForInStep.yield s' ∧ I (i + 1) s') :
    I n (forIn (m := Id) [:n] s f) := by
  have := list_inv I f n 0 s h0 fun j _ h => hs j (by omega)
  rw [Nat.zero_add] at this
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using this

/-- The same for a loop that can stop early with `E`. -/
private theorem list_exit {σ : Type} (I : Nat → σ → Prop) (E : σ → Prop) (f : Nat → σ → Id (ForInStep σ)) :
    ∀ (k i : Nat) (s : σ), I i s →
      (∀ j, i ≤ j → j < i + k → ∀ s, I j s → (∃ s', f j s = ForInStep.yield s' ∧ I (j + 1) s') ∨
        ∃ s', f j s = ForInStep.done s' ∧ E s') →
      I (i + k) (forIn (m := Id) (List.range' i k) s f) ∨ E (forIn (m := Id) (List.range' i k) s f)
  | 0, _, _, h, _ => Or.inl h
  | k + 1, i, s, h, hs => by
    rw [List.range'_succ, List.forIn_cons]
    rcases hs i (Nat.le_refl i) (by omega) s h with ⟨s', he, h'⟩ | ⟨s', he, h'⟩
    · have := list_exit I E f k (i + 1) s' h' fun j h1 h2 => hs j (by omega) (by omega)
      rw [he, show i + (k + 1) = i + 1 + k by omega]
      exact this
    · rw [he]; exact Or.inr h'

private theorem range_exit {σ : Type} (I : Nat → σ → Prop) (E : σ → Prop)
    {f : Nat → σ → Id (ForInStep σ)} {n : Nat} {s : σ} (h0 : I 0 s)
    (hs : ∀ i, i < n → ∀ s, I i s → (∃ s', f i s = ForInStep.yield s' ∧ I (i + 1) s') ∨
      ∃ s', f i s = ForInStep.done s' ∧ E s') :
    I n (forIn (m := Id) [:n] s f) ∨ E (forIn (m := Id) [:n] s f) := by
  have := list_exit I E f n 0 s h0 fun j _ h => hs j (by omega)
  rw [Nat.zero_add] at this
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using this

private theorem after_range {σ β : Type} {Q : β → Prop} (I : Nat → σ → Prop)
    {f : Nat → σ → Id (ForInStep σ)} {n : Nat} {s : σ} {k : σ → Id β} (h0 : I 0 s)
    (hs : ∀ i, i < n → ∀ s, I i s → Goes (I (i + 1)) (f i s))
    (h : ∀ s, I n s → Q (k s)) : Q (forIn [:n] s f >>= k) := h _ (range_inv I h0 hs)

private theorem after_range_exit {σ β : Type} {Q : β → Prop} (I : Nat → σ → Prop) (E : σ → Prop)
    {f : Nat → σ → Id (ForInStep σ)} {n : Nat} {s : σ} {k : σ → Id β} (h0 : I 0 s)
    (hs : ∀ i, i < n → ∀ s, I i s → Exits (I (i + 1)) E (f i s))
    (h : ∀ s, I n s ∨ E s → Q (k s)) : Q (forIn [:n] s f >>= k) := h _ (range_exit I E h0 hs)

/-- The checker's overflow test. -/
private theorem over_iff (x : Nat) : x > LeanGuard.Days.SplitMix.maxU64 ↔ ¬ x < word := by
  unfold LeanGuard.Days.SplitMix.maxU64 LeanGuard.Days.SplitMix.modulus word
  omega

/-! ## The generator -/

theorem mix_eq (v : Nat) : LeanGuard.Days.SplitMix.mix v = SeededSpec.mix v := by
  unfold SeededSpec.mix output
  rw [Nat.one_mul]
  rfl

private theorem key_eq (p : LeanGuard.Days.Collective.SeededMatrix.Params) :
    LeanGuard.Days.SplitMix.mix (LeanGuard.Days.SplitMix.mix
      (LeanGuard.Days.SplitMix.mix p.seed ^^^ p.matrix) ^^^ p.group) = key (paramsOf p) := by
  rw [mix_eq, mix_eq, mix_eq]
  rfl

/-- The stream has made `i` draws from `seed`. -/
private def At (seed i : Nat) (x : LeanGuard.Days.Collective.SeededMatrix.Stream) : Prop :=
  x.state % word = (seed + i * gamma) % word

private theorem at_start (seed : Nat) : At seed 0 ⟨seed⟩ := by
  unfold At
  rw [Nat.zero_mul, Nat.add_zero]

private theorem below_at {seed i : Nat} {x : LeanGuard.Days.Collective.SeededMatrix.Stream}
    (h : At seed i x) (bound : Nat) :
    ∃ y, x.below bound = (draw seed (i + 1) bound, y) ∧ At seed (i + 1) y := by
  have hs : (x.state + gamma) % word = (seed + (i + 1) * gamma) % word := by
    rw [Nat.add_mod, h, ← Nat.add_mod, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  refine ⟨⟨(x.state + gamma) % word⟩, ?_, ?_⟩
  · unfold draw output
    rw [← hs]
    rfl
  · unfold At
    dsimp only
    rw [Nat.mod_mod, hs]

/-! ## The popularity order and the cumulative weights -/

private theorem swap_eq (xs : Array Nat) {j k : Nat} (hj : j < xs.size) (hk : k < xs.size) :
    (xs.swapIfInBounds j k).toList = exchange xs.toList j k := by
  unfold exchange Array.swapIfInBounds
  rw [dite_eq_left hj, dite_eq_left hk, Array.toList_swap, getElem!_pos xs.toList k (by simpa using hk),
    getElem!_pos xs.toList j (by simpa using hj)]
  simp

private theorem exchange_length' (xs : List Nat) (j k : Nat) : (exchange xs j k).length = xs.length := by
  simp [exchange]

private theorem sum_lt {ws : List Nat} (hL : ws.length < 2 ^ 24) (hw : ∀ w ∈ ws, w ≤ 2 ^ 40) :
    ws.sum < word := by
  have h : ∀ l : List Nat, (∀ w ∈ l, w ≤ 2 ^ 40) → l.sum ≤ l.length * 2 ^ 40 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have h1 := h a List.mem_cons_self
      have h2 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
      rw [List.sum_cons, List.length_cons, Nat.add_mul]
      omega
  have := h ws hw
  unfold word
  omega

/-- The weight loop's result: the interval ends of `l`'s weights, after `tot`. -/
private theorem weigh_loop (w : Nat → Nat) {R : Type}
    {f : Nat → Option R × Array Nat × Nat → Id (ForInStep (Option R × Array Nat × Nat))}
    (hf : ∀ x cum tot, tot + w x < word →
      f x (none, cum, tot) = ForInStep.yield (none, cum.push (tot + w x), tot + w x)) :
    ∀ (l : List Nat) (cum : Array Nat) (tot : Nat), tot + (l.map w).sum < word →
      ∃ cum', forIn (m := Id) l (none, cum, tot) f = (none, cum', tot + (l.map w).sum) ∧
        cum'.toList = cum.toList ++ (List.range l.length).map fun e => tot + pre (l.map w) (e + 1)
  | [], cum, tot, _ => ⟨cum, rfl, by simp⟩
  | x :: l, cum, tot, h => by
    rw [List.map_cons, List.sum_cons] at h ⊢
    obtain ⟨cum', h1, h2⟩ := weigh_loop w hf l (cum.push (tot + w x)) (tot + w x) (by omega)
    refine ⟨cum', ?_, ?_⟩
    · rw [List.forIn_cons, hf x cum tot (by omega), ← Nat.add_assoc]
      exact h1
    · rw [h2, Array.toList_push, List.append_assoc, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      refine congrArg _ (congrArg₂ List.cons (by simp [pre]) (List.map_congr_left fun e _ => ?_))
      simp only [Function.comp_apply, pre, Nat.succ_eq_add_one, List.take_succ_cons, List.sum_cons]
      omega

/-! ## One draw -/

theorem partition_eq (cum : Array Nat) (d : Nat)
    (hm : ∀ i j, i ≤ j → j < cum.size → cum.getD i 0 ≤ cum.getD j 0) {x : Nat} (hx : x < cum.size)
    (lo : ∀ i, i < x → cum.getD i 0 ≤ d) (hi : d < cum.getD x 0) :
    LeanGuard.Days.Collective.SeededMatrix.partitionPoint cum d = x := by
  unfold LeanGuard.Days.Collective.SeededMatrix.partitionPoint
  have h := range_inv (n := cum.size + 1) (s := (0, cum.size)) (f := fun _ s =>
      if s.1 < s.2 then
        if cum.getD ((s.1 + s.2) / 2) 0 ≤ d then pure (.yield ((s.1 + s.2) / 2 + 1, s.2))
        else pure (.yield (s.1, (s.1 + s.2) / 2))
      else pure (.yield s))
    (fun k s => s.1 ≤ x ∧ x ≤ s.2 ∧ s.2 ≤ cum.size ∧ s.2 - s.1 ≤ cum.size - k)
    ⟨Nat.zero_le _, Nat.le_of_lt hx, Nat.le_refl _, by simp⟩ (by
      rintro k hk ⟨low, high⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4 ⊢
      by_cases hlt : low < high
      · rw [ite_eq_left hlt]
        by_cases hc : cum.getD ((low + high) / 2) 0 ≤ d
        · rw [ite_eq_left hc]
          refine ⟨_, rfl, ?_, h2, h3, by dsimp only; omega⟩
          dsimp only
          by_contra hn
          have := hm x ((low + high) / 2) (by omega) (by omega)
          omega
        · rw [ite_eq_right hc]
          refine ⟨_, rfl, h1, ?_, by dsimp only; omega, by dsimp only; omega⟩
          dsimp only
          by_contra hn
          exact hc (lo _ (by omega))
      · rw [ite_eq_right hlt]
        exact ⟨_, rfl, h1, h2, h3, by dsimp only; omega⟩)
  exact (fun out : Nat × Nat => fun (h : out.1 ≤ x ∧ x ≤ out.2 ∧ out.2 ≤ cum.size ∧
    out.2 - out.1 ≤ cum.size - (cum.size + 1)) => (by omega : out.1 = x)) _ h

/-- The chosen weight below `e`. -/
private def under (ws cs : List Nat) (e : Nat) : Nat := ((cs.filter (· < e)).map (ws[·]!)).sum

private theorem under_eq (ws : List Nat) {ch cs : List Nat} (sorted : cs.Pairwise (· < ·))
    (mem : ∀ z, z ∈ ch ↔ z ∈ cs) (e : Nat) : under ws cs e = chosenBelow ws ch e := by
  unfold under chosenBelow
  refine List.Perm.sum_eq (List.Perm.map _ ((List.perm_ext_iff_of_nodup
    ((sorted.imp Nat.ne_of_lt).filter _) (List.nodup_range.filter _)).mpr fun x => ?_))
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, mem]
  exact and_comm

private theorem under_le (ws : List Nat) {e : Nat} (he : e ≤ ws.length) : ∀ (cs : List Nat) (c : Nat),
    cs.Pairwise (· < ·) → (∀ x ∈ cs, c ≤ x) → c ≤ e → pre ws c + under ws cs e ≤ pre ws e
  | [], c, _, _, h => by simpa [under] using pre_mono ws h
  | d :: cs, c, hs, hc, h => by
    rw [List.pairwise_cons] at hs
    have hcd := hc d List.mem_cons_self
    by_cases hd : d < e
    · have h1 := under_le ws he cs (d + 1) hs.2 (fun x hx => hs.1 x hx) hd
      have h2 := pre_mono ws hcd
      rw [pre_succ ws (by omega)] at h1
      have : under ws (d :: cs) e = ws[d]! + under ws cs e := by simp [under, hd]
      omega
    · have : under ws (d :: cs) e = 0 := by
        unfold under
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simpa using hd
          · have := hs.1 x hx
            simp only [decide_eq_true_eq]; omega
      rw [this]
      exact pre_mono ws h

private def interval (ws : List Nat) (c : Nat) : Nat × Nat := (pre ws c, ws[c]!)

/-- Shifting a draw past the chosen intervals below expert `e` lands in `e`'s interval. -/
theorem restore_eq (ws : List Nat) {e : Nat} (he : e < ws.length) : ∀ (cs : List Nat) (q : Nat),
    cs.Pairwise (· < ·) → e ∉ cs → pre ws e ≤ q + under ws cs e → q + under ws cs e < pre ws (e + 1) →
    restoreDraw q (cs.map (interval ws)) = q + under ws cs e
  | [], q, _, _, _, _ => rfl
  | c :: cs, q, hs, hn, h1, h2 => by
    rw [List.pairwise_cons] at hs
    rw [List.mem_cons, not_or] at hn
    rw [List.map_cons]
    by_cases hc : c < e
    · have hu : under ws (c :: cs) e = ws[c]! + under ws cs e := by simp [under, hc]
      have h3 := under_le ws (Nat.le_of_lt he) cs (c + 1) hs.2 (fun x hx => hs.1 x hx) hc
      rw [pre_succ ws (by omega)] at h3
      have : ¬ q < pre ws c := by omega
      rw [hu, ← Nat.add_assoc]
      rw [hu, ← Nat.add_assoc] at h1 h2
      unfold interval restoreDraw
      rw [ite_eq_right this]
      exact restore_eq ws he cs (q + ws[c]!) hs.2 hn.2 h1 h2
    · have hu : under ws (c :: cs) e = 0 := by
        unfold under
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simpa using hc
          · have := hs.1 x hx
            simp only [decide_eq_true_eq]; omega
      rw [hu, Nat.add_zero] at h2 ⊢
      have := pre_mono ws (show e + 1 ≤ c by omega)
      unfold interval restoreDraw
      rw [ite_eq_left (by omega)]

/-- Insert `e` into an increasing list. -/
private def place (e : Nat) : List Nat → List Nat
  | [] => [e]
  | c :: cs => if e < c then e :: c :: cs else c :: place e cs

private theorem mem_place (e x : Nat) : ∀ cs, x ∈ place e cs ↔ x = e ∨ x ∈ cs
  | [] => by simp [place]
  | c :: cs => by
    unfold place
    split
    · simp
    · rw [List.mem_cons, mem_place e x cs, List.mem_cons]; tauto

private theorem place_sorted (e : Nat) : ∀ cs : List Nat, cs.Pairwise (· < ·) → e ∉ cs →
    (place e cs).Pairwise (· < ·)
  | [], _, _ => List.pairwise_singleton _ _
  | c :: cs, hs, hn => by
    rw [List.mem_cons, not_or] at hn
    unfold place
    split
    · rename_i h
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hs⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h
      · exact Nat.lt_trans h ((List.pairwise_cons.mp hs).1 x hx)
    · rename_i h
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, place_sorted e cs (List.pairwise_cons.mp hs).2 hn.2⟩
      rcases (mem_place e x cs).mp hx with rfl | hx
      · omega
      · exact (List.pairwise_cons.mp hs).1 x hx

private theorem insert_eq (ws : List Nat) {e : Nat} (he : e < ws.length) (hw : 0 < ws[e]!) :
    ∀ cs : List Nat, e ∉ cs →
      insertInterval (pre ws e) ws[e]! (cs.map (interval ws)) = (place e cs).map (interval ws)
  | [], _ => rfl
  | c :: cs, hn => by
    rw [List.mem_cons, not_or] at hn
    have hlt : pre ws e < pre ws c ↔ e < c := by
      constructor
      · intro h
        by_contra hc
        have := pre_mono ws (show c ≤ e by omega)
        omega
      · intro h
        have h1 := pre_mono ws (show e + 1 ≤ c by omega)
        rw [pre_succ ws he] at h1
        omega
    unfold place
    rw [List.map_cons]
    unfold insertInterval
    by_cases h : e < c
    · rw [ite_eq_left h, ite_eq_left (show pre ws e < (interval ws c).1 from hlt.mpr h)]; rfl
    · rw [ite_eq_right h, ite_eq_right (show ¬ pre ws e < (interval ws c).1 from fun x => h (hlt.mp x)),
        insert_eq ws he hw cs hn.2]
      rfl

/-! ## The draws of one source -/

/-- The cumulative array of the weights `ws`. -/
private def Ends (ws : List Nat) (cum : Array Nat) : Prop := cum.toList = cumulative ws

private theorem Ends.size {ws : List Nat} {cum : Array Nat} (h : Ends ws cum) : cum.size = ws.length := by
  rw [← Array.length_toList, h]; simp [cumulative]

private theorem Ends.get {ws : List Nat} {cum : Array Nat} (h : Ends ws cum) {i : Nat}
    (hi : i < ws.length) : cum.getD i 0 = pre ws (i + 1) := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h]
  simp [cumulative, hi]

/-- The counts of the copies in `rows`, by source and target, without the diagonal. -/
private def Tally (n per : Nat) (rows : List (List Nat)) (counts : Array Nat) : Prop :=
  counts.size = n * n ∧ ∀ s t, s < n → t < n →
    counts.getD (s * n + t) 0 = if s = t then 0 else (rows.getD s []).countP fun e => e / per == t

private theorem cell_inj {n s t s' t' : Nat} (ht : t < n) (ht' : t' < n) (h : s * n + t = s' * n + t') :
    s = s' ∧ t = t' := by
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  have hn : 0 < n := by omega
  simp only [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt ht', Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht'] at h1 h2
  exact ⟨h1, h2⟩

private theorem cell_lt {n s t : Nat} (hs : s < n) (ht : t < n) : s * n + t < n * n := by
  have : (s + 1) * n ≤ n * n := Nat.mul_le_mul_right n hs
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

private theorem Tally.add {n per : Nat} {rows : List (List Nat)} {flat : List Nat} {counts : Array Nat}
    (h : Tally n per (rows ++ [flat]) counts) {e : Nat} (he : e / per < n) :
    Tally n per (rows ++ [flat ++ [e]]) (if (e / per != rows.length) = true then
      counts.modify (rows.length * n + e / per) (· + 1) else counts) := by
  obtain ⟨h1, h2⟩ := h
  have hOther : ∀ s x, s ≠ rows.length → (rows ++ [x]).getD s [] = rows.getD s [] := by
    intro s x hne
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  have hSelf : ∀ x, (rows ++ [x]).getD rows.length [] = x := by
    intro x; simp [List.getD_eq_getElem?_getD]
  by_cases hne : e / per = rows.length
  · rw [ite_eq_right (by simp [hne])]
    refine ⟨h1, fun s t hs' ht => ?_⟩
    rw [h2 s t hs' ht]
    by_cases hst : s = t
    · rw [ite_eq_left hst, ite_eq_left hst]
    · rw [ite_eq_right hst, ite_eq_right hst]
      by_cases hsr : s = rows.length
      · subst hsr
        rw [hSelf, hSelf, List.countP_append]
        simp [hne, hst]
      · rw [hOther s _ hsr, hOther s _ hsr]
  · rw [ite_eq_left (by simpa using hne)]
    refine ⟨by rw [Array.size_modify, h1], fun s t hs' ht => ?_⟩
    have hi := cell_lt hs' ht
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, ← h1] at *
    have h3 := h2 s t hs' ht
    rw [Array.getD_eq_getD_getElem?] at h3
    by_cases hc : rows.length * n + e / per = s * n + t
    · obtain ⟨rfl, rfl⟩ := cell_inj he ht hc
      rw [ite_eq_left rfl]
      rw [ite_eq_right (Ne.symm hne), hSelf] at h3
      rw [ite_eq_right (Ne.symm hne), hSelf, List.countP_append, ← h3,
        Array.getElem?_eq_getElem (by omega)]
      simp
    · rw [ite_eq_right hc, h3]
      by_cases hst : s = t
      · rw [ite_eq_left hst, ite_eq_left hst]
      · rw [ite_eq_right hst, ite_eq_right hst]
        by_cases hsr : s = rows.length
        · subst hsr
          have : e / per ≠ t := fun h => hc (by rw [h])
          rw [hSelf, hSelf, List.countP_append]
          simp [this]
        · rw [hOther s _ hsr, hOther s _ hsr]

private abbrev Draws := Array Nat × LeanGuard.Days.Collective.SeededMatrix.Stream × Nat × List (Nat × Nat)

/-- The state after `j` of a token's draws. `first` draws preceded the token. -/
private def Token (ws : List Nat) (n per seed first topk : Nat) (rows : List (List Nat)) (flat : List Nat)
    (j : Nat) (s : Draws) : Prop :=
  ∃ ch cs : List Nat, ch.length = j ∧ ch.Nodup ∧ (∀ e ∈ ch, e < ws.length) ∧ cs.Pairwise (· < ·) ∧
    (∀ z, z ∈ ch ↔ z ∈ cs) ∧
    tokenDraws ws seed first topk [] = tokenDraws ws seed first (topk - j) ch ∧
    Tally n per (rows ++ [flat ++ ch]) s.1 ∧ At seed (first + j) s.2.1 ∧
    s.2.2.1 = remaining ws ch ∧ s.2.2.2 = cs.map (interval ws)

private theorem token_step {ws : List Nat} {n per seed first topk : Nat} {rows : List (List Nat)}
    {flat : List Nat} {cum : Array Nat} (hC : Ends ws cum)
    (hPer : ∀ e, e < ws.length → e / per < n) (hK : topk ≤ positiveCount ws) {j : Nat} (hj : j < topk)
    {s : Draws} (h : Token ws n per seed first topk rows flat j s) :
    ∃ s', (match s.2.1.below s.2.2.1 with
      | (draw, next) =>
        have expert := LeanGuard.Days.Collective.SeededMatrix.partitionPoint cum (restoreDraw draw s.2.2.2)
        have start := if expert = 0 then 0 else cum.getD (expert - 1) 0
        have weight := cum.getD expert 0 - start
        have chosen := insertInterval start weight s.2.2.2
        have remaining := s.2.2.1 - weight
        have target := expert / per
        if (target != rows.length) = true then
          have counts := s.1.modify (rows.length * n + target) fun x => x + 1
          pure (ForInStep.yield (counts, next, remaining, chosen))
        else pure (ForInStep.yield (s.1, next, remaining, chosen)) : Id (ForInStep Draws)) =
      ForInStep.yield s' ∧ Token ws n per seed first topk rows flat (j + 1) s' := by
  obtain ⟨counts, x, rem, chosen⟩ := s
  obtain ⟨ch, cs, hLen, hNd, hLt, hSort, hMem, hTok, hTally, hAt, hRem, hCh⟩ := h
  dsimp only at hTally hAt hRem hCh
  subst hRem hCh
  obtain ⟨y, hBelow, hAt'⟩ := below_at hAt (remaining ws ch)
  have hPos := remaining_pos ws ch hNd (by omega)
  obtain ⟨e, he, hHold⟩ := holds_exists (ws := ws) (ch := ch)
    (u := draw seed (first + j + 1) (remaining ws ch)) (Nat.mod_lt _ hPos)
  have hPick := pick_eq he hHold
  obtain ⟨hFresh, h1, h2⟩ := hHold
  have hFresh' : e ∉ cs := fun h => hFresh ((hMem e).mpr h)
  have hw : 0 < ws[e]! := by omega
  have hU := under_eq ws hSort hMem e
  have hSplit := pre_split ws ch (Nat.le_of_lt he)
  have hNext := pre_succ ws he
  have hRest := restore_eq ws he cs (draw seed (first + j + 1) (remaining ws ch)) hSort hFresh'
    (by omega) (by omega)
  have hExpert : LeanGuard.Days.Collective.SeededMatrix.partitionPoint cum
      (restoreDraw (draw seed (first + j + 1) (remaining ws ch)) (cs.map (interval ws))) = e := by
    rw [hRest]
    refine partition_eq cum _ (fun a b hab hb => ?_) (by rw [hC.size]; exact he) (fun i hi => ?_) ?_
    · rw [hC.size] at hb
      rw [hC.get hb, hC.get (by omega)]
      exact pre_mono ws (by omega)
    · rw [hC.get (by omega)]
      have := pre_mono ws (show i + 1 ≤ e by omega)
      omega
    · rw [hC.get he]; omega
  have hStart : (if e = 0 then 0 else cum.getD (e - 1) 0) = pre ws e := by
    by_cases h0 : e = 0
    · subst h0; simp [pre]
    · rw [ite_eq_right h0, hC.get (by omega), Nat.sub_add_cancel (by omega)]
  have hWeight : cum.getD e 0 - pre ws e = ws[e]! := by rw [hC.get he]; omega
  have hRemain := remaining_append ws ch hFresh he
  have hT := hTally.add (hPer e he)
  dsimp only
  rw [hBelow]
  dsimp only
  rw [hExpert, hStart, hWeight, insert_eq ws he hw cs hFresh']
  refine ⟨(if (e / per != rows.length) = true then
      counts.modify (rows.length * n + e / per) (· + 1) else counts, y, remaining ws ch - ws[e]!,
      (place e cs).map (interval ws)), by split <;> rfl, ch ++ [e], place e cs, by simp [hLen], ?_, ?_,
    place_sorted e cs hSort hFresh', ?_, ?_, ?_, hAt', ?_, rfl⟩
  · exact List.nodup_append.mpr ⟨hNd, List.nodup_singleton _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact fun h => hFresh (h ▸ ha)⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hLt x hx
    · rw [List.mem_singleton.mp hx]; exact he
  · intro z
    rw [mem_place, List.mem_append, List.mem_singleton, hMem]
    exact or_comm
  · rw [hTok, show topk - j = (topk - (j + 1)) + 1 by omega, tokenDraws_succ, hLen, hPick]
    rfl
  · rw [← List.append_assoc]; exact hT
  · dsimp only; omega

/-- The state after `t` tokens of source `rows.length`. -/
private def Source (p : Params) (ws : List Nat) (n per seed : Nat) (rows : List (List Nat)) (t : Nat)
    (s : Array Nat × LeanGuard.Days.Collective.SeededMatrix.Stream) : Prop :=
  ∃ flat, ((List.range t).mapM fun t => tokenDraws ws seed (t * p.topk) p.topk []).map List.flatten =
      some flat ∧ Tally n per (rows ++ [flat]) s.1 ∧ At seed (t * p.topk) s.2

/-- The copies of `t + 1` tokens. -/
private theorem all_tokens {p : Params} {ws : List Nat} {seed t : Nat} {flat ch : List Nat}
    (h : ((List.range t).mapM fun t => tokenDraws ws seed (t * p.topk) p.topk []).map List.flatten =
      some flat) (hT : tokenDraws ws seed (t * p.topk) p.topk [] = some ch) :
    ((List.range (t + 1)).mapM fun t => tokenDraws ws seed (t * p.topk) p.topk []).map List.flatten =
      some (flat ++ ch) := by
  rw [List.range_succ, List.mapM_append]
  cases hm : (List.range t).mapM fun t => tokenDraws ws seed (t * p.topk) p.topk [] with
  | none => rw [hm] at h; cases h
  | some xs =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    simp [hT, ← h]

private theorem Tally.grow {n per : Nat} {rows : List (List Nat)} {counts : Array Nat}
    (h : Tally n per rows counts) : Tally n per (rows ++ [[]]) counts := by
  refine ⟨h.1, fun s t hs ht => (h.2 s t hs ht).trans ?_⟩
  have : (rows ++ [[]]).getD s [] = rows.getD s [] := by
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_trichotomy s rows.length with hlt | rfl | hgt
    · rw [List.getElem?_append_left hlt]
    · simp
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  rw [this]

/-- What the draws of all sources return. -/
private theorem all_sources {p : Params} {ws : List Nat} {s : Nat} {rows : List (List Nat)} {flat : List Nat}
    (h : (List.range s).mapM (copies p ws) = some rows) (hF : copies p ws s = some flat) :
    (List.range (s + 1)).mapM (copies p ws) = some (rows ++ [flat]) := by
  rw [List.range_succ, List.mapM_append, h]
  simp [hF]

/-! ## The matrix -/

private theorem weights_length (p : Params) : (weights p).length = p.experts := by
  simp [weights, popularity, shuffle_length]

/-- The wire bytes from rank `s` to rank `t`. -/
private def entry (p : Params) (rows : List (List Nat)) (n s t : Nat) : Nat :=
  if s = t then 0 else ((rows.getD s []).countP fun e => e / (p.experts / n) == t) * p.bytesPerCopy

private def flow (p : Params) (rows : List (List Nat)) (n s t : Nat) : Nat :=
  if p.transpose then entry p rows n t s else entry p rows n s t

private def Fits (p : Params) (rows : List (List Nat)) (n : Nat) : Prop :=
  ∀ s t, s < n → t < n → flow p rows n s t < word

private theorem fits_iff (p : Params) (rows : List (List Nat)) (n : Nat) :
    Fits p rows n ↔ ∀ s t, s < n → t < n → entry p rows n s t < word := by
  unfold Fits flow
  cases p.transpose
  · exact Iff.rfl
  · exact ⟨fun h s t hs ht => h t s ht hs, fun h s t hs ht => h t s ht hs⟩

/-- The specification's matrix, read from the copies of every source. -/
private theorem spec_bytes {p : Params} {n index : Nat} {rows : List (List Nat)}
    (hA : admissible p n = true) (hI : p.experts ≤ index) (hN : n * n ≤ index)
    (hC : p.tokens * p.topk < word) (hW : (weights p).sum < word) (hn : 0 < n)
    (hRows : (List.range n).mapM (copies p (weights p)) = some rows) :
    (Fits p rows n → SeededSpec.bytes index p n =
      some ((List.range (n * n)).map fun i => flow p rows n (i / n) (i % n))) ∧
    (¬ Fits p rows n → SeededSpec.bytes index p n = none) := by
  have hLen : rows.length = n := by
    have h : ∀ (l : List Nat) (out : List (List Nat)), l.mapM (copies p (weights p)) = some out →
        out.length = l.length := by
      intro l
      induction l with
      | nil => intro out h; cases h; rfl
      | cons a l ih =>
        intro out h
        rw [List.mapM_cons] at h
        cases h1 : copies p (weights p) a with
        | none => rw [h1] at h; cases h
        | some x =>
          cases h2 : l.mapM (copies p (weights p)) with
          | none => rw [h1, h2] at h; cases h
          | some xs => rw [h1, h2] at h; cases h; simp [ih xs h2]
    simpa using h _ _ hRows
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  -- The dispatch counts, whether or not anything is routed.
  have hD : dispatch index p n = some ((List.range (n * n)).map fun i =>
      (rows.getD (i / n) []).countP fun e => e / (p.experts / n) == i % n) := by
    unfold dispatch
    rw [ite_eq_right (by simp [hA]; omega)]
    by_cases h0 : p.tokens = 0 ∨ p.topk = 0
    · rw [ite_eq_left (by simpa using h0)]
      have hEmpty : ∀ s < n, rows.getD s [] = [] := by
        intro s hs
        obtain ⟨hs', hEq⟩ : ∃ hs' : s < rows.length, copies p (weights p) s = some rows[s] := by
          have h : ∀ (l : List Nat) (out : List (List Nat)), l.mapM (copies p (weights p)) = some out →
              ∀ i (hi : i < l.length), ∃ hi' : i < out.length, copies p (weights p) l[i] = some out[i] := by
            intro l
            induction l with
            | nil => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
            | cons a l ih =>
              intro out h i hi
              rw [List.mapM_cons] at h
              cases h1 : copies p (weights p) a with
              | none => rw [h1] at h; cases h
              | some x =>
                cases h2 : l.mapM (copies p (weights p)) with
                | none => rw [h1, h2] at h; cases h
                | some xs =>
                  rw [h1, h2] at h
                  cases h
                  cases i with
                  | zero => exact ⟨Nat.succ_pos _, h1⟩
                  | succ i =>
                    obtain ⟨hi', h3⟩ := ih xs h2 i (Nat.lt_of_succ_lt_succ hi)
                    exact ⟨Nat.succ_lt_succ hi', h3⟩
          obtain ⟨hs', h⟩ := h _ _ hRows s (by simpa using hs)
          exact ⟨hs', by simpa using h⟩
        have := copies_length p (weights p) s hEq
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs']
        refine List.eq_nil_of_length_eq_zero (this.trans ?_)
        rcases h0 with h0 | h0 <;> simp [h0]
      refine congrArg some (List.ext_getElem (by simp) fun i h1 h2 => ?_)
      have hi : i < n * n := by simpa using h1
      simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
      rw [hEmpty _ (Nat.div_lt_of_lt_mul hi)]
      rfl
    · rw [ite_eq_right (by simpa using h0), ite_eq_right (by omega), hRows]
      refine congrArg some (List.map_congr_left fun i hi => ?_)
      have : i / n < rows.length := by rw [hLen]; exact Nat.div_lt_of_lt_mul (List.mem_range.mp hi)
      rw [getElem!_pos rows _ this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
      rfl
  have hCell : ∀ s t, s < n → t < n → (if s = t then 0 else
      ((List.range (n * n)).map fun i =>
        (rows.getD (i / n) []).countP fun e => e / (p.experts / n) == i % n)[s * n + t]! * p.bytesPerCopy) =
      entry p rows n s t := by
    intro s t hs ht
    have hi := cell_lt hs ht
    rw [getElem!_pos _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    rw [Nat.mul_comm s n, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht]
    rfl
  unfold SeededSpec.bytes
  rw [hD, Option.bind_some]
  unfold wire
  have hAny : ((List.range n).any fun s => (List.range n).any fun t => decide (word ≤ if s = t then 0 else
      ((List.range (n * n)).map fun i =>
        (rows.getD (i / n) []).countP fun e => e / (p.experts / n) == i % n)[s * n + t]! *
          p.bytesPerCopy)) = true ↔ ¬ Fits p rows n := by
    rw [fits_iff]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, not_forall, Nat.not_lt]
    constructor
    · rintro ⟨s, hs, t, ht, h⟩; exact ⟨s, t, hs, ht, by rwa [hCell s t hs ht] at h⟩
    · rintro ⟨s, t, hs, ht, h⟩; exact ⟨s, hs, t, ht, by rwa [hCell s t hs ht]⟩
  dsimp only
  constructor
  · intro hF
    rw [ite_eq_right (by rw [hAny]; exact fun h => h hF)]
    refine congrArg some (List.map_congr_left fun i hi => ?_)
    have h1 : i / n < n := Nat.div_lt_of_lt_mul (List.mem_range.mp hi)
    have h2 : i % n < n := Nat.mod_lt _ hn
    unfold flow
    rw [hCell _ _ h1 h2, hCell _ _ h2 h1]
  · intro hF
    rw [ite_eq_left (hAny.mpr hF)]

private def Returns (spec : Option (List Nat)) (r : Id (Option (Array Nat))) : Prop :=
  r.run.map Array.toList = spec

theorem bytes_eq (p : LeanGuard.Days.Collective.SeededMatrix.Params) (n index : Nat)
    (hE : p.experts < 2 ^ 24) (hI : p.experts ≤ index) (hN : n * n ≤ index) :
    (LeanGuard.Days.Collective.SeededMatrix.bytes p n).map Array.toList =
      SeededSpec.bytes index (paramsOf p) n := by
  change Returns _ (LeanGuard.Days.Collective.SeededMatrix.bytes p n)
  unfold LeanGuard.Days.Collective.SeededMatrix.bytes
  change Returns _ (if _ then _ else _)
  have hAdm : (decide (n = 0) || decide (p.experts = 0) || decide (p.topk > p.experts) ||
      p.experts % n != 0) = !admissible (paramsOf p) n := by
    unfold admissible paramsOf zipfScale
    dsimp only
    rw [Bool.eq_iff_iff]
    simp
    omega
  by_cases hA : admissible (paramsOf p) n = true
  · refine GuardStep.no (by rw [hAdm, hA]; decide) ?_
    have hq : (paramsOf p).experts = p.experts := rfl
    have hn : 0 < n ∧ 0 < p.experts ∧ p.topk ≤ p.experts ∧ p.experts % n = 0 := by
      have h := hAdm; rw [hA] at h
      simp only [Bool.not_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at h
      omega
    obtain ⟨hn, hExp, hTopk, hDvd⟩ := hn
    generalize hws : weights (paramsOf p) = ws
    have hLen : ws.length = p.experts := by rw [← hws]; exact weights_length _
    have hSum : ws.sum < word := sum_lt (by rw [hLen]; exact hE) (by
      intro w hw
      rw [← hws] at hw
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hw
      unfold weight zipfScale
      split
      · decide
      · exact Nat.div_le_self _ _)
    have hPer : ∀ e, e < ws.length → e / (p.experts / n) < n := by
      intro e he
      rw [hLen] at he
      refine Nat.div_lt_of_lt_mul ?_
      rwa [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hDvd)]
    dsimp -zeta only
    iterate 4 step_value
    refine after_range
        (fun i (s : Array Nat × LeanGuard.Days.Collective.SeededMatrix.Stream) =>
          s.1.size = p.experts ∧ s.1.toList = (List.range i).foldl (fun acc d =>
            let j := p.experts - 1 - d
            exchange acc j (draw (permutationSeed (paramsOf p)) (d + 1) (j + 1))) (List.range p.experts) ∧
          At (permutationSeed (paramsOf p)) i s.2) ?_ ?_ ?_
    · refine ⟨by simp, by simp, ?_⟩
      rw [key_eq, mix_eq]
      exact at_start (permutationSeed (paramsOf p))
    · rintro i hi ⟨order, x⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      obtain ⟨y, hB, hY⟩ := below_at h3 (p.experts - 1 - i + 1)
      have hk : draw (permutationSeed (paramsOf p)) (i + 1) (p.experts - 1 - i + 1) < order.size := by
        have := Nat.mod_lt (output (permutationSeed (paramsOf p)) (i + 1))
          (show 0 < p.experts - 1 - i + 1 by omega)
        unfold draw; omega
      dsimp only
      rw [hB]
      refine ⟨_, rfl, by simpa using h1, ?_, hY⟩
      dsimp only
      rw [swap_eq order (by omega) hk, List.range_succ, List.foldl_append, ← h2]
      rfl
    rintro ⟨order, _⟩ ⟨_, hOrder, _⟩
    have hPop : order.toList = popularity (paramsOf p) := by
      refine hOrder.trans ?_
      unfold popularity SeededSpec.shuffle
      rw [List.length_range, hq]
    dsimp -zeta only
    iterate 3 step_value
    refine after (R := fun r : Option (Option (Array Nat)) × Array Nat × Nat =>
      ∃ cum, r = (none, cum, ws.sum) ∧ Ends ws cum) ?_ ?_
    · rw [← Array.forIn_toList, hPop]
      have hW : ∀ x, (match p.skew with
          | .uniform => 1
          | .zipf1 => 2 ^ 40 / (x + 1)) = weight (paramsOf p).skew x := by
        intro x
        unfold paramsOf weight
        cases p.skew <;> rfl
      obtain ⟨cum, h1, h2⟩ := weigh_loop (weight (paramsOf p).skew) (R := Option (Array Nat))
        (f := fun x s => if s.2.2 + (match p.skew with
            | .uniform => 1
            | .zipf1 => 2 ^ 40 / (x + 1)) > LeanGuard.Days.SplitMix.maxU64 then
              pure (.done (some none, s.2.1, s.2.2 + (match p.skew with
                | .uniform => 1
                | .zipf1 => 2 ^ 40 / (x + 1))))
          else pure (.yield (none, s.2.1.push (s.2.2 + (match p.skew with
                | .uniform => 1
                | .zipf1 => 2 ^ 40 / (x + 1))), s.2.2 + (match p.skew with
                | .uniform => 1
                | .zipf1 => 2 ^ 40 / (x + 1)))))
        (fun x cum tot h => by
          dsimp only
          rw [hW, ite_eq_right (by rw [over_iff, not_not]; exact h)]
          rfl) (popularity (paramsOf p)) (Array.mkEmpty p.experts) 0
        (by rw [Nat.zero_add]; rw [← hws] at hSum; exact hSum)
      refine ⟨cum, h1.trans ?_, ?_⟩
      · rw [Nat.zero_add, ← hws]; rfl
      · unfold Ends
        rw [h2, ← hws]
        simp [cumulative, weights]
    · rintro _ ⟨cum, rfl, hC⟩
      dsimp -zeta only
      iterate 4 step_value
      dsimp -zeta only
      step_value
      by_cases hCopies : p.tokens * p.topk < word
      · refine GuardStep.no (by rw [over_iff, not_not]; exact hCopies) ?_
        have hAll : ∀ (rows : List (List Nat)) (counts : Array Nat) ,
            (List.range n).mapM (copies (paramsOf p) ws) = some rows → Tally n (p.experts / n) rows counts →
            (Fits (paramsOf p) rows n → SeededSpec.bytes index (paramsOf p) n =
              some ((List.range (n * n)).map fun i => flow (paramsOf p) rows n (i / n) (i % n))) ∧
            (¬ Fits (paramsOf p) rows n → SeededSpec.bytes index (paramsOf p) n = none) := by
          intro rows _ h _
          rw [← hws] at h hSum
          exact spec_bytes hA hI hN hCopies hSum hn h
        step_value
        refine after_range (fun s (counts : Array Nat) => ∃ rows : List (List Nat),
          rows.length = s ∧ (List.range s).mapM (copies (paramsOf p) ws) = some rows ∧
            Tally n (p.experts / n) rows counts) ?_ ?_ ?_
        · refine ⟨[], rfl, rfl, by simp, fun s t hs ht => ?_⟩
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left (cell_lt hs ht)]
          simp
        · rintro i hi counts ⟨rows, rfl, hMap, hTally⟩
          iterate 2 step_value
          refine after_range (Source (paramsOf p) ws n (p.experts / n) (sourceSeed (paramsOf p) rows.length)
            rows) ?_ ?_ ?_
          · refine ⟨[], rfl, hTally.grow, ?_⟩
            rw [key_eq, mix_eq, Nat.zero_mul]
            exact at_start (sourceSeed (paramsOf p) rows.length)
          · rintro t ht ⟨counts, x⟩ ⟨flat, hFlat, hTally, hAt⟩
            dsimp -zeta only
            iterate 4 step_value
            refine after_range (Token ws n (p.experts / n) (sourceSeed (paramsOf p) rows.length)
              (t * p.topk) p.topk rows flat) ?_ ?_ ?_
            · refine ⟨[], [], rfl, List.nodup_nil, by simp, List.Pairwise.nil, by simp, rfl, ?_, hAt, ?_, rfl⟩
              · rw [List.append_nil]; exact hTally
              · have := pre_split ws [] (Nat.le_refl _)
                simp only [pre, List.take_length, chosenBelow] at this
                simpa [remaining] using this
            · intro j hj s hs
              have hK : p.topk ≤ positiveCount ws := by
                rw [← hws]
                exact positive_weights (paramsOf p) n hA (show p.tokens ≠ 0 by omega)
              exact token_step hC hPer hK hj hs
            · rintro s ⟨ch, cs, hLen, _, _, _, _, hTok, hT, hX, _⟩
              rw [Nat.sub_self] at hTok
              refine ⟨_, rfl, flat ++ ch, all_tokens hFlat hTok, hT, ?_⟩
              rw [Nat.add_mul, Nat.one_mul]
              exact hX
          · rintro ⟨counts, x⟩ ⟨flat, hFlat, hT, _⟩
            exact ⟨_, rfl, rows ++ [flat], by simp, all_sources hMap hFlat, hT⟩
        · rintro counts ⟨rows, hRows, hMap, hTally⟩
          obtain ⟨hFit, hOver⟩ := hAll rows counts hMap hTally
          have hFlow : ∀ s t, s < n → t < n → (if p.transpose = true then counts.getD (t * n + s) 0
              else counts.getD (s * n + t) 0) * p.bytesPerCopy = flow (paramsOf p) rows n s t := by
            intro s t hs ht
            unfold flow entry
            show _ = if p.transpose = true then _ else _
            cases p.transpose
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hTally.2 s t hs ht, ite_mul, Nat.zero_mul]; rfl
            · simp only [↓reduceIte]
              rw [hTally.2 t s ht hs, ite_mul, Nat.zero_mul]; rfl
          have hCell : ∀ s t, t < n → flow (paramsOf p) rows n ((s * n + t) / n) ((s * n + t) % n) =
              flow (paramsOf p) rows n s t := by
            intro s t ht
            rw [Nat.mul_comm s n, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod,
              Nat.mod_eq_of_lt ht]
          iterate 2 step_value
          refine after_range_exit (fun s (r : Option (Option (Array Nat)) × Array Nat) =>
              r.1 = none ∧ r.2.toList = (List.range (s * n)).map (fun i => flow (paramsOf p) rows n (i / n) (i % n)) ∧
                ∀ s' t, s' < s → t < n → flow (paramsOf p) rows n s' t < word)
            (fun r => r.1 = some none ∧ ¬ Fits (paramsOf p) rows n) ?_ ?_ ?_
          · exact ⟨rfl, by simp, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
          · rintro s hs ⟨_, res⟩ ⟨rfl, hRes, hLow⟩
            dsimp -zeta only
            iterate 1 step_value
            refine after_range_exit (fun t (r : Option (Option (Array Nat)) × Array Nat) =>
                r.1 = none ∧ r.2.toList = (List.range (s * n + t)).map
                  (fun i => flow (paramsOf p) rows n (i / n) (i % n)) ∧
                  ∀ t', t' < t → flow (paramsOf p) rows n s t' < word)
              (fun r => r.1 = some none ∧ ¬ Fits (paramsOf p) rows n) ?_ ?_ ?_
            · exact ⟨rfl, hRes, fun _ h => absurd h (Nat.not_lt_zero _)⟩
            · rintro t ht ⟨_, res⟩ ⟨rfl, hRes, hLow'⟩
              dsimp only
              rw [hFlow s t hs ht]
              by_cases hBig : flow (paramsOf p) rows n s t < word
              · rw [ite_eq_right (by rw [over_iff, not_not]; exact hBig)]
                refine Or.inl ⟨_, rfl, rfl, ?_, fun t' h => ?_⟩
                · dsimp only
                  rw [Array.toList_push, hRes, ← Nat.add_assoc, List.range_succ, List.map_append,
                    List.map_singleton, hCell s t ht]
                · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
                  · exact hLow' t' h
                  · exact hBig
              · rw [ite_eq_left (by rw [over_iff]; exact hBig)]
                exact Or.inr ⟨_, rfl, rfl, fun h => hBig (h s t hs ht)⟩
            · rintro ⟨r, res⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
              · dsimp only at h1; subst h1
                refine Or.inl ⟨_, rfl, rfl, ?_, fun s' t h ht => ?_⟩
                · rw [Nat.add_mul, Nat.one_mul]; exact h2
                · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
                  · exact hLow s' t h ht
                  · exact h3 t ht
              · dsimp only at h1; subst h1
                exact Or.inr ⟨_, rfl, rfl, h2⟩
          · rintro ⟨r, res⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
            · dsimp only at h1 h2; subst h1
              rw [hFit fun s t hs ht => h3 s t hs ht]
              exact congrArg some h2
            · dsimp only at h1; subst h1
              rw [hOver h2]
              rfl
      · refine GuardStep.yes (by rw [over_iff]; exact hCopies) ?_
        have : word ≤ (paramsOf p).tokens * (paramsOf p).topk := Nat.le_of_not_lt hCopies
        simp [Returns, SeededSpec.bytes, dispatch, this]
  · refine GuardStep.yes (by rw [hAdm]; simpa using hA) ?_
    simp [Returns, SeededSpec.bytes, dispatch, hA]

end SeededGuard
