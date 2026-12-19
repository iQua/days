import Proof.FatTree.Select
import Proof.FatTree.Cables

/-! The shipped classifier accepts exactly the k-ary fat trees. -/

namespace FatTreeProof

open Aeneas Aeneas.Std Result Protocols RustRail FatTreeSpec

/-- The graph boundary: the reads of one immutable switch graph with `n` switches and cable list
`edges`. `linked` on two switches answers whether a cable joins them in either orientation. -/
structure Reads {T : Type} (GI : topos.route.fat_tree.Graph T) (g : T) (n : Nat)
    (edges : List (Nat × Nat)) : Prop where
  nodes : ∃ x, GI.node_count g = ok x ∧ x.val = n
  count : ∃ x, GI.edge_count g = ok x ∧ x.val = edges.length
  linked : ∀ a b : Usize, a.val < n → b.val < n →
    GI.linked g a b = ok (decide (undirected (a.val, b.val) ∈ edges.map undirected))

theorem Reads.bound {T : Type} {GI : topos.route.fat_tree.Graph T} {g : T} {n : Nat}
    {edges : List (Nat × Nat)} (r : Reads GI g n edges) : n ≤ Usize.max := by
  obtain ⟨x, _, rfl⟩ := r.nodes
  scalar_tac

/-- Whether switch `s` links each of its `width` uplinks from `f` on. -/
def Linked (edges : List (Nat × Nat)) (s f width : Nat) : Prop :=
  ∀ i < width, undirected (s, f + i) ∈ edges.map undirected

theorem uplinked_loop_spec {T : Type} (GI : topos.route.fat_tree.Graph T) (g : T) (n : Nat)
    (edges : List (Nat × Nat)) (r : Reads GI g n edges) (src first width : Usize)
    (hs : src.val < n) (hf : first.val + width.val ≤ n) (off : Usize) (ho : off.val ≤ width.val)
    (pre : ∀ i < off.val, undirected (src.val, first.val + i) ∈ edges.map undirected) :
    ∃ b, topos.route.fat_tree.uplinked_loop GI g src first width off = ok b ∧
      (b = true ↔ Linked edges src.val first.val width.val) := by
  have hn := r.bound
  rw [topos.route.fat_tree.uplinked_loop.eq_def]
  by_cases lt : off.val < width.val
  · have lt' : off < width := by scalar_tac
    obtain ⟨j, hj, jv⟩ := success (Usize.add_spec (x := first) (y := off) (by scalar_tac))
    have hl := r.linked src j hs (by scalar_tac)
    by_cases m : undirected (src.val, j.val) ∈ edges.map undirected
    · obtain ⟨o1, ho1, o1v⟩ := success (Usize.add_spec (x := off) (y := 1#usize) (by scalar_tac))
      obtain ⟨b, hb, bv⟩ := uplinked_loop_spec GI g n edges r src first width hs hf o1
        (by scalar_tac) (by
          intro i hi
          by_cases e : i = off.val
          · subst e; rw [← jv]; exact m
          · exact pre i (by scalar_tac))
      refine ⟨b, ?_, bv⟩
      simp only [lt', ↓reduceIte, hj, bind_ok, hl, m, decide_true, ho1, hb]
    · have no : ¬ Linked edges src.val first.val width.val := fun h => m (by rw [jv]; exact h _ lt)
      refine ⟨false, ?_, by simp [no]⟩
      simp only [lt', ↓reduceIte, hj, bind_ok, hl, m, decide_false]
      rfl
  · have ge : ¬ off < width := by scalar_tac
    have yes : Linked edges src.val first.val width.val := fun i hi => pre i (by omega)
    refine ⟨true, ?_, by simp [yes]⟩
    simp only [ge, ↓reduceIte]
termination_by width.val - off.val
decreasing_by scalar_tac

theorem first_lt (L W s : Nat) (hW : 0 < W) (hL : L = 2 * W * W) (hs : s < 2 * L) :
    first L W s + W ≤ 2 * L + W * W := by
  unfold first
  split
  · have : s / W < 2 * W := by
      rw [Nat.div_lt_iff_lt_mul hW]; nlinarith
    nlinarith
  · have : (s - L) % W < W := Nat.mod_lt _ hW
    nlinarith

theorem first_uplink_spec (leaves width s : Usize) (hW : 0 < width.val)
    (hL : leaves.val = 2 * width.val * width.val) (hs : s.val < 2 * leaves.val)
    (room : 2 * leaves.val + width.val * width.val ≤ Usize.max) :
    ∃ x, topos.route.fat_tree.first_uplink leaves width s = ok x ∧
      x.val = first leaves.val width.val s.val := by
  have fl := first_lt leaves.val width.val s.val hW hL hs
  unfold topos.route.fat_tree.first_uplink
  by_cases lt : s.val < leaves.val
  · have lt' : s < leaves := by scalar_tac
    have f : first leaves.val width.val s.val = leaves.val + s.val / width.val * width.val := by
      simp [first, lt]
    obtain ⟨q, hq, qv⟩ := success (Usize.div_spec s (y := width) (by omega))
    obtain ⟨m, hm, mv⟩ := success (Usize.mul_spec (x := q) (y := width) (by
      rw [qv]; have := Nat.div_mul_le_self s.val width.val; scalar_tac))
    obtain ⟨x, hx, xv⟩ := success (Usize.add_spec (x := leaves) (y := m) (by
      rw [mv, qv]; rw [f] at fl; scalar_tac))
    refine ⟨x, ?_, ?_⟩
    · simp only [lt', ↓reduceIte, hq, bind_ok, hm, hx]
    · rw [xv, mv, qv, f]
  · have ge : ¬ s < leaves := by scalar_tac
    have f : first leaves.val width.val s.val =
        2 * leaves.val + (s.val - leaves.val) % width.val * width.val := by
      simp [first, lt]
    obtain ⟨d, hd, dv⟩ := success (Usize.mul_spec (x := 2#usize) (y := leaves) (by scalar_tac))
    obtain ⟨e, he, ev, _⟩ := success (Usize.sub_spec (x := s) (y := leaves) (by scalar_tac))
    obtain ⟨r, hr, rv⟩ := success (Usize.rem_spec e (y := width) (by omega))
    have rl : r.val < width.val := by rw [rv]; exact Nat.mod_lt _ hW
    obtain ⟨m, hm, mv⟩ := success (Usize.mul_spec (x := r) (y := width) (by
      have : r.val * width.val ≤ width.val * width.val := Nat.mul_le_mul_right _ (le_of_lt rl)
      scalar_tac))
    obtain ⟨x, hx, xv⟩ := success (Usize.add_spec (x := d) (y := m) (by
      have e2 : (2#usize).val = 2 := by decide
      rw [dv, mv, e2]; rw [f, ← ev, ← rv] at fl; scalar_tac))
    refine ⟨x, ?_, ?_⟩
    · simp only [ge, ↓reduceIte, hd, bind_ok, he, hr, hm, hx]
    · have e2 : (2#usize).val = 2 := by decide
      rw [xv, dv, mv, rv, ev, f, e2]

/-- Every edge and aggregation switch links each of its uplinks. -/
def Cabled (edges : List (Nat × Nat)) (L W : Nat) : Prop :=
  ∀ s < 2 * L, Linked edges s (first L W s) W

theorem cabled_loop_spec {T : Type} (GI : topos.route.fat_tree.Graph T) (g : T) (n : Nat)
    (edges : List (Nat × Nat)) (r : Reads GI g n edges) (leaves width : Usize) (hW : 0 < width.val)
    (hL : leaves.val = 2 * width.val * width.val) (hn : n = 2 * leaves.val + width.val * width.val)
    (sw : Usize) (hsw : sw.val ≤ 2 * leaves.val)
    (pre : ∀ s < sw.val, Linked edges s (first leaves.val width.val s) width.val) :
    ∃ b, topos.route.fat_tree.cabled_loop GI g leaves width sw = ok b ∧
      (b = true ↔ Cabled edges leaves.val width.val) := by
  have bound := r.bound
  have e2 : (2#usize).val = 2 := by decide
  rw [topos.route.fat_tree.cabled_loop.eq_def]
  obtain ⟨d, hd, dv⟩ := success (Usize.mul_spec (x := 2#usize) (y := leaves) (by
    rw [e2]; nlinarith))
  rw [e2] at dv
  by_cases lt : sw.val < 2 * leaves.val
  · have lt' : sw < d := by scalar_tac
    obtain ⟨f, hf, fv⟩ := first_uplink_spec leaves width sw hW hL lt (by omega)
    have fl := first_lt leaves.val width.val sw.val hW hL lt
    obtain ⟨b, hb, bv⟩ := uplinked_loop_spec GI g n edges r sw f width (by omega) (by omega)
      0#usize (by simp) (by simp)
    by_cases yes : b = true
    · obtain ⟨s1, hs1, s1v⟩ := success (Usize.add_spec (x := sw) (y := 1#usize) (by scalar_tac))
      have this_one := (bv.mp yes)
      rw [fv] at this_one
      obtain ⟨c, hc, cv⟩ := cabled_loop_spec GI g n edges r leaves width hW hL hn s1 (by scalar_tac)
        (by
          intro s hs
          by_cases e : s = sw.val
          · subst e; exact this_one
          · exact pre s (by scalar_tac))
      refine ⟨c, ?_, cv⟩
      simp only [hd, bind_ok, lt', ↓reduceIte, hf, topos.route.fat_tree.uplinked, hb, yes, hs1, hc]
    · have no : ¬ Cabled edges leaves.val width.val := by
        intro h; apply yes; apply bv.mpr; rw [fv]; exact h _ lt
      refine ⟨false, ?_, by simp [no]⟩
      simp only [hd, bind_ok, lt', ↓reduceIte, hf, topos.route.fat_tree.uplinked, hb]
      simp at yes; simp [yes]
  · have ge : ¬ sw < d := by scalar_tac
    have all : Cabled edges leaves.val width.val := fun s hs => pre s (by omega)
    refine ⟨true, ?_, by simp [all]⟩
    simp only [hd, bind_ok, ge, ↓reduceIte]
termination_by 2 * leaves.val - sw.val
decreasing_by scalar_tac

theorem even_root_loop_spec (k square : Usize) (hk : k.val % 2 = 0)
    (pre : ∀ j, j % 2 = 0 → j < k.val → j * j < square.val) :
    ∃ o, topos.route.fat_tree.even_root_loop k square = ok o ∧
      ∀ j : Nat, (o.map (·.val) = some j ↔ j % 2 = 0 ∧ j * j = square.val) := by
  rw [topos.route.fat_tree.even_root_loop.eq_def]
  simp only [lift, bind_ok]
  cases hm : Usize.checked_mul k k with
  | none =>
    refine ⟨none, by simp, ?_⟩
    have over : Usize.max < k.val * k.val := by
      have := Usize.checked_mul_bv_spec k k; simp [hm] at this; scalar_tac
    intro j
    simp only [Option.map_none, reduceCtorEq, false_iff, not_and]
    intro he hj
    by_cases lt : j < k.val
    · have := pre j he lt; omega
    · have : k.val * k.val ≤ j * j := Nat.mul_le_mul (by omega) (by omega)
      have := square.hBounds; scalar_tac
  | some k2 =>
    have kv : k2.val = k.val * k.val := by
      have := Usize.checked_mul_bv_spec k k; simp [hm] at this; exact this.2.1
    by_cases lt : k2 < square
    · have lt2 : k.val * k.val < square.val := by scalar_tac
      have e2 : (2#usize).val = 2 := by decide
      have smax : square.val ≤ Usize.max := by scalar_tac
      obtain ⟨k1, hk1, k1v⟩ := success (Usize.add_spec (x := k) (y := 2#usize) (by
        rw [e2]
        rcases Nat.lt_or_ge k.val 2 with h | h
        · have : 4 ≤ Usize.max := by scalar_tac
          omega
        · nlinarith))
      obtain ⟨o, ho, ov⟩ := even_root_loop_spec k1 square (by rw [k1v, e2]; omega) (by
        intro j he hj
        rw [k1v, e2] at hj
        by_cases e : j = k.val
        · subst e; exact lt2
        · exact pre j he (by omega))
      refine ⟨o, ?_, ov⟩
      simp only [lt, ↓reduceIte, hk1, bind_ok, ho]
    · by_cases eq : k2 = square
      · refine ⟨some k, by simp [lt, eq], ?_⟩
        have sq : square.val = k.val * k.val := by rw [← kv, eq]
        intro j
        simp only [Option.map_some, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨hk, sq.symm⟩
        · rintro ⟨he, hj⟩
          rw [sq] at hj
          exact (Nat.mul_self_inj.mp hj).symm
      · refine ⟨none, by simp [lt, eq], ?_⟩
        have gt : square.val < k.val * k.val := by
          have : k2.val ≠ square.val := fun h => eq (UScalar.eq_equiv _ _ |>.mpr h)
          scalar_tac
        intro j
        simp only [Option.map_none, reduceCtorEq, false_iff, not_and]
        intro he hj
        by_cases jl : j < k.val
        · have := pre j he jl; omega
        · have : k.val * k.val ≤ j * j := Nat.mul_le_mul (by omega) (by omega)
          omega
termination_by square.val - k.val
decreasing_by
  rw [k1v, e2]
  have : k.val < square.val := by
    rcases Nat.lt_or_ge k.val 2 with h | h
    · rcases Nat.lt_or_ge k.val 1 with h' | h'
      · have : k.val = 0 := by omega
        rw [this] at lt2; simpa [this] using lt2
      · nlinarith
    · nlinarith
  omega

/-- A tree's sizes in its half-width `W`: `k = 2W`, `k²/2 = 2W²` edge switches, `5W²`
switches and `2W² · k` cables. -/
theorem sizes (t : Tree) (k2 : 2 ≤ t.k) (ke : t.k % 2 = 0) :
    t.k = 2 * t.width ∧ 0 < t.width ∧ t.leaves = 2 * (t.width * t.width) ∧
      t.nodes = 5 * (t.width * t.width) ∧ t.cables.length = t.leaves * t.k := by
  have kw : t.k = 2 * t.width := by simp [Tree.width]; omega
  have wp : 0 < t.width := by simp [Tree.width]; omega
  have hl : t.leaves = 2 * (t.width * t.width) := by simp only [Tree.leaves]; rw [kw]; ring
  refine ⟨kw, wp, hl, ?_, ?_⟩
  · rw [Tree.nodes, Tree.cores, hl]; ring
  · rw [cables_eq t wp, blocks_length, hl, kw]; ring

theorem is_facts {t : Tree} {n : Nat} {edges : List (Nat × Nat)} (h : t.Is n edges) :
    t.k = 2 * t.width ∧ 0 < t.width ∧ t.leaves = 2 * (t.width * t.width) ∧
      n = 5 * (t.width * t.width) ∧ edges.length = t.leaves * t.k := by
  obtain ⟨k2, ke, hn, hp⟩ := h
  obtain ⟨kw, wp, hl, nodes, len⟩ := sizes t k2 ke
  refine ⟨kw, wp, hl, by rw [hn, nodes], ?_⟩
  have := hp.length_eq
  rw [List.length_map] at this
  rw [this, len]

/-- The shipped classifier: `some (leaves, width, k)` exactly when the graph is the k-ary fat tree,
`none` exactly when it is no fat tree. -/
theorem shape_spec {T : Type} (GI : topos.route.fat_tree.Graph T) (g : T) (n : Nat)
    (edges : List (Nat × Nat)) (r : Reads GI g n edges) :
    ∃ o, topos.route.fat_tree.shape GI g = ok o ∧
      (∀ L W k : Usize, o = some (L, W, k) →
        (⟨k.val⟩ : Tree).Is n edges ∧ L.val = (⟨k.val⟩ : Tree).leaves ∧
          W.val = (⟨k.val⟩ : Tree).width) ∧
      (o = none → ∀ t : Tree, ¬ t.Is n edges) := by
  obtain ⟨x, hx, xv⟩ := r.nodes
  obtain ⟨m, hm, mv⟩ := r.count
  have bound := r.bound
  have e2 : (2#usize).val = 2 := by decide
  have e5 : (5#usize).val = 5 := by decide
  unfold topos.route.fat_tree.shape
  simp only [hx, bind_ok]
  by_cases z : x = 0#usize
  · refine ⟨none, by simp [z], by simp, fun _ t h => ?_⟩
    obtain ⟨_, wp, _, hn, _⟩ := is_facts h
    have : x.val = 0 := by rw [z]; rfl
    rw [xv] at this; rw [this] at hn
    have : 0 < t.width * t.width := Nat.mul_pos wp wp
    omega
  have xz : x.val ≠ 0 := fun h => z (UScalar.eq_equiv _ _ |>.mpr (by rw [h]; rfl))
  have zf : (x = 0#usize) = False := by simp [z]
  by_cases five : x.val % 5 = 0
  swap
  · have mul5 : core.num.Usize.is_multiple_of x 5#usize = ok false := by
      simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, e5, five]
    refine ⟨none, by simp [zf, mul5], by simp, fun _ t h => five ?_⟩
    obtain ⟨_, _, _, hn, _⟩ := is_facts h
    rw [xv, hn]; omega
  have mul5 : core.num.Usize.is_multiple_of x 5#usize = ok true := by
    simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, e5, five]
  obtain ⟨q, hq, qv⟩ := success (Usize.div_spec x (y := 5#usize) (by decide))
  rw [e5] at qv
  obtain ⟨L, hL, Lv⟩ := success (Usize.mul_spec (x := q) (y := 2#usize) (by rw [e2]; scalar_tac))
  rw [e2] at Lv
  obtain ⟨sq, hsq, sqv⟩ := success (Usize.mul_spec (x := 2#usize) (y := L) (by
    rw [e2]; scalar_tac))
  rw [e2] at sqv
  obtain ⟨o, ho, ov⟩ := even_root_loop_spec 0#usize sq (by decide) (by intro j _ h; simp at h)
  -- Any fat tree on these switches has half-width `W` with `n = 5W²` and `k = 2W`.
  have unique : ∀ t : Tree, t.Is n edges → o.map (·.val) = some t.k := by
    intro t h
    obtain ⟨kw, _, _, hn, _⟩ := is_facts h
    apply (ov t.k).mpr
    refine ⟨by omega, ?_⟩
    rw [sqv, Lv, qv, xv, hn, kw]
    have : 5 * (t.width * t.width) / 5 = t.width * t.width := by omega
    rw [this]; ring
  cases o with
  | none =>
    refine ⟨none, ?_, by simp, fun _ t h => by simpa using unique t h⟩
    simp only [zf, ↓reduceIte, mul5, bind_ok, hq, hL, hsq, topos.route.fat_tree.even_root, ho]
  | some k =>
    obtain ⟨keven, ksq⟩ := (ov k.val).mp rfl
    let t : Tree := ⟨k.val⟩
    have k2 : 2 ≤ t.k := by
      change 2 ≤ k.val
      rcases Nat.lt_or_ge k.val 2 with h | h
      · have : k.val = 0 := by omega
        rw [this, sqv, Lv, qv] at ksq; omega
      · exact h
    obtain ⟨kw, wp, hl, nodes, clen⟩ := sizes t k2 keven
    have kk : k.val * k.val = 4 * (t.width * t.width) := by
      change t.k * t.k = _; rw [kw]; ring
    have ht : L.val = t.leaves := by rw [hl]; rw [sqv, kk] at ksq; omega
    have hn : n = t.nodes := by rw [nodes, ← xv]; rw [sqv, Lv, qv, kk] at ksq; omega
    have same : ∀ t' : Tree, t'.Is n edges → t' = t := by
      intro t' h
      have := unique t' h
      simp only [Option.map_some, Option.some.injEq] at this
      cases t'; simp [t, this]
    cases hc : Usize.checked_mul L k with
    | none =>
      have over : Usize.max < L.val * k.val := by
        have := Usize.checked_mul_bv_spec L k; simp [hc] at this; scalar_tac
      refine ⟨none, ?_, by simp, fun _ t' h => ?_⟩
      · simp only [zf, ↓reduceIte, mul5, bind_ok, hq, hL, hsq, topos.route.fat_tree.even_root, ho,
          lift, hc]
      · obtain ⟨_, _, _, _, len⟩ := is_facts h
        rw [same t' h] at len
        have : edges.length ≤ Usize.max := by rw [← mv]; scalar_tac
        rw [len, ← ht] at this
        change L.val * k.val ≤ Usize.max at this
        omega
    | some cables =>
      have cv : cables.val = L.val * k.val := by
        have := Usize.checked_mul_bv_spec L k; simp [hc] at this; exact this.2.1
      obtain ⟨w, hw', wv⟩ := success (Usize.div_spec k (y := 2#usize) (by decide))
      rw [e2] at wv
      change w.val = t.width at wv
      by_cases eq : cables = m
      · have eqv : cables.val = edges.length := by rw [eq, mv]
        have hl' : L.val = 2 * w.val * w.val := by rw [ht, hl, wv]; ring
        have hn' : n = 2 * L.val + w.val * w.val := by
          rw [hn, Tree.nodes, Tree.cores, ht, wv]
        obtain ⟨b, hb, bv⟩ := cabled_loop_spec GI g n edges r L w (by rw [wv]; exact wp)
          hl' hn' 0#usize (by simp) (by simp)
        have mem_iff : ∀ s < 2 * L.val, ∀ i < w.val,
            (s, first L.val w.val s + i) ∈ t.cables ∧
              undirected (s, first L.val w.val s + i) = (s, first L.val w.val s + i) := by
          intro s hs i hi
          have hb : (s, first L.val w.val s + i) ∈ blocks L.val w.val :=
            (blocks_mem _ _ _).mpr ⟨s, hs, i, hi, rfl⟩
          refine ⟨?_, undirected_of_lt _ (blocks_lt _ _ _ hb)⟩
          rw [cables_eq t wp, ← ht, ← wv]; exact hb
        have cover : Cabled edges L.val w.val ↔ t.Is n edges := by
          constructor
          · intro c
            refine ⟨k2, keven, hn, ?_⟩
            apply perm_of_cover _ _ (by rw [cables_eq t wp]; exact blocks_nodup _ _)
            · rw [← eqv, cv, ht, clen]
            · intro cab hcab
              rw [cables_eq t wp, ← ht, ← wv, blocks_mem] at hcab
              obtain ⟨s, hs, i, hi, rfl⟩ := hcab
              have := c s hs i hi
              rwa [(mem_iff s hs i hi).2] at this
          · intro h s hs i hi
            have := h.2.2.2.mem_iff.mpr (mem_iff s hs i hi).1
            rwa [(mem_iff s hs i hi).2]
        by_cases yes : b = true
        · refine ⟨some (L, w, k), ?_, ?_, by simp⟩
          · simp only [zf, ↓reduceIte, mul5, bind_ok, hq, hL, hsq,
              topos.route.fat_tree.even_root, ho, lift, hc, hm, eq, hw',
              topos.route.fat_tree.cabled, hb, yes]
          · intro L' W' k' h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨cover.mp (bv.mp yes), ht, wv⟩
        · refine ⟨none, ?_, by simp, fun _ t' h => ?_⟩
          · simp only [zf, ↓reduceIte, mul5, bind_ok, hq, hL, hsq,
              topos.route.fat_tree.even_root, ho, lift, hc, hm, eq, hw',
              topos.route.fat_tree.cabled, hb]
            simp [yes]
          · rw [same t' h] at h
            exact yes (bv.mpr (cover.mpr h))
      · refine ⟨none, ?_, by simp, fun _ t' h => ?_⟩
        · simp only [zf, ↓reduceIte, mul5, bind_ok, hq, hL, hsq,
            topos.route.fat_tree.even_root, ho, lift, hc, hm]
          simp [eq]
        · obtain ⟨_, _, _, _, len⟩ := is_facts h
          rw [same t' h] at len
          apply eq; apply UScalar.eq_equiv _ _ |>.mpr
          rw [cv, mv, len, ← ht]

end FatTreeProof
