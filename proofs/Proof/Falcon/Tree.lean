import Proof.Time.Funs
import Proof.Words

/-!
# The tree of departures of a Falcon sender

A slice of `2 * 2 ^ k` numbers: the leaves are its second half, and each inner node is the lesser of its two children. `tree_set`
keeps that, the root is the least leaf, `tree_first` finds the first leaf that is not above a bound, and `tree_least` the least
leaf of a range.
-/

namespace FalconProof

open Aeneas Aeneas.Std Result Protocols RustTime RustTime.falcon_window

/-- Node `n`. -/
def node (t : Slice U64) (n : Nat) : Nat := (t.val[n]?.map (·.val)).getD 0

/-- Leaf `i`. -/
def leaf (t : Slice U64) (k i : Nat) : Nat := node t (2 ^ k + i)

def NodeOk (t : Slice U64) (n : Nat) : Prop := node t n = min (node t (2 * n)) (node t (2 * n + 1))

structure Tree (t : Slice U64) (k : Nat) : Prop where
  length : t.length = 2 * 2 ^ k
  nodes : ∀ n, 1 ≤ n → n < 2 ^ k → NodeOk t n

theorem node_eq {t : Slice U64} {i : Usize} {x : U64} (h : i.val < t.length) (hx : x = t.val[i.val]) :
    node t i.val = x.val := by
  subst hx
  simp [node, List.getElem?_eq_getElem h]

theorem node_set {t : Slice U64} (i : Usize) (x : U64) (n : Nat) (h : i.val < t.length) :
    node (t.set i x) n = if n = i.val then x.val else node t n := by
  unfold node
  rw [Slice.set_val_eq, List.getElem?_set]
  by_cases hn : i.val = n
  · subst hn; simp [h]
  · simp [hn, Ne.symm hn]

theorem least_spec (a b : U64) : least a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold least
  split
  · simp only [WP.spec_ok]; scalar_tac
  · simp only [WP.spec_ok]; scalar_tac

/-! ## Nodes above leaves -/

/-- A node is at most each node below it. -/
theorem node_le {t : Slice U64} {k : Nat} (ht : Tree t k) (h m : Nat) (h1 : 1 ≤ m / 2 ^ h) (h2 : m < 2 * 2 ^ k) :
    node t (m / 2 ^ h) ≤ node t m := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hd : m / 2 ^ (h + 1) = m / 2 ^ h / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hle : m / 2 ^ h ≤ m := Nat.div_le_self _ _
    rw [hd] at h1 ⊢
    have hok := ht.nodes (m / 2 ^ h / 2) h1 (by omega)
    have := ih (by omega)
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ h) with hm | hm
    · rw [show m / 2 ^ h = 2 * (m / 2 ^ h / 2) by omega] at this
      unfold NodeOk at hok; omega
    · rw [show m / 2 ^ h = 2 * (m / 2 ^ h / 2) + 1 by omega] at this
      unfold NodeOk at hok; omega

/-- A node of height `h` has its leaves from `n * 2 ^ h` on. -/
theorem node_le_leaf {t : Slice U64} {k : Nat} (ht : Tree t k) {n h m : Nat} (h1 : 1 ≤ n) (h2 : n * 2 ^ h ≤ m)
    (h3 : m < (n + 1) * 2 ^ h) (h4 : m < 2 * 2 ^ k) : node t n ≤ node t m := by
  have : m / 2 ^ h = n := by
    rw [Nat.div_eq_iff (Nat.pow_pos (by decide))]
    have : 0 < 2 ^ h := Nat.pow_pos (by decide)
    rw [Nat.add_mul] at h3
    omega
  have := node_le ht h m (by omega) h4
  simp_all

/-- One of them has the same number. -/
theorem exists_leaf {t : Slice U64} {k : Nat} (ht : Tree t k) (h n : Nat) (h1 : 1 ≤ n) (h2 : 2 ^ k ≤ n * 2 ^ h)
    (h3 : (n + 1) * 2 ^ h ≤ 2 * 2 ^ k) : ∃ m, n * 2 ^ h ≤ m ∧ m < (n + 1) * 2 ^ h ∧ node t m = node t n := by
  induction h generalizing n with
  | zero => exact ⟨n, by simp, by simp, rfl⟩
  | succ h ih =>
    have hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
    have e1 : n * 2 ^ (h + 1) = 2 * n * 2 ^ h := by rw [Nat.pow_succ]; ring
    have e2 : (n + 1) * 2 ^ (h + 1) = (2 * n + 1 + 1) * 2 ^ h := by rw [Nat.pow_succ]; ring
    have e3 : (2 * n + 1 + 1) * 2 ^ h = (2 * n + 1) * 2 ^ h + 2 ^ h := by ring
    have e4 : (2 * n + 1) * 2 ^ h = 2 * n * 2 ^ h + 2 ^ h := by ring
    have hn : n < 2 ^ k := by
      have : (n + 1) * 2 ≤ (n + 1) * 2 ^ (h + 1) := Nat.mul_le_mul_left _ (by rw [Nat.pow_succ]; omega)
      omega
    have hok := ht.nodes n h1 hn
    unfold NodeOk at hok
    rcases Nat.le_total (node t (2 * n)) (node t (2 * n + 1)) with hle | hle
    · obtain ⟨m, a, b, c⟩ := ih (2 * n) (by omega) (by omega) (by omega)
      exact ⟨m, by omega, by omega, by omega⟩
    · obtain ⟨m, a, b, c⟩ := ih (2 * n + 1) (by omega) (by omega) (by omega)
      exact ⟨m, by omega, by omega, by omega⟩

/-- The root is the least leaf. -/
theorem root_le {t : Slice U64} {k : Nat} (ht : Tree t k) (i : Nat) (hi : i < 2 ^ k) : node t 1 ≤ leaf t k i := by
  exact node_le_leaf ht (h := k) (by omega) (by omega) (by omega) (by omega)

theorem root_leaf {t : Slice U64} {k : Nat} (ht : Tree t k) : ∃ i, i < 2 ^ k ∧ leaf t k i = node t 1 := by
  obtain ⟨m, a, b, c⟩ := exists_leaf ht k 1 (by omega) (by omega) (by omega)
  exact ⟨m - 2 ^ k, by omega, by unfold leaf; rw [show 2 ^ k + (m - 2 ^ k) = m by omega, c]⟩

/-! ## Writing a leaf -/

theorem tree_set_loop_spec (k : Nat) (t : Slice U64) (n : Usize) (hlen : t.length = 2 * 2 ^ k) (h1 : 1 ≤ n.val)
    (h2 : n.val < 2 * 2 ^ k) (hok : ∀ m, 1 ≤ m → m < 2 ^ k → m ≠ n.val / 2 → NodeOk t m) :
    tree_set_loop t n ⦃ r => Tree r k ∧ ∀ i, leaf r k i = leaf t k i ⦄ := by
  unfold tree_set_loop
  split
  case isFalse hle =>
    have : n.val = 1 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨⟨hlen, fun m a b => hok m a b (by omega)⟩, by simp⟩
  case isTrue hgt =>
    have hgt' : 1 < n.val := by scalar_tac
    have hu : t.length ≤ Usize.max := t.property
    step as ⟨p, hp⟩
    have hp : p.val = n.val / 2 := by scalar_tac
    step as ⟨l, hl⟩
    step as ⟨a, ha⟩
    step as ⟨l1, hl1⟩
    step as ⟨b, hb⟩
    step with least_spec as ⟨c, hc⟩
    step as ⟨old, hold⟩
    have na := node_eq (t := t) (i := l) (by omega) ha
    have nb := node_eq (t := t) (i := l1) (by omega) hb
    have no := node_eq (t := t) (i := p) (by omega) hold
    rw [hl] at na
    rw [hl1, hl] at nb
    have hpar : (2 * p.val) = 2 * (n.val / 2) := by omega
    split
    case isTrue heq =>
      simp only [WP.spec_ok]
      refine ⟨⟨hlen, fun m h3 h4 => ?_⟩, by simp⟩
      by_cases hm : m = n.val / 2
      · subst hm
        unfold NodeOk
        rw [← hp, no, na, nb, heq, hc]
      · exact hok m h3 h4 hm
    case isFalse hne =>
      step as ⟨t1, ht1⟩
      have hset : ∀ m, node t1 m = if m = p.val then c.val else node t m := by
        intro m; rw [ht1]; exact node_set p c m (by omega)
      have hlen1 : t1.length = 2 * 2 ^ k := by rw [ht1, Slice.set_length]; exact hlen
      have := tree_set_loop_spec k t1 p hlen1 (by omega) (by omega) (fun m h3 h4 h5 => by
        unfold NodeOk
        rw [hset, hset, hset, ite_eq_right (show 2 * m ≠ p.val by omega), ite_eq_right (show 2 * m + 1 ≠ p.val by omega)]
        by_cases hm : m = p.val
        · subst hm
          rw [ite_eq_left rfl, na, nb, hc]
        · rw [ite_eq_right hm]
          exact hok m h3 h4 (by omega))
      apply WP.spec_mono this
      rintro r ⟨hr, hl⟩
      refine ⟨hr, fun i => ?_⟩
      rw [hl i]
      unfold leaf
      rw [hset, ite_eq_right (by omega)]
termination_by n.val
decreasing_by omega

theorem tree_set_spec {k : Nat} {t : Slice U64} (ht : Tree t k) (place : Usize) (v : U64) (hp : place.val < 2 ^ k) :
    tree_set t place v ⦃ r => Tree r k ∧ ∀ i, leaf r k i = if i = place.val then v.val else leaf t k i ⦄ := by
  unfold tree_set
  have hu : t.length ≤ Usize.max := t.property
  have hlen := ht.length
  step as ⟨half, hhalf⟩
  have hhalf : half.val = 2 ^ k := by have := Slice.len_val t; omega
  step as ⟨n, hn⟩
  step as ⟨t1, ht1⟩
  have hset : ∀ m, node t1 m = if m = n.val then v.val else node t m := by
    intro m; rw [ht1]; exact node_set n v m (by omega)
  apply WP.spec_mono (tree_set_loop_spec k t1 n (by rw [ht1, Slice.set_length]; exact hlen) (by omega) (by omega)
    (fun m h1 h2 h3 => by
      unfold NodeOk
      rw [hset, hset, hset, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ht.nodes m h1 h2))
  rintro r ⟨hr, hl⟩
  refine ⟨hr, fun i => ?_⟩
  rw [hl i]
  unfold leaf
  rw [hset]
  by_cases hi : i = place.val
  · rw [ite_eq_left (by omega), ite_eq_left hi]
  · rw [ite_eq_right (by omega), ite_eq_right hi]

/-! ## The first leaf within a bound -/

theorem highest_spec (n : Usize) (h : Nat) (h1 : 1 ≤ n.val) :
    highest_with_start_loop n ⦃ r => 1 ≤ r.val ∧ (r.val = 1 ∨ r.val % 2 = 1) ∧ ∃ h', r.val * 2 ^ h' = n.val * 2 ^ h ⦄ := by
  unfold highest_with_start_loop
  split
  case isFalse hle => simp only [WP.spec_ok]; exact ⟨h1, .inl (by scalar_tac), h, rfl⟩
  case isTrue hgt =>
    have hgt' : 1 < n.val := by scalar_tac
    simp only [lift, bind_ok]
    have hand : (n &&& 1#usize).val = n.val % 2 := by
      rw [UScalar.val_and]; exact Nat.and_one_is_mod _
    split
    case isTrue heq =>
      have : n.val % 2 = 0 := by rw [← hand, heq]; rfl
      step as ⟨n1, hn1⟩
      have hn1 : n1.val = n.val / 2 := by scalar_tac
      apply WP.spec_mono (highest_spec n1 (h + 1) (by omega))
      rintro r ⟨a, b, h', c⟩
      refine ⟨a, b, h', ?_⟩
      rw [c, hn1, Nat.pow_succ, Nat.mul_comm (2 ^ h) 2, ← Nat.mul_assoc, show n.val / 2 * 2 = n.val by omega]
    case isFalse hne =>
      simp only [WP.spec_ok]
      refine ⟨h1, .inr ?_, h, rfl⟩
      have : (n &&& 1#usize).val ≠ 0 := fun h0 => hne (by scalar_tac)
      omega
termination_by n.val
decreasing_by omega

/-- The way down: `n` has a leaf within the bound, and no leaf before its own is. -/
theorem descend_spec {k : Nat} {t : Slice U64} (ht : Tree t k) (bound : U64) (leaves n : Usize) (h start : Nat)
    (hl : leaves.val = 2 ^ k) (h1 : 1 ≤ n.val) (h2 : 2 ^ k ≤ n.val * 2 ^ h) (h3 : (n.val + 1) * 2 ^ h ≤ 2 * 2 ^ k)
    (h4 : start ≤ n.val * 2 ^ h) (h5 : node t n.val ≤ bound.val)
    (h6 : ∀ m, start ≤ m → m < n.val * 2 ^ h → bound.val < node t m) :
    tree_first_loop0_loop0 t bound leaves n ⦃ r => 2 ^ k ≤ r.val ∧ r.val < 2 * 2 ^ k ∧ start ≤ r.val ∧
      node t r.val ≤ bound.val ∧ ∀ m, start ≤ m → m < r.val → bound.val < node t m ⦄ := by
  unfold tree_first_loop0_loop0
  have hu : t.length ≤ Usize.max := t.property
  have hlen := ht.length
  have hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
  split
  case isFalse hge =>
    have hge : 2 ^ k ≤ n.val := by scalar_tac
    have h0 : h = 0 := by
      rcases h with _ | h
      · rfl
      · exfalso
        have : (n.val + 1) * 2 ≤ (n.val + 1) * 2 ^ (h + 1) := Nat.mul_le_mul_left _ (by rw [Nat.pow_succ]; have : 0 < 2 ^ h := Nat.pow_pos (by decide); omega)
        omega
    subst h0
    simp only [Nat.pow_zero, Nat.mul_one] at *
    simp only [WP.spec_ok]
    exact ⟨hge, by omega, h4, h5, h6⟩
  case isTrue hlt =>
    have hlt : n.val < 2 ^ k := by scalar_tac
    rcases h with _ | h
    · simp only [Nat.pow_zero, Nat.mul_one] at *; omega
    have hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
    have e1 : n.val * 2 ^ (h + 1) = 2 * n.val * 2 ^ h := by rw [Nat.pow_succ]; ring
    have e2 : (n.val + 1) * 2 ^ (h + 1) = (2 * n.val + 1 + 1) * 2 ^ h := by rw [Nat.pow_succ]; ring
    have e3 : (2 * n.val + 1 + 1) * 2 ^ h = (2 * n.val + 1) * 2 ^ h + 2 ^ h := by ring
    have e4 : (2 * n.val + 1) * 2 ^ h = 2 * n.val * 2 ^ h + 2 ^ h := by ring
    rw [e1] at h2 h4 h6
    rw [e2] at h3
    have hok := ht.nodes n.val h1 hlt
    unfold NodeOk at hok
    step as ⟨n1, hn1⟩
    have hn1 : n1.val = 2 * n.val := by scalar_tac
    step as ⟨x, hx⟩
    have nx := node_eq (t := t) (i := n1) (by omega) hx
    rw [hn1] at nx
    split
    case isTrue hgt =>
      have hgt : bound.val < x.val := by scalar_tac
      step as ⟨n2, hn2⟩
      have hn2 : n2.val = 2 * n.val + 1 := by omega
      apply descend_spec ht bound leaves n2 h start hl (by omega) (by rw [hn2]; omega) (by rw [hn2]; omega)
        (by rw [hn2]; omega) (by rw [hn2]; omega)
      intro m a b
      rw [hn2] at b
      by_cases hm : m < 2 * n.val * 2 ^ h
      · exact h6 m a hm
      · have := node_le_leaf ht (n := 2 * n.val) (h := h) (m := m) (by omega) (by omega) (by omega) (by omega)
        omega
    case isFalse hle =>
      have hle : x.val ≤ bound.val := by scalar_tac
      apply descend_spec ht bound leaves n1 h start hl (by omega) (by rw [hn1]; omega) (by rw [hn1]; omega)
        (by rw [hn1]; omega) (by rw [hn1]; omega)
      intro m a b
      rw [hn1] at b
      exact h6 m a b
termination_by 2 ^ k - n.val
decreasing_by all_goals omega

theorem first_loop_spec {k : Nat} {t : Slice U64} (ht : Tree t k) (bound : U64) (leaves n : Usize) (h start : Nat)
    (hl : leaves.val = 2 ^ k) (h1 : 1 ≤ n.val) (h2 : 2 ^ k ≤ n.val * 2 ^ h) (h3 : (n.val + 1) * 2 ^ h ≤ 2 * 2 ^ k)
    (h4 : start ≤ n.val * 2 ^ h) (h6 : ∀ m, start ≤ m → m < n.val * 2 ^ h → bound.val < node t m) :
    tree_first_loop0 t bound leaves n ⦃ r =>
      (r.val = 2 ^ k ∧ ∀ m, start ≤ m → m < 2 * 2 ^ k → bound.val < node t m) ∨
      (r.val < 2 ^ k ∧ start ≤ 2 ^ k + r.val ∧ node t (2 ^ k + r.val) ≤ bound.val ∧
        ∀ m, start ≤ m → m < 2 ^ k + r.val → bound.val < node t m) ⦄ := by
  unfold tree_first_loop0
  have hu : t.length ≤ Usize.max := t.property
  have hlen := ht.length
  have hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have e1 : (n.val + 1) * 2 ^ h = n.val * 2 ^ h + 2 ^ h := by ring
  have hn : n.val < 2 * 2 ^ k := by
    have : n.val + 1 ≤ (n.val + 1) * 2 ^ h := Nat.le_mul_of_pos_right _ hp
    omega
  step as ⟨x, hx⟩
  have nx := node_eq (t := t) (i := n) (by omega) hx
  split
  case isFalse hle =>
    have hle : x.val ≤ bound.val := by scalar_tac
    step with descend_spec ht bound leaves n h start hl h1 h2 h3 h4 (by omega) h6 as ⟨r, r1, r2, r3, r4, r5⟩
    step as ⟨d, hd⟩
    right
    have : 2 ^ k + d.val = r.val := by omega
    rw [this]
    exact ⟨by omega, r3, r4, r5⟩
  case isTrue hgt =>
    have hgt : bound.val < x.val := by scalar_tac
    have hall : ∀ m, start ≤ m → m < (n.val + 1) * 2 ^ h → bound.val < node t m := by
      intro m a b
      by_cases hm : m < n.val * 2 ^ h
      · exact h6 m a hm
      · have := node_le_leaf ht (n := n.val) (h := h) (m := m) h1 (by omega) b (by omega)
        omega
    step as ⟨n1, hn1⟩
    unfold highest_with_start
    step with highest_spec n1 h (by omega) as ⟨r, r1, r2, h', r3⟩
    rw [hn1] at r3
    split
    case isTrue heq =>
      have heq : r.val = 1 := by rw [heq]; rfl
      simp only [WP.spec_ok]
      left
      refine ⟨hl, fun m a b => hall m a ?_⟩
      -- The next leaf would be a power of two above `2 ^ k`.
      rw [heq, Nat.one_mul] at r3
      have : k < h' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      have : 2 ^ (k + 1) ≤ 2 ^ h' := Nat.pow_le_pow_right (by decide) this
      rw [Nat.pow_succ] at this
      omega
    case isFalse hne =>
      have hne : r.val ≠ 1 := fun h0 => hne (by scalar_tac)
      have hodd : r.val % 2 = 1 := by omega
      have hp' : 0 < 2 ^ h' := Nat.pow_pos (by decide)
      -- An odd number of blocks is not a power of two, so there is one more leaf.
      have hnot : r.val * 2 ^ h' ≠ 2 * 2 ^ k := by
        intro h0
        have hdvd : r.val ∣ 2 ^ (k + 1) := ⟨2 ^ h', by rw [Nat.pow_succ, h0]; ring⟩
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        rcases j with _ | j
        · simp at hj; omega
        · rw [Nat.pow_succ] at hj; omega
      have hmore : (r.val + 1) * 2 ^ h' ≤ 2 * 2 ^ k := by
        have hh : h' ≤ k + 1 := by
          by_contra hc
          have : 2 ^ (k + 2) ≤ 2 ^ h' := Nat.pow_le_pow_right (by decide) (by omega)
          have h7 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
          have : 2 ^ h' ≤ r.val * 2 ^ h' := Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hfac : 2 * 2 ^ k = 2 ^ (k + 1 - h') * 2 ^ h' := by
          rw [← Nat.pow_add, show k + 1 - h' + h' = k + 1 by omega]; ring
        rw [hfac]
        apply Nat.mul_le_mul_right
        have : r.val * 2 ^ h' < 2 ^ (k + 1 - h') * 2 ^ h' := by omega
        have := Nat.lt_of_mul_lt_mul_right this
        omega
      have hdec : 2 * 2 ^ k - r.val * 2 ^ h' < 2 * 2 ^ k - n.val * 2 ^ h := by omega
      apply first_loop_spec ht bound leaves r h' start hl r1 (by omega) hmore (by omega)
      intro m a b
      exact hall m a (by omega)
termination_by 2 * 2 ^ k - n.val * 2 ^ h
decreasing_by exact hdec

theorem tree_first_spec {k : Nat} {t : Slice U64} (ht : Tree t k) (place : Usize) (bound : U64) (hp : place.val < 2 ^ k) :
    tree_first t place bound ⦃ r =>
      (r.val = 2 ^ k ∧ ∀ i, place.val ≤ i → i < 2 ^ k → bound.val < leaf t k i) ∨
      (r.val < 2 ^ k ∧ place.val ≤ r.val ∧ leaf t k r.val ≤ bound.val ∧
        ∀ i, place.val ≤ i → i < r.val → bound.val < leaf t k i) ⦄ := by
  unfold tree_first
  have hu : t.length ≤ Usize.max := t.property
  have hlen := ht.length
  step as ⟨half, hhalf⟩
  have hhalf : half.val = 2 ^ k := by have := Slice.len_val t; omega
  step as ⟨n, hn⟩
  apply WP.spec_mono (first_loop_spec ht bound half n 0 n.val hhalf (by omega) (by omega) (by omega) (by omega)
    (fun m a b => by omega))
  rintro r (⟨a, b⟩ | ⟨a, b, c, d⟩)
  · exact .inl ⟨a, fun i h1 h2 => b _ (by omega) (by omega)⟩
  · exact .inr ⟨a, by omega, c, fun i h1 h2 => d _ (by omega) (by omega)⟩

/-! ## The least leaf of a range -/

theorem tree_least_loop_spec {k : Nat} {t : Slice U64} (ht : Tree t k) (left right : Usize) (e : U64) (h : Nat)
    (h1 : 1 ≤ left.val) (h2 : 2 ^ k ≤ left.val * 2 ^ h) (h3 : right.val * 2 ^ h ≤ 2 * 2 ^ k) (h4 : left.val ≤ right.val) :
    tree_least_loop t left right e ⦃ r => r.val ≤ e.val ∧
      (∀ m, left.val * 2 ^ h ≤ m → m < right.val * 2 ^ h → r.val ≤ node t m) ∧
      (r.val = e.val ∨ ∃ m, left.val * 2 ^ h ≤ m ∧ m < right.val * 2 ^ h ∧ node t m = r.val) ⦄ := by
  unfold tree_least_loop
  have hu : t.length ≤ Usize.max := t.property
  have hlen := ht.length
  have hp : 0 < 2 ^ h := Nat.pow_pos (by decide)
  split
  case isFalse hge =>
    have hge : right.val ≤ left.val := by scalar_tac
    have : right.val = left.val := by omega
    simp only [WP.spec_ok]
    exact ⟨Nat.le_refl _, fun m a b => by rw [this] at b; omega, .inl (by simp)⟩
  case isTrue hlt =>
    have hlt : left.val < right.val := by scalar_tac
    have hr : right.val ≤ 2 * 2 ^ k := by
      have : right.val ≤ right.val * 2 ^ h := Nat.le_mul_of_pos_right _ hp
      omega
    simp only [lift, bind_ok]
    have handl : (left &&& 1#usize).val = left.val % 2 := by rw [UScalar.val_and]; exact Nat.and_one_is_mod _
    have handr : (right &&& 1#usize).val = right.val % 2 := by rw [UScalar.val_and]; exact Nat.and_one_is_mod _
    -- The left end.
    have hL : (if left &&& 1#usize = 1#usize then do
          let i1 ← Slice.index_usize t left
          let earliest2 ← least e i1
          let left2 ← left + 1#usize
          ok (left2, earliest2)
        else ok (left, e)) ⦃ p => p.1.val % 2 = 0 ∧ left.val ≤ p.1.val ∧ p.1.val ≤ left.val + 1 ∧ p.2.val ≤ e.val ∧
          (∀ m, left.val * 2 ^ h ≤ m → m < p.1.val * 2 ^ h → p.2.val ≤ node t m) ∧
          (p.2.val = e.val ∨ ∃ m, left.val * 2 ^ h ≤ m ∧ m < p.1.val * 2 ^ h ∧ node t m = p.2.val) ⦄ := by
      split
      case isTrue heq =>
        have hodd : left.val % 2 = 1 := by rw [← handl, heq]; rfl
        step as ⟨x, hx⟩
        have nx := node_eq (t := t) (i := left) (by omega) hx
        step with least_spec as ⟨c, hc⟩
        step as ⟨l1, hl1⟩
        refine ⟨by omega, by omega, by omega, by omega, fun m a b => ?_, ?_⟩
        · rw [hl1] at b
          have := node_le_leaf ht (n := left.val) (h := h) (m := m) h1 a b (by
            have : (left.val + 1) * 2 ^ h ≤ right.val * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
            omega)
          omega
        · rcases Nat.le_total e.val x.val with hle | hle
          · left; omega
          · right
            obtain ⟨m, a, b, c'⟩ := exists_leaf ht h left.val h1 h2 (by
              have : (left.val + 1) * 2 ^ h ≤ right.val * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
              omega)
            exact ⟨m, a, by rw [hl1]; exact b, by omega⟩
      case isFalse hne =>
        simp only [WP.spec_ok]
        have : (left &&& 1#usize).val ≠ 1 := fun h0 => hne (by scalar_tac)
        exact ⟨by omega, by omega, by omega, Nat.le_refl _, fun m a b => by omega, .inl (by simp)⟩
    apply WP.spec_bind hL
    rintro ⟨l, e1⟩ ⟨l1, l2, l3, l4, l5, l6⟩
    dsimp only at l1 l2 l3 l4 l5 l6 ⊢
    have hR : (if right &&& 1#usize = 1#usize then do
          let right2 ← right - 1#usize
          let i2 ← Slice.index_usize t right2
          let earliest3 ← least e1 i2
          ok (right2, earliest3)
        else ok (right, e1)) ⦃ p => p.1.val % 2 = 0 ∧ p.1.val ≤ right.val ∧ right.val ≤ p.1.val + 1 ∧ p.2.val ≤ e1.val ∧
          (∀ m, p.1.val * 2 ^ h ≤ m → m < right.val * 2 ^ h → p.2.val ≤ node t m) ∧
          (p.2.val = e1.val ∨ ∃ m, p.1.val * 2 ^ h ≤ m ∧ m < right.val * 2 ^ h ∧ node t m = p.2.val) ⦄ := by
      split
      case isTrue heq =>
        have hodd : right.val % 2 = 1 := by rw [← handr, heq]; rfl
        step as ⟨r1, hr1⟩
        have hr1' : right.val = r1.val + 1 := by scalar_tac
        step as ⟨x, hx⟩
        have nx := node_eq (t := t) (i := r1) (by omega) hx
        step with least_spec as ⟨c, hc⟩
        have hsub : left.val * 2 ^ h ≤ r1.val * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
        rw [hr1'] at h3
        refine ⟨by omega, by omega, by omega, by omega, fun m a b => ?_, ?_⟩
        · rw [hr1'] at b
          have := node_le_leaf ht (n := r1.val) (h := h) (m := m) (by omega) a b (by omega)
          omega
        · rcases Nat.le_total e1.val x.val with hle | hle
          · left; omega
          · right
            obtain ⟨m, a, b, c'⟩ := exists_leaf ht h r1.val (by omega) (by omega) h3
            exact ⟨m, a, by rw [hr1']; exact b, by omega⟩
      case isFalse hne =>
        simp only [WP.spec_ok]
        have : (right &&& 1#usize).val ≠ 1 := fun h0 => hne (by scalar_tac)
        exact ⟨by omega, by omega, by omega, Nat.le_refl _, fun m a b => by omega, .inl (by simp)⟩
    apply WP.spec_bind hR
    rintro ⟨r, e2⟩ ⟨r1, r2, r3, r4, r5, r6⟩
    dsimp only at r1 r2 r3 r4 r5 r6 ⊢
    step as ⟨l', hl'⟩
    step as ⟨r', hr'⟩
    have hl' : l.val = 2 * l'.val := by omega
    have hr' : r.val = 2 * r'.val := by omega
    have el : l'.val * 2 ^ (h + 1) = l.val * 2 ^ h := by rw [hl', Nat.pow_succ]; ring
    have er : r'.val * 2 ^ (h + 1) = r.val * 2 ^ h := by rw [hr', Nat.pow_succ]; ring
    have ml : left.val * 2 ^ h ≤ l.val * 2 ^ h := Nat.mul_le_mul_right _ l2
    have mr : r.val * 2 ^ h ≤ right.val * 2 ^ h := Nat.mul_le_mul_right _ r2
    have hdec : r'.val < right.val := by omega
    apply WP.spec_mono (tree_least_loop_spec ht l' r' e2 (h + 1) (by omega) (by omega) (by omega) (by omega))
    rintro q ⟨q1, q2, q3⟩
    rw [el, er] at q2 q3
    refine ⟨by omega, fun m a b => ?_, ?_⟩
    · by_cases hm1 : m < l.val * 2 ^ h
      · have := l5 m a hm1; omega
      · by_cases hm2 : m < r.val * 2 ^ h
        · exact q2 m (by omega) hm2
        · have := r5 m (by omega) b; omega
    · rcases q3 with q3 | ⟨m, a, b, c⟩
      · rcases r6 with r6 | ⟨m, a, b, c⟩
        · rcases l6 with l6 | ⟨m, a, b, c⟩
          · left; omega
          · right; exact ⟨m, a, by
              have : l.val * 2 ^ h ≤ right.val * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
              omega, by omega⟩
        · right; exact ⟨m, by
            have : left.val * 2 ^ h ≤ r.val * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
            omega, b, by omega⟩
      · right; exact ⟨m, by omega, by omega, c⟩
termination_by right.val
decreasing_by exact hdec

theorem not_in_flight_val : NOT_IN_FLIGHT.val = 2 ^ 64 - 1 := by
  unfold NOT_IN_FLIGHT; rfl

theorem tree_least_spec {k : Nat} {t : Slice U64} (ht : Tree t k) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ 2 ^ k) :
    tree_least t a b ⦃ r => (∀ i, a.val ≤ i → i < b.val → r.val ≤ leaf t k i) ∧
      (r.val = 2 ^ 64 - 1 ∨ ∃ i, a.val ≤ i ∧ i < b.val ∧ leaf t k i = r.val) ⦄ := by
  unfold tree_least
  have hu : t.length ≤ Usize.max := t.property
  have hlen := ht.length
  have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  step as ⟨half, hhalf⟩
  have hhalf : half.val = 2 ^ k := by have := Slice.len_val t; omega
  step as ⟨l, hl⟩
  step as ⟨r, hr⟩
  apply WP.spec_mono (tree_least_loop_spec ht l r NOT_IN_FLIGHT 0 (by omega) (by omega) (by omega) (by omega))
  rintro q ⟨_, q2, q3⟩
  simp only [Nat.pow_zero, Nat.mul_one, not_in_flight_val] at q2 q3
  refine ⟨fun i c d => q2 _ (by omega) (by omega), ?_⟩
  rcases q3 with q3 | ⟨m, c, d, e⟩
  · exact .inl q3
  · exact .inr ⟨m - 2 ^ k, by omega, by omega, by unfold leaf; rw [show 2 ^ k + (m - 2 ^ k) = m by omega, e]⟩

end FalconProof
