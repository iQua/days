import Proof.Trees.Spec

/-!
# Properties of the double-tree schedule

The inter-node proof removes a level of even labels at a time. A head uses
the resulting node order. All other ranks follow their local predecessor.
The same decreasing measure orders reductions, with its reverse ordering
broadcasts. The order is a proof device and adds no barrier to the schedule.
-/

namespace TreeSpec

variable {p : Profile} {m i j k r s : Nat}

/-- Exactly the requirements on heads used by the trees, independently of traffic. -/
structure Profile.Valid (p : Profile) : Prop where
  sorted : p.heads.Pairwise (· < ·)
  zero : 0 ∈ p.heads
  bounded : ∀ r ∈ p.heads, r < p.ranks

theorem profile_valid {servers : List Nat} {channels total : Nat}
    (h : profile servers channels total = some p) : p.Valid := by
  unfold profile at h
  dsimp only at h
  split at h
  · next ht =>
      cases h
      have hn : 0 < servers.length := by
        simp only [Profile.fits, Bool.and_eq_true, decide_eq_true_eq] at ht
        omega
      refine ⟨List.pairwise_lt_range.filter _, ?_, ?_⟩
      · simp [headsOf, hn]
      · exact fun _ hr => List.mem_range.mp (List.mem_filter.mp hr).1
  · contradiction

theorem Profile.Valid.nodup (h : p.Valid) : p.heads.Nodup :=
  h.sorted.imp Nat.ne_of_lt

theorem Profile.Valid.nodes (h : p.Valid) : 0 < p.heads.length :=
  List.length_pos_of_mem h.zero

/-! ## The binary tree before relabeling -/

theorem binaryParent_lt (hi : i < m) : binaryParent m i < m := by
  induction m, i using binaryParent.induct with
  | case1 m => simpa [binaryParent] using hi
  | case2 m i hz he ih =>
    have h := ih (by omega)
    rw [binaryParent, ite_eq_right hz, ite_eq_left he]
    omega
  | case3 m i hz he hw =>
    rw [binaryParent, ite_eq_right hz, ite_eq_right he, ite_eq_left hw]
    omega
  | case4 m i hz he hw =>
    rw [binaryParent, ite_eq_right hz, ite_eq_right he, ite_eq_right hw]
    omega

theorem binaryParent_even (m i : Nat) : binaryParent m i % 2 = 0 := by
  rw [binaryParent]
  repeat' first | split | omega

/-- Removing the odd leaves leaves the binary tree on half as many positions,
rounding up at the right end. -/
theorem binaryParent_double (m i : Nat) :
    binaryParent m (2 * i) = 2 * binaryParent ((m + 1) / 2) i := by
  by_cases hi : i = 0
  · subst i
    simp [binaryParent]
  rw [binaryParent, ite_eq_right (by omega), ite_eq_left (by omega), Nat.mul_div_cancel_left i (by decide : 0 < 2)]

/-- A decreasing measure toward the root. The odd leaves lie above every even vertex. -/
def binaryLevel (m i : Nat) : Nat :=
  if i = 0 then 0 else if i % 2 = 0 then binaryLevel ((m + 1) / 2) (i / 2) else m
termination_by i

private theorem binaryLevel_double (m i : Nat) :
    binaryLevel m (2 * i) = binaryLevel ((m + 1) / 2) i := by
  by_cases hi : i = 0
  · subst i
    simp [binaryLevel]
  rw [binaryLevel, ite_eq_right (by omega), ite_eq_left (by omega), Nat.mul_div_cancel_left i (by decide : 0 < 2)]

private theorem binaryLevel_le (m i : Nat) : binaryLevel m i ≤ m := by
  induction m, i using binaryLevel.induct <;> rw [binaryLevel] <;> repeat' first | split | omega

theorem binaryLevel_lt (hi : i < m) (hne : i ≠ 0) :
    binaryLevel m (binaryParent m i) < binaryLevel m i := by
  induction i using Nat.strongRecOn generalizing m with
  | ind i ih =>
    by_cases he : i % 2 = 0
    · rw [binaryParent, ite_eq_right hne, ite_eq_left he, binaryLevel_double,
          binaryLevel.eq_def m i, ite_eq_right hne, ite_eq_left he]
      exact ih (i / 2) (by omega) (by omega) (by omega)
    rw [binaryLevel.eq_def m i, ite_eq_right hne, ite_eq_right he]
    have := binaryParent_even m i
    have h := binaryLevel_le ((m + 1) / 2) (binaryParent m i / 2)
    rw [binaryLevel]
    repeat' first | split | omega

theorem binaryParent_eq_self (hi : i < m) : binaryParent m i = i ↔ i = 0 := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro hn
    have h := binaryLevel_lt hi hn
    rw [he] at h
    omega
  · rintro rfl
    simp [binaryParent]

/-! ## Reflection for even node counts, rotation for odd ones -/

theorem complement_lt (hi : i < m) : complement m i < m := by
  unfold complement
  split
  · omega
  · exact Nat.mod_lt _ (by omega)

theorem unlabel_lt (hi : i < m) : unlabel m i < m := by
  unfold unlabel
  split
  · omega
  · exact Nat.mod_lt _ (by omega)

theorem unlabel_complement (hi : i < m) : unlabel m (complement m i) = i := by
  unfold complement unlabel
  split
  · omega
  · by_cases h : i + 1 < m
    · rw [Nat.mod_eq_of_lt h, show i + 1 + m - 1 = i + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rw [show i + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
      omega

theorem complement_unlabel (hi : i < m) : complement m (unlabel m i) = i := by
  unfold complement unlabel
  split
  · omega
  · by_cases h : i = 0
    · subst i
      rw [Nat.mod_eq_of_lt (show 0 + m - 1 < m by omega), show 0 + m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show i + m - 1 = i - 1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show i - 1 < m by omega), show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

theorem nodeParent_lt (k : Nat) (hi : i < m) : nodeParent m k i < m := by
  unfold nodeParent
  split
  · exact binaryParent_lt hi
  · exact complement_lt (binaryParent_lt (unlabel_lt hi))

def nodeRoot (m k : Nat) : Nat := if k % 2 = 0 then 0 else complement m 0

theorem nodeRoot_lt (k : Nat) (hm : 0 < m) : nodeRoot m k < m := by
  unfold nodeRoot
  split
  · exact hm
  · exact complement_lt hm

theorem nodeParent_complement (hi : i < m) (hk : k % 2 ≠ 0) :
    nodeParent m k (complement m i) = complement m (binaryParent m i) := by
  rw [nodeParent, ite_eq_right hk, unlabel_complement hi]

theorem nodeParent_eq_self (k : Nat) (hi : i < m) :
    nodeParent m k i = i ↔ i = nodeRoot m k := by
  unfold nodeParent nodeRoot
  split
  · exact binaryParent_eq_self hi
  · have hm : 0 < m := by omega
    constructor
    · intro h
      have hu := congrArg (unlabel m) h
      rw [unlabel_complement (binaryParent_lt (unlabel_lt hi)),
          binaryParent_eq_self (unlabel_lt hi)] at hu
      rw [← complement_unlabel hi, hu]
    · intro h
      rw [h, unlabel_complement hm, (binaryParent_eq_self hm).mpr rfl]

def nodeLevel (m k i : Nat) : Nat :=
  binaryLevel m (if k % 2 = 0 then i else unlabel m i)

theorem nodeLevel_lt (hi : i < m) (hn : i ≠ nodeRoot m k) :
    nodeLevel m k (nodeParent m k i) < nodeLevel m k i := by
  unfold nodeRoot at hn
  unfold nodeLevel nodeParent
  by_cases he : k % 2 = 0
  · simp only [he, ite_true] at hn ⊢
    exact binaryLevel_lt hi hn
  · simp only [he, ite_false] at hn ⊢
    rw [unlabel_complement (binaryParent_lt (unlabel_lt hi))]
    apply binaryLevel_lt (unlabel_lt hi)
    intro h
    apply hn
    rw [← complement_unlabel hi, h]

/-- Whether a node has a non-self inter-node child. A local chain is separate. -/
def Internal (m k j : Nat) : Prop := ∃ i < m, i ≠ j ∧ nodeParent m k i = j

private theorem complementary_parent (hi : i < m) (hk : k % 2 ≠ 0)
    (h0 : nodeParent m k i ≠ 0) : nodeParent m k i % 2 = 1 := by
  rw [nodeParent, ite_eq_right hk] at h0 ⊢
  have he := binaryParent_even m (unlabel m i)
  have hb := binaryParent_lt (unlabel_lt hi)
  unfold complement at h0 ⊢
  split
  · omega
  · by_cases hl : binaryParent m (unlabel m i) + 1 < m
    · rw [Nat.mod_eq_of_lt hl]
      omega
    · simp only [show ¬m % 2 = 0 by omega, ite_false,
                 show binaryParent m (unlabel m i) + 1 = m by omega, Nat.mod_self] at h0
      contradiction

/-- An internal node on both channels must be vertex zero of an odd-sized tree.
For odd sizes the rotation brings the last even vertex to zero. -/
theorem complementary_leaves (he : k % 2 = 0)
    (h : Internal m k j) (h' : Internal m (k + 1) j) : m % 2 = 1 ∧ j = 0 := by
  obtain ⟨a, _, _, ha⟩ := h
  obtain ⟨b, hb, _, hb'⟩ := h'
  rw [nodeParent, ite_eq_left he] at ha
  have hje : j % 2 = 0 := ha ▸ binaryParent_even m a
  have hk : (k + 1) % 2 ≠ 0 := by omega
  by_cases hj : j = 0
  · refine ⟨?_, hj⟩
    rw [nodeParent, ite_eq_right hk, complement] at hb'
    have hbe := binaryParent_even m (unlabel m b)
    have hbl := binaryParent_lt (unlabel_lt hb)
    split at hb' <;> omega
  · have ho := complementary_parent hb hk (by rw [hb']; exact hj)
    omega

/-- Every even vertex is actually used as a parent once at least two nodes
participate. Vertices congruent to two modulo four have a left child immediately
next to them. The remaining vertices inherit a child from the smaller tree. -/
theorem binaryParent_has_child (hm : 2 ≤ m) (hj : j < m) (he : j % 2 = 0) :
    ∃ i < m, i ≠ j ∧ binaryParent m i = j := by
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    by_cases ht : m = 2
    · have : j = 0 := by omega
      subst m j
      exact ⟨1, by decide, by decide, by simp [binaryParent]⟩
    by_cases h4 : j % 4 = 2
    · refine ⟨j - 1, by omega, by omega, ?_⟩
      rw [binaryParent, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    obtain ⟨c, hc, hn, hp⟩ := ih ((m + 1) / 2) (by omega) (j := j / 2)
      (by omega) (by omega) (by omega)
    exact ⟨2*c, by omega, by omega, by rw [binaryParent_double, hp]; omega⟩

theorem internal_iff (hm : 2 ≤ m) (hj : j < m) :
    Internal m k j ↔ (if k % 2 = 0 then j else unlabel m j) % 2 = 0 := by
  by_cases he : k % 2 = 0
  · rw [ite_eq_left he]
    constructor
    · rintro ⟨i, _, _, rfl⟩
      rw [nodeParent, ite_eq_left he]
      exact binaryParent_even _ _
    · intro h
      obtain ⟨i, hi, hn, hp⟩ := binaryParent_has_child hm hj h
      exact ⟨i, hi, hn, by rw [nodeParent, ite_eq_left he, hp]⟩
  · rw [ite_eq_right he]
    constructor
    · rintro ⟨i, hi, _, rfl⟩
      rw [nodeParent, ite_eq_right he, unlabel_complement (binaryParent_lt (unlabel_lt hi))]
      exact binaryParent_even _ _
    · intro h
      obtain ⟨i, hi, hn, hp⟩ := binaryParent_has_child hm (unlabel_lt hj) h
      refine ⟨complement m i, complement_lt hi, ?_, ?_⟩
      · intro heq
        exact hn (by rw [← heq, unlabel_complement hi])
      · rw [nodeParent_complement hi he, hp, complement_unlabel hj]

private theorem odd_even_sides (hi : i < m) (hj : j < m) (ho : i % 2 ≠ 0)
    (he : j % 2 = 0) (hp : binaryParent m i = binaryParent m j)
    (hs : i < binaryParent m i ↔ j < binaryParent m j) (hj' : j ≠ 0) : False := by
  have := binaryParent_even ((m + 1) / 2) (j / 2)
  have hne := mt (binaryParent_eq_self hj).mp hj'
  rw [binaryParent, ite_eq_right hj', ite_eq_left he] at hne
  rw [binaryParent.eq_def m j, ite_eq_right hj', ite_eq_left he,
      binaryParent.eq_def m i, ite_eq_right (by omega), ite_eq_right ho] at hp hs
  split at hp <;> split at hs <;> omega

/-- At most one left child and one right child per inter-node vertex. -/
theorem binaryParent_side_injective (hi : i < m) (hj : j < m) (hi' : i ≠ 0) (hj' : j ≠ 0)
    (hp : binaryParent m i = binaryParent m j)
    (hs : i < binaryParent m i ↔ j < binaryParent m j) : i = j := by
  induction m using Nat.strongRecOn generalizing i j with
  | ind m ih =>
    by_cases hi2 : i % 2 = 0 <;> by_cases hj2 : j % 2 = 0
    · rw [binaryParent.eq_def m i, ite_eq_right hi', ite_eq_left hi2,
          binaryParent.eq_def m j, ite_eq_right hj', ite_eq_left hj2] at hp hs
      have h := ih ((m + 1) / 2) (by omega) (i := i / 2) (j := j / 2)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
    · exact (odd_even_sides hj hi hj2 hi2 hp.symm hs.symm hi').elim
    · exact (odd_even_sides hi hj hi2 hj2 hp hs hj').elim
    · rw [binaryParent.eq_def m i, ite_eq_right hi', ite_eq_right hi2,
          binaryParent.eq_def m j, ite_eq_right hj', ite_eq_right hj2] at hp hs
      repeat' first | split at hp | split at hs | omega

/-! ## Lifting node links and local chains to ranks -/

private theorem getD_head (h : p.Valid) (hi : i < p.heads.length) (d : Nat) :
    p.heads.getD i d ∈ p.heads ∧ p.heads.idxOf (p.heads.getD i d) = i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact ⟨List.getElem_mem hi, h.nodup.idxOf_getElem i hi⟩

theorem root_mem (h : p.Valid) (k : Nat) : root p k ∈ p.heads :=
  (getD_head h (nodeRoot_lt k h.nodes) 0).1

theorem root_idx (h : p.Valid) (k : Nat) :
    p.heads.idxOf (root p k) = nodeRoot p.heads.length k :=
  (getD_head h (nodeRoot_lt k h.nodes) 0).2

theorem root_lt (h : p.Valid) (k : Nat) : root p k < p.ranks :=
  h.bounded _ (root_mem h k)

theorem parent_head (h : p.Valid) (k : Nat) (hr : r ∈ p.heads) :
    parent p k r ∈ p.heads ∧
    p.heads.idxOf (parent p k r) = nodeParent p.heads.length k (p.heads.idxOf r) := by
  rw [parent, ite_eq_left hr]
  exact getD_head h (nodeParent_lt k (List.idxOf_lt_length_of_mem hr)) r

theorem parent_chain (h : p.Valid) (k : Nat) (hr : r ∉ p.heads) :
    0 < r ∧ parent p k r = r - 1 := by
  have hn : r ≠ 0 := fun he => hr (he ▸ h.zero)
  exact ⟨Nat.zero_lt_of_ne_zero hn, by rw [parent, ite_eq_right hr]⟩

theorem parent_lt (h : p.Valid) (k : Nat) (hr : r < p.ranks) :
    parent p k r < p.ranks := by
  by_cases hh : r ∈ p.heads
  · exact h.bounded _ (parent_head h k hh).1
  · rw [(parent_chain h k hh).2]
    omega

private theorem head_eq (hr : r ∈ p.heads) (hs : s ∈ p.heads) :
    p.heads.idxOf r = p.heads.idxOf s ↔ r = s := by
  constructor
  · intro he
    have hr' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hr)
    have hs' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hs)
    rw [← hr', ← hs']
    simp only [he]
  · rintro rfl
    rfl

theorem parent_eq_self (h : p.Valid) : parent p k r = r ↔ r = root p k := by
  by_cases hh : r ∈ p.heads
  · have hc := parent_head h k hh
    rw [← head_eq hc.1 hh, hc.2, nodeParent_eq_self k (List.idxOf_lt_length_of_mem hh),
        ← head_eq hh (root_mem h k), root_idx h]
  · have hn : r ≠ root p k := fun he => hh (he ▸ root_mem h k)
    have hc := parent_chain h k hh
    omega

/-- A well-founded order on all ranks. Local ranks first approach their own
head, after which only the inter-node measure is needed. -/
def depth (p : Profile) (k r : Nat) : Nat :=
  if r ∈ p.heads then nodeLevel p.heads.length k (p.heads.idxOf r)
  else p.heads.length + r

theorem depth_le (p : Profile) (k r : Nat) : depth p k r ≤ p.heads.length + r := by
  unfold depth nodeLevel
  split
  · exact Nat.le_trans (binaryLevel_le _ _) (Nat.le_add_right _ _)
  · exact Nat.le_refl _

theorem parent_depth_lt (h : p.Valid) (hn : r ≠ root p k) :
    depth p k (parent p k r) < depth p k r := by
  by_cases hh : r ∈ p.heads
  · have hc := parent_head h k hh
    rw [depth, ite_eq_left hc.1, hc.2, depth, ite_eq_left hh]
    apply nodeLevel_lt (List.idxOf_lt_length_of_mem hh)
    rw [← root_idx h k]
    exact mt (head_eq hh (root_mem h k)).mp hn
  · have hc := parent_chain h k hh
    rw [depth.eq_def p k r, ite_eq_right hh, hc.2]
    have := depth_le p k (r - 1)
    omega

/-! ## Coverage and contribution sets -/

theorem mem_children :
    s ∈ children p k r ↔ s < p.ranks ∧ s ≠ r ∧ parent p k s = r := by
  simp [children]

private theorem route_properties (h : p.Valid) (k : Nat) (hr : r < p.ranks) (t : Nat) :
    (∀ x ∈ route p k r t, x < p.ranks ∧ depth p k x ≤ depth p k r) ∧
    (route p k r t).Nodup ∧
    (root p k ∈ route p k r t ∨ (route p k r t).length = t + 1) := by
  induction t generalizing r with
  | zero => simp [route, hr]
  | succ t ih =>
    rw [route]
    split
    · next he =>
      have := (parent_eq_self h).mp he
      simp [hr, this.symm]
    · next hn =>
      have hd := parent_depth_lt h (mt (parent_eq_self h).mpr hn)
      obtain ⟨hb, hu, hl⟩ := ih (parent_lt h k hr)
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, hu⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hr, Nat.le_refl _⟩
        · exact ⟨(hb x hx).1, Nat.le_trans (hb x hx).2 (Nat.le_of_lt hd)⟩
      · intro hc
        exact (Nat.not_le_of_lt hd) (hb r hc).2
      · rcases hl with hl | hl
        · exact .inl (List.mem_cons_of_mem _ hl)
        · exact .inr (by rw [List.length_cons, hl])

/-- After at most one visit per rank the parent walk must reach its unique root. -/
theorem root_mem_route (h : p.Valid) (k : Nat) (hr : r < p.ranks) :
    root p k ∈ route p k r p.ranks := by
  obtain ⟨hb, hu, hl⟩ := route_properties h k hr p.ranks
  rcases hl with hx | hl
  · exact hx
  have hc := hu.length_le_of_subset (l₂ := List.range p.ranks)
    (fun {_} hm => List.mem_range.mpr (hb _ hm).1)
  rw [List.length_range, hl] at hc
  omega

theorem root_contributions (h : p.Valid) (k : Nat) :
    contributions p k (root p k) = List.range p.ranks := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact decide_eq_true (root_mem_route h k (List.mem_range.mp hx))

theorem broadcast_carries (h : p.Valid) (k r : Nat) :
    (Edge.mk true k r).carries p = List.range p.ranks :=
  root_contributions h k

theorem mem_contributions :
    s ∈ contributions p k r ↔ s < p.ranks ∧ r ∈ route p k s p.ranks := by
  simp [contributions]

private theorem route_self (p : Profile) (k r t : Nat) : r ∈ route p k r t := by
  cases t with
  | zero => simp [route]
  | succ t => rw [route]; split <;> simp

private theorem route_predecessor (h : p.Valid) (hs : s < p.ranks) {t : Nat}
    (hr : r ∈ route p k s t) :
    s = r ∨ ∃ c ∈ children p k r, c ∈ route p k s t := by
  induction t generalizing s with
  | zero => exact .inl (List.mem_singleton.mp hr).symm
  | succ t ih =>
    rw [route] at hr ⊢
    split
    · next he =>
      rw [ite_eq_left he] at hr
      exact .inl (List.mem_singleton.mp hr).symm
    · next hn =>
      rw [ite_eq_right hn] at hr
      rcases List.mem_cons.mp hr with hr | hr
      · exact .inl hr.symm
      rcases ih (parent_lt h k hs) hr with he | ⟨c, hc, hm⟩
      · exact .inr ⟨s, mem_children.mpr ⟨hs, by omega, he⟩, List.mem_cons_self⟩
      · exact .inr ⟨c, hc, List.mem_cons_of_mem _ hm⟩

private theorem route_next (h : p.Valid) {t : Nat}
    (hroot : root p k ∈ route p k s t) (hr : r ∈ route p k s t) :
    parent p k r ∈ route p k s t := by
  induction t generalizing s with
  | zero =>
    have he := (List.mem_singleton.mp hr).trans (List.mem_singleton.mp hroot).symm
    rw [(parent_eq_self h).mpr he]
    exact hr
  | succ t ih =>
    rw [route] at hr hroot ⊢
    split
    · next he =>
      rw [ite_eq_left he] at hr
      rw [List.mem_singleton.mp hr, he]
      simp
    · next hn =>
      rw [ite_eq_right hn] at hr hroot
      have hs : root p k ≠ s := fun he => hn ((parent_eq_self h).mpr he.symm)
      rcases List.mem_cons.mp hr with hr | hr
      · rw [hr]
        exact List.mem_cons_of_mem _ (route_self ..)
      · exact List.mem_cons_of_mem _ (ih ((List.mem_cons.mp hroot).resolve_left hs) hr)

/-- The input at a rank and the contributions arriving from its children
are exactly the terms of its reduction. -/
theorem contributions_split (h : p.Valid) :
    s ∈ contributions p k r ↔
      s < p.ranks ∧ (s = r ∨ ∃ c ∈ children p k r, s ∈ contributions p k c) := by
  rw [mem_contributions]
  constructor
  · rintro ⟨hs, hr⟩
    refine ⟨hs, ?_⟩
    rcases route_predecessor h hs hr with he | ⟨c, hc, hm⟩
    · exact .inl he
    · exact .inr ⟨c, hc, mem_contributions.mpr ⟨hs, hm⟩⟩
  · rintro ⟨hs, rfl | ⟨c, hc, hm⟩⟩
    · exact ⟨hs, route_self ..⟩
    · have hn := route_next h (root_mem_route h k hs) (mem_contributions.mp hm).2
      rw [(mem_children.mp hc).2.2] at hn
      exact ⟨hs, hn⟩

theorem child_depth_lt (h : p.Valid) (hc : i ∈ children p k r) :
    depth p k r < depth p k i := by
  obtain ⟨_, hi, hp⟩ := mem_children.mp hc
  have hn : i ≠ root p k := fun he => hi (((parent_eq_self h).mpr he).symm.trans hp)
  exact hp ▸ parent_depth_lt h hn

theorem self_not_in_child (h : p.Valid) (hc : i ∈ children p k r) :
    r ∉ contributions p k i := by
  intro hm
  obtain ⟨hr, hm⟩ := mem_contributions.mp hm
  exact (Nat.not_le_of_lt (child_depth_lt h hc)) ((route_properties h k hr _).1 _ hm).2

private theorem siblings_on_route (h : p.Valid) (hs : s < p.ranks)
    (hi : i ∈ children p k r) (hj : j ∈ children p k r) {t : Nat}
    (hi' : i ∈ route p k s t) (hj' : j ∈ route p k s t) : i = j := by
  induction t generalizing s with
  | zero => exact (List.mem_singleton.mp hi').trans (List.mem_singleton.mp hj').symm
  | succ t ih =>
    rw [route] at hi' hj'
    by_cases he : parent p k s = s
    · rw [ite_eq_left he] at hi' hj'
      exact (List.mem_singleton.mp hi').trans (List.mem_singleton.mp hj').symm
    rw [ite_eq_right he] at hi' hj'
    have hp := parent_lt h k hs
    have hb := (route_properties h k hp t).1
    rcases List.mem_cons.mp hi' with rfl | hi' <;> rcases List.mem_cons.mp hj' with rfl | hj'
    · rfl
    · have hl := (hb _ hj').2
      rw [(mem_children.mp hi).2.2] at hl
      exact ((Nat.not_le_of_lt (child_depth_lt h hj)) hl).elim
    · have hl := (hb _ hi').2
      rw [(mem_children.mp hj).2.2] at hl
      exact ((Nat.not_le_of_lt (child_depth_lt h hi)) hl).elim
    · exact ih hp hi' hj'

/-- Different children supply disjoint subsets of the participants. -/
theorem contributions_disjoint (h : p.Valid)
    (hi : i ∈ children p k r) (hj : j ∈ children p k r)
    (hi' : s ∈ contributions p k i) (hj' : s ∈ contributions p k j) : i = j :=
  siblings_on_route h (mem_contributions.mp hi').1 hi hj
    (mem_contributions.mp hi').2 (mem_contributions.mp hj').2

/-! ## Directed edges and stage identities -/

variable {e f : Edge}

theorem mem_edges : e ∈ edges p ↔
    e.channel < p.channels ∧ e.child < p.ranks ∧ e.child ≠ root p e.channel := by
  cases e with
  | mk d k r => cases d <;> simp [edges]

theorem edges_nodup (p : Profile) : (edges p).Nodup := by
  unfold edges
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      simp
    · apply List.Pairwise.imp _ (List.pairwise_lt_range.filter _)
      intro a b hab x hx y hy
      simp at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Nat.ne_of_lt hab]
  · apply List.Pairwise.imp _ List.pairwise_lt_range
    intro a b hab x hx y hy
    obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.mp hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Nat.ne_of_lt hab]

private theorem nonroot_count (h : p.Valid) (k : Nat) :
    ((List.range p.ranks).filter fun r => r != root p k).length = p.ranks - 1 := by
  rw [← List.nodup_range.erase_eq_filter, List.length_erase_of_mem (List.mem_range.mpr (root_lt h k)),
      List.length_range]

private theorem sum_const {α : Type} (l : List α) (n : Nat) :
    (l.map fun _ => n).sum = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem edges_length (h : p.Valid) :
    (edges p).length = 2 * (p.ranks - 1) * p.channels := by
  simp only [edges, List.length_flatMap, List.length_cons, List.length_nil, sum_const,
    nonroot_count h, List.length_range]
  rw [Nat.mul_comm p.channels, Nat.mul_comm (p.ranks - 1)]

theorem endpoints (h : p.Valid) (he : e ∈ edges p) :
    e.source p < p.ranks ∧ e.target p < p.ranks ∧ e.source p ≠ e.target p := by
  obtain ⟨_, hc, hn⟩ := mem_edges.mp he
  have hp := parent_lt h e.channel hc
  have hd := mt (parent_eq_self h).mp hn
  unfold Edge.source Edge.target
  split
  · exact ⟨hp, hc, hd⟩
  · exact ⟨hc, hp, Ne.symm hd⟩

theorem step_bounds (h : p.Valid) (he : e ∈ edges p) :
    0 < e.step p ∧ e.step p < p.ranks ∧
    (e.source p + e.step p) % p.ranks = e.target p := by
  obtain ⟨hs, ht, hn⟩ := endpoints h he
  unfold Edge.step
  by_cases hlt : e.target p < e.source p
  · rw [Nat.mod_eq_of_lt (show e.target p + p.ranks - e.source p < p.ranks by omega),
        show e.source p + (e.target p + p.ranks - e.source p) = e.target p + p.ranks by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    omega
  · rw [show e.target p + p.ranks - e.source p = e.target p - e.source p + p.ranks by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show e.target p - e.source p < p.ranks by omega),
        show e.source p + (e.target p - e.source p) = e.target p by omega,
        Nat.mod_eq_of_lt ht]
    omega

/-- The canonical stage key distinguishes siblings even when several sends
share a rank, channel and phase. -/
theorem position_injective (h : p.Valid) (he : e ∈ edges p) (hf : f ∈ edges p)
    (hd : e.down = f.down) (hk : e.channel = f.channel)
    (hs : e.source p = f.source p) (ht : e.step p = f.step p) : e = f := by
  have htgt : e.target p = f.target p := by
    rw [← (step_bounds h he).2.2, ← (step_bounds h hf).2.2, hs, ht]
  cases e with
  | mk d k i =>
    cases f with
    | mk d' k' j =>
      dsimp only at hd hk
      subst d' k'
      cases d
      · exact congrArg (Edge.mk false k) hs
      · exact congrArg (Edge.mk true k) htgt

theorem mem_received : e ∈ received p r ↔
    e ∈ edges p ∧ e.down = true ∧ e.child = r := by
  cases e with
  | mk d k i => cases d <;> simp [received, Edge.target]

theorem rank_result (h : p.Valid) (hk : k < p.channels) (hr : r < p.ranks) :
    (r = root p k ∧ contributions p k r = List.range p.ranks) ∨
    (Edge.mk true k r ∈ received p r ∧ (Edge.mk true k r).carries p = List.range p.ranks) := by
  by_cases hn : r = root p k
  · exact .inl ⟨hn, hn.symm ▸ root_contributions h k⟩
  · exact .inr ⟨mem_received.mpr ⟨mem_edges.mpr ⟨hk, hr, hn⟩, rfl, rfl⟩, broadcast_carries h k r⟩

/-! ## Causality of the release dependencies -/

/-- A topological numbering. Reduction messages precede broadcasts in this
numbering. Edges on other channels need no ordering at runtime. -/
def Edge.order (e : Edge) (p : Profile) : Nat :=
  let base := p.heads.length + p.ranks
  let childLevel := depth p e.channel e.child
  if e.down then base + 1 + childLevel else base - childLevel

theorem child_nonroot (h : p.Valid) (hc : i ∈ children p k r) : i ≠ root p k := by
  obtain ⟨_, hi, hp⟩ := mem_children.mp hc
  exact fun he => hi (((parent_eq_self h).mpr he).symm.trans hp)

/-- Every required predecessor exists, carries this stripe, and ends at the
rank that needs it. Its strictly smaller number rules out cyclic waits. -/
theorem waits_decrease (h : p.Valid) (he : e ∈ edges p) (hf : f ∈ e.waits p) :
    f ∈ edges p ∧ f.channel = e.channel ∧ f.target p = e.source p ∧
    f.order p < e.order p := by
  obtain ⟨hk, hr, hn⟩ := mem_edges.mp he
  rw [Edge.waits] at hf
  split at hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    obtain ⟨hb, _, hp⟩ := mem_children.mp hc
    refine ⟨mem_edges.mpr ⟨hk, hb, child_nonroot h hc⟩, rfl, hp, ?_⟩
    have hd := child_depth_lt h hc
    have hl := depth_le p e.channel c
    simp only [Edge.source] at hd
    simp only [Edge.order, Bool.false_eq_true, ite_false]
    cases hed : e.down <;> simp only [hed, Bool.false_eq_true, ite_true, ite_false] at hd ⊢ <;> omega
  · next hentry =>
    have hdown : e.down = true ∧ e.source p ≠ root p e.channel := by
      simpa [Edge.entry] using hentry
    have hp := parent_depth_lt h hn
    have hs := (endpoints h he).1
    rw [List.mem_singleton.mp hf]
    refine ⟨mem_edges.mpr ⟨hk, hs, hdown.2⟩, rfl, rfl, ?_⟩
    simp only [Edge.order, Edge.source, hdown.1, ite_true]
    omega

def Before (p : Profile) : Edge → Edge → Prop :=
  Relation.TransGen fun a b => b ∈ edges p ∧ a ∈ b.waits p

theorem before_lt (h : p.Valid) (hb : Before p f e) : f.order p < e.order p := by
  induction hb with
  | single hstep => exact (waits_decrease h hstep.1 hstep.2).2.2.2
  | tail _ hstep ih => exact Nat.lt_trans ih (waits_decrease h hstep.1 hstep.2).2.2.2

theorem waits_acyclic (h : p.Valid) (e : Edge) : ¬Before p e e :=
  fun hb => (Nat.lt_irrefl _) (before_lt h hb)

private theorem reduction_to_root {r : Nat} (h : p.Valid) (hk : k < p.channels)
    (hr : r < p.ranks) (hn : r ≠ root p k) (hs : s < p.ranks) (hsn : s ≠ root p k)
    (hsr : parent p k s = root p k) :
    Before p ⟨false, k, r⟩ ⟨true, k, s⟩ := by
  have hc : r ∈ children p k (parent p k r) :=
    mem_children.mpr ⟨hr, Ne.symm (mt (parent_eq_self h).mp hn), rfl⟩
  by_cases he : parent p k r = root p k
  · refine .single ⟨mem_edges.mpr ⟨hk, hs, hsn⟩, ?_⟩
    rw [he] at hc
    simp only [Edge.waits, Edge.entry, Edge.source, hsr, beq_self_eq_true,
               Bool.or_true, ite_true]
    exact List.mem_map.mpr ⟨r, hc, rfl⟩
  · have hprev : Before p ⟨false, k, r⟩ ⟨false, k, parent p k r⟩ :=
      .single ⟨mem_edges.mpr ⟨hk, parent_lt h k hr, he⟩, List.mem_map.mpr ⟨r, hc, rfl⟩⟩
    exact Relation.TransGen.trans hprev (reduction_to_root h hk (parent_lt h k hr) he hs hsn hsr)
termination_by depth p k r
decreasing_by exact parent_depth_lt h hn

/-- Every reduction in a stripe transitively precedes every broadcast in
that stripe, even at a relay in a different subtree. -/
theorem reduction_before_broadcast {s : Nat} (h : p.Valid) (hk : k < p.channels)
    (hr : r < p.ranks) (hn : r ≠ root p k) (hs : s < p.ranks) (hsn : s ≠ root p k) :
    Before p ⟨false, k, r⟩ ⟨true, k, s⟩ := by
  by_cases he : parent p k s = root p k
  · exact reduction_to_root h hk hr hn hs hsn he
  · have hprev := reduction_before_broadcast h hk hr hn (parent_lt h k hs) he
    refine .tail hprev ⟨mem_edges.mpr ⟨hk, hs, hsn⟩, ?_⟩
    simp [Edge.waits, Edge.entry, Edge.source, he]
termination_by depth p k s
decreasing_by exact parent_depth_lt h hsn

/-! ## Byte partition and total directed traffic -/

open CollectiveSpec (block block_tiles block_last)

theorem stripe_bounds (hc : p.channels ≤ p.total) (hk : k < p.channels) :
    0 < (block p.total p.channels k).2 ∧
      (block p.total p.channels k).1 + (block p.total p.channels k).2 ≤ p.total := by
  have hb := Nat.div_pos hc (by omega)
  have hl := Nat.le_trans (Nat.mul_le_mul_right (p.total / p.channels) hk)
    (Nat.mul_div_le p.total p.channels)
  rw [Nat.succ_mul] at hl
  unfold block
  dsimp only
  split <;> omega

theorem stripe_disjoint (hij : i < j) (hj : j < p.channels) :
    (block p.total p.channels i).1 + (block p.total p.channels i).2 ≤
      (block p.total p.channels j).1 := by
  rw [block_tiles _ _ _ (by omega)]
  exact Nat.mul_le_mul_right _ hij

def Covers (p : Profile) (k b : Nat) : Prop :=
  let stripe := block p.total p.channels k
  stripe.1 ≤ b ∧ b < stripe.1 + stripe.2

theorem stripe_unique {b : Nat} (hi : i < p.channels) (hj : j < p.channels)
    (hbi : Covers p i b) (hbj : Covers p j b) : i = j := by
  dsimp only [Covers] at hbi hbj
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := stripe_disjoint h hj
    omega
  · exact h
  · have := stripe_disjoint h hi
    omega

/-- Every declared byte belongs to exactly one active stripe. The final
stripe includes the entire remainder even when it exceeds one base size. -/
theorem stripes_partition (hc : 0 < p.channels) (ht : p.channels ≤ p.total)
    {b : Nat} (hb : b < p.total) :
    ∃ k < p.channels, Covers p k b ∧ ∀ i < p.channels, Covers p i b → i = k := by
  let base := p.total / p.channels
  let k := min (b / base) (p.channels - 1)
  have hk : k < p.channels := by unfold k; omega
  have he : Covers p k b := by
    have hbase : 0 < base := Nat.div_pos ht hc
    have lo := Nat.le_trans (Nat.mul_le_mul_right base (Nat.min_le_left (b / base) (p.channels - 1)))
      (Nat.div_mul_le_self b base)
    change k * base ≤ b at lo
    refine ⟨lo, ?_⟩
    by_cases hl : k = p.channels - 1
    · rw [hl, block_last _ _ hc]
      exact hb
    · rw [block_tiles _ _ _ (by omega)]
      change b < (k + 1) * base
      have hq : k = b / base := by unfold k at *; omega
      rw [hq, Nat.succ_mul, Nat.mul_comm (b / base)]
      have := Nat.div_add_mod b base
      have := Nat.mod_lt b hbase
      omega
  exact ⟨k, hk, he, fun _ hi hbi => stripe_unique hi hk hbi he⟩

theorem stripe_total (hc : 0 < p.channels) :
    ((List.range p.channels).map fun k => (block p.total p.channels k).2).sum = p.total := by
  have hs : List.range p.channels =
      List.range (p.channels - 1) ++ [p.channels - 1] := by
    rw [← List.range_succ, show (p.channels - 1).succ = p.channels by omega]
  have hh : ((List.range (p.channels - 1)).map fun k => (block p.total p.channels k).2) =
      (List.range (p.channels - 1)).map fun _ => p.total / p.channels := by
    apply List.map_congr_left
    intro k hk
    have := List.mem_range.mp hk
    simp only [block, ite_eq_right (show k + 1 ≠ p.channels by omega)]
  rw [hs, List.map_append, List.sum_append, hh, sum_const, List.length_range,
      List.map_singleton, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact block_last _ _ hc

private theorem sum_flat {α : Type} (l : List α) (f : α → List Edge) (g : Edge → Nat) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_append]

private theorem sum_scaled (l : List Nat) (f : Nat → Nat) (n : Nat) :
    (l.map fun i => n * f i).sum = n * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_add]

/-- Count logical message bytes in both directions, excluding retransmissions. -/
theorem traffic_bytes (h : p.Valid) (hc : 0 < p.channels) :
    ((edges p).map fun e => (e.stripe p).2).sum = 2 * (p.ranks - 1) * p.total := by
  simp only [edges, sum_flat, Edge.stripe, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, sum_const, nonroot_count h]
  have hs : ∀ b : Nat, (p.ranks - 1) * (b + b) = 2 * (p.ranks - 1) * b := by
    intro b
    rw [← Nat.two_mul, Nat.mul_left_comm, Nat.mul_assoc]
  simp only [hs]
  rw [sum_scaled, stripe_total hc]

/-! ## Fan-in and reuse of one pair of tables -/

theorem parent_mod (p : Profile) (k r : Nat) : parent p (k % 2) r = parent p k r := by
  simp only [parent, nodeParent, Nat.mod_mod]

theorem children_mod (p : Profile) (k r : Nat) : children p (k % 2) r = children p k r := by
  simp only [children, parent_mod]

private def original (p : Profile) (k r : Nat) : Nat :=
  let i := p.heads.idxOf r
  if k % 2 = 0 then i else unlabel p.heads.length i

private theorem original_lt (k : Nat) (hr : r ∈ p.heads) : original p k r < p.heads.length := by
  have hi := List.idxOf_lt_length_of_mem hr
  unfold original
  dsimp only
  split
  · exact hi
  · exact unlabel_lt hi

private theorem original_injective (hi : i ∈ p.heads) (hj : j ∈ p.heads)
    (he : original p k i = original p k j) : i = j := by
  apply (head_eq hi hj).mp
  dsimp only [original] at he
  split at he
  · exact he
  · rw [← complement_unlabel (List.idxOf_lt_length_of_mem hi), he,
        complement_unlabel (List.idxOf_lt_length_of_mem hj)]

private theorem original_parent (h : p.Valid) (k : Nat) (hr : r ∈ p.heads) :
    original p k (parent p k r) = binaryParent p.heads.length (original p k r) := by
  dsimp only [original]
  rw [(parent_head h k hr).2, nodeParent]
  split
  · rfl
  · exact unlabel_complement (binaryParent_lt (unlabel_lt (List.idxOf_lt_length_of_mem hr)))

private theorem original_nonzero (h : p.Valid) (hi : i ∈ p.heads) (hc : i ∈ children p k r) :
    original p k i ≠ 0 := by
  intro he
  have hn := original_parent h k hi
  rw [(binaryParent_eq_self (original_lt k hi)).mpr he] at hn
  exact child_nonroot h hc ((parent_eq_self h).mp (original_injective (parent_head h k hi).1 hi hn))

/-- Classify inter-node children on the original left or right side.
A rank on the local chain takes the third class. -/
private def side (p : Profile) (k r : Nat) : Nat :=
  if r ∈ p.heads then
    if original p k r < binaryParent p.heads.length (original p k r) then 0 else 1
  else 2

private theorem side_injective (h : p.Valid) (hi : i ∈ children p k r)
    (hj : j ∈ children p k r) (he : side p k i = side p k j) : i = j := by
  have hpi := (mem_children.mp hi).2.2
  have hpj := (mem_children.mp hj).2.2
  unfold side at he
  by_cases hhi : i ∈ p.heads <;> by_cases hhj : j ∈ p.heads
  · apply original_injective (k := k) hhi hhj
    apply binaryParent_side_injective (original_lt k hhi) (original_lt k hhj)
      (original_nonzero h hhi hi) (original_nonzero h hhj hj)
    · rw [← original_parent h k hhi, ← original_parent h k hhj, hpi, hpj]
    · rw [ite_eq_left hhi, ite_eq_left hhj] at he
      split at he <;> split at he <;> omega
  · rw [ite_eq_left hhi, ite_eq_right hhj] at he
    split at he <;> omega
  · rw [ite_eq_right hhi, ite_eq_left hhj] at he
    split at he <;> omega
  · have := parent_chain h k hhi
    have := parent_chain h k hhj
    omega

theorem children_length_le (h : p.Valid) (k r : Nat) : (children p k r).length ≤ 3 := by
  have hs : (children p k r).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hu : ((children p k r).map (side p k)).Nodup := by
    apply List.pairwise_map.mpr
    exact hs.imp_of_mem fun hi hj hn he => (Nat.ne_of_lt hn) (side_injective h hi hj he)
  have hb : (children p k r).map (side p k) ⊆ List.range 3 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range, side]
    repeat' first | split | omega
  simpa using hu.length_le_of_subset hb

end TreeSpec
