import Proof.Trees.Laws
import Proof.Trees.Funs
import Proof.Words

/-!
# Refinement of the two precomputed tree tables

Each half of the vector first receives its parent fields. A second scan
fills the three child slots in increasing rank order. The loop invariants
describe the actual borrowed head slice and the prefix of the concrete
vector, including entries retained from the first tree.
-/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustTrees TreeSpec

def padded (xs : List Nat) : List Nat :=
  xs ++ List.replicate (3 - xs.length) (2^32 - 1)

structure PairOk (p : Profile) (pair : alloc.vec.Vec trees.Branch) : Prop where
  length : pair.val.length = 2 * p.ranks
  atRank : ∀ (k r : Nat), r < p.ranks → ∃ b,
    pair.val[(k % 2) * p.ranks + r]? = some b ∧
    b.parent.val = parent p k r ∧ b.children.val.map (·.val) = padded (children p k r)

/-! ## The low-bit loop -/

/-- Given an index factored as odd × distance (possibly still even), each
iteration halves the index and doubles the distance. The final displacement
in the input index's own scale determines its parent at every node count. -/
theorem binary_parent_loop_refines (odd distance : U32) (ho : 0 < odd.val)
    (hcap : odd.val * distance.val ≤ U32.max) :
    ∃ a d, trees.binary_parent_loop odd distance = ok (a, d) ∧
      ∃ step : Nat, d.val = step * distance.val ∧ step ≤ odd.val ∧
      ∀ m, odd.val < m → binaryParent m odd.val =
        if a.val % 4 = 1 ∧ odd.val + step < m then odd.val + step else odd.val - step := by
  rw [trees.binary_parent_loop.eq_def]
  obtain ⟨r, hr, rv⟩ := success (U32.rem_spec odd (y := 2#u32) (by decide))
  simp only [hr, bind_ok]
  by_cases he : r = 0#u32
  · have h2 : odd.val % 2 = 0 := by rw [he] at rv; exact rv.symm
    obtain ⟨x, hx, xv⟩ := success (U32.div_spec odd (y := 2#u32) (by decide))
    change x.val = odd.val / 2 at xv
    have hdist : distance.val * 2 ≤ U32.max := by
      rw [Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hcap
    obtain ⟨y, hy, yv⟩ := success (U32.mul_spec (x := distance) (y := 2#u32) hdist)
    change y.val = distance.val * 2 at yv
    have hxy : x.val * y.val ≤ U32.max := by
      rw [yv, Nat.mul_comm distance.val 2, ← Nat.mul_assoc,
          show x.val * 2 = odd.val by omega]
      exact hcap
    obtain ⟨a, d, hloop, s, hd, hs, hm⟩ :=
      binary_parent_loop_refines x y (by omega) hxy
    refine ⟨a, d, by simp only [he, ite_true, hx, hy, bind_ok, hloop], 2*s, ?_, by omega, ?_⟩
    · rw [hd, yv, Nat.mul_comm distance.val, Nat.mul_left_comm s, Nat.mul_assoc]
    · intro m hi
      rw [binaryParent, ite_eq_right (by omega), ite_eq_left h2, ← xv, hm ((m+1)/2) (by omega)]
      split <;> split <;> omega
  · have h2 : odd.val % 2 ≠ 0 := by
      intro hz
      exact he (UScalar.eq_of_val_eq (rv.trans hz))
    refine ⟨odd, distance, by simp only [he, ite_false], 1, by simp, ho, ?_⟩
    intro m _
    rw [binaryParent, ite_eq_right (by omega), ite_eq_right h2]
termination_by odd.val
decreasing_by omega

theorem binary_parent_refines (nodes index : U32) (hi : index.val < nodes.val) :
    ∃ up, trees.binary_parent nodes index = ok up ∧
      up.val = binaryParent nodes.val index.val := by
  by_cases hz : index = 0#u32
  · subst index
    exact ⟨0#u32, by simp [trees.binary_parent], by simp [binaryParent]⟩
  have hn : index.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
  have hN : nodes.val ≤ U32.max := by scalar_tac
  obtain ⟨a, d, hloop, step, hd, hs, hp⟩ :=
    binary_parent_loop_refines index 1#u32 (by omega) (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq, Nat.mul_one] at hd
  obtain ⟨r, hr, rv⟩ := success (U32.rem_spec a (y := 4#u32) (by decide))
  change r.val = a.val % 4 at rv
  obtain ⟨below, hb, bv, _⟩ := success (U32.sub_spec (x := index) (y := d) (by omega))
  simp [trees.binary_parent, hz, hloop, hr, hp _ hi]
  by_cases he : r = 1#u32
  · have ho : a.val % 4 = 1 := by rw [← rv, he]; rfl
    obtain ⟨room, hx, xv, _⟩ := success (U32.sub_spec (x := nodes) (y := index) (by omega))
    simp only [he, ite_true, hx, bind_ok]
    by_cases hlt : d.val < room.val
    · obtain ⟨above, ha, av⟩ := success (U32.add_spec (x := index) (y := d) (by omega))
      exact ⟨above, by rw [ite_eq_left hlt, ha], by rw [ite_eq_left (by omega), av, hd]⟩
    · exact ⟨below, by rw [ite_eq_right hlt, hb], by rw [ite_eq_right (by omega), bv, hd]⟩
  · have ho : a.val % 4 ≠ 1 := fun h => he (UScalar.eq_of_val_eq (rv.trans h))
    exact ⟨below, by rw [ite_eq_right he, hb], by rw [ite_eq_right (by omega), bv, hd]⟩

private theorem rotate_back (nodes index : U32) (hi : index.val < nodes.val)
    (hn : nodes.val % 2 ≠ 0) :
    ∃ original, (if index = 0#u32 then nodes - 1#u32 else index - 1#u32) = ok original ∧
      original.val = unlabel nodes.val index.val := by
  unfold unlabel
  rw [ite_eq_right hn]
  by_cases hz : index = 0#u32
  · obtain ⟨x, hx, xv, _⟩ := success (U32.sub_spec (x := nodes) (y := 1#u32) (by simp; omega))
    rw [ite_eq_left hz, hz]
    exact ⟨x, hx, by rw [Nat.mod_eq_of_lt (by simp; omega)]; simpa using xv⟩
  · have hnz : index.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
    obtain ⟨x, hx, xv, _⟩ := success (U32.sub_spec (x := index) (y := 1#u32) (by simp; omega))
    refine ⟨x, by rw [ite_eq_right hz, hx], ?_⟩
    rw [show index.val + nodes.val - 1 = index.val - 1 + nodes.val by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact xv

theorem node_parent_refines (nodes index : U32) (second : Bool) (hi : index.val < nodes.val) :
    ∃ up, trees.node_parent nodes index second = ok up ∧
      up.val = nodeParent nodes.val (if second then 1 else 0) index.val := by
  cases second with
  | false => exact binary_parent_refines nodes index hi
  | true =>
    obtain ⟨r, hr, rv⟩ := success (U32.rem_spec nodes (y := 2#u32) (by decide))
    change r.val = nodes.val % 2 at rv
    simp only [trees.node_parent, ite_true, hr, bind_ok, nodeParent,
      ite_eq_right (by decide : ¬1 % 2 = 0)]
    by_cases he : r = 0#u32
    · have hm : nodes.val % 2 = 0 := by rw [← rv, he]; rfl
      obtain ⟨last, hl, lv, _⟩ := success (U32.sub_spec (x := nodes) (y := 1#u32) (by simp; omega))
      change last.val = nodes.val - 1 at lv
      obtain ⟨x, hx, xv, _⟩ := success (U32.sub_spec (x := last) (y := index) (by omega))
      have hi' : x.val < nodes.val := by omega
      obtain ⟨y, hy, yv⟩ := binary_parent_refines nodes x hi'
      have hb := binaryParent_lt hi'
      obtain ⟨z, hz, zv, _⟩ := success (U32.sub_spec (x := last) (y := y) (by omega))
      exact ⟨z, by simp only [he, ite_true, hl, hx, hy, hz, bind_ok],
        by simp only [zv, yv, xv, lv, complement, unlabel, hm, ite_true]⟩
    · have hm : nodes.val % 2 ≠ 0 := fun h => he (UScalar.eq_of_val_eq (rv.trans h))
      obtain ⟨x, hx, xv⟩ := rotate_back nodes index hi hm
      have hi' : x.val < nodes.val := xv.symm ▸ unlabel_lt hi
      obtain ⟨y, hy, yv⟩ := binary_parent_refines nodes x hi'
      have hb := binaryParent_lt hi'
      have hN : nodes.val ≤ U32.max := by scalar_tac
      obtain ⟨z, hz, zv⟩ := success (U32.add_spec (x := y) (y := 1#u32) (by simp; omega))
      obtain ⟨up, hu, uv⟩ := success (U32.rem_spec z (y := nodes) (by omega))
      exact ⟨up, by simp only [he, ite_false, hx, hy, hz, hu, bind_ok],
        by simp only [uv, zv, yv, xv, complement, hm, ite_false]; rfl⟩

/-! ## The three child slots -/

private theorem read_slot (v : Array U32 3#usize) (i : Usize) (hi : i.val < 3)
    (xs : List Nat) (hx : v.val.map (·.val) = xs) :
    ∃ x, Array.index_usize v i = ok x ∧ xs[i.val]? = some x.val := by
  have hb : i.val < v.val.length := by simpa using hi
  obtain ⟨x, h, hv⟩ := success (Array.index_usize_spec v i hb)
  refine ⟨x, h, ?_⟩
  rw [← hx, List.getElem?_map, List.getElem?_eq_getElem hb, hv]
  rfl

private theorem occupied {x : U32} {n : Nat} (hx : some n = some x.val)
    (hn : n < 2^32 - 1) : x ≠ core.num.U32.MAX := by
  intro he
  rw [Option.some.inj hx, he] at hn
  exact (Nat.lt_irrefl _) hn

/-- On each incoming edge, the first sentinel follows the children already seen. -/
theorem attach_refines (v : Array U32 3#usize) (child : U32) (xs : List Nat)
    (hl : xs.length < 3) (hb : ∀ i ∈ xs, i < 2^32 - 1)
    (hv : v.val.map (·.val) = padded xs) :
    ∃ w, trees.attach v child = ok (true, w) ∧
      w.val.map (·.val) = padded (xs ++ [child.val]) := by
  obtain ⟨a, ha, av⟩ := read_slot v 0#usize (by decide) _ hv
  cases xs with
  | nil =>
    have he : a = core.num.U32.MAX := UScalar.eq_of_val_eq (Option.some.inj av.symm)
    obtain ⟨_, hu, rfl⟩ := success (Array.update_spec v 0#usize child (by simp))
    refine ⟨v.set 0#usize child, by simp only [trees.attach, ha, he, ite_true, hu, bind_ok], ?_⟩
    rw [Array.set_val_eq, List.map_set, hv]
    rfl
  | cons x xs =>
    have he : a ≠ core.num.U32.MAX := occupied av (hb x List.mem_cons_self)
    obtain ⟨b, hbx, bv⟩ := read_slot v 1#usize (by decide) _ hv
    cases xs with
    | nil =>
      have hf : b = core.num.U32.MAX := UScalar.eq_of_val_eq (Option.some.inj bv.symm)
      obtain ⟨_, hu, rfl⟩ := success (Array.update_spec v 1#usize child (by simp))
      refine ⟨v.set 1#usize child, by
        simp only [trees.attach, ha, he, ite_false, hbx, hf, ite_true, hu, bind_ok], ?_⟩
      rw [Array.set_val_eq, List.map_set, hv]
      rfl
    | cons y xs =>
      have hf : b ≠ core.num.U32.MAX := occupied bv (hb y (by simp))
      have hx : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
      subst xs
      obtain ⟨c, hc, cv⟩ := read_slot v 2#usize (by decide) _ hv
      have hg : c = core.num.U32.MAX := UScalar.eq_of_val_eq (Option.some.inj cv.symm)
      obtain ⟨_, hu, rfl⟩ := success (Array.update_spec v 2#usize child (by simp))
      refine ⟨v.set 2#usize child, by
        simp only [trees.attach, ha, he, ite_false, hbx, hf, hc, hg, ite_true, hu, bind_ok], ?_⟩
      rw [Array.set_val_eq, List.map_set, hv]
      rfl

/-! ## Rank scan and admission -/

variable {p : Profile} {i j n r k : Nat} {ranks : U32} {heads : Slice U32}

private def headAt (p : Profile) (i : Nat) : Nat := p.heads.getD i 0

private theorem headAt_eq (hi : i < p.heads.length) : headAt p i = p.heads[i] := by
  simp only [headAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem headAt_lt (h : p.Valid) (hij : i < j) (hj : j < p.heads.length) :
    headAt p i < headAt p j := by
  rw [headAt_eq (Nat.lt_trans hij hj), headAt_eq hj]
  exact List.pairwise_iff_getElem.mp h.sorted i j _ _ hij

private theorem headAt_mem (hi : i < p.heads.length) : headAt p i ∈ p.heads := by
  rw [headAt_eq hi]
  exact List.getElem_mem hi

/-- These are the checked inputs to the two passes. No ordering assumption is
made on the heads. The scan itself enforces their ordering. -/
private structure Inputs (p : Profile) (ranks : U32) (heads : Slice U32) : Prop where
  size : ranks.val = p.ranks
  values : heads.val.map (·.val) = p.heads
  min : 2 ≤ p.ranks
  cap : p.ranks ≤ U32.max / 2
  count : p.heads.length ≤ p.ranks
  nonempty : 0 < p.heads.length
  first : headAt p 0 = 0

private theorem Inputs.length (h : Inputs p ranks heads) : heads.val.length = p.heads.length := by
  rw [← h.values, List.length_map]

private theorem Inputs.zero (h : Inputs p ranks heads) : 0 ∈ p.heads :=
  h.first ▸ headAt_mem h.nonempty

/-- The first `i` heads have been encountered at strictly increasing ranks
before `r`. For ordered input no head before `r` remains unseen. -/
private structure Cursor (p : Profile) (i r : Nat) : Prop where
  bound : i ≤ p.heads.length
  seen : ∀ j < i, headAt p j < r
  increasing : ∀ a b, a < b → b < i → headAt p a < headAt p b
  unseen : p.Valid → ∀ j, i ≤ j → j < p.heads.length → r ≤ headAt p j

private theorem cursor_start (p : Profile) : Cursor p 0 0 :=
  ⟨Nat.zero_le _, fun _ h => by omega, fun _ _ _ h => by omega, fun _ _ _ _ => Nat.zero_le _⟩

private theorem Cursor.hit (c : Cursor p i r) (hi : i < p.heads.length) (he : headAt p i = r) :
    Cursor p (i+1) (r+1) := by
  refine ⟨hi, ?_, ?_, ?_⟩
  · intro j hj
    by_cases h : j = i
    · rw [h, he]; omega
    · have := c.seen j (by omega)
      omega
  · intro a b hab hb
    by_cases h : b = i
    · rw [h, he]
      exact c.seen a (by omega)
    · exact c.increasing a b hab (by omega)
  · intro hv j hj hj'
    have := headAt_lt hv (show i < j from hj) hj'
    omega

private theorem Cursor.miss (c : Cursor p i r) (hm : i < p.heads.length → headAt p i ≠ r) :
    Cursor p i (r+1) := by
  refine ⟨c.bound, fun j hj => Nat.lt_succ_of_lt (c.seen j hj), c.increasing, ?_⟩
  intro hv j hj hj'
  have hi : i < p.heads.length := by omega
  have := c.unseen hv i (Nat.le_refl _) hi
  have := hm hi
  by_cases he : i = j
  · rw [← he]; omega
  · have := headAt_lt hv (show i < j by omega) hj'
    omega

private theorem Cursor.nonhead (c : Cursor p i (r+1)) (c0 : Cursor p i r) (hv : p.Valid) :
    r ∉ p.heads := by
  intro hr
  have hj := List.idxOf_lt_length_of_mem hr
  have he : headAt p (p.heads.idxOf r) = r := by rw [headAt_eq hj, List.getElem_idxOf hj]
  by_cases h : p.heads.idxOf r < i
  · have := c0.seen _ h
    omega
  · have := c.unseen hv _ (Nat.le_of_not_lt h) hj
    omega

/-- A malformed or out-of-range head cannot be consumed by the scan. -/
private theorem Cursor.finish (c : Cursor p i p.ranks) (hz : 0 ∈ p.heads) :
    i = p.heads.length ↔ p.Valid := by
  constructor
  · rintro he
    refine ⟨List.pairwise_iff_getElem.mpr ?_, hz, ?_⟩
    · intro a b ha hb hab
      rw [← headAt_eq ha, ← headAt_eq hb]
      exact c.increasing a b hab (by omega)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [← headAt_eq hj]
      exact c.seen j (by omega)
  · intro hv
    have := c.bound
    by_cases hi : i < p.heads.length
    · have := c.unseen hv i (Nat.le_refl _) hi
      have := hv.bounded _ (headAt_mem hi)
      omega
    · omega

private theorem Inputs.lookup (h : Inputs p ranks heads) (i : Usize)
    (hi : i.val < p.heads.length) :
    ∃ x, Slice.index_usize heads i = ok x ∧ x.val = headAt p i.val := by
  have hb : i.val < heads.val.length := by rw [h.length]; exact hi
  obtain ⟨x, hx, xv⟩ := success (Slice.index_usize_spec heads i hb)
  refine ⟨x, hx, ?_⟩
  rw [headAt, ← h.values, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hb, xv]
  rfl

private theorem parent_at (h : p.Valid) (k : Nat) (hi : i < p.heads.length)
    (he : headAt p i = r) :
    parent p k r = headAt p (nodeParent p.heads.length k i) := by
  have hr := headAt_mem hi
  have hj := nodeParent_lt k hi
  rw [← he, parent, ite_eq_left hr, headAt_eq hi, h.nodup.idxOf_getElem i hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, headAt_eq hj]
  rfl

private abbrev Branches := alloc.vec.Vec trees.Branch

private def blank (q : U32) : trees.Branch :=
  { parent := q, children := Array.repeat 3#usize core.num.U32.MAX }

private def prefixChildren (p : Profile) (k r seen : Nat) : List Nat :=
  (List.range seen).filter fun child => child != r && parent p k child == r

/-- The first scan increases rows from zero. The second scan increases seen
from zero. For both scans the table before this half is unchanged. -/
private structure Table (p : Profile) (start : List trees.Branch) (k rows seen : Nat)
    (v : Branches) : Prop where
  length : v.val.length = start.length + rows
  keep : ∀ i, i < start.length → v.val[i]? = start[i]?
  atRank : p.Valid → ∀ r, r < rows → ∃ b,
    v.val[start.length + r]? = some b ∧ b.parent.val = parent p k r ∧
      b.children.val.map (·.val) = padded (prefixChildren p k r seen)

variable {start : List trees.Branch} {rows seen : Nat} {v w : Branches}

private theorem Table.init (p : Profile) (k : Nat) (v : Branches) :
    Table p v.val k 0 0 v :=
  ⟨rfl, fun _ _ => rfl, fun _ _ h => by omega⟩

private theorem Table.push (t : Table p start k rows 0 v) (q : U32)
    (hp : p.Valid → q.val = parent p k rows) (hw : w.val = v.val ++ [blank q]) :
    Table p start k (rows+1) 0 w := by
  have hl := t.length
  refine ⟨by simp [hw, hl, Nat.add_assoc], ?_, ?_⟩
  · intro i hi
    rw [hw, List.getElem?_append_left (by omega), t.keep i hi]
  · intro hv r hr
    by_cases he : r = rows
    · subst r
      refine ⟨blank q, ?_, hp hv, rfl⟩
      rw [hw, ← hl, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [hw, List.getElem?_append_left (by omega)]
      exact t.atRank hv r (by omega)

private def half (base : U32) : Nat := if base != 0#u32 then 1 else 0

private theorem Inputs.cast (h : Inputs p ranks heads) (i : Usize)
    (hi : i.val ≤ p.heads.length) : (UScalar.cast .U32 i).val = i.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have := h.cap
  have := h.count
  change i.val < 2^32
  rw [U32.max_eq] at *
  omega

private theorem Inputs.len (h : Inputs p ranks heads) :
    (Slice.len heads).val = p.heads.length := by
  simpa [Slice.len, Slice.length] using h.length

/-- Every iteration emits the parent or the local predecessor. This also
covers bad inputs, where the eventual cursor check rejects the table. -/
private theorem next_parent (h : Inputs p ranks heads) (base : U32) (node : Usize)
    (rank : U32) (hlt : rank < ranks) (c : Cursor p node.val rank.val) :
    ∃ (next : Usize) (q : U32),
      Cursor p next.val (rank.val + 1) ∧ (p.Valid → q.val = parent p (half base) rank.val) ∧
      ∀ (v w : Branches) (r : U32), alloc.vec.Vec.push v (blank q) = ok w →
        rank + 1#u32 = ok r →
        trees.append_loop0 v ranks heads base node rank =
          trees.append_loop0 w ranks heads base next r := by
  have hl := h.len
  by_cases hit : node.val < p.heads.length ∧ headAt p node.val = rank.val
  · obtain ⟨hi, he⟩ := hit
    obtain ⟨x, hx, xv⟩ := h.lookup node hi
    have xe : x = rank := UScalar.eq_of_val_eq (xv.trans he)
    have hn : node < Slice.len heads := by
      change node.val < (Slice.len heads).val
      omega
    have hlen := h.cast (Slice.len heads) (Nat.le_of_eq hl)
    have hnode := h.cast node (Nat.le_of_lt hi)
    obtain ⟨up, hu, uv⟩ := node_parent_refines (UScalar.cast .U32 (Slice.len heads))
      (UScalar.cast .U32 node) (base != 0#u32) (by omega)
    rw [hlen, hl, hnode] at uv
    change up.val = nodeParent p.heads.length (half base) node.val at uv
    have hu' : (UScalar.cast .Usize up).val < p.heads.length := by
      rw [U32.cast_Usize_val_eq, uv]
      exact nodeParent_lt _ hi
    obtain ⟨q, hq, qv⟩ := h.lookup _ hu'
    have hmax : (Slice.len heads).val ≤ Usize.max := by scalar_tac
    obtain ⟨next, hn', nv⟩ := success (Usize.add_spec (x := node) (y := 1#usize) (by simp; omega))
    refine ⟨next, q, by rw [nv]; exact c.hit hi he, ?_, ?_⟩
    · intro hv
      rw [qv, U32.cast_Usize_val_eq, uv, parent_at hv _ hi he]
    · intro v w r hw hr
      unfold blank at hw
      rw [trees.append_loop0.eq_def]
      simp only [ite_eq_left hlt, ite_eq_left hn, hx, xe, ite_true, lift, hu, hn', hq,
        bind_ok, hr]
      simp [hw]
  · have hm : node.val < p.heads.length → headAt p node.val ≠ rank.val :=
      fun hi he => hit ⟨hi, he⟩
    have hp : 0 < rank.val := by
      by_contra hz
      by_cases hi : node.val = 0
      · exact hit (by rw [hi, h.first]; exact ⟨h.nonempty, by omega⟩)
      · have := c.seen 0 (by omega)
        omega
    obtain ⟨q, hq, qv, _⟩ := success (U32.sub_spec (x := rank) (y := 1#u32) (by simp; omega))
    refine ⟨node, q, c.miss hm, ?_, ?_⟩
    · intro hv
      rw [qv, (parent_chain hv _ ((c.miss hm).nonhead c hv)).2]
      rfl
    · intro v w r hw hr
      unfold blank at hw
      rw [trees.append_loop0.eq_def]
      by_cases hn : node < Slice.len heads
      · have hi : node.val < p.heads.length := by rw [← hl]; exact hn
        obtain ⟨x, hx, xv⟩ := h.lookup node hi
        have he : x ≠ rank := fun he => hm hi (by rw [← xv, he])
        simp only [ite_eq_left hlt, ite_eq_left hn, hx, ite_eq_right he, hq, bind_ok, hr]
        simp [hw]
      · simp only [ite_eq_left hlt, ite_eq_right hn, hq, bind_ok, hr]
        simp [hw]

private theorem append_parents (h : Inputs p ranks heads) (base : U32)
    (hcap : start.length ≤ p.ranks) (v : Branches) (node : Usize) (rank : U32)
    (hb : rank.val ≤ p.ranks) (c : Cursor p node.val rank.val)
    (t : Table p start (half base) rank.val 0 v) :
    ∃ w i, trees.append_loop0 v ranks heads base node rank = ok (w, i) ∧
      Cursor p i.val p.ranks ∧ Table p start (half base) p.ranks 0 w := by
  have hs := h.size
  by_cases hlt : rank < ranks
  · have hr : rank.val < p.ranks := by rw [← hs]; exact hlt
    obtain ⟨next, q, c', qp, step⟩ := next_parent h base node rank hlt c
    have := h.cap
    have := t.length
    have hu : U32.max ≤ Usize.max := by scalar_tac
    obtain ⟨w, hw, wv⟩ := success (alloc.vec.Vec.push_spec v (blank q) (by omega))
    obtain ⟨r, hx, rv⟩ := success (U32.add_spec (x := rank) (y := 1#u32) (by simp; omega))
    change r.val = rank.val + 1 at rv
    rw [step _ _ _ hw hx]
    exact append_parents h base hcap w next r (by omega)
      (rv.symm ▸ c') (rv.symm ▸ t.push q qp wv)
  · have hr : rank.val = p.ranks := by
      have : ¬ rank.val < ranks.val := hlt
      omega
    rw [trees.append_loop0.eq_def, ite_eq_right hlt]
    exact ⟨v, node, rfl, hr ▸ c, hr ▸ t⟩
termination_by p.ranks - rank.val
decreasing_by omega

/-! ## Filling incoming child slots -/

private theorem prefix_same (h : seen = r ∨ parent p k seen ≠ r) :
    prefixChildren p k r (seen+1) = prefixChildren p k r seen := by
  rcases h with he | he <;> simp [prefixChildren, List.range_succ, he]

private theorem prefix_next (h : seen ≠ parent p k seen) :
    prefixChildren p k (parent p k seen) (seen+1) =
      prefixChildren p k (parent p k seen) seen ++ [seen] := by
  simp [prefixChildren, List.range_succ, h]

private theorem prefix_length (h : p.Valid) (k r : Nat) (hs : seen ≤ p.ranks) :
    (prefixChildren p k r seen).length ≤ 3 := by
  have ho : (prefixChildren p k r seen).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hu : (prefixChildren p k r seen).Nodup := ho.imp Nat.ne_of_lt
  refine Nat.le_trans (hu.length_le_of_subset ?_) (children_length_le h k r)
  intro x hx
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hx
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp ha) hs), hb⟩

private theorem Table.skip (t : Table p start k rows seen v) (he : seen = parent p k seen) :
    Table p start k rows (seen+1) v := by
  refine ⟨t.length, t.keep, ?_⟩
  intro hv r hr
  rw [prefix_same (show seen = r ∨ parent p k seen ≠ r by omega)]
  exact t.atRank hv r hr

private theorem Table.put (t : Table p start k rows seen v)
    (i : Usize) (hi : i.val = start.length + parent p k seen) (hb : parent p k seen < rows)
    (he : seen ≠ parent p k seen) (b : trees.Branch) (hp : b.parent.val = parent p k (parent p k seen))
    (hc : b.children.val.map (·.val) = padded (prefixChildren p k (parent p k seen) seen ++ [seen])) :
    Table p start k rows (seen+1) (v.set i b) := by
  have hl := t.length
  refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, hl], ?_, ?_⟩
  · intro j hj
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set, ite_eq_right (by omega), t.keep j hj]
  · intro hv r hr
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
    by_cases hx : parent p k seen = r
    · subst r
      rw [ite_eq_left hi, ite_eq_left (by omega), prefix_next he]
      exact ⟨b, rfl, hp, hc⟩
    · rw [ite_eq_right (by omega), prefix_same (Or.inr hx)]
      exact t.atRank hv r hr

private theorem Table.offset (t : Table p start k p.ranks seen v) (h : Inputs p ranks heads)
    (hv : p.Valid) (hcap : start.length ≤ p.ranks) (base r : U32)
    (hb : base.val = start.length) (hr : r.val < p.ranks) :
    ∃ (i : U32) (b : trees.Branch), base + r = ok i ∧
      (UScalar.cast .Usize i).val = start.length + r.val ∧
      (UScalar.cast .Usize i).val < v.val.length ∧
      v.val[(UScalar.cast .Usize i).val]? = some b ∧ b.parent.val = parent p k r.val ∧
      b.children.val.map (·.val) = padded (prefixChildren p k r.val seen) := by
  have := h.cap
  obtain ⟨i, hx, iv⟩ := success (U32.add_spec (x := base) (y := r) (by omega))
  obtain ⟨b, hidx, hp, hc⟩ := t.atRank hv r.val hr
  have hi : (UScalar.cast .Usize i).val = start.length + r.val := by
    rw [U32.cast_Usize_val_eq, iv, hb]
  refine ⟨i, b, hx, hi, by rw [hi, t.length]; omega, by rw [hi, hidx], hp, hc⟩

private theorem index_at (i : Usize) (hi : i.val < v.val.length) {b : trees.Branch}
    (hb : v.val[i.val]? = some b) : alloc.vec.Vec.index_usize v i = ok b := by
  obtain ⟨x, hx, xv⟩ := success (alloc.vec.Vec.index_usize_spec v i hi)
  rw [List.getElem?_eq_getElem hi] at hb
  rw [hx, xv, Option.some.inj hb]

private theorem index_mut_at (i : Usize) (hi : i.val < v.val.length) {b : trees.Branch}
    (hb : v.val[i.val]? = some b) : alloc.vec.Vec.index_mut_usize v i = ok (b, v.set i) := by
  obtain ⟨⟨x, back⟩, hx, xv, hv⟩ := success (alloc.vec.Vec.index_mut_usize_spec v i hi)
  rw [List.getElem?_eq_getElem hi] at hb
  rw [hx, xv, Option.some.inj hb, hv]

private theorem next_child (h : Inputs p ranks heads) (hv : p.Valid)
    (hcap : start.length ≤ p.ranks) (base : U32) (hb : base.val = start.length)
    (child : U32) (hlt : child < ranks) (t : Table p start k p.ranks child.val v) :
    ∃ (w : Branches) (r : U32), trees.append_loop1 v ranks base child = trees.append_loop1 w ranks base r ∧
      r.val = child.val + 1 ∧ Table p start k p.ranks (child.val+1) w := by
  have hc : child.val < p.ranks := by rw [← h.size]; exact hlt
  have hlimit := h.cap
  obtain ⟨i, b, hx, _, ib, idx, bp, _⟩ := t.offset h hv hcap base child hb hc
  have hread := index_at _ ib idx
  obtain ⟨r, hr, rv⟩ := success (U32.add_spec (x := child) (y := 1#u32) (by simp; omega))
  by_cases he : child = b.parent
  · have he' : child.val = parent p k child.val := by rw [← bp, he]
    refine ⟨v, r, ?_, rv, t.skip he'⟩
    rw [trees.append_loop1.eq_def]
    simp only [ite_eq_left hlt, hx, lift, alloc.vec.Vec.index_slice_index, hread, bind_ok, hr]
    simp [he]
  · have he' : child.val ≠ parent p k child.val := by
      rw [← bp]
      exact fun heq => he (UScalar.eq_of_val_eq heq)
    have hp : b.parent.val < p.ranks := by rw [bp]; exact parent_lt hv _ hc
    obtain ⟨j, a, hy, jv, jb, hj, ap, ac⟩ := t.offset h hv hcap base b.parent hb hp
    have hmut := index_mut_at _ jb hj
    rw [bp] at jv hp ap ac
    have hroom : (prefixChildren p k (parent p k child.val) child.val).length < 3 := by
      have hl := prefix_length hv k (parent p k child.val)
        (show child.val+1 ≤ p.ranks from hc)
      rw [prefix_next he', List.length_append, List.length_singleton] at hl
      omega
    have hslots : ∀ i ∈ prefixChildren p k (parent p k child.val) child.val, i < 2^32 - 1 := by
      intro n hn
      have := List.mem_range.mp (List.mem_filter.mp hn).1
      rw [U32.max_eq] at hlimit
      omega
    obtain ⟨xs, ha, hv'⟩ := attach_refines a.children child _ hroom hslots ac
    refine ⟨_, r, ?_, rv, t.put _ jv hp he' { a with children := xs } ap hv'⟩
    rw [trees.append_loop1.eq_def]
    simp only [ite_eq_left hlt, hx, lift, alloc.vec.Vec.index_slice_index, hread, bind_ok, hr,
      hy, alloc.vec.Vec.index_mut_slice_index, hmut]
    simp [he, ha]

private theorem append_children (h : Inputs p ranks heads) (hv : p.Valid)
    (hcap : start.length ≤ p.ranks) (base : U32) (hb : base.val = start.length)
    (v : Branches) (child : U32) (hc : child.val ≤ p.ranks)
    (t : Table p start k p.ranks child.val v) :
    ∃ w, trees.append_loop1 v ranks base child = ok (some w) ∧
      Table p start k p.ranks p.ranks w := by
  have hs := h.size
  by_cases hlt : child < ranks
  · have hlt' : child.val < ranks.val := hlt
    obtain ⟨w, next, step, nv, tw⟩ := next_child h hv hcap base hb child hlt t
    rw [step]
    exact append_children h hv hcap base hb w next (by omega) (nv.symm ▸ tw)
  · have hi : child.val = p.ranks := by
      have : ¬ child.val < ranks.val := hlt
      omega
    rw [trees.append_loop1.eq_def, ite_eq_right hlt]
    exact ⟨v, rfl, hi ▸ t⟩
termination_by p.ranks - child.val
decreasing_by omega

private theorem append_refines (h : Inputs p ranks heads) (base : U32) (v : Branches)
    (hb : base.val = v.val.length) (hcap : v.val.length ≤ p.ranks) :
    (¬ p.Valid → trees.append v ranks heads base = ok none) ∧
    (p.Valid → ∃ w, trees.append v ranks heads base = ok (some w) ∧
      Table p v.val (half base) p.ranks p.ranks w) := by
  obtain ⟨w, i, hscan, c, t⟩ := append_parents h base hcap v 0#usize 0#u32
    (Nat.zero_le _) (cursor_start p) (Table.init p (half base) v)
  have hi : i = Slice.len heads ↔ p.Valid := by
    rw [← c.finish h.zero, ← h.len]
    exact ⟨fun he => by rw [he], UScalar.eq_of_val_eq⟩
  constructor
  · intro hn
    have hi' : i.val ≠ heads.val.length := by rw [h.length]; exact mt (c.finish h.zero).mp hn
    simp [trees.append, hscan, hi']
  · intro hv
    obtain ⟨out, hout, to'⟩ := append_children h hv hcap base hb w 0#u32 (Nat.zero_le _) t
    refine ⟨out, ?_, to'⟩
    simp [trees.append, hscan, hi.mpr hv, hout]

/-! ## Both halves and the admission gates -/

private theorem combine (h : Inputs p ranks heads) (hv : p.Valid)
    (first : Table p [] (half 0#u32) p.ranks p.ranks v)
    (second : Table p v.val (half ranks) p.ranks p.ranks w) :
    PairOk p w := by
  have hl : v.val.length = p.ranks := by simpa using first.length
  have h1 : half ranks = 1 := by
    have hn : ranks ≠ 0#u32 := by
      intro he
      have := h.size
      have := h.min
      rw [he] at *
      simp at *
      omega
    simp [half, hn]
  refine ⟨by rw [second.length, hl, Nat.two_mul], ?_⟩
  intro k r hr
  rw [← parent_mod p k r, ← children_mod p k r]
  by_cases he : k % 2 = 0
  · rw [he, Nat.zero_mul, Nat.zero_add, second.keep r (by omega)]
    have ht := first.atRank hv r hr
    rw [show half 0#u32 = 0 by rfl, List.length_nil, Nat.zero_add] at ht
    exact ht
  · have he' : k % 2 = 1 := by omega
    rw [he', Nat.one_mul]
    have ht := second.atRank hv r hr
    rw [hl, h1] at ht
    exact ht

private theorem pair_build (h : Inputs p ranks heads) (capacity : Usize) :
    let v := alloc.vec.Vec.with_capacity trees.Branch capacity
    let build := do
      let o ← trees.append v ranks heads 0#u32
      match o with
      | none => ok none
      | some first => trees.append first ranks heads ranks
    (¬ p.Valid → build = ok none) ∧
      (p.Valid → ∃ pair, build = ok (some pair) ∧ PairOk p pair) := by
  intro v build
  have he : v.val = [] := rfl
  obtain ⟨no, yes⟩ := append_refines h 0#u32 v (by simp [he]) (by simp [he])
  constructor
  · intro hn
    simp [build, no hn]
  · intro hv
    obtain ⟨first, hfirst, t⟩ := yes hv
    rw [he] at t
    have hl : first.val.length = p.ranks := by simpa using t.length
    obtain ⟨pair, hpair, t'⟩ :=
      (append_refines h ranks first (h.size.trans hl.symm) (Nat.le_of_eq hl)).2 hv
    exact ⟨pair, by simp [build, hfirst, hpair], combine h hv t t'⟩

/-- The rank and head bounds checked by pair. Channels and bytes are checked
separately by fits before the executor requests this table. -/
def PairAdmissible (p : Profile) : Prop :=
  2 ≤ p.ranks ∧ p.ranks ≤ U32.max / 2 ∧ p.Valid

private theorem valid_first (hv : p.Valid) : headAt p 0 = 0 := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv.zero
  rw [← headAt_eq hi] at he
  by_cases hz : i = 0
  · subst i; exact he
  · have := headAt_lt hv (show 0 < i by omega) hi
    omega

private theorem valid_length (hv : p.Valid) : p.heads.length ≤ p.ranks := by
  have hs : p.heads ⊆ List.range p.ranks := fun i hi => List.mem_range.mpr (hv.bounded i hi)
  simpa using hv.nodup.length_le_of_subset hs

private def PairResult (p : Profile) (result : Result (Option Branches)) : Prop :=
  (¬ PairAdmissible p → result = ok none) ∧
    (PairAdmissible p → ∃ pair, result = ok (some pair) ∧ PairOk p pair)

private theorem refused (h : ¬ PairAdmissible p) : PairResult p (ok none) :=
  ⟨fun _ => rfl, fun hp => False.elim (h hp)⟩

/-- Exhaustive result of the extracted pair builder, including unsorted,
duplicate, out-of-range or absent heads. -/
theorem pair_checked (hr : ranks.val = p.ranks) (hh : heads.val.map (·.val) = p.heads) :
    (¬ PairAdmissible p → trees.pair ranks heads = ok none) ∧
      (PairAdmissible p → ∃ pair, trees.pair ranks heads = ok (some pair) ∧ PairOk p pair) := by
  change PairResult p (trees.pair ranks heads)
  rw [trees.pair]
  by_cases hsmall : ranks < 2#u32
  · rw [ite_eq_left hsmall]
    change ranks.val < 2 at hsmall
    exact refused fun hp => by have := hp.1; omega
  obtain ⟨limit, hd, lv⟩ := success (U32.div_spec core.num.U32.MAX (y := 2#u32) (by decide))
  rw [show core.num.U32.MAX.val = U32.max by rw [U32.max_eq]; rfl] at lv
  change limit.val = U32.max / 2 at lv
  simp only [ite_eq_right hsmall, hd, bind_ok]
  by_cases hlarge : ranks > limit
  · rw [ite_eq_left hlarge]
    change limit.val < ranks.val at hlarge
    exact refused fun hp => by have := hp.2.1; omega
  simp only [ite_eq_right hlarge, core.slice.Slice.is_empty, bind_ok]
  have hlen : heads.val.length = p.heads.length := by rw [← hh, List.length_map]
  by_cases hempty : heads.length = 0
  · simp only [decide_eq_true hempty, ite_true]
    change heads.val.length = 0 at hempty
    exact refused fun hp => by have := hp.2.2.nodes; omega
  change heads.val.length ≠ 0 at hempty
  have h0 : (0#usize).val < heads.val.length := Nat.pos_of_ne_zero hempty
  obtain ⟨first, hx, xv⟩ := success (Slice.index_usize_spec heads 0#usize h0)
  have hfirst : first.val = headAt p 0 := by
    rw [headAt, ← hh, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show 0 < heads.val.length from h0), xv]
    rfl
  simp only [decide_eq_false (show heads.length ≠ 0 from hempty),
    Bool.false_eq_true, ite_false, hx, bind_ok]
  by_cases hz : first = 0#u32
  · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ite_false, lift, bind_ok]
    have hl : (Slice.len heads).val = p.heads.length := by
      simpa [Slice.len, Slice.length] using hlen
    have hc := U32.cast_Usize_val_eq ranks
    by_cases hmany : Slice.len heads > UScalar.cast .Usize ranks
    · rw [ite_eq_left hmany]
      change (UScalar.cast .Usize ranks).val < (Slice.len heads).val at hmany
      exact refused fun hp => by have := valid_length hp.2.2; omega
    rw [ite_eq_right hmany]
    change ¬ ranks.val < 2 at hsmall
    change ¬ limit.val < ranks.val at hlarge
    change ¬ (UScalar.cast .Usize ranks).val < (Slice.len heads).val at hmany
    have h : Inputs p ranks heads :=
      ⟨hr, hh, by omega, by omega, by omega, by omega, by rw [← hfirst, hz]; rfl⟩
    have hmax : U32.max ≤ Usize.max := by scalar_tac
    obtain ⟨capacity, hm, _⟩ := success (Usize.mul_spec (x := 2#usize)
      (y := UScalar.cast .Usize ranks) (by simp; omega))
    simp only [hm, bind_ok]
    obtain ⟨no, yes⟩ := pair_build h capacity
    exact ⟨fun hn => no fun hv => hn ⟨h.min, h.cap, hv⟩, fun hp => yes hp.2.2⟩
  · rw [ite_eq_left (show (first != 0#u32) = true by simp [hz])]
    exact refused fun hp => hz (UScalar.eq_of_val_eq (hfirst.trans (valid_first hp.2.2)))

/-- Even the smallest permitted channel count bounds the pair capacity. -/
theorem pair_admissible (hv : p.Valid) (hf : p.fits = true) : PairAdmissible p := by
  simp only [Profile.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨hr, _⟩, hc⟩, _⟩, _⟩, _⟩, hb⟩ := hf
  have := Nat.mul_le_mul_left (2 * (p.ranks - 1)) hc
  exact ⟨hr, by rw [U32.max_eq]; omega, hv⟩

/-- Refinement for any admitted topology and message size. Every rank's
parent and the ordered, sentinel-padded children are read from the actual
two-half vector returned by the Rust builder. -/
theorem pair_refines (hv : p.Valid) (hf : p.fits = true)
    (hr : ranks.val = p.ranks) (hh : heads.val.map (·.val) = p.heads) :
    ∃ pair, trees.pair ranks heads = ok (some pair) ∧ PairOk p pair :=
  (pair_checked hr hh).2 (pair_admissible hv hf)

/-- The head check is exact even for inputs that bypass the topology checks. -/
theorem pair_refuses (hn : ¬ p.Valid) (hr : ranks.val = p.ranks)
    (hh : heads.val.map (·.val) = p.heads) : trees.pair ranks heads = ok none :=
  (pair_checked hr hh).1 fun h => hn h.2.2

end TreeProof
