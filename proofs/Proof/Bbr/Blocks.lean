import Proof.Bbr.Joined

/-!
# The blocks of an ACK in ascending order

`ascending` of `executor/src/sack/bbr.rs` sorts the blocks and cuts them at SND.UNA and SND.NXT (`ascending_spec`). It neither adds nor
loses an octet. Two blocks can overlap.
-/

namespace BbrProof

open Aeneas Aeneas.Std Result RustTime
open Protocols (success)
open SackProof (blocksOf pair)
open SackSpec (isSacked)

abbrev Cells := Array sack.Range 4#usize

/-! ## One block finds its place -/

theorem four (a : Cells) : a.val.length = 4 := by have := a.property; simp

theorem cell_read (a : Cells) {A B : List sack.Range} {z : sack.Range} (i : Usize) (e : a.val = A ++ z :: B) (hi : i.val = A.length) :
    Array.index_usize a i = ok z := by
  have len := four a
  have lt : i.val < a.val.length := by rw [e]; simp; omega
  obtain ⟨y, run, value⟩ := success (Array.index_usize_spec a i lt)
  rw [run, value]
  congr 1
  simp only [e, hi]
  simp

theorem cell_write (a : Cells) {A B : List sack.Range} {z : sack.Range} (i : Usize) (e : a.val = A ++ z :: B) (hi : i.val = A.length)
    (y : sack.Range) : ∃ a', Array.update a i y = ok a' ∧ a'.val = A ++ y :: B := by
  have len := four a
  have lt : i.val < a.val.length := by rw [e]; simp; omega
  obtain ⟨a', run, value⟩ := success (Array.update_spec a i y lt)
  refine ⟨a', run, ?_⟩
  rw [value, Array.set_val_eq, e, hi]
  simp

/-- The blocks that begin above `x` move up, and `x` gets the place below them. -/
theorem insert_loop_spec (x : sack.Range) : ∀ (n : ℕ) (a : Cells) (p : Usize) (A S T : List sack.Range) (w : sack.Range), A.length = n → p.val = n →
    a.val = A ++ w :: (S ++ T) → (∀ y ∈ S, x.start.val < y.start.val) →
    ∃ (a' : Cells) (p' : Usize) (A' S' : List sack.Range) (w' : sack.Range), sack.bbr.insert_loop a x p = ok (a', x, p') ∧ A' ++ S' = A ++ S ∧
      p'.val = A'.length ∧ a'.val = A' ++ w' :: (S' ++ T) ∧ (∀ y ∈ S', x.start.val < y.start.val) ∧ ∀ y, A'.getLast? = some y → y.start.val ≤ x.start.val := by
  intro n
  have zero : (0#usize : Usize).val = 0 := rfl
  induction n with
  | zero =>
    intro a p A S T w hA hp e above
    have none' : A = [] := List.length_eq_zero_iff.mp hA
    refine ⟨a, p, A, S, w, ?_, rfl, by omega, e, above, by rw [none']; intro y hy; cases hy⟩
    rw [sack.bbr.insert_loop.eq_def, ite_eq_right (show ¬ p > 0#usize from fun c => by have : 0 < p.val := c; omega)]
  | succ n ih =>
    intro a p A S T w hA hp e above
    obtain ⟨A0, z, rfl⟩ : ∃ A0 z, A = A0 ++ [z] := by
      have : A ≠ [] := by intro c; rw [c] at hA; cases hA
      exact ⟨A.dropLast, A.getLast this, (List.dropLast_append_getLast this).symm⟩
    have hA0 : A0.length = n := by simpa using hA
    obtain ⟨i, r1, v1, -⟩ := success (Usize.sub_spec (x := p) (y := 1#usize) (by show 1 ≤ p.val; omega))
    have v1 : i.val = n := by have : (1#usize : Usize).val = 1 := rfl; omega
    have e' : a.val = A0 ++ z :: (w :: (S ++ T)) := by rw [e]; simp
    have r2 := cell_read a i e' (by omega)
    rw [sack.bbr.insert_loop.eq_def, ite_eq_left (show p > 0#usize from (by show 0 < p.val; omega)), r1, bind_ok, r2, bind_ok]
    by_cases c : x.start < z.start
    · have c' : x.start.val < z.start.val := c
      obtain ⟨a1, r3, e1⟩ := cell_write a p e (by omega) z
      have e1' : a1.val = A0 ++ z :: ((z :: S) ++ T) := by rw [e1]; simp
      obtain ⟨a', p', A', S', w', r4, list, place, shape, above', last⟩ := ih a1 i A0 (z :: S) T z hA0 v1 e1' (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact c'
        · exact above y hy)
      exact ⟨a', p', A', S', w', by rw [ite_eq_left c, bind_ok, r3, bind_ok]; exact r4, by rw [list]; simp, place, shape, above', last⟩
    · have c' : ¬ x.start.val < z.start.val := c
      refine ⟨a, p, A0 ++ [z], S, w, by rw [ite_eq_right c], rfl, by simp; omega, e, above, ?_⟩
      intro y hy
      rw [List.getLast?_append] at hy
      simp at hy
      rw [← hy]; omega

/-- The blocks in the first places. -/
def held (b : sack.SackBlocks) : List sack.Range := b.ranges.val.take b.count.val

theorem blocksOf_held (b : sack.SackBlocks) : blocksOf b = (held b).map pair := rfl

theorem insert_spec (b : sack.SackBlocks) (x : sack.Range) (few : b.count.val < 4) (sorted : (held b).Pairwise fun y z => y.start.val ≤ z.start.val) :
    ∃ b', sack.bbr.insert b x = ok b' ∧ b'.count.val = b.count.val + 1 ∧ (held b').Pairwise (fun y z => y.start.val ≤ z.start.val) ∧
      ∀ y, y ∈ held b' ↔ y = x ∨ y ∈ held b := by
  have len := four b.ranges
  obtain ⟨w, T, e⟩ : ∃ w T, b.ranges.val = held b ++ w :: ([] ++ T) := by
    have lt : b.count.val < b.ranges.val.length := by omega
    refine ⟨b.ranges.val[b.count.val], b.ranges.val.drop (b.count.val + 1), ?_⟩
    rw [List.nil_append, ← List.drop_eq_getElem_cons lt]
    exact (List.take_append_drop _ _).symm
  have hlen : (held b).length = b.count.val := by unfold held; rw [List.length_take]; omega
  obtain ⟨a', p', A', S', w', r1, list, place, shape, above, last⟩ := insert_loop_spec x _ b.ranges b.count (held b) [] T w hlen rfl e (by intro y hy; cases hy)
  rw [List.append_nil] at list
  obtain ⟨a2, r2, shape'⟩ := cell_write a' p' shape place x
  obtain ⟨c, r3, v3⟩ := success (Usize.add_spec (x := b.count) (y := 1#usize) (by have : (1#usize : Usize).val = 1 := rfl; scalar_tac))
  have v3 : c.val = b.count.val + 1 := v3
  have total : A'.length + S'.length = b.count.val := by rw [← hlen, ← list, List.length_append]
  have new : held { count := c, ranges := a2 } = A' ++ x :: S' := by
    unfold held
    dsimp only
    rw [v3, shape', ← total, show A' ++ x :: (S' ++ T) = (A' ++ x :: S') ++ T by simp]
    exact List.take_left' (by simp; omega)
  refine ⟨{ count := c, ranges := a2 }, by unfold sack.bbr.insert; simp only [r1, bind_ok, uncurry_apply_pair, r2, r3], v3, ?_, ?_⟩
  · rw [new]
    rw [← list] at sorted
    obtain ⟨p1, p2, p3⟩ := List.pairwise_append.mp sorted
    have low : ∀ y ∈ A', y.start.val ≤ x.start.val := by
      intro y hy
      have some' : A' ≠ [] := List.ne_nil_of_mem hy
      have top := last _ (List.getLast?_eq_some_getLast some')
      rw [← List.dropLast_append_getLast some'] at hy p1
      rcases List.mem_append.mp hy with hy | hy
      · exact ((List.pairwise_append.mp p1).2.2 y hy _ (List.mem_singleton.mpr rfl)).trans top
      · rw [List.mem_singleton.mp hy]; exact top
    refine List.pairwise_append.mpr ⟨p1, List.pairwise_cons.mpr ⟨fun y hy => (above y hy).le, p2⟩, fun y hy z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact low y hy
    · exact p3 y hy z hz
  · intro y
    rw [new, ← list]
    simp only [List.mem_append, List.mem_cons]
    tauto

/-! ## All blocks -/

/-- What `ascending` makes of the blocks `bs`. -/
structure Sorted (una nxt : ℕ) (bs : List SackSpec.Range) (b : sack.SackBlocks) : Prop where
  few : b.count.val ≤ 4
  order : (held b).Pairwise fun y z => y.start.val ≤ z.start.val
  inside : ∀ y ∈ held b, una ≤ y.start.val ∧ y.start.val < y.end.val ∧ y.end.val ≤ nxt
  octets : ∀ x, isSacked (blocksOf b) x ↔ una ≤ x ∧ x < nxt ∧ isSacked bs x

theorem ascending_loop_spec (blocks : sack.SackBlocks) (una nxt : U64) : ∀ (n : ℕ) (i : Usize) (b : sack.SackBlocks),
    n = 4 - i.val → b.count.val ≤ i.val → i.val ≤ 4 → Sorted una.val nxt.val ((blocksOf blocks).take i.val) b →
    ∃ b', sack.bbr.ascending_loop blocks una nxt b i = ok b' ∧ Sorted una.val nxt.val (blocksOf blocks) b' := by
  intro n
  have len := four blocks.ranges
  have max' : sack.MAX_BLOCKS.val = 4 := by simp only [sack.MAX_BLOCKS]; rfl
  have done : ∀ (i : Usize) (b : sack.SackBlocks), (blocks.count.val ≤ i.val ∨ 4 ≤ i.val) → Sorted una.val nxt.val ((blocksOf blocks).take i.val) b →
      Sorted una.val nxt.val (blocksOf blocks) b := by
    intro i b all sorted
    rw [List.take_of_length_le (by rw [blocksOf_held, List.length_map]; unfold held; rw [List.length_take]; omega)] at sorted
    exact sorted
  induction n with
  | zero =>
    intro i b hn few le sorted
    refine ⟨b, ?_, done i b (.inr (by omega)) sorted⟩
    rw [sack.bbr.ascending_loop.eq_def]
    have c : ¬ i < sack.MAX_BLOCKS := fun c => by have : i.val < sack.MAX_BLOCKS.val := c; omega
    simp only [c, ↓reduceIte, ite_self]
  | succ n ih =>
    intro i b hn few le sorted
    rw [sack.bbr.ascending_loop.eq_def]
    by_cases c1 : i < blocks.count
    swap
    · exact ⟨b, by rw [ite_eq_right c1], done i b (.inl (Nat.le_of_not_lt c1)) sorted⟩
    have c1' : i.val < blocks.count.val := c1
    have c2 : i < sack.MAX_BLOCKS := by show i.val < sack.MAX_BLOCKS.val; omega
    have lt : i.val < blocks.ranges.val.length := by omega
    obtain ⟨r, r1, v1⟩ := success (Array.index_usize_spec blocks.ranges i lt)
    obtain ⟨j, r2, v2⟩ := success (Usize.add_spec (x := i) (y := 1#usize) (by have : (1#usize : Usize).val = 1 := rfl; scalar_tac))
    have v2 : j.val = i.val + 1 := v2
    have next : (blocksOf blocks).take j.val = (blocksOf blocks).take i.val ++ [pair r] := by
      have at' : (blocksOf blocks)[i.val]? = some (pair r) := by
        rw [blocksOf_held]
        unfold held
        rw [List.getElem?_map, List.getElem?_take_of_lt c1', List.getElem?_eq_getElem lt, v1]; rfl
      rw [v2, List.take_add_one, at']; rfl
    rw [ite_eq_left c1, ite_eq_left c2, r1, bind_ok]
    simp only [lift, bind_ok]
    have new : ∀ x, isSacked ((blocksOf blocks).take j.val) x ↔ isSacked ((blocksOf blocks).take i.val) x ∨ (r.start.val ≤ x ∧ x < r.end.val) := by
      intro x
      rw [next]
      unfold isSacked
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      rfl
    by_cases c3 : core.cmp.impls.OrdU64.max r.start una < core.cmp.impls.OrdU64.min r.end nxt
    · have c3' : max r.start.val una.val < min r.end.val nxt.val := by rw [← max_word, ← min_word]; exact c3
      obtain ⟨b1, r3, count, order, mem⟩ := insert_spec b ⟨core.cmp.impls.OrdU64.max r.start una, core.cmp.impls.OrdU64.min r.end nxt⟩ (by omega) sorted.order
      rw [ite_eq_left c3, r3, bind_ok, r2, bind_ok]
      refine ih j b1 (by omega) (by omega) (by omega) ⟨by omega, order, ?_, ?_⟩
      · intro y hy
        rcases (mem y).mp hy with rfl | hy
        · dsimp only; rw [max_word, min_word]; omega
        · exact sorted.inside y hy
      · intro x
        rw [new]
        have old := sorted.octets x
        have both : isSacked (blocksOf b1) x ↔ (max r.start.val una.val ≤ x ∧ x < min r.end.val nxt.val) ∨ isSacked (blocksOf b) x := by
          rw [blocksOf_held, blocksOf_held]
          unfold isSacked
          simp only [List.mem_map]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
            rcases (mem y).mp hy with rfl | hy
            · left
              have h : (core.cmp.impls.OrdU64.max r.start una).val ≤ x ∧ x < (core.cmp.impls.OrdU64.min r.end nxt).val := h
              rw [max_word, min_word] at h; exact h
            · exact .inr ⟨_, ⟨y, hy, rfl⟩, h⟩
          · rintro (h | ⟨_, ⟨y, hy, rfl⟩, h⟩)
            · refine ⟨_, ⟨_, (mem _).mpr (.inl rfl), rfl⟩, ?_⟩
              show (core.cmp.impls.OrdU64.max r.start una).val ≤ x ∧ x < (core.cmp.impls.OrdU64.min r.end nxt).val
              rw [max_word, min_word]; exact h
            · exact ⟨_, ⟨y, (mem y).mpr (.inr hy), rfl⟩, h⟩
        rw [both, old]
        constructor
        · rintro (h | h)
          · exact ⟨by omega, by omega, .inr (by omega)⟩
          · exact ⟨h.1, h.2.1, .inl h.2.2⟩
        · rintro ⟨h1, h2, h | h⟩
          · exact .inr ⟨h1, h2, h⟩
          · exact .inl (by omega)
    · have c3' : ¬ max r.start.val una.val < min r.end.val nxt.val := by rw [← max_word, ← min_word]; exact c3
      rw [ite_eq_right c3, bind_ok, r2, bind_ok]
      refine ih j b (by omega) (by omega) (by omega) ⟨sorted.few, sorted.order, sorted.inside, ?_⟩
      intro x
      rw [new, sorted.octets x]
      constructor
      · exact fun h => ⟨h.1, h.2.1, .inl h.2.2⟩
      · rintro ⟨h1, h2, h | h⟩
        · exact ⟨h1, h2, h⟩
        · omega

/-- **The blocks in ascending order, between SND.UNA and SND.NXT.** -/
theorem ascending_spec (blocks : sack.SackBlocks) (una nxt : U64) :
    ∃ b, sack.bbr.ascending blocks una nxt = ok b ∧ Sorted una.val nxt.val (blocksOf blocks) b := by
  obtain ⟨b, run, zero⟩ : ∃ b, sack.SackBlocks.Insts.CoreDefaultDefault.default = ok b ∧ b.count.val = 0 := by
    unfold sack.SackBlocks.Insts.CoreDefaultDefault.default
    obtain ⟨a, run⟩ : ∃ a, core.default.DefaultArray.default 4#usize sack.Range.Insts.CoreDefaultDefault = ok a := by
      simp [core.default.DefaultArray.default, sack.Range.Insts.CoreDefaultDefault, sack.Range.Insts.CoreDefaultDefault.default]
    exact ⟨_, by rw [run, bind_ok], rfl⟩
  have none' : held b = [] := by unfold held; rw [zero]; rfl
  unfold sack.bbr.ascending
  rw [run, bind_ok]
  refine ascending_loop_spec blocks una nxt 4 0#usize b rfl (by rw [zero]; exact Nat.zero_le _) (by decide) ⟨by omega, by rw [none']; exact .nil,
    fun y hy => (by rw [none'] at hy; cases hy), ?_⟩
  intro x
  rw [blocksOf_held, none']
  constructor
  · rintro ⟨_, hy, _⟩; cases hy
  · rintro ⟨-, -, _, hy, _⟩
    have : (blocksOf blocks).take (0#usize : Usize).val = [] := rfl
    rw [this] at hy; cases hy

end BbrProof
