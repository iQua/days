import Proof.Trees.Admission
import Proof.Trees.Pair

/-! Importing a restart retains the same stripe count, byte intervals and join arities.
The common index checks distinct positions, predecessor identities and progress separately. -/

namespace TreeProof

open Aeneas Aeneas.Std Result Protocols RustTrees TreeSpec

theorem stripe_refines (S : U64) (c k : U32) (off b : U64) (hk : k.val < c.val) :
    trees.stripe S c k off b =
      ok (decide ((off.val, b.val) = CollectiveSpec.block S.val c.val k.val)) := by
  obtain ⟨q, hq, qv⟩ := UScalar.div_spec S (y := UScalar.cast .U64 c) (by rw [widen]; omega)
  rw [widen] at qv
  have prod : k.val * q.val ≤ S.val := by
    rw [qv]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hk)) (Nat.mul_div_le _ _)
  obtain ⟨x, hx, xv⟩ := success (UScalar.mul_spec (x := q) (y := UScalar.cast .U64 k)
    (by rw [widen, Nat.mul_comm]; scalar_tac))
  rw [widen, Nat.mul_comm] at xv
  obtain ⟨i, hi, iv⟩ := success (UScalar.add_spec (x := k) (y := 1#u32) (by scalar_tac))
  simp at iv
  obtain ⟨y, hy, yv, _⟩ := success (UScalar.sub_spec (x := S) (y := x) (by omega))
  have last : i = c ↔ k.val + 1 = c.val := by rw [UScalar.eq_equiv, iv]
  simp only [trees.stripe, lift, bind_ok, hq, hx, hi, last, CollectiveSpec.block]
  split <;> simp only [hy, bind_ok, UScalar.eq_equiv, Prod.mk.injEq, yv, xv, qv] <;>
    split <;> simp_all

/-- The summary reads precisely the channel counts bound to a single identity. -/
structure SummaryOk {T : Type} (ops : validate.partitions.Summary T) (s : T)
    (counts : List (Nat × Nat)) : Prop where
  size : ∃ c, ops.channels s = ok c ∧ c.val = counts.length
  contiguous : ops.contiguous s = ok (decide (counts.map Prod.fst = List.range counts.length))
  countsEq : ∀ m, ops.every_channel s m = ok (counts.all fun x => x.2 == m.val)

def validCounts (n total : Nat) (counts : List (Nat × Nat)) : Bool :=
  Profile.fits ⟨n, [], counts.length, total⟩ &&
    counts.map Prod.fst == List.range counts.length &&
    counts.all fun x => x.2 == 2 * (n - 1)

theorem judge_refines {T : Type} (ops : validate.partitions.Summary T) (n : U32)
    (total : U64) (s : T) (counts : List (Nat × Nat)) (summary : SummaryOk ops s counts) :
    ∃ res, validate.trees.judge ops n total s = ok res ∧
      res.map (·.val) = if validCounts n.val total.val counts then some counts.length else none := by
  obtain ⟨c, hc, cv⟩ := summary.size
  by_cases big : c > UScalar.cast .U64 core.num.U32.MAX
  · have out : 2^32 ≤ counts.length := by
      change (UScalar.cast .U64 core.num.U32.MAX).val < c.val at big
      rw [widen, max32] at big; omega
    have bad : Profile.fits ⟨n.val, [], counts.length, total.val⟩ = false := by
      apply Bool.eq_false_iff.mpr
      intro hf
      have : counts.length < 2^32 := (bounds hf).2.2.2.2.2.2.2
      omega
    exact ⟨none, by simp only [validate.trees.judge, hc, lift, bind_ok, big, ↓reduceIte],
      by simp [validCounts, bad]⟩
  · have small : c.val < 2^32 := by
      change ¬ (UScalar.cast .U64 core.num.U32.MAX).val < c.val at big
      rw [widen, max32] at big; omega
    let ch := UScalar.cast .U32 c
    have chv : ch.val = counts.length :=
      (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ small).trans cv
    have hf := fits_refines (UScalar.cast .U64 n) ch total []
    rw [widen, chv] at hf
    unfold ch at hf chv
    simp only [validate.trees.judge, hc, lift, bind_ok, big, ↓reduceIte, hf]
    cases h : Profile.fits ⟨n.val, [], counts.length, total.val⟩ with
    | false => exact ⟨none, rfl, by simp [validCounts, h]⟩
    | true =>
      have two : 2 ≤ n.val := (bounds h).1
      obtain ⟨x, hx, xv, _⟩ := success (UScalar.sub_spec (x := UScalar.cast .U64 n)
        (y := 1#u64) (by rw [widen]; scalar_tac))
      rw [widen] at xv
      obtain ⟨m, hm, mv⟩ := success (UScalar.mul_spec (x := 2#u64) (y := x) (by scalar_tac))
      simp [xv] at mv
      simp only [ite_true, summary.contiguous, bind_ok, hx, hm, summary.countsEq, mv]
      by_cases hseq : counts.map Prod.fst = List.range counts.length
      · cases he : counts.all (fun x => x.2 == 2 * (n.val - 1)) with
        | true =>
          refine ⟨some (UScalar.cast .U32 c), by simp [hseq], ?_⟩
          simp only [validCounts, h, he, Bool.and_true, Bool.true_and, beq_iff_eq,
            hseq, ↓reduceIte, Option.map_some, chv]
        | false =>
          exact ⟨none, by simp [hseq], by simp only [validCounts, he, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Option.map_none]⟩
      · exact ⟨none, by simp [hseq], by simp [validCounts, hseq]⟩

private theorem slot (a : Std.Array U32 3#usize) (i : Usize) (hi : i.val < 3)
    (xs : List Nat) (hx : a.val.map (·.val) = padded xs) (hb : ∀ x ∈ xs, x < 2^32-1) :
    ∃ x, Array.index_usize a i = ok x ∧ (x = core.num.U32.MAX ↔ xs.length ≤ i.val) := by
  have hl : i.val < a.val.length := by simpa using hi
  obtain ⟨x, h, hv⟩ := success (Array.index_usize_spec a i hl)
  have entry : (padded xs)[i.val]? = some x.val := by
    rw [← hx, List.getElem?_map, List.getElem?_eq_getElem hl, hv]; rfl
  refine ⟨x, h, ?_⟩
  unfold padded at entry
  rw [UScalar.eq_equiv, max32]
  by_cases valid : i.val < xs.length
  · rw [List.getElem?_append_left valid, List.getElem?_eq_getElem valid] at entry
    have := hb xs[i.val] (List.getElem_mem valid)
    rw [Option.some.inj entry] at this
    omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by simp; omega),
        List.getElem_replicate] at entry
    exact ⟨fun _ => by omega, fun _ => (Option.some.inj entry).symm⟩

set_option maxHeartbeats 800000 in
/-- At an indexed tree position, the validator accepts exactly the number
of distinct same-channel deliveries prescribed by the dependencies. Relays
also exclude external waits. -/
theorem join_refines {p : Profile} (hv : p.Valid) (hf : p.fits = true)
    (e : Edge) (b : trees.Branch) (r inputs : U32) (external : Bool)
    (hr : r.val = e.source p) (hp : b.parent.val = parent p e.channel (e.source p))
    (hchildren : b.children.val.map (·.val) = padded (children p e.channel (e.source p))) :
    validate.trees.join b r e.down inputs external =
      ok (decide (inputs.val = (e.waits p).length ∧ (e.entry p = true ∨ external = false))) := by
  let xs := children p e.channel (e.source p)
  have max : xs.length ≤ 3 := children_length_le hv _ _
  have small : ∀ x ∈ xs, x < 2^32-1 := by
    intro x hx
    have := (mem_children.mp hx).1
    have := (bounds hf).2.2.2.2.2.2.1
    omega
  obtain ⟨u, hu, uv⟩ := slot b.children 0#usize (by decide) xs hchildren small
  obtain ⟨v, hv', vv⟩ := slot b.children 1#usize (by decide) xs hchildren small
  obtain ⟨w, hw, wv⟩ := slot b.children 2#usize (by decide) xs hchildren small
  have nonroot : b.parent ≠ r ↔ e.source p ≠ root p e.channel := by
    rw [ne_eq, UScalar.eq_equiv, hp, hr, parent_eq_self hv]
  by_cases hg : e.entry p = true
  · have cond : e.down = true → b.parent = r := by
      intro hd
      exact of_not_not (fun bad => nonroot.mp bad (by simpa [Edge.entry,hd] using hg))
    have len : (e.waits p).length = xs.length := by simp [Edge.waits, hg, xs]
    have arity : xs.length = 0 ∨ xs.length = 1 ∨ xs.length = 2 ∨ xs.length = 3 := by omega
    rw [len]
    cases hd : e.down
    · simp only [validate.trees.join, Bool.false_eq_true, ↓reduceIte, hu, bind_ok, uv, vv,
        wv, hv', hw, hg]
      rcases arity with h|h|h|h <;> simp [h, UScalar.eq_equiv]
    · have eq := cond hd
      simp only [validate.trees.join, eq, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, hu, bind_ok, uv, vv, wv, hv', hw, hg]
      rcases arity with h|h|h|h <;> simp [h, UScalar.eq_equiv]
  · obtain ⟨hd,hn⟩ : e.down = true ∧ e.source p ≠ root p e.channel := by
      simpa [Edge.entry] using hg
    have ne := nonroot.mpr hn
    have len : (e.waits p).length = 1 := by simp [Edge.waits, hg]
    rw [hd, len]
    simp only [validate.trees.join, ite_true, bne_iff_ne, ite_eq_left ne]
    cases external <;> by_cases h : inputs = 1#u32 <;> simp [h, hg]
    simpa [UScalar.eq_equiv] using h

end TreeProof
