import Proof.Seeded.Token
import Proof.Seeded.Shuffle

/-! The setup of `dispatch_counts`: index conversions, the identity order, the
interval buffer, the stream keys and the positive-weight support. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

theorem setup_usize_pow : 2 ^ UScalarTy.Usize.numBits = Usize.max + 1 := by
  have h1 : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.pow_pos (by decide)
  rw [Usize.max_def, Usize.numBits_def]
  omega

theorem setup_usize_le_u64 : Usize.max ≤ U64.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

/-- `index` converts exactly the values within the platform's index range. -/
theorem index_refines (v : U64) :
    (v.val ≤ Usize.max → ∃ i, seeded_matrix.index v = ok (.Ok i) ∧ i.val = v.val) ∧
    (Usize.max < v.val → seeded_matrix.index v = ok (.Err ())) := by
  have hidx : (UScalar.cast .Usize v).val = v.val % (Usize.max + 1) := by
    rw [UScalar.cast_val_eq, setup_usize_pow]
  have hlt : (UScalar.cast .Usize v).val ≤ Usize.max := by
    rw [hidx]; have := Nat.mod_lt v.val (show 0 < Usize.max + 1 by omega); omega
  have hback : (UScalar.cast .U64 (UScalar.cast .Usize v)).val = (UScalar.cast .Usize v).val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have := setup_usize_le_u64
    have : U64.max + 1 = 2 ^ UScalarTy.U64.numBits := by simp [U64.max_eq]
    omega
  constructor
  · intro hv
    have keep : (UScalar.cast .Usize v).val = v.val := by
      rw [hidx]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨UScalar.cast .Usize v, ?_, keep⟩
    have : UScalar.cast .U64 (UScalar.cast .Usize v) = v := by
      apply UScalar.eq_of_val_eq; rw [hback, keep]
    simp [seeded_matrix.index, lift, this]
  · intro hv
    have : UScalar.cast .U64 (UScalar.cast .Usize v) ≠ v := by
      intro h
      have := congrArg UScalar.val h
      rw [hback] at this
      omega
    simp [seeded_matrix.index, lift, this]

/-- The identity order: the loop pushes `expert, …, experts - 1`. -/
theorem push_range (experts : U64) (order : alloc.vec.Vec U64) (expert : U64)
    (hstart : vals order.val = List.range expert.val) (hle : expert.val ≤ experts.val)
    (fits : experts.val ≤ Usize.max) :
    ∃ out, seeded_matrix.SeededAllToAll.dispatch_counts_loop0 experts order expert = ok out ∧
      vals out.val = List.range experts.val := by
  rw [seeded_matrix.SeededAllToAll.dispatch_counts_loop0.eq_def]
  by_cases h : expert < experts
  · simp only [h, ↓reduceIte]
    have hlen : order.val.length = expert.val := by
      have := congrArg List.length hstart
      simpa [vals] using this
    have hlt : expert.val < experts.val := by scalar_tac
    obtain ⟨o1, push, ho1⟩ := success (alloc.vec.Vec.push_spec order expert (by omega))
    obtain ⟨e1, add, he1⟩ := success (U64.add_spec (x := expert) (y := 1#u64) (by scalar_tac))
    have he1' : e1.val = expert.val + 1 := by rw [he1]; simp
    obtain ⟨out, run, hout⟩ := push_range experts o1 e1
      (by rw [ho1, he1', List.range_succ, ← hstart]; simp [vals]) (by omega) fits
    exact ⟨out, by rw [push, bind_ok, add, bind_ok, run], hout⟩
  · have : expert.val = experts.val := by scalar_tac
    simp only [h, ↓reduceIte]
    exact ⟨order, rfl, by rw [hstart, this]⟩
termination_by experts.val - expert.val
decreasing_by scalar_tac

/-- The interval buffer: `n` zero intervals. -/
theorem resize_pairs (v : alloc.vec.Vec (U64 × U64)) (n : Usize) (empty : v.length = 0) :
    ∃ w, alloc.vec.Vec.resize (core.clone.CloneTuple2 core.clone.CloneU64 core.clone.CloneU64) v n
      (0#u64, 0#u64) = ok w ∧ w.length = n.val := by
  obtain ⟨w, hw, wv⟩ := success (alloc.vec.Vec.resize_spec
    (core.clone.CloneTuple2 core.clone.CloneU64 core.clone.CloneU64) v n (0#u64, 0#u64)
    (by simp [core.clone.CloneTuple2.clone]))
  have nil : v.val = [] := List.eq_nil_of_length_eq_zero empty
  exact ⟨w, hw, by simp [wv, nil]⟩

/-- The stream key of `(seed, matrix, group)`. -/
theorem key_refines (self : seeded_matrix.SeededAllToAll) :
    ∃ k, (do
      let i ← splitmix.mix self.seed
      let i1 ← lift (i ^^^ self.matrix)
      let i2 ← splitmix.mix i1
      let i3 ← lift (i2 ^^^ self.group)
      splitmix.mix i3 : Result U64) = ok k ∧ k.val = key (params self) := by
  obtain ⟨a, ha, av⟩ := mix_refines self.seed
  obtain ⟨b, hb, bv⟩ := mix_refines (a ^^^ self.matrix)
  obtain ⟨k, hk, kv⟩ := mix_refines (b ^^^ self.group)
  refine ⟨k, by simp only [lift, bind_ok, ha, hb, hk], ?_⟩
  rw [kv, UScalar.val_xor, bv, UScalar.val_xor, av]
  rfl

/-- A derived stream seed: the mixer of the key and a constant. -/
theorem seed_refines (k : U64) (c : U64) :
    ∃ s, splitmix.mix (k ^^^ c) = ok s ∧ s.val = mix (k.val ^^^ c.val) := by
  obtain ⟨s, hs, sv⟩ := mix_refines (k ^^^ c)
  exact ⟨s, hs, by rw [sv, UScalar.val_xor]⟩

theorem setup_range_map_get (l : List Nat) : (List.range l.length).map (fun e => l[e]!) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact getElem!_pos l i h2

theorem setup_count_lt (c : Nat) : ∀ n, (List.range n).countP (fun r => decide (r < c)) = min n c := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : n < c
    · simp [h]; omega
    · simp [h]; omega

/-- Under admission a token's choices fit within the experts of positive weight. -/
theorem positive_weights (p : Params) (n : Nat) (h : admissible p n = true) (ht : p.tokens ≠ 0) :
    p.topk ≤ positiveCount (weights p) := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  obtain ⟨⟨⟨⟨_, _⟩, hk⟩, _⟩, hz⟩ := h
  have count : positiveCount (weights p) =
      (List.range p.experts).countP (fun r => decide (0 < weight p.skew r)) := by
    unfold positiveCount
    rw [← List.countP_eq_length_filter]
    have lift : (List.range (weights p).length).countP (fun e => decide (0 < (weights p)[e]!)) =
        ((List.range (weights p).length).map (fun e => (weights p)[e]!)).countP
          (fun w => decide (0 < w)) := by
      rw [List.countP_map]; rfl
    rw [lift, setup_range_map_get, weights, List.countP_map]
    exact (shuffle_perm _ _).countP_eq _
  rw [count]
  cases hs : p.skew with
  | uniform =>
    simp only [weight, Nat.lt_one_iff, decide_true, List.countP_true,
      List.length_range]
    exact hk
  | zipf1 =>
    have : ∀ r, decide (0 < weight .zipf1 r) = decide (r < zipfScale) := by
      intro r
      simp only [weight, decide_eq_decide, Nat.div_pos_iff]
      constructor
      · intro ⟨_, h2⟩; omega
      · intro h2; exact ⟨by omega, by omega⟩
    simp only [this, setup_count_lt]
    rw [hs] at hz
    have : p.topk ≤ zipfScale := by simpa [ht] using hz
    omega

end SeededProof
