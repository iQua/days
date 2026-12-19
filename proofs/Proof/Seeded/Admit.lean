import Proof.Seeded.Model

/-! Admission of a seeded all-to-all and its routed bytes. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

@[simp] private theorem params_experts (p : seeded_matrix.SeededAllToAll) :
    (params p).experts = p.experts.val := rfl
@[simp] private theorem params_topk (p : seeded_matrix.SeededAllToAll) :
    (params p).topk = p.topk.val := rfl
@[simp] private theorem params_tokens (p : seeded_matrix.SeededAllToAll) :
    (params p).tokens = p.tokens.val := rfl
@[simp] private theorem params_skew (p : seeded_matrix.SeededAllToAll) :
    (params p).skew = skewOf p.skew := rfl

theorem u64_max_word : U64.max + 1 = word := by
  rw [U64.max, U64.numBits]
  rfl

/-- `checked_mul` returns the exact product below `2^64`, otherwise nothing. -/
theorem checked_mul_word (x y : U64) :
    (word ≤ x.val * y.val ∧ U64.checked_mul x y = none) ∨
      (x.val * y.val < word ∧ ∃ z, U64.checked_mul x y = some z ∧ z.val = x.val * y.val) := by
  have h := U64.checked_mul_bv_spec x y
  have m := u64_max_word
  revert h
  cases U64.checked_mul x y with
  | none => intro h; left; exact ⟨by omega, rfl⟩
  | some z => intro h; right; exact ⟨by omega, z, rfl, h.2.1⟩

/-- `checked_add` returns the exact sum below `2^64`, otherwise nothing. -/
theorem checked_add_word (x y : U64) :
    (word ≤ x.val + y.val ∧ U64.checked_add x y = none) ∨
      (x.val + y.val < word ∧ ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val) := by
  have h := U64.checked_add_bv_spec x y
  have m := u64_max_word
  revert h
  cases U64.checked_add x y with
  | none => intro h; left; exact ⟨by omega, rfl⟩
  | some z => intro h; right; exact ⟨by omega, z, rfl, h.2.1⟩

theorem admit_zipf_scale : ∃ z, seeded_matrix.ZIPF_SCALE = ok z ∧ z.val = zipfScale := by
  unfold seeded_matrix.ZIPF_SCALE
  obtain ⟨z, hz, hv, _⟩ := success (U64.ShiftLeft_IScalar_spec 1#u64 40#i32 (by decide) (by decide))
  refine ⟨z, hz, ?_⟩
  rw [hv]
  simp [zipfScale, U64.size, U64.numBits]

/-- `routed_bytes_per_source` is `tokens x topk x bytes_per_copy` below `2^64`. -/
theorem routed_refines (self : seeded_matrix.SeededAllToAll) :
    ∃ o, seeded_matrix.SeededAllToAll.routed_bytes_per_source self = ok o ∧
      o.map (·.val) = routed (params self) := by
  simp only [seeded_matrix.SeededAllToAll.routed_bytes_per_source, lift, bind_ok, routed, params]
  rcases checked_mul_word self.tokens self.topk with ⟨big, hn⟩ | ⟨small, c, hs, cv⟩
  · refine ⟨none, by simp [hn], ?_⟩
    simp [big]
  · rw [hs]
    rcases checked_mul_word c self.bytes_per_copy with ⟨big2, none2⟩ | ⟨small2, z, some2, zv⟩
    · refine ⟨none, by simp [none2], ?_⟩
      rw [cv] at big2
      simp [big2]
    · refine ⟨some z, by simp [some2], ?_⟩
      rw [cv] at small2 zv
      have : ¬ word ≤ self.tokens.val * self.topk.val := by omega
      have : ¬ word ≤ self.tokens.val * self.topk.val * self.bytes_per_copy.val := by omega
      simp [*]

/-- The specification's refusal of a Rust admission result. -/
def refusal : core.result.Result Unit seeded_matrix.Inadmissible → Option Refusal
  | .Ok _ => none
  | .Err .Experts => some .experts
  | .Err .Choices => some .choices
  | .Err .Size => some .size

/-- Admission refuses for the same first reason as the specification. -/
theorem admission_refines (self : seeded_matrix.SeededAllToAll) (ranks total : U64) :
    ∃ res, seeded_matrix.SeededAllToAll.admission self ranks total = ok res ∧
      refusal res = SeededSpec.admission (params self) ranks.val total.val := by
  obtain ⟨o, ho, ov⟩ := routed_refines self
  simp only [seeded_matrix.SeededAllToAll.admission, SeededSpec.admission, params_experts, params_topk,
    core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_ok, ho]
  by_cases e : self.experts = 0#u64
  · have : self.experts.val = 0 := by rw [e]; rfl
    simp [e, refusal]
  · have ne : self.experts.val ≠ 0 := fun h => e (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp only [e, ↓reduceIte, ne, decide_false, Bool.false_or]
    by_cases m : self.experts.val % ranks.val = 0
    · simp only [m, beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
      by_cases c : self.topk > self.experts
      · have : self.experts.val < self.topk.val := c
        simp [c, this, refusal]
      · have : ¬ self.experts.val < self.topk.val := c
        simp only [c, ↓reduceIte, this]
        cases o with
        | none =>
          simp only [Option.map_none] at ov
          rw [← ov]
          simp [refusal]
        | some b =>
          simp only [Option.map_some] at ov
          by_cases eq : b = total
          · rw [← ov]
            simp [eq, refusal]
          · have : b.val ≠ total.val := fun h => eq (UScalar.eq_of_val_eq h)
            rw [← ov]
            simp [eq, refusal, this]
    · simp [m, refusal]

/-- The matrix's own feasibility check is the specification's `admissible`. -/
theorem samples_refines (self : seeded_matrix.SeededAllToAll) (ranks : U64) :
    ∃ b, seeded_matrix.SeededAllToAll.samples self ranks = ok b ∧
      b = admissible (params self) ranks.val := by
  obtain ⟨z, hz, zv⟩ := admit_zipf_scale
  simp only [seeded_matrix.SeededAllToAll.samples, admissible, params_experts, params_topk,
    params_tokens, params_skew, hz, bind_ok, core.num.U64.is_multiple_of, UScalar.is_multiple_of]
  have e0 : self.experts = 0#u64 ↔ self.experts.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have r0 : ranks = 0#u64 ↔ ranks.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have t0 : self.tokens = 0#u64 ↔ self.tokens.val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  have le : self.topk ≤ self.experts ↔ self.topk.val ≤ self.experts.val := Iff.rfl
  have gt : self.topk > z ↔ zipfScale < self.topk.val := by rw [← zv]; exact Iff.rfl
  cases sk : self.skew <;>
    simp only [bne_iff_ne, ne_eq, r0, e0, t0, le, gt, skewOf] <;>
    by_cases a : ranks.val = 0 <;> by_cases b : self.experts.val = 0 <;>
    by_cases c : self.topk.val ≤ self.experts.val <;> by_cases d : zipfScale < self.topk.val <;>
    by_cases f : self.tokens.val = 0 <;> simp [a, b, c, d, f, Nat.pos_iff_ne_zero]

end SeededProof
