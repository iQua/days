import Proof.Collective.Layout

/-! The stage count lowering reserves before expanding, and the producer's ring sizing. -/

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols RustEndpoints CollectiveSpec

private theorem word : U64.max + 1 = 2 ^ 64 := by simp [U64.max_eq]

private theorem max64 : (core.num.U64.MAX).val = U64.max := by
  simp [core.num.U64.MAX, U64.max_eq]; decide

private theorem max32 : (core.num.U32.MAX).val = U32.max := by
  simp [core.num.U32.MAX, U32.max_eq]; decide

/-- `saturating` is the product capped at `u64::MAX`. -/
theorem saturating_spec (a b : U64) :
    ∃ c, scenario.compile.stages.saturating a b = ok c ∧
      c.val = if a.val * b.val ≤ U64.max then a.val * b.val else U64.max := by
  have h := U64.checked_mul_bv_spec a b
  revert h
  cases hm : U64.checked_mul a b with
  | none =>
    intro h
    refine ⟨core.num.U64.MAX, by simp [scenario.compile.stages.saturating, lift, hm], ?_⟩
    have : ¬ a.val * b.val ≤ U64.max := by have := word; omega
    simp only [this, ite_false]; exact max64
  | some z =>
    intro h
    refine ⟨z, by simp [scenario.compile.stages.saturating, lift, hm], ?_⟩
    have : a.val * b.val ≤ U64.max := by have := word; omega
    simp [this, h.2.1]

/-- **The stage count.** For every standard key with the layout `of` builds, `collective_stage_count` is the
number of stages `expand` appends: the spec's stage count, when it fits in `u64`. -/
theorem count_refines (semantic : Key) (layout : Layout) (S : U64) (pairs : List Nat)
    (hstd : (algOf semantic.algorithm).standard = true)
    (hS : semantic.traffic.termination = .Bytes S) (hA : Agrees layout (specOf semantic S.val pairs))
    (hn : semantic.flow_count.val ≤ 2 ^ 31)
    (hP : semantic.algorithm = .AllToAll → layout.pair_bytes.val.map (·.val) = pairs ∧
      layout.pair_bytes.length = semantic.flow_count.val * semantic.flow_count.val)
    (hfit : (stages (specOf semantic S.val pairs)).length ≤ U64.max) :
    ∃ c, scenario.compile.stages.collective_stage_count semantic layout = ok c ∧
      c.val = (stages (specOf semantic S.val pairs)).length := by
  have hS' := total_bytes_eq semantic S hS
  by_cases small : semantic.flow_count.val ≤ 1 ∨ S.val = 0
  · have nst : (specOf semantic S.val pairs).n ≤ 1 ∨ (specOf semantic S.val pairs).total = 0 := by
      simpa [specOf] using small
    refine ⟨0#u64, ?_, by simp [stages, nst]⟩
    rcases small with h | h
    · have : ¬ 1 < semantic.flow_count.val := by omega
      simp [scenario.compile.stages.collective_stage_count, hS', this]
    · have z : S = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using h
      simp [scenario.compile.stages.collective_stage_count, hS', z]
  · have nst : ¬ ((specOf semantic S.val pairs).n ≤ 1 ∨ (specOf semantic S.val pairs).total = 0) := by
      simpa [specOf] using small
    have n1 : 1 < semantic.flow_count.val := by omega
    have n1' : ¬ semantic.flow_count.val ≤ 1 := by omega
    have s0 : ¬ S.val = 0 := by omega
    have s0' : ¬ S = 0#u64 := by intro h; apply s0; rw [h]; rfl
    cases ha : semantic.algorithm with
    | TreeAllReduce | RecursiveAllReduce | RecursiveReduceScatter | RecursiveAllGather | HierarchicalAllReduce | Broadcast | NvlsAllReduce => simp [ha, algOf, Algorithm.standard] at hstd
    | AllToAll =>
      obtain ⟨hPv, hlen⟩ := hP ha
      have nb : semantic.flow_count.val ≤ U32.max := by rw [U32.max_eq]; omega
      have ncast : (UScalar.cast .U32 semantic.flow_count).val = semantic.flow_count.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; simp; omega
      obtain ⟨c, hc, cv⟩ := AllToAllProof.count_refines (alloc.vec.Vec.deref layout.pair_bytes)
        (UScalar.cast .U32 semantic.flow_count) (by
          rw [ncast, ← hlen]; simp [alloc.vec.Vec.deref, Slice.length]) (by rw [ncast]; exact hn)
      have nbr : semantic.flow_count.val ≤ U32.rMax := by
        have := nb; rw [U32.max_eq] at this; unfold U32.rMax; simp; omega
      refine ⟨c, ?_, ?_⟩
      · have nb' : semantic.flow_count ≤ UScalar.cast .U64 core.num.U32.MAX := by
          have : (UScalar.cast .U64 core.num.U32.MAX).val = U32.max := by
            rw [U32.cast_U64_val_eq]; exact max32
          scalar_tac
        simp [scenario.compile.stages.collective_stage_count, hS', ha, n1', s0', lift, massert, nb',
          nbr, hc]
      · rw [cv, ncast]
        have hv : AllToAllProof.vals (alloc.vec.Vec.deref layout.pair_bytes) = pairs := by
          rw [← hPv]; simp [AllToAllProof.vals, alloc.vec.Vec.deref]
        rw [hv, stages, if_neg nst]
        simp only [specOf, ha, algOf]
        rw [pairStages_eq]
        simp only [SeededSpec.stageCount, pairsOf, List.length_flatMap, List.length_map]
    | SendRecv =>
      refine ⟨1#u64, by simp [scenario.compile.stages.collective_stage_count, hS', ha, n1', s0'], ?_⟩
      rw [stages, if_neg nst]; simp [specOf, ha, algOf]
    | RingAllReduce | AllGather | ReduceScatter =>
      obtain ⟨c, hcount, cv⟩ := hA.channels
      have hl := ringStages_length (specOf semantic S.val pairs)
      have hst : stages (specOf semantic S.val pairs) = ringStages (specOf semantic S.val pairs) := by
        rw [stages, if_neg nst]; simp [specOf, ha, algOf]
      rw [hst] at hfit ⊢
      rw [hl] at hfit ⊢
      have ccast : (UScalar.cast .U64 c).val = c.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]; have := c.hBounds
        cases System.Platform.numBits_eq <;> simp_all [UScalar.max] <;> omega
      set p := (algOf semantic.algorithm).phases.length with hp
      have hpv : p = (specOf semantic S.val pairs).algorithm.phases.length := rfl
      have p1 : 1 ≤ p := by rw [hp, ha]; simp [algOf, Algorithm.phases]
      have hc1 : 1 ≤ c.val := by
        rw [cv]; simp only [Collective.c, Collective.rings]; split <;> simp_all
        exact List.length_pos_of_ne_nil (by assumption)
      have hpc : ∃ q, scenario.compile.stages.phase_count semantic.algorithm = ok q ∧
          (UScalar.cast .U64 q).val = p := by
        rw [hp, ha]; simp [scenario.compile.stages.phase_count, algOf, Algorithm.phases]
      obtain ⟨q, hq, qv⟩ := hpc
      have nn : (specOf semantic S.val pairs).n = semantic.flow_count.val := rfl
      rw [nn, ← hpv, ← cv] at hfit
      have big : p * c.val * semantic.flow_count.val * (semantic.flow_count.val - 1) ≤ U64.max := by
        have : p * (c.val * (semantic.flow_count.val * (semantic.flow_count.val - 1))) =
            p * c.val * semantic.flow_count.val * (semantic.flow_count.val - 1) := by ring
        omega
      have b1 : p * c.val ≤ U64.max := by
        have : p * c.val * 1 * 1 ≤ p * c.val * semantic.flow_count.val * (semantic.flow_count.val - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
        simpa using le_trans this big
      have b2 : p * c.val * semantic.flow_count.val ≤ U64.max := by
        have : p * c.val * semantic.flow_count.val * 1 ≤
            p * c.val * semantic.flow_count.val * (semantic.flow_count.val - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        simpa using le_trans this big
      obtain ⟨s1, hs1, s1v⟩ := saturating_spec (UScalar.cast .U64 q) (UScalar.cast .U64 c)
      rw [qv, ccast, if_pos b1] at s1v
      obtain ⟨s2, hs2, s2v⟩ := saturating_spec s1 semantic.flow_count
      rw [s1v, if_pos b2] at s2v
      obtain ⟨nm, hnm, nmv, _⟩ := success (U64.sub_spec (x := semantic.flow_count) (y := 1#u64)
        (by simp; omega))
      obtain ⟨s3, hs3, s3v⟩ := saturating_spec s2 nm
      rw [s2v, nmv, if_pos (by simpa using big)] at s3v
      rw [ha] at hq
      refine ⟨s3, ?_, ?_⟩
      · simp [scenario.compile.stages.collective_stage_count, hS', ha, n1', s0', lift, hq, hcount,
          hs1, hs2, hnm, hs3]
      · rw [s3v, ← hpv, ← cv]; simp only [Nat.mul_assoc]; rfl

/-- The producer's ring step count (`CollectiveShape::steps`) is the spec's. -/
theorem steps_refines (shape : scenario.collective_shapes.CollectiveShape) (n : U64)
    (hn : n.val ≤ 2 ^ 62) :
    ∃ s, scenario.collective_shapes.CollectiveShape.steps shape n = ok s ∧
      s.val = steps (match shape with
        | .AllGather => .allGather
        | .ReduceScatter => .reduceScatter
        | .AllReduce => .allReduce
        | .AllToAll => .allToAll) n.val := by
  have sub : (core.num.U64.saturating_sub n 1#u64).val = n.val - 1 := by
    show (BitVec.ofNat 64 (max 0 (n.val - (1#u64).val))).toNat = n.val - 1
    rw [BitVec.toNat_ofNat]; simp; omega
  cases shape
  · exact ⟨_, rfl, by simp [steps, Algorithm.phases, sub]⟩
  · exact ⟨_, rfl, by simp [steps, Algorithm.phases, sub]⟩
  · obtain ⟨d, hd, dv⟩ := success (UScalar.mul_spec (x := 2#u64)
      (y := core.num.U64.saturating_sub n 1#u64) (by rw [sub]; simp [U64.max_eq]; omega))
    refine ⟨d, by simpa [scenario.collective_shapes.CollectiveShape.steps, lift] using hd, ?_⟩
    rw [dv, sub]; simp [steps, Algorithm.phases]
  · exact ⟨_, rfl, rfl⟩

/-- The producer's message size (`uniform_floor_message_bytes`) is SimAI's: `⌊⌊S/n⌋/c⌋` on a
ring, `⌊S/n⌋` per all-to-all pair, and 0 for no ranks or no channels. -/
theorem uniform_floor_refines (shape : scenario.collective_shapes.CollectiveShape) (S n c : U64) :
    ∃ b, scenario.collective_shapes.uniform_floor_message_bytes shape S n c = ok b ∧
      b.val = if n.val = 0 ∨ c.val = 0 then 0
        else match shape with
          | .AllToAll => S.val / n.val
          | _ => uniform S.val n.val c.val := by
  by_cases hn : n = 0#u64
  · subst hn; exact ⟨0#u64, by simp [scenario.collective_shapes.uniform_floor_message_bytes], by simp⟩
  by_cases hc : c = 0#u64
  · subst hc; exact ⟨0#u64, by simp [scenario.collective_shapes.uniform_floor_message_bytes, hn], by simp⟩
  have n0 : n.val ≠ 0 := fun h => hn (UScalar.eq_of_val_eq (by simpa using h))
  have c0 : c.val ≠ 0 := fun h => hc (UScalar.eq_of_val_eq (by simpa using h))
  obtain ⟨q, hq, qv⟩ := UScalar.div_spec S (y := n) n0
  obtain ⟨m, hm, mv⟩ := UScalar.div_spec q (y := c) c0
  have ring : ∀ sh : scenario.collective_shapes.CollectiveShape,
      sh ≠ .AllToAll → scenario.collective_shapes.uniform_floor_message_bytes sh S n c = ok m := by
    intro sh h
    cases sh <;> simp_all [scenario.collective_shapes.uniform_floor_message_bytes]
  cases shape
  · exact ⟨m, ring _ (by simp), by simp [n0, c0, mv, qv, uniform]⟩
  · exact ⟨m, ring _ (by simp), by simp [n0, c0, mv, qv, uniform]⟩
  · exact ⟨m, ring _ (by simp), by simp [n0, c0, mv, qv, uniform]⟩
  · exact ⟨q, by simp [scenario.collective_shapes.uniform_floor_message_bytes, hn, hc, n0, c0, hq],
      by simp [n0, c0, qv]⟩

end CollectiveProof
