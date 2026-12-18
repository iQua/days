import Proof.Stage.Progress
import Proof.Words

namespace StageProof

open Aeneas Aeneas.Std Result Protocols
open RustStage.image RustStage.validate
open LeanGuard.Days.Collective LeanGuard.Days.CollectiveEventLog

def algorithm : CollectiveAlgorithm → Algorithm
  | .AllGather => .allGather
  | .ReduceScatter => .reduceScatter
  | .RingAllReduce => .ringAllReduce
  | .AllToAll => .allToAll
  | .SendRecv => .sendRecv

def phase : CollectivePhase → Phase
  | .AllGather => .allGather
  | .ReduceScatter => .reduceScatter
  | .AllToAll => .allToAll
  | .SendRecv => .sendRecv

theorem validate_ring_refines (a : CollectiveAlgorithm) :
    is_ring_algorithm a = ok (algorithm a).isRing := by
  cases a <;> rfl

private theorem last_step (step n : U32) :
    (match U32.checked_add step 1#u32 with
      | none => ok false
      | some x => if x = n then ok true else ok false) =
    ok (decide (step.val + 1 = n.val)) := by
  have h := U32.checked_add_bv_spec step 1#u32
  cases e : U32.checked_add step 1#u32 with
  | none =>
    rw [e, U32.max_eq] at h
    have hn := U32.le_max n
    have hv : (1#u32).val = 1 := rfl
    change 4294967295 < step.val + (1#u32).val at h
    simp [show step.val + 1 ≠ n.val from by omega]
  | some x =>
    rw [e] at h
    have hv : x.val = step.val + 1 := h.2.1
    simp only [UScalar.eq_equiv, hv]
    split <;> simp [*]

theorem completion_refines (s : CollectiveStageIdentity) (r : Row)
    (ha : r.algorithm = some (algorithm s.algorithm))
    (hp : r.collectivePhase = some (phase s.phase))
    (ht : r.stageKind.isTransport = true)
    (hs : r.step = s.step.val) (hn : r.groupSize = s.group_size.val) :
    is_completion_stage s = ok (isCompletion r) := by
  simp only [isCompletion, ha, hp, hs, hn, ht, Bool.true_and]
  cases h₁ : s.algorithm <;> cases h₂ : s.phase <;>
    simp only [is_completion_stage, h₁, h₂, algorithm, phase, Algorithm.lastPhase,
      bind_ok, lift, ite_true] <;>
    first | rfl | exact last_step s.step s.group_size

theorem previous_rank_refines (rank n : U32) :
    ∃ prev, previous_rank rank n = ok prev ∧
      prev.val = if rank.val = 0 then n.val - 1 else rank.val - 1 := by
  simp only [previous_rank, UScalar.eq_equiv, show (0#u32).val = 0 from rfl]
  split
  · refine ⟨_, rfl, ?_⟩
    have := U32.le_max n
    simp only [core.num.U32.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat,
      UScalarTy.U32_numBits_eq, Nat.zero_max]
    exact Nat.mod_eq_of_lt (by omega)
  · rename_i hn
    have hsub : (1#u32).val ≤ rank.val := Nat.pos_of_ne_zero hn
    obtain ⟨prev, ep, vp, _⟩ := success (U32.sub_spec hsub)
    exact ⟨prev, ep, vp⟩

/-- On a rank-order ring the previous rank's message targets this rank. -/
theorem previous_target_refines (rank n : U32) (h : rank.val < n.val) :
    ∃ prev, previous_rank rank n = ok prev ∧
      ∀ (r : Row) (a : Algorithm), a.isRing = true → r.algorithm = some a →
        r.channelPolicy = some .ringNext → r.rank = prev.val → r.groupSize = n.val →
        targetRank r = some rank.val := by
  obtain ⟨prev, ep, vp⟩ := previous_rank_refines rank n
  refine ⟨prev, ep, ?_⟩
  intro r a hring ha hc hr hn
  have he : (prev.val + 1) % n.val = rank.val := by
    rw [vp]
    split
    · rename_i hz
      rw [show n.val - 1 + 1 = n.val by omega, Nat.mod_self, hz]
    · rw [show rank.val - 1 + 1 = rank.val by omega, Nat.mod_eq_of_lt h]
  cases a <;> simp [Algorithm.isRing, targetRank, ha, hc, hr, hn, he] at hring ⊢

end StageProof
