import Proof.Words
import Proof.Collective.Funs
import LeanGuard.Days.CollectiveWitness
import Batteries.Tactic.OpenPrivate

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols
open RustCollective.days_executor.image RustCollective.scenario.collective_shapes
open RustCollective.scenario.compile LeanGuard.Days.Collective
open private ringPhases from LeanGuard.Days.CollectiveWitness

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

def shape : CollectiveShape → Algorithm
  | .AllGather => .allGather
  | .ReduceScatter => .reduceScatter
  | .AllReduce => .ringAllReduce
  | .AllToAll => .allToAll

theorem is_ring_refines (a : CollectiveAlgorithm) :
    is_ring_algorithm a = ok (algorithm a).isRing := by
  cases a <;> rfl

theorem owner_offset_refines (a : CollectiveAlgorithm) (p : CollectivePhase) :
    ∃ r, owner_offset a p = ok r ∧ r.val = ownerOffset (algorithm a) (phase p) := by
  cases a <;> cases p <;> exact ⟨_, rfl, rfl⟩

theorem ring_phases_refines (a : CollectiveAlgorithm) :
    ∃ ps, ring_phases a = ok ps ∧ ps.val.map phase = ringPhases (algorithm a) := by
  cases a <;> exact ⟨_, rfl, rfl⟩

/-- Channels must be positive in a lowered ring. Both workload adapters pass
    one for all-to-all. Also specify the Rust guard for a zero count. -/
theorem uniform_floor_refines (s : CollectiveShape) (total ranks channels : U64) :
    ∃ b, uniform_floor_message_bytes s total ranks channels = ok b ∧
      b.val = if channels.val = 0 then 0
        else uniformFloorBytes (shape s) total.val ranks.val channels.val := by
  simp only [uniform_floor_message_bytes, UScalar.eq_equiv, show (0#u64).val = 0 from rfl]
  by_cases hc : channels.val = 0
  · simp [hc]
  rw [ite_eq_right hc]
  by_cases hn : ranks.val = 0
  · cases s <;> simp [shape, uniformFloorBytes, hn]
  obtain ⟨q, eq, vq⟩ := UScalar.div_spec total (y := ranks) hn
  obtain ⟨b, eb, vb⟩ := UScalar.div_spec q (y := channels) hc
  cases s <;> simp [hn, hc, eq, eb, vb, vq, shape, uniformFloorBytes]

/-- One independent all-to-all exchange, or one traversal per ring phase. -/
def stepCount (s : CollectiveShape) (n : Nat) : Nat :=
  if (shape s).isRing then (shape s).phases * (n - 1) else 1

theorem steps_refines (s : CollectiveShape) (ranks : U64) :
    if stepCount s ranks.val ≤ maxU64 then
      ∃ k, s.steps ranks = ok k ∧ k.val = stepCount s ranks.val
    else s.steps ranks = fail .integerOverflow := by
  let d := core.num.U64.saturating_sub ranks 1#u64
  have vd : d.val = ranks.val - 1 := by
    have := U64.le_max ranks
    simp only [d, core.num.U64.saturating_sub, UScalar.saturating_sub,
      UScalar.val, BitVec.toNat_ofNat, UScalarTy.U64_numBits_eq, Nat.zero_max]
    exact Nat.mod_eq_of_lt (by omega)
  have hd : ranks.val - 1 ≤ maxU64 := vd ▸ U64.le_max d
  cases s with
  | AllToAll => exact ⟨1#u64, rfl, rfl⟩
  | AllGather | ReduceScatter =>
    simp only [stepCount, shape, Algorithm.isRing, Algorithm.phases, ↓reduceIte,
      one_mul, hd]
    exact ⟨d, rfl, vd⟩
  | AllReduce =>
    simp only [CollectiveShape.steps, lift, bind_ok]
    change if 2 * (ranks.val - 1) ≤ maxU64 then
      ∃ k, (2#u64 * d : Result U64) = ok k ∧ k.val = 2 * (ranks.val - 1)
      else (2#u64 * d : Result U64) = fail .integerOverflow
    split
    · rename_i h
      rw [← vd] at h ⊢
      exact success (U64.mul_spec (x := 2#u64) (y := d) (by rw [U64.max_eq]; exact h))
    · rename_i h
      change UScalar.tryMk .U64 (2 * d.val) = _
      have hfail : ¬ UScalar.check_bounds .U64 (2 * d.val) := by
        rw [UScalar.check_bounds_eq_inBounds, vd]
        change ¬ 2 * (ranks.val - 1) < 2 ^ 64
        unfold maxU64 at h
        omega
      simp only [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_right hfail, ofOption]

theorem chunk_bounds_refines (total n owner : U64) (ho : owner.val < n.val) :
    ∃ off bytes, collective_chunk_bounds total n owner = ok (off, bytes) ∧
      (off.val, bytes.val) = chunkBounds total.val n.val owner.val := by
  have hn : n.val ≠ 0 := by omega
  obtain ⟨q, eq, vq⟩ := UScalar.div_spec total (y := n) hn
  have hprod : owner.val * q.val ≤ total.val := by
    rw [vq]
    exact (Nat.mul_le_mul_right _ ho.le).trans (Nat.mul_div_le _ _)
  have hmul : owner.val * q.val ≤ U64.max := by
    rw [U64.max_eq]
    exact hprod.trans (U64.le_max total)
  obtain ⟨off, eo, vo⟩ := success (U64.mul_spec hmul)
  have hnext : owner.val + (1#u64).val ≤ U64.max := by
    rw [U64.max_eq]
    exact Nat.le_trans ho (U64.le_max n)
  obtain ⟨next, en, vn⟩ := success (U64.add_spec hnext)
  have hsub : off.val ≤ total.val := vo ▸ hprod
  obtain ⟨rem, er, vr, _⟩ := success (U64.sub_spec hsub)
  simp only [collective_chunk_bounds, eq, eo, en, bind_ok, UScalar.eq_equiv, vn,
    show (1#u64).val = 1 from rfl, chunkBounds]
  split <;> simp [er, vr, vo, vq]

end CollectiveProof
