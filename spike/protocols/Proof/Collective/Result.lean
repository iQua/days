import Proof.Collective.Layout

namespace CollectiveProof

open Aeneas Aeneas.Std Result Protocols
open RustCollective.days_executor.image RustCollective.scenario.compile LeanGuard.Days.Collective
open private GroupDecl GroupDecl.hosts GroupDecl.posOf GroupDecl.rankAt GroupDecl.numChannels
  GroupDecl.ringChunk GroupDecl.chunk GroupDecl.totalBytes
  from LeanGuard.Days.CollectiveWitness

/-- The two chunk policies permitted for rings. Only UniformFloor computes a
    flattened owner/channel index. Keep its exact machine bound explicit. -/
def RingPolicy (k : CollectiveKey) (g : GroupDecl) (ch owner : Nat) : Prop :=
  match k.chunk with
  | .EqualRemainderLast => GroupDecl.chunk g = some .equalRemainderLast
  | .UniformFloor => GroupDecl.chunk g = some .uniformFloor ∧
      ch < GroupDecl.numChannels g ∧ owner * GroupDecl.numChannels g + ch ≤ maxU64
  | .Seeded => False

def ownerPos (k : CollectiveKey) (g : GroupDecl) (p : CollectivePhase)
    (ch rank step : Nat) : Nat :=
  stageOwner (algorithm k.algorithm) (phase p) k.flow_count.val (GroupDecl.posOf g ch rank) step

private theorem widen (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have h : x.val < 2 ^ System.Platform.numBits := x.bv.isLt
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  apply Nat.mod_eq_of_lt
  cases System.Platform.numBits_eq with
  | inl h32 => rw [h32] at h; omega
  | inr h64 => rw [h64] at h; exact h

private theorem offset_le_total (total n o c ch : Nat) (ho : o < n) (hc : ch < c) :
    (o * c + ch) * (total / n / c) ≤ total := by
  have hi : o * c + ch < n * c := calc
    _ < o * c + c := Nat.add_lt_add_left hc _
    _ = (o + 1) * c := by rw [Nat.add_mul, one_mul]
    _ ≤ n * c := Nat.mul_le_mul_right _ ho
  calc
    _ ≤ n * c * (total / n / c) := Nat.mul_le_mul_right _ hi.le
    _ = n * (c * (total / n / c)) := Nat.mul_assoc _ _ _
    _ ≤ n * (total / n) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ total := Nat.mul_div_le _ _

theorem ring_chunk_refines (k : CollectiveKey) (l : CollectiveLayout) (g : GroupDecl)
    (p : CollectivePhase) (ch : Usize) (rank : U32) (step total : U64)
    (h : SameLayout l g) (ht : k.traffic.termination = .Bytes total)
    (hv : GroupDecl.totalBytes g = total.val) (hn : (GroupDecl.hosts g).size = k.flow_count.val)
    (hnz : k.flow_count.val ≠ 0) (hsize : k.flow_count.val ≤ 2 ^ 32)
    (hi : HasIndex l.positions ch rank.val)
    (hs : step.val ≤ GroupDecl.posOf g ch.val rank.val + k.flow_count.val)
    (ho : HasIndex l.rings ch (ownerPos k g p ch.val rank.val step.val))
    (hb : GroupDecl.rankAt g ch.val (ownerPos k g p ch.val rank.val step.val) < k.flow_count.val)
    (hp : RingPolicy k g ch.val (GroupDecl.rankAt g ch.val (ownerPos k g p ch.val rank.val step.val))) :
    ∃ off bytes, ring_chunk k l p ch rank step = ok (off, bytes) ∧
      (off.val, bytes.val) =
        GroupDecl.ringChunk g (algorithm k.algorithm) (phase p) ch.val rank.val step.val := by
  obtain ⟨o, eo, vo⟩ := stage_owner_refines k.algorithm p l g ch k.flow_count rank step
    h hnz hsize hi hs ho
  change o.val = GroupDecl.rankAt g ch.val (ownerPos k g p ch.val rank.val step.val) at vo
  rw [← vo] at hb hp
  unfold ownerPos stageOwner at vo
  simp only [ring_chunk, ht, eo, bind_ok, GroupDecl.ringChunk, hv, hn, ← vo]
  unfold RingPolicy at hp
  cases hk : k.chunk with
  | Seeded => rw [hk] at hp; exact False.elim hp
  | EqualRemainderLast =>
    rw [hk] at hp
    change GroupDecl.chunk g = some .equalRemainderLast at hp
    simp only [hp]
    exact chunk_bounds_refines total k.flow_count o hb
  | UniformFloor =>
    rw [hk] at hp
    obtain ⟨hg, hch, hidx⟩ := hp
    obtain ⟨c, ec, vc, hpos⟩ := channels_refines l g h
    rw [← vc] at hch hidx
    let cw := UScalar.cast .U64 c
    let chw := UScalar.cast .U64 ch
    have vcw : cw.val = c.val := widen c
    have vchw : chw.val = ch.val := widen ch
    have hcnz : cw.val ≠ 0 := by omega
    obtain ⟨q, eq, vq⟩ := UScalar.div_spec total (y := k.flow_count) hnz
    obtain ⟨b, eb, vb⟩ := UScalar.div_spec q (y := cw) hcnz
    have hmul : o.val * cw.val ≤ U64.max := by
      rw [vcw, U64.max_eq]
      unfold maxU64 at hidx
      omega
    obtain ⟨base, ebase, vbase⟩ := success (U64.mul_spec hmul)
    have hadd : base.val + chw.val ≤ U64.max := by
      rw [vbase, vcw, vchw, U64.max_eq]
      exact hidx
    obtain ⟨idx, eidx, vidx⟩ := success (U64.add_spec hadd)
    have hprod : idx.val * b.val ≤ U64.max := by
      rw [vidx, vbase, vchw, vb, vq, vcw, U64.max_eq]
      exact (offset_le_total _ _ _ _ _ hb hch).trans (U64.le_max total)
    obtain ⟨off, eoff, voff⟩ := success (U64.mul_spec hprod)
    refine ⟨off, b, ?_, ?_⟩
    · dsimp [cw] at eb ebase
      dsimp [chw] at eidx
      simp only [ec, lift, eq, eb, ebase, eidx, eoff, bind_ok]
    · simp only [hg, voff, vidx, vbase, vchw, vb, vq, vcw, vc]

theorem stages_refine (s : RustCollective.scenario.collective_shapes.CollectiveShape)
    (ranks : U64) (hmin : 2 ≤ ranks.val) (hfit : stepCount s ranks.val ≤ maxU64) :
    ∃ k, s.steps ranks = ok k ∧ k.val = 1 + nonRootStagesPerRank (shape s) ranks.val := by
  have hit := steps_refines s ranks
  rw [ite_eq_left hfit] at hit
  obtain ⟨k, ek, vk⟩ := hit
  refine ⟨k, ek, ?_⟩
  rw [vk]
  cases s <;> simp [stepCount, shape, Algorithm.isRing, Algorithm.phases, nonRootStagesPerRank] <;>
    omega

end CollectiveProof
