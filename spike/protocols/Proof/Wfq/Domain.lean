import Proof.Wfq.Vectors

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image

def weights (s : WfqSchedulerState) := s.weights.val.map UScalar.val

def weight (s : WfqSchedulerState) (p : PacketDescriptor) :=
  (weights s).getD (classId s p) 0

def count (s : WfqSchedulerState) (p : PacketDescriptor) :=
  (clockState s).activePackets.getD (classId s p) 0

/-- Only the selected class must have a positive weight and a packet. -/
structure Ready (s : WfqSchedulerState) (p : PacketDescriptor) : Prop where
  finish : s.finish_times.val.length = s.weights.val.length
  active : s.active_packets.val.length = s.weights.val.length
  weighted : 0 < weight s p
  occupied : 0 < count s p

structure Selected (s : WfqSchedulerState) (p : PacketDescriptor) (k : Usize) : Prop where
  pick : scheduler_class p.flow s.weights.len = ok (some k)
  eq : k.val = classId s p
  inWeights : k.val < s.weights.val.length
  inFinishes : k.val < s.finish_times.val.length
  inCounts : k.val < s.active_packets.val.length
  weight : s.weights.val[k.val]'inWeights ≠ 0#u64
  count : s.active_packets.val[k.val]'inCounts ≠ 0#u64

theorem weighted_nonempty (s : WfqSchedulerState) (p : PacketDescriptor)
    (positive : 0 < weight s p) : 0 < s.weights.val.length := by
  by_contra h
  have empty : s.weights.val = [] := List.length_eq_zero_iff.mp (by omega)
  simp [weight, weights, empty] at positive

theorem selected (s : WfqSchedulerState) (p : PacketDescriptor) (ready : Ready s p) :
    ∃ k, Selected s p k := by
  obtain ⟨k, pick, bound, eq⟩ := class_exists s p (weighted_nonempty s p ready.weighted)
  have f := ready.finish
  have a := ready.active
  have acc : k.val < s.active_packets.val.length := by omega
  refine ⟨k, pick, eq, bound, by omega, acc, ?_, ?_⟩
  · have pos := ready.weighted
    simp only [weight, weights, ← eq, read_word s.weights k bound] at pos
    rw [ne_eq, UScalar.eq_equiv]
    exact pos.ne'
  · have pos := ready.occupied
    simp only [count, clockState, ← eq, read_word s.active_packets k acc] at pos
    rw [ne_eq, UScalar.eq_equiv]
    exact pos.ne'

theorem len_eq {T U : Type} (v : alloc.vec.Vec T) (w : alloc.vec.Vec U) :
    (v.len != w.len) = true ↔ v.val.length ≠ w.val.length := by
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]

theorem invalid_state (s : WfqSchedulerState) (p : PacketDescriptor) (time rate node : U64)
    (invalid : ¬Ready s p) :
    wfq_complete s p time rate node = ok (.Err (.InvalidSchedulerState node), s) := by
  have initial := scheduler_class_refines p.flow s.weights.len p.id.val p.size_bytes.val
  split at initial
  · simp only [wfq_complete, initial, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp [core.convert.FromSame.from]
  · obtain ⟨k, pick, bound, eq⟩ := initial
    have size : s.weights.len.val = s.weights.val.length := alloc.vec.Vec.len_val _
    rw [size] at bound eq
    change k.val = classId s p at eq
    simp only [wfq_complete, pick, bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, index s.weights k bound, len_eq]
    split
    · rfl
    · rename_i weighted
      split
      · rfl
      · rename_i finish
        split
        · rfl
        · rename_i active
          have acc : k.val < s.active_packets.val.length := by omega
          rw [index _ _ acc, bind_ok]
          split
          · rfl
          · rename_i occupied
            apply (invalid ⟨by omega, by omega, ?_, ?_⟩).elim
            · rw [UScalar.eq_equiv] at weighted
              simp only [weight, weights, ← eq, read_word s.weights k bound]
              exact Nat.pos_of_ne_zero weighted
            · rw [UScalar.eq_equiv] at occupied
              simp only [count, clockState, ← eq, read_word s.active_packets k acc]
              exact Nat.pos_of_ne_zero occupied

end WfqProof
