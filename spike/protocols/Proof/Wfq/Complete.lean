import Proof.Wfq.Reference
import Proof.Wfq.All

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image

theorem complete_backwards (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate node : U64) (ready : Ready s p) (early : time.val < s.last_updated_ns.val) :
    wfq_complete s p time rate node = ok (.Err (.NonMonotoneWfqTime node s.last_updated_ns time), s) := by
  obtain ⟨k, sel⟩ := selected s p ready
  simp only [wfq_complete, sel.pick, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, index s.weights k sel.inWeights,
    sel.weight, len_eq, ready.finish, ready.active, ne_eq, not_true_eq_false, ite_false,
    index s.active_packets k sel.inCounts, sel.count, advance_backwards s time rate node early,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  simp [core.convert.FromSame.from]

/-- The caller has applied the fluid update when a missing packet tag
    is detected. The timestamp and physical counts are still unchanged. -/
theorem complete_missing (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate node : U64) (ready : Ready s p) (monotone : s.last_updated_ns.val ≤ time.val)
    (progress : Progress s time rate) (uniq : Unique s.packet_finish_times)
    (miss : readTag p.id.val s.packet_finish_times = none) :
    wfq_complete s p time rate node = ok (.Err (.MissingWfqFinishTag node p.id),
      {s with virtual_time := advanceTime s time rate}) := by
  obtain ⟨k, sel⟩ := selected s p ready
  have removed := remove_refines s.packet_finish_times p.id uniq
  rw [miss, miss_unchanged _ _ miss] at removed
  unfold removeTag at removed
  simp only [wfq_complete, sel.pick, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, index s.weights k sel.inWeights,
    sel.weight, len_eq, ready.finish, ready.active, ne_eq, not_true_eq_false, ite_false,
    index s.active_packets k sel.inCounts, sel.count, advance_refines s time rate node monotone progress]
  simp [removed, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

theorem complete_success (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate node : U64) (ready : Ready s p) (monotone : s.last_updated_ns.val ≤ time.val)
    (progress : Progress s time rate) (uniq : Unique s.packet_finish_times)
    (found : readTag p.id.val s.packet_finish_times ≠ none) :
    ∃ out, wfq_complete s p time rate node = ok (.Ok (), out) ∧
      out.weights = s.weights ∧ clockState out = completedClock s p time rate ∧
      out.packet_finish_times = erased p.id.val s.packet_finish_times := by
  obtain ⟨k, sel⟩ := selected s p ready
  obtain ⟨tag, hit⟩ := Option.ne_none_iff_exists'.mp found
  have removed := remove_refines s.packet_finish_times p.id uniq
  rw [hit] at removed
  unfold removeTag at removed
  have current : count s p = (s.active_packets.val[k.val]'sel.inCounts).val := by
    simp only [count, clockState, ← sel.eq, read_word s.active_packets k sel.inCounts]
  obtain ⟨n, dec, val⟩ := decrement _ (current ▸ ready.occupied)
  obtain ⟨rest, test⟩ := all_zero (s.active_packets.set k n)
  have writtenCounts : ((s.active_packets.set k n).val.map UScalar.val) = remainingCounts s p := by
    rw [written, List.map_set, val, ← current, sel.eq]
    rfl
  rw [writtenCounts] at test
  unfold allZero zeroTest at test
  simp only [wfq_complete, sel.pick, bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, index s.weights k sel.inWeights,
    sel.weight, len_eq, ready.finish, ready.active, ne_eq, not_true_eq_false, ite_false,
    index s.active_packets k sel.inCounts, sel.count, advance_refines s time rate node monotone progress]
  simp [-alloc.vec.Vec.index_mut_slice_index, -List.all_eq_true, removed,
    index_mut s.active_packets k sel.inCounts, dec, core.slice.Slice.iter,
    test, zero_value, index_mut s.finish_times k sel.inFinishes]
  split
  · rename_i idle
    refine ⟨_, rfl, rfl, ?_, rfl⟩
    simp only [clockState, writtenCounts]
    rw [completedClock, ite_eq_left idle, written, sel.eq]
  · rename_i busy
    refine ⟨_, rfl, rfl, ?_, rfl⟩
    simp only [clockState, writtenCounts]
    rw [completedClock, ite_eq_right busy]

end WfqProof
