import Proof.WfqIdle.Inventory

namespace WfqIdleProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image
open WfqProof LeanGuard.Days LeanGuard.Days.Semantics

theorem weighted_class (s : WfqSchedulerState) (p : PacketDescriptor) (weighted : 0 < weight s p) :
    ∃ k w, scheduler_class p.flow s.weights.len = ok (some k) ∧
      k.val = classId s p ∧ alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64)
        s.weights k = ok w ∧ w.val = weight s p ∧ w ≠ 0#u64 := by
  obtain ⟨k, pick, bound, eq⟩ := class_exists s p (weighted_nonempty s p weighted)
  have value : s.weights.val[k.val].val = weight s p := by
    simp only [weight, weights, ← eq, read_word _ k bound]
  refine ⟨k, _, pick, eq, WfqProof.index _ k bound, value, ?_⟩
  rw [ne_eq, UScalar.eq_equiv, value]
  exact weighted.ne'

/-- These are the translated components used by the enqueue clock branch.
    The enqueue state, arithmetic and insertion position on the right are
    from LeanGuard. No translation of the overall Rust enqueue is assumed. -/
theorem enqueue_components (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate node : U64) (line : Nat) (ts : Table) (waiting : List Packet)
    (monotone : s.last_updated_ns.val ≤ time.val) (weighted : 0 < weight s p)
    (progress : idleFlag s = false → Progress s time rate) :
    ∃ k w b rest out,
      scheduler_class p.flow s.weights.len = ok (some k) ∧ k.val = classId s p ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) s.weights k = ok w ∧
      w.val = weight s p ∧ w ≠ 0#u64 ∧
      testAll ⟨s.active_packets.deref, 0⟩ () = ok (b, rest) ∧ b = idleFlag s ∧
      Wfq.enqueue line rate.val (weights s) (clockState s) k.val p.size_bytes.val time.val =
        .ok (out, startTime s p time rate, finishTime s p time rate) ∧
      (scheduler s ts).enqueue line rate.val time.val (packet p) waiting =
        .ok (.wfq (weights s) out (ts.insert p.id.val (finishTime s p time rate)),
          waiting.findIdx (fun q => finishTime s p time rate < ts.getD q.id 0)) ∧
      (if b then zero_rational = ok out.virtualTime
       else wfq_advance_virtual_time s time rate node =
         ok (.Ok (), {s with virtual_time := out.virtualTime})) := by
  obtain ⟨k, w, pick, eq, read, val, nz⟩ := weighted_class s p weighted
  obtain ⟨rest, test, branch⟩ := clock_components s time rate node monotone progress
  obtain ⟨out, semantic, v, _⟩ := reference_enqueue s p time rate line monotone weighted
  refine ⟨k, w, idleFlag s, rest, out, pick, eq, read, val, nz, test, rfl,
    by rwa [eq], scheduler_enqueue _ _ _ _ _ _ _ _ semantic, ?_⟩
  rwa [v]

/-- A specification of the future Rust search helper. LeanGuard's
    insertion position follows every preceding smaller or tied tag and
    stops at the first strictly larger tag, or at the end. -/
theorem reference_position (ts : Table) (waiting : List Packet) (finish : Rat) :
    ∃ left right, waiting = left ++ right ∧
      waiting.findIdx (fun q => finish < ts.getD q.id 0) = left.length ∧
      (∀ q ∈ left, ts.getD q.id 0 ≤ finish) ∧
      (∀ q, right.head? = some q → finish < ts.getD q.id 0) := by
  induction waiting with
  | nil => exact ⟨[], [], rfl, rfl, by simp, by simp⟩
  | cons p ps ih =>
    by_cases gt : finish < ts.getD p.id 0
    · exact ⟨[], p :: ps, rfl, by simp [List.findIdx_cons, gt], by simp, by simp [gt]⟩
    · obtain ⟨left, right, eq, position, earlierTags, next⟩ := ih
      refine ⟨p :: left, right, by simp [eq], ?_, ?_, next⟩
      · simp [List.findIdx_cons, gt, position]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | tail
        · exact le_of_not_gt gt
        · exact earlierTags q tail

end WfqIdleProof
