import Proof.WfqIdle.Enqueue

namespace WfqIdleProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image
open WfqProof LeanGuard.Days LeanGuard.Days.MechanismEventLog

theorem idle_counts (s : WfqSchedulerState) (configured : Configured s) :
    idleFlag s = true ↔
      ∀ i < s.weights.val.length, (clockState s).activePackets.getD i 0 = 0 := by
  have length : (clockState s).activePackets.length = s.weights.val.length := by
    simp [clockState, configured.active]
  rw [idleFlag, List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro all i bound
    rw [List.getD_eq_getElem _ _ (length ▸ bound : i < (clockState s).activePackets.length)]
    exact all _ (List.getElem_mem _)
  · intro indexed x hx
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [← List.getD_eq_getElem _ 0 h]
    exact indexed i (by omega)

theorem idle_no_flows (s : WfqSchedulerState) (q : WfqLog.QueueReplay)
    (configured : Configured s) (physical : Physical s q) :
    idleFlag s = true ↔ heldFlows q = [] := by
  rw [idle_counts _ configured]
  constructor
  · intro all
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro f hf
    let i := f % s.weights.val.length
    have bound : i < s.weights.val.length := Nat.mod_lt _ configured.nonempty
    have zero : heldCount q s.weights.val.length i = 0 :=
      (physical.counts _ bound).symm.trans (all _ bound)
    have positive : 0 < heldCount q s.weights.val.length i :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true rfl⟩)
    exact positive.ne' zero
  · intro empty i bound
    rw [physical.counts _ bound]
    simp [heldCount, empty]

theorem idle_empty (s : WfqSchedulerState) (q : WfqLog.QueueReplay)
    (configured : Configured s) (physical : Physical s q) :
    idleFlag s = true ↔ q.inService = none ∧ q.waiting.isEmpty := by
  rw [idle_no_flows s q configured physical]
  have empty : q.waiting.toList = [] ↔ q.waiting.isEmpty := by
    rw [← Std.HashMap.isEmpty_toList]
    cases q.waiting.toList <;> simp
  simp [heldFlows, empty]

/-- The generated closure as used by Iterator::all decides the empty
    inventory condition even if some fluid finish times remain live. -/
theorem inventory_test (s : WfqSchedulerState) (q : WfqLog.QueueReplay)
    (configured : Configured s) (physical : Physical s q) :
    ∃ b rest, testAll ⟨s.active_packets.deref, 0⟩ () = ok (b, rest) ∧
      (b = true ↔ q.inService = none ∧ q.waiting.isEmpty) := by
  obtain ⟨rest, run⟩ := enqueue_all s
  exact ⟨idleFlag s, rest, run, idle_empty s q configured physical⟩

end WfqIdleProof
