import Proof.Wfq.Physical

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image
open LeanGuard.Days LeanGuard.Days.MechanismEventLog

/-- One completion, its actual recorder call and the corresponding
    LeanGuard row. The row projection carries the selection's finish,
    as the CSV writer does. Serialization and global row order are separate. -/
theorem certificate_refines (s : WfqSchedulerState) (p : PacketDescriptor)
    (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64)
    (line : Nat) (ts : Table) (q : WfqLog.QueueReplay) (tag : WfqLog.Tagged)
    (monitors : Std.HashMap (Nat × Nat) Bool) (replay : WfqLog.Replay)
    (cfg : Configured s) (same : Related s ts) (physical : Physical s q)
    (serving : Serving q p tag key.time_ns)
    (lookup : replay.queues[(node.val, slot.val)]? = some q)
    (phase : key.phase.val = 1) (link : 0 < rate.val) (rateEq : q.rateBps = rate.val)
    (monotone : s.last_updated_ns.val ≤ key.time_ns.val) :
    ts.get? p.id.val = some tag.finish ∧
    ∃ out, let record := observed key node slot rate out p
      wfq_complete s p key.time_ns rate node = ok (.Ok (), out) ∧
      wfq_record .Complete key node slot rate out p none none
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (.Wfq record) ∧
      (scheduler s ts).complete line rate.val key.time_ns.val (packet p) =
        .ok (scheduler out (ts.erase p.id.val)) ∧
      WfqLog.checkRow monitors replay (completionRow record (clockState s) tag.finish q.pfcMonitor line) =
        .ok {replay with queues := replay.queues.insert (node.val, slot.val) (retired q out p)} ∧
      Configured out ∧ Related out (ts.erase p.id.val) ∧ Physical out (retired q out p) := by
  obtain ⟨ready, hit⟩ := serving_present s q p tag key.time_ns cfg physical serving
  have surface : ts.get? p.id.val = some tag.finish := (same.tags _).symm.trans hit
  have progress : Progress s key.time_ns rate := .inr (.inl link)
  obtain ⟨out, run, ws, clock, tags⟩ :=
    complete_success s p key.time_ns rate node ready monotone progress same.unique (by simp [hit])
  obtain ⟨other, run', model, related, preservation⟩ :=
    complete_refines s p key.time_ns rate node line ts same ready monotone progress (by rw [surface]; exact Option.some_ne_none _)
  rw [run] at run'
  have equal : out = other := by simpa using run'
  subst other
  have valid := preservation cfg
  refine ⟨surface, out, run, record_complete _ _ _ _ _ _, model, ?_, valid, related,
    physical_after s out q p tag key.time_ns rate cfg physical serving ws clock tags⟩
  let r := row s out p key node slot rate q tag line
  have nodeEq : r.nodeId = node.val := rfl
  have slotEq : r.queueId = slot.val := widen_val slot
  have weightEq : q.weights = r.weights := by
    change q.weights = weights out
    simp only [physical.weights, weights, ws]
  have shape := row_shape s out p key node slot rate q tag line cfg valid ws phase link
  have step := replay_step s out p key node slot rate q tag line replay serving physical.clock ws
    clock monotone ready.occupied
  have checked := check_row monitors replay r q (retired q out p) shape
    (by rw [nodeEq, slotEq]; exact lookup) rateEq weightEq rfl physical.clock.symm step
  rw [nodeEq, slotEq] at checked
  exact checked

end WfqProof
