import Proof.WfqIdle.Validation

namespace WfqIdleProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image
open WfqProof LeanGuard.Days LeanGuard.Days.MechanismEventLog LeanGuard.Days.Semantics

def charge (s : WfqSchedulerState) (p : PacketDescriptor) : Rat :=
  ((p.size_bytes.val * 8 : Nat) : Rat) / (weight s p : Rat)

theorem recover_start (s : WfqSchedulerState) (p : PacketDescriptor) (time rate : U64) :
    finishTime s p time rate - charge s p = startTime s p time rate := by
  exact add_sub_cancel_right _ _

/-- Exact acceptance test on a candidate post-state and its observed
    finish tag. The enqueue recorder is translated. Its caller computes
    start by subtraction and patches the priority, both explicit inputs
    at this boundary. This does not assert that wfq_enqueue produced out. -/
theorem enqueue_record_iff (s out : WfqSchedulerState) (p : PacketDescriptor)
    (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64) (line : Nat)
    (q : WfqLog.QueueReplay) (monitors : Std.HashMap (Nat × Nat) Bool)
    (replay : WfqLog.Replay) (priority : U8) (finish : Rat)
    (cfg : Configured s) (ws : out.weights = s.weights)
    (lookup : replay.queues[(node.val, slot.val)]? = some q)
    (clock : q.state = clockState s) (weightEq : q.weights = weights s)
    (rateEq : q.rateBps = rate.val) (link : 0 < rate.val)
    (phase : key.phase.val = 0) (monotone : s.last_updated_ns.val ≤ key.time_ns.val)
    (fresh : FreshPacket q p priority) (tag : readTag p.id.val out.packet_finish_times = some finish)
    (safe : charge s p ≤ finish) :
    ∃ after, Wfq.enqueue line rate.val (weights s) (clockState s)
        (classId s p) p.size_bytes.val key.time_ns.val =
        .ok (after, startTime s p key.time_ns rate, finishTime s p key.time_ns rate) ∧
      let start := finish - charge s p
      let record := enqueueRecord key node slot rate out p start finish
      0 ≤ start ∧
      wfq_record .Enqueue key node slot rate out p (some start) (some finish)
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (.Wfq record) ∧
      ((∃ final, WfqLog.checkRow monitors replay
         (enqueueRow record (clockState s) q.pfcMonitor priority line) = .ok final) ↔
        clockState out = after ∧
        readTag p.id.val out.packet_finish_times = some (finishTime s p key.time_ns rate)) := by
  obtain ⟨after, semantic, _⟩ := reference_enqueue s p key.time_ns rate line monotone
    (configured_weight s p cfg)
  let start := finish - charge s p
  let r := enqueueRow (enqueueRecord key node slot rate out p start finish)
    (clockState s) q.pfcMonitor priority line
  have id : r.nodeId = node.val := rfl
  have queue : r.queueId = slot.val := widen_val slot
  have prior : replay.queues[(r.nodeId, r.queueId)]? = some q := by rwa [id, queue]
  have weight : q.weights = r.weights := by
    change q.weights = weights out
    simp only [weightEq, weights, ws]
  have iff := check_enqueue_iff s out p key node slot rate line q replay priority start finish
    after fresh clock ws semantic
  refine ⟨after, semantic, sub_nonneg.mpr safe, record_enqueue _ _ _ _ _ _ _ _, ?_⟩
  constructor
  · intro checked
    obtain ⟨next, step⟩ := check_requires_step monitors replay r q prior rateEq weight rfl
      clock.symm checked
    obtain ⟨_, exactTag, state, _⟩ := (iff next).mp step
    exact ⟨state, by rw [tag, exactTag]⟩
  · rintro ⟨state, matched⟩
    have correct : finish = finishTime s p key.time_ns rate := by
      rw [tag] at matched
      exact Option.some.inj matched
    have paid : start = startTime s p key.time_ns rate := by
      unfold start
      rw [correct, recover_start]
    have step := (iff (admitted q p priority finish after)).mpr ⟨paid, correct, state, rfl⟩
    have valid := admission_configured s out p key.time_ns rate line cfg ws monotone
      (by rwa [state])
    have shape := enqueue_shape s out p key node slot rate q priority line start finish
      cfg valid ws phase link
    exact ⟨_, check_row monitors replay r q _ shape prior rateEq weight rfl clock.symm step⟩

end WfqIdleProof
