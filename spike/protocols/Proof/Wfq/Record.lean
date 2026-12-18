import Proof.Wfq.Class
import Proof.Wfq.Representation

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image RustWfq.mechanism_trace
open LeanGuard.Days LeanGuard.Days.MechanismEventLog

def snapshot (s : WfqSchedulerState) : WfqReplayState :=
  ⟨s.virtual_time, s.last_updated_ns, s.finish_times, s.active_packets⟩

def snapshotClock (x : WfqReplayState) : Semantics.Wfq.State :=
  ⟨x.virtual_time, x.last_updated_ns.val, x.finish_times.val, x.active_packets.val.map UScalar.val⟩

def eventKey (key : event.EventKey) : DaysExecutor.EventKey :=
  ⟨key.time_ns.val, key.phase.val, key.origin_node.val, key.origin_seq.val⟩

def observed (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64)
    (out : WfqSchedulerState) (p : PacketDescriptor) : WfqTransitionRecord :=
  ⟨key, node, UScalar.cast .U64 slot, .Complete, rate, out.weights,
    ⟨p.id, p.flow, p.size_bytes⟩, none, none, snapshot out,
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, 0#u8⟩

/-- Completion CSV rows carry the finish from the earlier selection and
    the prior queue state. These two inputs are external to wfq_record. -/
def completionRow (r : WfqTransitionRecord) (before : Semantics.Wfq.State)
    (finish : Rat) (monitor : Bool) (line : Nat) : WfqLog.Row where
  key := eventKey r.key
  kind := match r.kind with
    | .Enqueue => .enqueue
    | .Select => .select
    | .Complete => .complete
  nodeId := r.node.val
  queueId := r.queue_id.val
  rateBps := r.rate_bps.val
  weights := r.weights.val.map UScalar.val
  pfcMonitor := monitor
  payload := some r.packet.payload.val
  flow := some r.packet.flow.val
  sizeBytes := some r.packet.size_bytes.val
  pfcPriority := none
  virtualStart := r.virtual_start
  finish := some finish
  before := before
  queuedPackets := r.queued_packets.val.map fun x =>
    ⟨x.packet.payload.val, x.packet.flow.val, x.packet.size_bytes.val, x.pfc_priority.val, x.finish⟩
  pausedPriorities := r.paused_priorities.val.map UScalar.val
  after := snapshotClock r.after
  srcLine := line

theorem canonical_ratio (q : Rat) (valid : Representable q) :
    0 < q.den ∧ Nat.gcd q.num.natAbs q.den = 1 ∧
      (q.num.natAbs : Rat) / (q.den : Rat) = q := by
  refine ⟨q.den_pos, q.reduced.gcd_eq_one, ?_⟩
  have nonneg := Rat.num_nonneg.mpr ((representable_iff q).mp valid)
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg nonneg, Rat.num_div_den]

private theorem copy_vec {T : Type} (cl : core.clone.Clone T) (law : ∀ x, cl.clone x = ok x)
    (v : alloc.vec.Vec T) : alloc.vec.CloneVec.clone cl v = ok v := by
  obtain ⟨s, run, eq⟩ := Protocols.success
    (Slice.clone_spec (s := v.slice) (clone := cl.clone) (fun x _ => law x))
  simp only [alloc.vec.CloneVec.clone, run, bind_tc_ok, ← eq]

theorem replay_snapshot (s : WfqSchedulerState) :
    WfqReplayState.of s = ok (snapshot s) ∧ snapshotClock (snapshot s) = clockState s := by
  refine ⟨?_, rfl⟩
  simp only [WfqReplayState.of, snapshot, num_rational.Ratio.Insts.CoreCloneClone.clone,
    copy_vec (num_rational.Ratio.Insts.CoreCloneClone
      num_bigint.biguint.BigUint.Insts.CoreCloneClone) (fun _ => rfl),
    copy_vec core.clone.CloneU64 (fun _ => rfl), bind_ok]

theorem record_complete (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64)
    (out : WfqSchedulerState) (p : PacketDescriptor) :
    wfq_record .Complete key node slot rate out p none none
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (.Wfq (observed key node slot rate out p)) := by
  simp only [wfq_record, observed, RustWfq.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    lift, bind_ok, core.result.Result.unwrap_or, copy_vec core.clone.CloneU64 (fun _ => rfl),
    scheduler_packet, (replay_snapshot out).1]

end WfqProof
