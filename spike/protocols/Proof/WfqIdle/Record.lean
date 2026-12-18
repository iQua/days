import Proof.WfqIdle.Components

namespace WfqIdleProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image RustWfq.mechanism_trace
open WfqProof LeanGuard.Days LeanGuard.Days.MechanismEventLog LeanGuard.Days.Semantics

/-- Header and payload presented to wfq_record by the enqueue observer. -/
def enqueueRecord (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64)
    (out : WfqSchedulerState) (p : PacketDescriptor) (start finish : Rat) : WfqTransitionRecord :=
  {observed key node slot rate out p with
    kind := .Enqueue
    virtual_start := some start
    finish := some finish}

/-- The caller patches pfc_priority after the recorder returns. Both
    the preceding clock and this patch are explicit projection inputs. -/
def enqueueRow (r : WfqTransitionRecord) (before : Wfq.State)
    (monitor : Bool) (priority : U8) (line : Nat) : WfqLog.Row :=
  {completionRow r before 0 monitor line with
    pfcPriority := some priority.val
    finish := r.finish}

def admitted (q : WfqLog.QueueReplay) (p : PacketDescriptor) (priority : U8)
    (finish : Rat) (after : Wfq.State) : WfqLog.QueueReplay :=
  {q with
    state := after
    waiting := q.waiting.insert p.id.val
      ⟨p.flow.val, p.size_bytes.val, priority.val, finish, q.enqueued⟩
    enqueued := q.enqueued + 1}

structure FreshPacket (q : WfqLog.QueueReplay) (p : PacketDescriptor) (priority : U8) : Prop where
  size : 0 < p.size_bytes.val
  priorityBound : priority.val < 8
  monitor : q.pfcMonitor = true ∨ priority.val = 0
  unretired : q.retired.contains p.id.val = false
  absent : q.waiting.contains p.id.val = false
  outside : q.inService.map (·.1) ≠ some p.id.val

theorem record_enqueue (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64)
    (out : WfqSchedulerState) (p : PacketDescriptor) (start finish : Rat) :
    wfq_record .Enqueue key node slot rate out p (some start) (some finish)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) =
      ok (.Wfq (enqueueRecord key node slot rate out p start finish)) := by
  have copy : alloc.vec.CloneVec.clone core.clone.CloneU64 out.weights = ok out.weights := by
    obtain ⟨s, run, eq⟩ := Protocols.success
      (Slice.clone_spec (s := out.weights.slice) (clone := core.clone.CloneU64.clone) (fun _ _ => rfl))
    simp only [alloc.vec.CloneVec.clone, run, bind_tc_ok, ← eq]
  simp only [wfq_record, enqueueRecord, observed, RustWfq.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    lift, bind_ok, core.result.Result.unwrap_or, copy, scheduler_packet, (replay_snapshot out).1]

theorem check_enqueue_iff (s out : WfqSchedulerState) (p : PacketDescriptor)
    (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64) (line : Nat)
    (q : WfqLog.QueueReplay) (replay : WfqLog.Replay) (priority : U8)
    (start finish : Rat) (after : Wfq.State) (fresh : FreshPacket q p priority)
    (clock : q.state = clockState s) (ws : out.weights = s.weights)
    (semantics : Wfq.enqueue line rate.val (weights s) (clockState s)
      (classId s p) p.size_bytes.val key.time_ns.val =
      .ok (after, startTime s p key.time_ns rate, finishTime s p key.time_ns rate)) :
    let r := enqueueRecord key node slot rate out p start finish
    ∀ next, WfqLog.step replay.pauses q
        (enqueueRow r (clockState s) q.pfcMonitor priority line) = .ok next ↔
      start = startTime s p key.time_ns rate ∧ finish = finishTime s p key.time_ns rate ∧
      clockState out = after ∧ next = admitted q p priority finish after := by
  dsimp only
  intro next
  have fits : p.size_bytes.val < 18446744073709551616 := by
    have := U64.le_max p.size_bytes
    omega
  have snapshot : snapshotClock (WfqProof.snapshot out) = clockState out := rfl
  unfold weights classId packet Semantics.packetClass at semantics
  simp [WfqLog.step, enqueueRow, enqueueRecord, completionRow, observed, eventKey, WfqLog.requireField,
    WfqLog.checkClass, alloc.vec.Vec.new, LeanGuard.Shared.require, Bind.bind, Except.bind,
    Pure.pure, Except.pure, fresh.size, fits, fresh.priorityBound, fresh.monitor, fresh.unretired,
    fresh.absent, fresh.outside, clock, ws, semantics, snapshot]
  have error (msg : String) : (throw msg : Except String Unit) = .error msg := rfl
  by_cases first : start = startTime s p key.time_ns rate
  · by_cases last : finish = finishTime s p key.time_ns rate
    · by_cases state : clockState out = after
      · simp [first, last, state, admitted, eq_comm]
      · simp [first, last, state, error]
    · simp [first, last, error]
  · simp [first, error]

end WfqIdleProof
