import Proof.Wfq.Equivalence
import Proof.Wfq.Record

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.model RustWfq.image
open LeanGuard.Days LeanGuard.Days.MechanismEventLog

def row (s out : WfqSchedulerState) (p : PacketDescriptor) (key : event.EventKey)
    (node : U64) (slot : Usize) (rate : U64) (q : WfqLog.QueueReplay)
    (tag : WfqLog.Tagged) (line : Nat) :=
  completionRow (observed key node slot rate out p) (clockState s) tag.finish q.pfcMonitor line

def retired (q : WfqLog.QueueReplay) (out : WfqSchedulerState) (p : PacketDescriptor) :
    WfqLog.QueueReplay :=
  {q with
    state := clockState out
    inService := none
    deadline := none
    retired := q.retired.insert p.id.val}

structure Serving (q : WfqLog.QueueReplay) (p : PacketDescriptor)
    (tag : WfqLog.Tagged) (time : U64) : Prop where
  busy : q.inService = some (p.id.val, tag)
  flow : tag.flow = p.flow.val
  size : tag.sizeBytes = p.size_bytes.val
  positive : 0 < p.size_bytes.val
  deadline : q.deadline.all (· == time.val)

theorem row_shape (s out : WfqSchedulerState) (p : PacketDescriptor)
    (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64)
    (q : WfqLog.QueueReplay) (tag : WfqLog.Tagged) (line : Nat)
    (cfg : Configured s) (valid : Configured out) (ws : out.weights = s.weights)
    (phase : key.phase.val = 1) (link : 0 < rate.val) :
    WfqLog.checkShape (row s out p key node slot rate q tag line) = .ok () := by
  simp [WfqLog.checkShape, row, completionRow, observed, eventKey, WfqLog.phase,
    snapshotClock, snapshot, clockState, LeanGuard.Shared.require, phase, link, cfg.finish, cfg.active,
    valid.finish, valid.active, ws, cfg.nonempty, Bind.bind, Except.bind, Pure.pure,
    Except.pure]
  rw [ite_eq_left cfg.positive]

theorem replay_step (s out : WfqSchedulerState) (p : PacketDescriptor)
    (key : event.EventKey) (node : U64) (slot : Usize) (rate : U64)
    (q : WfqLog.QueueReplay) (tag : WfqLog.Tagged) (line : Nat) (replay : WfqLog.Replay)
    (serving : Serving q p tag key.time_ns) (clock : q.state = clockState s)
    (ws : out.weights = s.weights) (after : clockState out = completedClock s p key.time_ns rate)
    (monotone : s.last_updated_ns.val ≤ key.time_ns.val) (busy : 0 < count s p) :
    WfqLog.step replay.pauses q (row s out p key node slot rate q tag line) =
      .ok (retired q out p) := by
  have fits : p.size_bytes.val < 18446744073709551616 := by
    have := U64.le_max p.size_bytes
    omega
  have complete := reference_complete s p key.time_ns rate line monotone busy
  unfold weights classId packet Semantics.packetClass at complete
  have output : snapshotClock (snapshot out) = completedClock s p key.time_ns rate := after
  simp [WfqLog.step, row, completionRow, observed, eventKey, WfqLog.requireField,
    alloc.vec.Vec.new, LeanGuard.Shared.require, Bind.bind, Except.bind, Pure.pure, Except.pure,
    serving.positive, serving.busy, serving.flow, serving.size, serving.deadline,
    clock, ws, complete, output, retired, after]
  rw [ite_eq_left fits]

theorem check_row (monitors : Std.HashMap (Nat × Nat) Bool) (replay : WfqLog.Replay)
    (r : WfqLog.Row) (q next : WfqLog.QueueReplay)
    (shape : WfqLog.checkShape r = .ok ())
    (lookup : replay.queues[(r.nodeId, r.queueId)]? = some q)
    (rate : q.rateBps = r.rateBps) (weights : q.weights = r.weights)
    (monitor : q.pfcMonitor = r.pfcMonitor) (clock : r.before = q.state)
    (step : WfqLog.step replay.pauses q r = .ok next) :
    WfqLog.checkRow monitors replay r = .ok
      {replay with queues := replay.queues.insert (r.nodeId, r.queueId) next} := by
  simp [WfqLog.checkRow, shape, Std.HashMap.getD_eq_getD_getElem?, lookup, rate, weights,
    monitor, clock, step, LeanGuard.Shared.require, Bind.bind, Except.bind, Pure.pure, Except.pure]

end WfqProof
