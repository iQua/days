import Proof.Wfq.Domain
import Proof.Wfq.Tags

namespace WfqProof
open Aeneas.Std Result RustWfq RustWfq.model RustWfq.image
open LeanGuard.Days LeanGuard.Days.Semantics

def remainingCounts (s : WfqSchedulerState) (p : PacketDescriptor) :=
  (clockState s).activePackets.set (classId s p) (count s p - 1)

def completedClock (s : WfqSchedulerState) (p : PacketDescriptor) (time rate : U64) :
    Wfq.State :=
  let active := remainingCounts s p
  if active.all (· = 0) then
    ⟨0, time.val, s.finish_times.val.set (classId s p) 0, active⟩
  else ⟨advanceTime s time rate, time.val, s.finish_times.val, active⟩

def scheduler (s : WfqSchedulerState) (ts : Table) : Scheduler.State :=
  .wfq (weights s) (clockState s) ts

theorem reference_complete (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate : U64) (line : Nat)
    (monotone : s.last_updated_ns.val ≤ time.val) (occupied : 0 < count s p) :
    Wfq.complete line rate.val (weights s) (clockState s) (classId s p) time.val =
      .ok (completedClock s p time rate) := by
  have time_ok : (clockState s).lastUpdatedNs ≤ time.val := monotone
  unfold count at occupied
  simp only [Wfq.complete, LeanGuard.Shared.require, time_ok, occupied, decide_true, ite_true,
    Bind.bind, Except.bind, Pure.pure, Except.pure, completedClock, remainingCounts, count]
  split <;> rename_i h <;> simp only [h, ite_true] <;> rfl

theorem scheduler_complete (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate : U64) (line : Nat) (ts : Table)
    (monotone : s.last_updated_ns.val ≤ time.val) (occupied : 0 < count s p) :
    (scheduler s ts).complete line rate.val time.val (packet p) =
      .ok (.wfq (weights s) (completedClock s p time rate) (ts.erase p.id.val)) := by
  have eq : Semantics.packetClass (packet p) (weights s).length = classId s p := by
    simp [classId, weights]
  simp only [Scheduler.State.complete, scheduler, eq, reference_complete s p time rate line monotone occupied,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

theorem scheduler_early (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate : U64) (line : Nat) (ts : Table) (early : time.val < s.last_updated_ns.val) :
    (scheduler s ts).complete line rate.val time.val (packet p) =
      .error s!"line {line}: {"WFQ time went backwards"}" := by
  have bad : ¬(clockState s).lastUpdatedNs ≤ time.val := not_le.mpr early
  simp only [Scheduler.State.complete, scheduler, Wfq.complete, LeanGuard.Shared.require,
    bad, decide_false, Bool.false_eq_true, ite_false, Bind.bind, Except.bind,
    throw, throwThe]
  rfl

theorem scheduler_empty (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate : U64) (line : Nat) (ts : Table)
    (monotone : s.last_updated_ns.val ≤ time.val) (empty : count s p = 0) :
    (scheduler s ts).complete line rate.val time.val (packet p) =
      .error s!"line {line}: {s!"WFQ class {classId s p} completes a packet it does not hold"}" := by
  have time_ok : (clockState s).lastUpdatedNs ≤ time.val := monotone
  have eq : Semantics.packetClass (packet p) (weights s).length = classId s p := by
    simp [classId, weights]
  unfold count at empty
  simp only [Scheduler.State.complete, scheduler, eq, Wfq.complete, LeanGuard.Shared.require,
    time_ok, decide_true, ite_true, empty, lt_self_iff_false, decide_false, Bool.false_eq_true,
    ite_false, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe]
  rfl

end WfqProof
