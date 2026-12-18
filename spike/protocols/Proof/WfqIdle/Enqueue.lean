import Proof.WfqIdle.Predicate

namespace WfqIdleProof
open Aeneas.Std Result RustWfq RustWfq.scalar RustWfq.model RustWfq.image
open WfqProof LeanGuard.Days LeanGuard.Days.Semantics

def priorTimes (s : WfqSchedulerState) :=
  if idleFlag s then List.replicate (weights s).length (0 : Rat) else s.finish_times.val

def previous (s : WfqSchedulerState) (p : PacketDescriptor) :=
  (priorTimes s).getD (classId s p) 0

def startTime (s : WfqSchedulerState) (p : PacketDescriptor) (time rate : U64) :=
  max (arrival s time rate) (previous s p)

def finishTime (s : WfqSchedulerState) (p : PacketDescriptor) (time rate : U64) :=
  startTime s p time rate + ((p.size_bytes.val * 8 : Nat) : Rat) / (weight s p : Rat)

theorem previous_idle (s : WfqSchedulerState) (p : PacketDescriptor)
    (idle : idleFlag s = true) : previous s p = 0 := by
  simp only [previous, priorTimes, idle, ite_true]
  by_cases h : classId s p < (weights s).length
  · exact List.getD_replicate _ h
  · simp [List.getD_eq_getElem?_getD, h]

theorem idle_service (s : WfqSchedulerState) (p : PacketDescriptor) (time rate : U64)
    (idle : idleFlag s = true) :
    startTime s p time rate = 0 ∧
    finishTime s p time rate = ((p.size_bytes.val * 8 : Nat) : Rat) / (weight s p : Rat) := by
  simp [finishTime, startTime, arrival, idle, previous_idle s p idle]

theorem finish_positive (s : WfqSchedulerState) (p : PacketDescriptor) (time rate : U64)
    (valid : Unsigned s) (weighted : 0 < weight s p) (size : 0 < p.size_bytes.val) :
    0 ≤ startTime s p time rate ∧
    startTime s p time rate < finishTime s p time rate ∧
    Representable (finishTime s p time rate) := by
  have clock : 0 ≤ arrival s time rate := by
    unfold arrival
    split
    · exact le_rfl
    · exact (representable_iff _).mp (advance_unsigned s time rate valid).1
  have lower : 0 ≤ startTime s p time rate := le_trans clock (le_max_left _ _)
  have inc : startTime s p time rate < finishTime s p time rate :=
    lt_add_of_pos_right _ (div_pos (Nat.cast_pos.mpr (Nat.mul_pos size (by decide)))
      (Nat.cast_pos.mpr weighted))
  exact ⟨lower, inc, (representable_iff _).mpr (lower.trans inc.le)⟩

private theorem later (x y : Rat) : (if x < y then y else x) = max x y := by
  rcases lt_or_ge x y with lt | ge
  · rw [ite_eq_left lt, max_eq_right lt.le]
  · rw [ite_eq_right (not_lt.mpr ge), max_eq_left ge]

theorem reference_enqueue (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate : U64) (line : Nat) (monotone : s.last_updated_ns.val ≤ time.val)
    (weighted : 0 < weight s p) :
    ∃ out, Wfq.enqueue line rate.val (weights s) (clockState s)
        (classId s p) p.size_bytes.val time.val =
        .ok (out, startTime s p time rate, finishTime s p time rate) ∧
      out.virtualTime = arrival s time rate ∧ out.lastUpdatedNs = time.val ∧
      out.finishTimes = (priorTimes s).set (classId s p) (finishTime s p time rate) ∧
      out.activePackets = (clockState s).activePackets.set (classId s p) (count s p + 1) := by
  have time_ok : (clockState s).lastUpdatedNs ≤ time.val := monotone
  unfold weight at weighted
  simp only [Wfq.enqueue, LeanGuard.Shared.require, time_ok, weighted, decide_true, ite_true,
    Bind.bind, Except.bind, Pure.pure, Except.pure, later]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem scheduler_enqueue (s : WfqSchedulerState) (p : PacketDescriptor)
    (time rate : U64) (line : Nat) (ts : Table) (waiting : List Packet) (out : Wfq.State)
    (semantics : Wfq.enqueue line rate.val (weights s) (clockState s)
      (classId s p) p.size_bytes.val time.val =
      .ok (out, startTime s p time rate, finishTime s p time rate)) :
    (scheduler s ts).enqueue line rate.val time.val (packet p) waiting =
      .ok (.wfq (weights s) out (ts.insert p.id.val (finishTime s p time rate)),
        waiting.findIdx (fun q => finishTime s p time rate < ts.getD q.id 0)) := by
  have eq : Semantics.packetClass (packet p) (weights s).length = classId s p := by
    simp [classId, weights]
  have bytes : (packet p).sizeBytes = p.size_bytes.val := rfl
  simp only [Scheduler.State.enqueue, scheduler, eq, bytes, semantics, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  rfl

end WfqIdleProof
