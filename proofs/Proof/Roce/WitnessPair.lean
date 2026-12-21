import Proof.Roce.WitnessTimers

/-! Recover the hidden departure in the transport witness. A pause
does not create a window floor. A closing send does, and a blocked
tick keeps the departure that just fired. -/

namespace RoceProof.Guard

open LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog LeanGuard.Days.RoceWitness
open LeanGuard.Days.Transport

def saved (p : Pair) : Option Nat :=
  if p.parked then some p.departure else none

theorem advance_tick (p : Pair) (r : SenderRow) (rate : Nat)
    (kind : r.kind = .tick) (live : p.parked = false) (time : p.departure = r.key.timeNs)
    (silent : r.classPaused → r.emitted = false)
    (held : r.windowBlocked → r.emitted = false ∧ r.after.pacer = .parked ∧
      r.after.nextPsn < r.config.totalBytes)
    (hidden : r.after.pacer = .parked → r.after.nextTickNs = none) :
    saved (advance p r rate) = replayFloor r (saved p) := by
  by_cases blocked : r.windowBlocked = true
  · obtain ⟨quiet, wait, more⟩ := held blocked
    simp [saved, advance, replayFloor, wait, hidden wait, time, blocked, quiet, more]
  by_cases sent : r.emitted = true
  · have openGate : ¬r.classPaused = true := fun h => by rw [silent h] at sent; contradiction
    by_cases waiting : r.after.pacer = .parked
    · by_cases more : r.after.nextPsn < r.config.totalBytes <;>
        simp [saved, advance, replayFloor, kind, sent, openGate, waiting, hidden waiting,
          more, blocked]
    · simp [saved, advance, replayFloor, kind, sent, openGate, waiting, blocked]
  · simp [saved, advance, replayFloor, kind, live, sent, blocked]

theorem advance_feedback (p : Pair) (r : SenderRow) (rate : Nat)
    (kind : r.kind = .ack ∨ r.kind = .nack)
    (free : r.windowBlocked = false) (silent : r.emitted = false)
    (order : r.after.sndUna ≤ r.after.nextPsn)
    (work : p.parked → r.after.pacer = .parked → r.after.sndUna < r.config.totalBytes →
      r.after.nextPsn < r.config.totalBytes)
    (hidden : r.after.pacer = .parked → r.after.nextTickNs = none) :
    saved (advance p r rate) = replayFloor r (saved p) := by
  by_cases parked : r.after.pacer = .parked
  · cases old : p.parked
    · rcases kind with k | k <;> simp [saved, advance, replayFloor, k, free, silent, old]
    · have live : r.after.nextPsn < r.config.totalBytes ↔ r.after.sndUna < r.config.totalBytes :=
        ⟨fun h => order.trans_lt h, work old parked⟩
      rcases kind with k | k <;>
        simp [saved, advance, replayFloor, k, free, silent, old, parked, hidden parked, live]
  · rcases kind with k | k <;> simp [saved, advance, replayFloor, k, free, silent, parked]

theorem advance_restart (p : Pair) (r : SenderRow) (rate : Nat)
    (kind : r.kind = .timeout ∨ r.kind = .resume)
    (free : r.windowBlocked = false) (silent : r.emitted = false)
    (released : r.after.pacer = .parked → r.config.totalBytes ≤ r.after.nextPsn) :
    saved (advance p r rate) = replayFloor r (saved p) := by
  by_cases idle : r.after.pacer = .parked
  · rcases kind with k | k <;>
      simp [saved, advance, replayFloor, k, free, silent, Nat.not_lt.mpr (released idle)]
  · rcases kind with k | k <;> simp [saved, advance, replayFloor, k, free, silent, idle]

open RustTime.image
open PfcControl.Grid (senderConfig senderState status pacerFor)

def transport (src : Source) (g : FlowGeneratorState) (a : RoceGenerator) : Pair :=
  ⟨src, senderConfig a, a.pacing_timer_payload.val, senderState g a,
   a.controller.current_rate_bps.val, g.next_emission.departure_time_ns.val,
   g.feedback.arrivals.val, a.window_parked⟩

theorem saved_transport (src : Source) (g : FlowGeneratorState) (a : RoceGenerator) :
    saved (transport src g a) = windowFloor g a := rfl

theorem visible_tick (g : FlowGeneratorState) (a : RoceGenerator) :
    (senderState g a).pacer = .armed → (senderState g a).nextTickNs.isSome := by
  intro h
  simp only [senderState] at h ⊢
  simp [h]

/-- The receiver of a row already knows the controller rate, the
dispatch token and the preceding departure. A sender with no tick
or window floor keeps the previous departure. -/
theorem advance_replayed (p : Pair) (r : SenderRow) (g : FlowGeneratorState) (a : RoceGenerator)
    (token : p.token = a.pacing_timer_payload.val)
    (config : p.config = senderConfig a)
    (after : r.after = senderState g a)
    (arrivals : p.arrivals + (if r.inputAcknowledgment.isSome then 1 else 0) =
      g.feedback.arrivals.val)
    (floor : saved (advance p r a.controller.current_rate_bps.val) = windowFloor g a)
    (idle : r.after.pacer = .parked → a.window_parked = false →
      p.departure = g.next_emission.departure_time_ns.val) :
    advance p r a.controller.current_rate_bps.val = transport p.source g a := by
  let q := advance p r a.controller.current_rate_bps.val
  have parked : q.parked = a.window_parked := by
    have h := congrArg Option.isSome floor
    change (saved q).isSome = _ at h
    cases hq : q.parked <;> cases ha : a.window_parked <;>
      simp [saved, windowFloor, hq, ha] at h ⊢
  have time : q.departure = g.next_emission.departure_time_ns.val := by
    cases ha : a.window_parked
    · have off := parked.trans ha
      by_cases wait : r.after.pacer = .parked
      · have empty : r.after.nextTickNs = none := by
          rw [after] at wait ⊢
          simp only [senderState] at wait ⊢
          simp [wait]
        change r.after.nextTickNs.getD (if q.parked && r.emitted then
          r.key.timeNs + r.config.pacingIntervalNs else p.departure) = _
        rw [empty, off]
        exact idle wait ha
      · have next : r.after.nextTickNs = some g.next_emission.departure_time_ns.val := by
          rw [after] at wait ⊢
          simp only [senderState] at wait ⊢
          simp [wait]
        simp [q, advance, next]
    · change saved q = _ at floor
      simpa [saved, parked, windowFloor, ha] using floor
  change Pair.mk p.source p.config p.token r.after a.controller.current_rate_bps.val
    q.departure (p.arrivals + (if r.inputAcknowledgment.isSome then 1 else 0)) q.parked = _
  rw [config, token, after, time, parked, arrivals]
  rfl

def generatorStatus : GeneratorStatus → String
  | .Blocked => "blocked"
  | .Scheduled => "scheduled"
  | .Stopped => "stopped"
  | .Finished => "finished"

def qpTable (a : RoceGenerator) : Qp :=
  ⟨a.pacer.first_pacing_time_ns.val, a.pacing_timer_payload.val, a.next_psn.val, a.snd_una.val,
   a.rto_deadline_ns.val, a.rto_ns.val, a.window_bytes.val, a.pacer_armed,
   a.variable_window, a.window_parked⟩

def senderTable (g : FlowGeneratorState) (a : RoceGenerator) : Sender :=
  ⟨g.packets_emitted.val, g.bytes_emitted.val, generatorStatus g.next_emission.status,
   g.next_emission.departure_time_ns.val, a.pacing_timer_payload.val, g.feedback.arrivals.val,
   g.feedback.outstanding_bytes.val, g.feedback.unacknowledged_bytes.val,
   a.pacer.credit_quanta.val, a.controller.current_rate_bps.val⟩

theorem snapshot_replayed (src : Source) (g : FlowGeneratorState) (a : RoceGenerator)
    (outstanding : mirrors g a) (count atDeadline : Nat)
    (timers : RoceSpec.timerInventory a.rto_ns.val (g.bytes_emitted.val - a.snd_una.val)
      a.rto_deadline_ns.val count atDeadline) :
    LeanGuard.Days.RoceWitness.snapshot (transport src g a) = (qpTable a, senderTable g a) := by
  have time : (senderState g a).rtoDeadlineNs.getD 0 = a.rto_deadline_ns.val := by
    simp only [senderState]
    split
    · rfl
    · unfold RoceSpec.timerInventory at timers
      rw [ite_eq_right (by omega), Bool.and_eq_true] at timers
      exact (of_decide_eq_true timers.2).symm
  have armed : ((senderState g a).pacer == .armed) = a.pacer_armed := by
    cases h : a.pacer_armed <;> simp [senderState, pacerFor, h]
    split <;> decide
  simp only [LeanGuard.Days.RoceWitness.snapshot, transport, time, armed, qpTable, senderTable,
    outstanding.1, outstanding.2, RoceSpec.outstanding]
  simp only [senderState]
  cases g.next_emission.status <;> rfl

end RoceProof.Guard
