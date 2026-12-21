import Proof.Tcp.Expire

/-! Replay of actual typed records. Before and after are the record's own
controllers, not recomputed fields. No CSV or log sorting assumptions
enter the sender theorems. -/

namespace TcpProof.Host

open Aeneas Aeneas.Std Result RustTime TcpHost
open LeanGuard.Days.TcpEventLog

set_option maxHeartbeats 900000

def baseRow (r : Record) (line : ℕ) : Row :=
  ⟨r.key.time_ns.val, r.key.phase.val, r.key.origin_node.val, r.key.origin_seq.val,
    .timeout, r.node.val, r.flow.val, Guard.algorithm (controlOf r.before), r.mss_bytes.val,
    none, none, 0, none, none, Guard.snapshot (controlOf r.before),
    Guard.snapshot (controlOf r.after), line⟩

def observed (r : Record) (line : ℕ) : Row := Guard.row (baseRow r line) (input r.input)

structure Recorded (r : Record) (line : ℕ) : Prop where
  positive : 0 < r.key.time_ns.val
  event : Guard.Event (baseRow r line) (input r.input)
  before : (controlOf r.before).Admitted
  after : (controlOf r.after).Admitted
  mss : (controlOf r.before).smss = r.mss_bytes.val
  effect : controlOf r.after =
    (reaction (controlOf r.before) r.key.time_ns.val (input r.input)).1

theorem replay_record (r : Record) (line : ℕ) (p : ReplayState)
    (time : 0 < r.key.time_ns.val)
    (event : Guard.Event (baseRow r line) (input r.input))
    (before : (controlOf r.before).Admitted) (after : (controlOf r.after).Admitted)
    (mss : (controlOf r.before).smss = r.mss_bytes.val)
    (step : controlOf r.after = (reaction (controlOf r.before) r.key.time_ns.val (input r.input)).1)
    (floor : Guard.Floor (controlOf r.before)) (hist : Guard.Prefix p (observed r line)) :
    stepRow p (observed r line) = .ok (Guard.extend p (observed r line)) ∧
    Guard.Floor (controlOf r.after) := by
  have cols : Guard.Columns (baseRow r line) :=
    ⟨time, fits _, fits _, fits _, fits _, fits _, fits _⟩
  have eq : observed r line = Guard.project (baseRow r line) (controlOf r.before) (input r.input) := by
    simp only [observed, Guard.project, baseRow, mss, ← step]
  have range := Guard.range_of_control r.after after
  rw [step] at range
  rw [eq] at hist ⊢
  rw [step]
  exact Guard.guard_refines p _ _ _ event cols (by rw [mss]; exact fits _) before
    (Guard.range_of_control _ before) range floor hist

theorem feedback_recorded {s t : Sender} {a : Action} {node : Node} {key : Key} {flow : Bank.Flow}
    {stage reserved : Bool} {h : AckHeader} (v : Valid s)
    (step : ActionResult s t a key.time_ns.val (onAck s h key.time_ns))
    (r : Record) (logged : (report node key flow s t a reserved stage).transition = some r)
    (line : ℕ) (time : 0 < key.time_ns.val) (phase : key.phase.val = 0) :
    Recorded r line := by
  obtain ⟨i, job, rfl⟩ := Option.map_eq_some_iff.mp logged
  have e := step.row
  rw [job, Option.map_some] at e
  have ctrl := step.ctrl
  rw [← e] at ctrl
  exact ⟨time,
    (.ack s.highest_ack.val s.next_sequence.val h.acknowledgment.val h.echoed_sent_time_ns.val
      (mode s.control && h.ece) (input i) phase (fits _) e.symm), v.control.1, step.state.control.1,
    (v.control.2.1.trans (congrArg UScalar.val step.frame.mss.symm)), ctrl⟩

theorem expiry_recorded {g g' : Gen} {node : Node} {e : Expiry} {r : Hit}
    (loss : LossResult g node e r g') (good : Good g)
    (live : ∀ s, g.kind = .Tcp s → s.active_timer.isSome → 0 < s.bytes_in_flight.val)
    (line : ℕ) (time : 0 < e.key.time_ns.val) (phase : e.key.phase.val = 1)
    (owner : e.key.origin_node = node) : Recorded r.2.2 line := by
  obtain ⟨s,t,c,rto,kind,timer,_,_,rfl,_,_,ctrl,valid⟩ := loss.effect
  have v := good s kind
  have pos := live s kind (by simp [timer])
  have flight := v.flight
  refine ⟨time, ?_, v.control.1, valid.control.1, v.control.2.1, ctrl⟩
  change Guard.Event _ (.expiry s.bytes_in_flight.val s.next_sequence.val)
  rw [flight]
  exact .timeout _ _ phase (congrArg UScalar.val owner) (by omega) (fits _)

theorem Recorded.replay {r : Record} {line : ℕ} (step : Recorded r line)
    (p : ReplayState) (floor : Guard.Floor (controlOf r.before))
    (hist : Guard.Prefix p (observed r line)) :
    stepRow p (observed r line) = .ok (Guard.extend p (observed r line)) ∧
    Guard.Floor (controlOf r.after) :=
  replay_record r line p step.positive step.event step.before step.after step.mss step.effect floor hist

theorem feedback_replayed {s t : Sender} {a : Action} {node : Node} {key : Key} {flow : Bank.Flow}
    {stage reserved : Bool} {h : AckHeader} (v : Valid s)
    (step : ActionResult s t a key.time_ns.val (onAck s h key.time_ns))
    (r : Record) (logged : (report node key flow s t a reserved stage).transition = some r)
    (line : ℕ) (p : ReplayState) (time : 0 < key.time_ns.val) (phase : key.phase.val = 0)
    (floor : Guard.Floor (controlOf s.control)) (hist : Guard.Prefix p (observed r line)) :
    stepRow p (observed r line) = .ok (Guard.extend p (observed r line)) ∧
    Guard.Floor (controlOf t.control) := by
  have result := feedback_recorded v step r logged line time phase
  obtain ⟨i, _, rfl⟩ := Option.map_eq_some_iff.mp logged
  exact result.replay p floor hist

theorem expiry_replayed {g g' : Gen} {node : Node} {e : Expiry} {r : Hit}
    (loss : LossResult g node e r g') (good : Good g)
    (live : ∀ s, g.kind = .Tcp s → s.active_timer.isSome → 0 < s.bytes_in_flight.val)
    (line : ℕ) (p : ReplayState) (time : 0 < e.key.time_ns.val) (phase : e.key.phase.val = 1)
    (owner : e.key.origin_node = node)
    (floor : Guard.Floor (controlOf r.2.2.before)) (hist : Guard.Prefix p (observed r.2.2 line)) :
    stepRow p (observed r.2.2 line) = .ok (Guard.extend p (observed r.2.2 line)) ∧
    Guard.Floor (controlOf r.2.2.after) := by
  exact (expiry_recorded loss good live line time phase owner).replay p floor hist

end TcpProof.Host
