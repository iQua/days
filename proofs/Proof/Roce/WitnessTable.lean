import Proof.Roce.Rows
import LeanGuard.Days.RoceWitness

/-!
# The tables and the timers of the witness checker

The witness checker (`RoceWitness.check`) follows each sender from row to row and compares it with the tables that Rust writes
after each event. It also computes from each row which timers the event sets or cancels. Here both are the ones of the Rust
steps:

* `advance_row`: after the row of a step, the checker has the new Rust sender.
* `snapshot_row`: the entries of its two tables are the fields of that sender.
* `tick_timers`, `frame_timers`, `reply_timers`, `timeout_timers`: the timers of each step.
-/

namespace RoceProof.Guard

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image LeanGuard.Days LeanGuard.Days.Roce
open LeanGuard.Days.RoceEventLog LeanGuard.Days.RoceWitness LeanGuard.Days.Transport

variable {g g' : FlowGeneratorState} {r r' : RoceGenerator}

/-! ## The sender between two rows -/

/-- The Rust sender as the witness checker has it. `arrivals`: the replies so far, which the caller of the step counts. -/
def pairOf (src : Source) (g : FlowGeneratorState) (r : RoceGenerator) (arrivals : Nat) : Pair :=
  ⟨src, senderConfig r, r.pacing_timer_payload.val, senderState g r, rate r, g.next_emission.departure_time_ns.val, arrivals⟩

/-- **After the row of a step, the checker has the new sender.** -/
theorem advance_row (src : Source) (row : SenderRow) (n : Nat) (moved : Moved g r g' r')
    (after : row.after = senderState g' r') :
    RoceWitness.advance (pairOf src g r n) row (rate r') =
      pairOf src g' r' (n + if row.inputAcknowledgment.isSome then 1 else 0) := by
  simp only [RoceWitness.advance, pairOf, moved.same_config, moved.token, after, moved.departure]
  cases (senderState g' r').pacer <;> rfl

def statusName : GeneratorStatus → String
  | .Blocked => "blocked"
  | .Scheduled => "scheduled"
  | .Stopped => "stopped"
  | .Finished => "finished"

/-- **The entries of the two tables are the fields of the Rust sender.** The time of the last frame, the deadline of the
timeout and the time of the tick are the stored numbers, also when no timer runs. -/
theorem snapshot_row (src : Source) (stands : Stands g r) (quiet : Quiet g r) :
    RoceWitness.snapshot (pairOf src g r g.feedback.arrivals.val) =
      (⟨r.pacer.first_pacing_time_ns.val, r.pacing_timer_payload.val, r.next_psn.val, r.snd_una.val, r.rto_deadline_ns.val,
          r.rto_ns.val, r.window_bytes.val, r.pacer_armed, r.variable_window⟩,
        ⟨g.packets_emitted.val, g.bytes_emitted.val, statusName g.next_emission.status,
          g.next_emission.departure_time_ns.val, r.pacing_timer_payload.val, g.feedback.arrivals.val,
          g.feedback.outstanding_bytes.val, g.feedback.unacknowledged_bytes.val, 0, r.controller.current_rate_bps.val⟩) := by
  have deadline : (senderState g r).rtoDeadlineNs.getD 0 = r.rto_deadline_ns.val := by
    by_cases on : r.rto_ns.val ≠ 0 ∧ r.snd_una.val < g.bytes_emitted.val
    · simp [senderState, on]
    · have none_ : (senderState g r).rtoDeadlineNs = none := ite_eq_right on
      rw [none_, quiet none_]
      rfl
  have armed : (senderState g r).pacer.due.isSome = r.pacer_armed := by
    cases h : r.pacer_armed <;> simp only [senderState, CardProof.pacerOf, h, Bool.false_eq_true, ite_false, ite_true]
    · split <;> rfl
    · rfl
  simp only [RoceWitness.snapshot, pairOf, deadline, armed, ← stands.shows, stands.unacknowledged, stands.outstanding]
  cases g.next_emission.status <;> rfl

/-! ## The timers of a row -/

/-- The tick that the event of a row sets. -/
def tickOf (row : SenderRow) : Option Nat :=
  if row.kind = .tick then row.after.pacer.due else row.before.pacer.scheduled row.after.pacer

/-- The timeout that the event of a row cancels, and the one that it sets. -/
def timeoutOf (row : SenderRow) : RoceSpec.Replacement :=
  let new := row.after.sndUna > row.before.sndUna || (row.kind == .nack && row.inputAcknowledgment == some row.before.sndUna)
  ⟨if new then row.before.rtoDeadlineNs else none,
    if new || row.kind == .timeout || row.before.rtoDeadlineNs.isNone then row.after.rtoDeadlineNs else none⟩

def insertTimer (timers : Timers) (id token : Nat) (cancel : Bool) (kind : String) : Option Nat → Timers
  | none => timers
  | some t => timers.insert (id, cancel, token, kind, t)

/-- What the checker expects of the event of a row: these timers, and no others. -/
theorem timers_row (row : SenderRow) (timers : Timers) (id token : Nat) :
    changeTimers timers id token row =
      insertTimer (insertTimer (insertTimer timers id token false "pacing_timer" (tickOf row))
        id token true "timeout" (timeoutOf row).remove) id token false "timeout" (timeoutOf row).install := by
  have tick : tickOf row = if row.kind == .tick || row.before.pacer.due.isNone then row.after.pacer.due else none := by
    unfold tickOf Turn.Pacer.scheduled
    by_cases kind : row.kind = .tick <;> cases row.before.pacer.due <;> simp [kind]
  simp only [changeTimers, Id.run, tick, timeoutOf]
  generalize (row.after.sndUna > row.before.sndUna || (row.kind == .nack && row.inputAcknowledgment == some row.before.sndUna)) = new
  generalize (row.kind == .tick || row.before.pacer.due.isNone) = first
  cases new <;> cases first <;> cases row.after.pacer.due <;> cases row.before.rtoDeadlineNs <;> cases row.after.rtoDeadlineNs <;>
    cases row.kind == .timeout <;> rfl

variable {row : SenderRow}

/-- **A tick** sets the next tick and changes no timeout. -/
theorem tick_timers {context : scalar.host.pair.Context} {tick : Option U64} {rows : scalar.host.RoceRows}
    (ticks : Ticks context g r tick g' r' rows) (kind : row.kind = .tick) (before : row.before = senderState g r)
    (after : row.after = senderState g' r') :
    tickOf row = tick.map (·.val) ∧ timeoutOf row = ⟨none, none⟩ := by
  refine ⟨by simp only [tickOf, kind, ite_true, after, ticks.tick], ?_⟩
  have una : (senderState g' r').sndUna = (senderState g r).sndUna := by rw [ticks.state]; rfl
  have deadline : (senderState g' r').rtoDeadlineNs = (senderState g r).rtoDeadlineNs := by rw [ticks.state]; rfl
  simp only [timeoutOf, kind, before, after, una, deadline]
  cases (senderState g r).rtoDeadlineNs <;> simp

/-- **A frame** sets the next tick, and the timeout if nothing else was on its way. -/
theorem frame_timers {context : scalar.host.pair.Context} {link : LinkDescriptor} {next sourced next' sourced' end_ : U64}
    {frame : scalar.host.pair.Frame} {rows : scalar.host.RoceRows} {packet : roce.RoceEmission}
    (frames : Frames context link g r next sourced frame g' r' next' sourced' rows end_ packet)
    (chosen : (senderState g r).pacer = .waiting) (kind : row.kind = .frame) (before : row.before = senderState g r)
    (after : row.after = senderState g' r') :
    tickOf row = frame.tick_ns.map (·.val) ∧ timeoutOf row = ⟨none, frame.timer_ns.map (·.val)⟩ := by
  refine ⟨by simp [tickOf, kind, before, after, chosen, Turn.Pacer.scheduled, Turn.Pacer.due, frames.tick], ?_⟩
  have state : senderState g' r' = _ := congrArg Prod.fst frames.step
  have una : (senderState g' r').sndUna = (senderState g r).sndUna := by rw [state]; rfl
  have deadline : (senderState g' r').rtoDeadlineNs = (send (senderConfig r) context.parent.key.time_ns.val
      (senderState g r)).1.rtoDeadlineNs := by rw [state]; rfl
  simp only [timeoutOf, kind, before, after, una, deadline, frames.timer, sendTimer, send]
  have old : (senderState g r).rtoDeadlineNs = if (senderConfig r).rtoNs ≠ 0 ∧
      (senderState g r).sndUna < (senderState g r).bytesEmitted then some r.rto_deadline_ns.val else none := rfl
  rw [old]
  by_cases on : (senderConfig r).rtoNs = 0 <;> by_cases sent : (senderState g r).sndUna < (senderState g r).bytesEmitted <;>
    simp [on, sent]

/-- **An ACK or a NACK** sets a tick if none is on its way. If it is new, it cancels the timeout and sets the next one. -/
theorem reply_timers {node : NodeId} {parent : Event} {flow : FlowId} {h : RoceAckHeader} {nack full : Bool} {stop : U64}
    {timers : scalar.qp.Timers} {line : Option dcqcn.DcqcnTransitionRecord} {k : dcqcn.DcqcnAdvance}
    (replies : Replies node parent flow h nack full stop g r timers line g' r' k)
    (kind : row.kind = if nack then .nack else .ack) (input : row.inputAcknowledgment = some h.acknowledgment.val)
    (before : row.before = senderState g r) (after : row.after = senderState g' r') :
    tickOf row = timers.tick_ns.map (·.val) ∧
      timeoutOf row = ⟨timers.superseded_ns.map (·.val), timers.timer_ns.map (·.val)⟩ := by
  refine ⟨by cases nack <;> simp [tickOf, kind, before, after, replies.tick], ?_⟩
  rw [replies.timeouts]
  have una : (senderState g' r').sndUna = if fresh (senderState g r) h.acknowledgment.val nack then
      max (senderState g r).sndUna h.acknowledgment.val else (senderState g r).sndUna := by
    rw [replies.state, onFeedback]; split <;> rfl
  have deadline : (senderState g' r').rtoDeadlineNs = if fresh (senderState g r) h.acknowledgment.val nack then
      (Roce.advance (senderConfig r) parent.key.time_ns.val h.acknowledgment.val nack (senderState g r)).rtoDeadlineNs
      else (senderState g r).rtoDeadlineNs := by
    rw [replies.state, onFeedback]; split <;> rfl
  simp only [timeoutOf, kind, input, before, after, una, deadline, RoceSpec.replace, fresh_iff, Roce.advance]
  by_cases more : (senderState g r).sndUna < h.acknowledgment.val
  · have top : max (senderState g r).sndUna h.acknowledgment.val = h.acknowledgment.val := by omega
    cases nack <;> simp [more, top]
  · by_cases same : h.acknowledgment.val = (senderState g r).sndUna <;> cases nack <;>
      cases (senderState g r).rtoDeadlineNs <;> simp [more, same]

/-- **A timeout** sets the next one, and a tick if none is on its way. -/
theorem timeout_timers {parent : Event} {flow : FlowId} {full : Bool} {stop : U64} {line : Option dcqcn.DcqcnTransitionRecord}
    {deadline : U64} {tick : Option U64} (expires : Expires parent flow full stop g r line deadline tick g' r')
    (kind : row.kind = .timeout) (before : row.before = senderState g r) (after : row.after = senderState g' r') :
    tickOf row = tick.map (·.val) ∧ timeoutOf row = ⟨none, some deadline.val⟩ := by
  refine ⟨by simp [tickOf, kind, before, after, expires.tick], ?_⟩
  have una : (senderState g' r').sndUna = (senderState g r).sndUna := by rw [expires.state]; rfl
  simp [timeoutOf, kind, before, after, una, expires.deadline.2]

end RoceProof.Guard
