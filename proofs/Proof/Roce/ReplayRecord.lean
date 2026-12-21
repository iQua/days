import Proof.Roce.Replay
import Proof.Roce.HostTick
import Proof.Roce.Install

/-! The typed rows of the extracted sender and the PFC host role feed
the same replay functions as the event log. -/

namespace RoceProof

open Aeneas Aeneas.Std Result RustTime RustTime.scalar RustTime.event RustTime.image
open RustTime.roce RustTime.mechanism_trace LeanGuard.Days.Roce LeanGuard.Days.RoceEventLog
open PfcControl.Grid (senderConfig senderView senderState resumeRecord)
open PfcControl.HostRole (Signal Reply responseAction expected)
open PfcControl.Host (responseInput)

variable {parent : Event} {g post j : FlowGeneratorState} {r a : RoceGenerator}
  {next sourced count k v stop : U64} {priority : U8} {before : RoceSenderView}

theorem Paced.replayed {tick : qp.Tick} (after : RoceSenderView) (due : U64)
    (line : Nat) (floor : Option Nat)
    (step : Paced g r next sourced parent.target count parent.key.time_ns priority
      (openTick g r parent.key.time_ns stop) tick post a k v)
    (order : r.snd_una.val ≤ r.next_psn.val)
    (hb : senderView before = senderState g r)
    (ha : senderView after = senderState post a) (hd : due.val = controllerDue a.controller) :
    let row := senderRow (senderRecord parent.key parent.target post.flow .Tick (tickPark tick)
      priority a tick.rate none tick.emission before after due) line
    let out := openTick g r parent.key.time_ns stop
    replaySender row a.controller.current_rate_bps.val floor = out ∧
      row.emission = out.emission ∧ replayFloor row floor = windowFloor post a := by
  intro row out
  have hc : row.config = senderConfig r := step.config
  have hr := step.control
  have off : row.classPaused = false := by
    change (match tickPark tick with | some .ClassPaused => true | _ => false) = false
    unfold tickPark
    cases tick.blocked_class <;> rfl
  have gate : row.windowBlocked = decide (held g r) := by
    change (match tickPark tick with | some .WindowBlocked => true | _ => false) = _
    rw [tickPark, step.blocked]
    by_cases h : held g r <;> simp [h]
  have closed : row.windowBlocked =
      closedTick row.config row.before a.controller.current_rate_bps.val row.classPaused := by
    rw [gate, hc, hr, show row.before = senderState g r from hb]
    rw [off]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp only [closedTick, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  have eq : out = RoceSpec.tick row.config row.before a.controller.current_rate_bps.val
      row.key.timeNs row.controllerDueNs stop.val row.classPaused := by
    rw [show row.controllerDueNs = controllerDue a.controller from hd, hc, hr,
      show row.before = senderState g r from hb, off]
    rfl
  have send : row.emitted = out.emission.isSome := by
    change tick.emission.isSome = _
    rw [← show tick.emission.map emitted = out.emission from step.packet, Option.isSome_map]
  have ord : row.before.sndUna ≤ row.before.nextPsn := by
    rw [show row.before = senderState g r from hb]
    exact order
  obtain ⟨h, f⟩ := tick_replayed row _ stop.val floor rfl ord closed out eq
    (ha.trans step.view) send
  refine ⟨h, step.packet, ?_⟩
  rw [f, off, gate, hc, step.floor]
  rfl

/-- A class pause precedes credit. The first rate can still be hidden
at this point in an event log. -/
theorem paused_replayed (parent : Event) (g : FlowGeneratorState) (r : RoceGenerator)
    (priority : U8) (before after : RoceSenderView) (due : U64) (line rate : Nat)
    (floor : Option Nat) (hb : senderView before = senderState g r) :
    let row := senderRow {resumeRecord parent.key parent.target g.flow priority r before
      after due with kind := .Tick, class_paused := true} line
    replaySender row rate floor =
        onPausedTick (senderConfig r) r.controller.current_rate_bps.val (senderState g r) ∧
      replayFloor row floor = none := by
  intro row
  constructor
  · change onPausedTick (senderConfig r) rate (senderView before) = _
    rw [hb]
    simp [onPausedTick, settle]
  · rfl

def answerRow (parent : Event) (signal : Signal) (post : FlowGeneratorState) (a : RoceGenerator)
    (priority : U8) (before after : RoceSenderView) (due : U64) : RoceSenderRecord :=
  let x := responseInput (responseAction signal)
  senderRecord parent.key parent.target post.flow x.1 none priority a none x.2 none before after due

theorem Response.replayed {signal : Signal} {within : Bool} {log : Option MechanismTransitionRecord}
    (step : Response parent signal g j r a within)
    (reply : Reply parent signal priority true before j post a log)
    (hb : senderView before = senderState g r) (line : Nat) :
    ∃ after due,
      let record := answerRow parent signal post a priority before after due
      let row := senderRow record line
      let check := replaySender row a.controller.current_rate_bps.val (windowFloor g r)
      log = some (.Roce (.Sender record)) ∧
        check.state = senderState post a ∧
        (replayFloor row (windowFloor g r)).isSome = a.window_parked := by
  obtain ⟨after, due, ha, hd, logged⟩ := reply.trace
  refine ⟨after, due, ?_⟩
  intro record row check
  have hc : row.config = senderConfig r := step.config
  have old : row.before = senderState g r := hb
  have observed : row.after = senderState post a := ha
  have view := (step.finish reply).1
  have next := observed.trans view
  have clock : row.controllerDueNs = DcqcnProof.due a.controller := hd
  have stamp : row.key.timeNs = parent.key.time_ns.val := rfl
  have result := step.transport.window
  refine ⟨logged, ?_⟩
  rw [view, result]
  unfold check
  cases signal with
  | none =>
    have h := timeout_replayed row a.controller.current_rate_bps.val within (windowFloor g r)
      rfl rfl (by rw [hc, stamp, old]; exact next)
    rw [h.1, h.2, hc, stamp, old]
    exact ⟨rfl, rfl⟩
  | some input =>
    obtain ⟨nack, h⟩ := input
    have echo : row.inputCeEcho = some h.ce_echo := by cases nack <;> rfl
    let out := onFeedback (senderConfig r) a.controller.current_rate_bps.val parent.key.time_ns.val
      h.acknowledgment.val (controllerDue a.controller) nack (some h.ce_echo) within
      (windowFloor g r) (senderState g r)
    have recovers := feedback_replayed row a.controller.current_rate_bps.val h.acknowledgment.val
      nack within (windowFloor g r) (by cases nack <;> rfl) (by cases nack <;> rfl) rfl out
      (by rw [hc, stamp, clock, echo, old]) next
    rw [recovers.1, recovers.2, hc]
    refine ⟨rfl, ?_⟩
    change _ = ((windowFloor g r).isSome && out.state.pacer == .parked &&
      decide (out.state.sndUna < (senderConfig r).totalBytes))
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    split <;> simp <;> grind

theorem resume_record_replayed (parent : Event) (g : FlowGeneratorState) (r : RoceGenerator)
    (priority : U8) (before after : RoceSenderView) (due : U64) (line : Nat) (within : Bool)
    (hb : senderView before = senderState g r)
    (ha : senderView after = (onResume (senderConfig r) r.controller.current_rate_bps.val
      parent.key.time_ns.val within (senderState g r)).state) :
    let row := senderRow (resumeRecord parent.key parent.target g.flow priority r before after due) line
    replaySender row r.controller.current_rate_bps.val none =
        onResume (senderConfig r) r.controller.current_rate_bps.val parent.key.time_ns.val within
          (senderState g r) ∧ replayFloor row none = none := by
  intro row
  have view : row.before = senderState g r := hb
  have h := resume_replayed row r.controller.current_rate_bps.val within none rfl rfl
    (by rw [view]; exact ha)
  rw [h.1, view]
  exact ⟨rfl, h.2⟩

end RoceProof
