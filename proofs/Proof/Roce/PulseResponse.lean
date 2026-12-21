import Proof.Roce.PulseReply

/-! The actual supersession and installation descriptors determine
the response bill. The reply's stale branch still uses one arrival. -/

namespace RoceProof

open LeanGuard.Days.Roce
open RoceSpec (slots packets)

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.scalar RustTime.event RustTime.dcqcn
open PfcControl.Grid (senderConfig senderState)

def responseClock (g : FlowGeneratorState) (r : RoceGenerator) :=
  clocksOf (responseView g r) (windowFloor g r)

variable {g j : FlowGeneratorState} {r a : RoceGenerator} {parent : Event}
    {now stop : U64} {h : RoceAckHeader} {nack : Bool} {d : DcqcnController}
    {tick : Option U64}

theorem Reacted.pulse (step : Reacted g r h nack now stop d j a tick)
    {phase : Nat} (arrival : phase ≤ now.val)
    (floor : floorOk g r) (aligned : boundary (senderConfig r) r.snd_una.val = true)
    (upper : h.acknowledgment.val ≤ r.pacer.total_bytes.val)
    (valid : boundary (senderConfig r) h.acknowledgment.val = true)
    (fits : ackFits g r h.acknowledgment nack now) :
    let timers := changes g r h.acknowledgment nack now tick
    Pulse (senderConfig r) stop.val (initialState g r) (responseClock j a) now.val phase phase
      ⟨0, tick.isSome.toNat, 1, timers.timer_ns.isSome.toNat⟩ := by
  intro timers
  have delta' := changes_refine g r h.acknowledgment nack now tick fits
  have timer : timers.timer_ns.isSome =
      (RoceSpec.replace (senderConfig r) (senderState g r)
        h.acknowledgment.val now.val nack).install.isSome := by
    rw [← delta', delta, Option.isSome_map]
  have old (held : windowFloor g r ≠ none) : pendingTick (senderState g r) = none := by
    have on : r.window_parked = true := by cases h : r.window_parked <;> simp_all [windowFloor]
    simp [pendingTick, senderState, PfcControl.Grid.pacerFor, (floor on).1, (floor on).2.1]
  have retain : windowFloor j a = none ∨ windowFloor j a = windowFloor g r := by
    cases bit : a.window_parked
    · exact .inl (by simp [windowFloor, bit])
    · have original := (Bool.and_eq_true_iff.mp (step.floor.1.symm.trans bit)).1
      exact .inr (by simp [windowFloor, bit, original, step.floor.2 bit])
  have live (held : windowFloor j a ≠ none) :
      (intended g r h nack now stop d).state.pacer = .parked ∧
      (intended g r h nack now stop d).state.sndUna < (senderConfig r).totalBytes := by
    have bit : a.window_parked = true := by cases h : a.window_parked <;> simp_all [windowFloor]
    have keep := (Bool.and_eq_true_iff.mp (step.floor.1.symm.trans bit)).2
    rw [waiting_view, step.view, step.config] at keep
    simpa using keep
  rw [responseClock, step.view, timer, ← Option.isSome_map (f := UScalar.val) (x := tick), step.timer]
  exact feedback_pulse _ arrival (timed_right g r) aligned upper valid old retain rfl live step.stopQuery

theorem Expired.pulse {deadline : U64} (phase : Nat) (step : Expired g r now stop j a deadline tick)
    (active : (senderState g r).rtoDeadlineNs = some now.val) :
    Pulse (senderConfig r) stop.val (initialState g r) (responseClock j a) now.val phase phase
      ⟨0, tick.isSome.toNat, 0, 1⟩ := by
  rw [responseClock, step.view, ← Option.isSome_map (f := UScalar.val) (x := tick), step.tickTime,
    show windowFloor j a = none by simp [windowFloor, step.clear]]
  exact timeout_pulse (timed_right g r) active (alarm_stop g r now stop)

end RoceProof
