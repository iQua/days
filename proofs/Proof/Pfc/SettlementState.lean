import Proof.Pfc.SettlementTransport
import Proof.Pfc.Response
import Proof.Dcqcn.Wrapper

/-! Only the ordinary transport's two byte offsets, armed flag, stop
and window decisions enter the derivation of pause-set membership. -/

namespace PfcControl.HostRole

open Aeneas Aeneas.Std RustTime.event RustTime.image RustTime.scalar
open LeanGuard.Days LeanGuard.Days.Semantics

abbrev Signal := Option (Bool × RoceAckHeader)

def interpretation : Signal → Response
  | none => .timeout
  | some (nack, h) => .feedback nack h.acknowledgment.val h.ce_echo

def floor (g : FlowGeneratorState) (r : RoceGenerator) : Option Nat :=
  if r.window_parked then some g.next_emission.departure_time_ns.val else none

def expected (parent : Event) (signal : Signal) (g : FlowGeneratorState) (prior r : RoceGenerator)
    (withinStop : Bool) : Roce.SenderState × Bool :=
  (interpretation signal).outcome (Grid.senderConfig prior) (Grid.senderState g prior)
    r.controller.current_rate_bps.val parent.key.time_ns.val (DcqcnProof.due r.controller)
    withinStop (floor g prior)

/-- The ordinary response computes timing, status and byte offsets before
the sender is settled and installed. In particular, a stopped restart
sets the generator status. The controller sets and pause index do not
enter this interface. -/
structure Transport (g staged : FlowGeneratorState) (prior r : RoceGenerator)
    (answer : Roce.SenderState × Bool) : Prop where
  writes : staged = {g with
    next_emission := {g.next_emission with
      status := staged.next_emission.status
      departure_time_ns := staged.next_emission.departure_time_ns }
    feedback := {g.feedback with arrivals := staged.feedback.arrivals }}
  total : r.pacer.total_bytes = prior.pacer.total_bytes
  next : r.next_psn.val = answer.1.nextPsn
  ack : r.snd_una.val = answer.1.sndUna
  armed : r.pacer_armed = true ↔ answer.1.pacer = .armed
  stop : r.pacer_armed = false → r.snd_una.val < r.pacer.total_bytes.val →
    (Grid.status staged.next_emission.status = .stopped ↔ answer.1.pacer = .stopped)
  window : r.window_parked = answer.2

def Settled (staged t : FlowGeneratorState) (r : RoceGenerator) : Prop :=
  Grid.senderState t r = Roce.settle (Grid.senderConfig r) r.controller.current_rate_bps.val
    (Grid.senderState staged r) (Grid.status staged.next_emission.status)

variable {g staged t : FlowGeneratorState} {prior r : RoceGenerator}

private theorem unfinished (settled : Settled staged t r) :
    ParkedWork (Grid.senderConfig r) (Grid.senderState t r) ↔
      r.pacer_armed = false ∧ Grid.status staged.next_emission.status ≠ .stopped ∧
        r.next_psn.val < r.pacer.total_bytes.val ∧ r.snd_una.val < r.pacer.total_bytes.val := by
  rw [settled]
  by_cases done : r.pacer.total_bytes.val ≤ r.snd_una.val
  · simp [ParkedWork, Grid.senderConfig, Roce.settle, Grid.senderState, Nat.not_lt_of_ge done]
  cases h : r.pacer_armed <;> cases status : staged.next_emission.status <;>
    simp [ParkedWork, Grid.senderConfig, Roce.settle, Grid.senderState, Grid.pacerFor,
      Grid.status, h, status, done]

private theorem work {answer : Roce.SenderState × Bool}
    (transport : Transport g staged prior r answer) (settled : Settled staged t r) :
    ParkedWork (Grid.senderConfig r) (Grid.senderState t r) ↔
      ParkedWork (Grid.senderConfig prior) answer.1 := by
  rw [unfinished settled]
  have next : r.next_psn.val < r.pacer.total_bytes.val ↔
      answer.1.nextPsn < (Grid.senderConfig prior).totalBytes := by
    rw [transport.total, transport.next]
    rfl
  have ack : r.snd_una.val < r.pacer.total_bytes.val ↔
      answer.1.sndUna < (Grid.senderConfig prior).totalBytes := by
    rw [transport.total, transport.ack]
    rfl
  constructor
  · rintro ⟨off, live, pending, openPair⟩
    have noArm := mt transport.armed.mpr (by simp [off])
    have noStop := mt (transport.stop off openPair).mpr live
    exact ⟨by cases h : answer.1.pacer <;> simp_all, next.mp pending, ack.mp openPair⟩
  · rintro ⟨park, pending, openPair⟩
    have off := Bool.eq_false_iff.mpr (mt transport.armed.mp (by simp [park]))
    have live := mt (transport.stop off (ack.mpr openPair)).mp (by simp [park])
    exact ⟨off, live, next.mpr pending, ack.mpr openPair⟩

/-- The settled sender's membership follows from the transport
projections and its previous membership, even on stale feedback. -/
theorem Transport.membership {parent : Event} {signal : Signal} {withinStop : Bool}
    (transport : Transport g staged prior r (expected parent signal g prior r withinStop))
    (settled : Settled staged t r) (active : Bool) (mask : Pfc.PauseMask) (priority : Nat) :
    Host.member active r.window_parked mask priority (Grid.senderConfig r) (Grid.senderState t r) ↔
      Host.member active prior.window_parked mask priority (Grid.senderConfig prior)
        (Grid.senderState g prior) ∧ ParkedWork (Grid.senderConfig r) (Grid.senderState t r) := by
  have stop : (Grid.senderState g prior).pacer = .stopped →
      (Grid.senderState g prior).status = .stopped := by
    simp [Grid.senderState, Grid.pacerFor]
    split <;> simp
  have isWindow : (floor g prior).isSome = prior.window_parked := by
    cases h : prior.window_parked <;> simp [floor, h]
  have inv := Response.inventory (interpretation signal) (Grid.senderConfig prior)
    (Grid.senderState g prior) r.controller.current_rate_bps.val parent.key.time_ns.val
    (DcqcnProof.due r.controller) withinStop (floor g prior) stop active mask priority
  dsimp only at inv
  rw [isWindow, member_work] at inv
  rw [member_work, transport.window, work transport settled]
  exact inv

end PfcControl.HostRole
