import Batteries.Tactic.OpenPrivate
import LeanGuard.Days.CollectiveWitness
import Proof.Stage.OrderSpec

/-! The joined transport witness and the collective event log have different
encodings. Here the packet is looked up by payload and the dispatch stamp
and source LP are already known. -/
namespace StageProof.Replay

open LeanGuard.Shared.Witness
open private advanceStage from LeanGuard.Days.TransportStages
open private timerMatches deliveryMatches from LeanGuard.Days.CollectiveWitness

theorem transport_step (pre req : StageSpec.Counts) (cause : StageSpec.Progress) :
    let inbound := match cause with
      | .completed => false
      | .delivered _ => true
    let delta := match cause with
      | .completed => 0
      | .delivered n => n
    let post := StageSpec.advance pre cause
    advanceStage pre.finished pre.received req.finished req.received inbound delta =
      (post.finished, post.received, StageSpec.ready req post) := by
  cases cause <;> cases req <;> simp [advanceStage, StageSpec.advance, StageSpec.ready] <;>
    apply Bool.eq_iff_iff.mpr <;> simp

private theorem stamp_eq (a b : Stamp) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> first | exact Iff.rfl | simp [BEq.beq, instBEqStamp.beq]

/-- The payload comes from the witness packet table, and S1 supplies its
value. The checker verifies the request and all descriptor fields it carries. -/
theorem timer_child (t : StageSpec.Timer) (now stop host width cursor flow : Nat)
    (live : now + t.waitNs ≤ stop) (e : Event) (p : Packet) (label : Stamp)
    (token : e.payload = StageSpec.token host width cursor) :
    timerMatches e p label host flow (now + t.waitNs) t.isNotify t.bytes = true ↔
      (StageSpec.release t now stop host width cursor).requests =
        [.timer e.target e.payload e.key.time] ∧
      e.kind = "pacing_timer" ∧ e.key.phase = 1 ∧ e.key.origin = host ∧
      p.stamp = label ∧ p.flow = flow ∧
      p.kind = (if t.isNotify then "stage_notify" else "data") ∧ p.bytes = t.bytes ∧
      p.ce = false := by
  cases t <;> simp [timerMatches, StageSpec.release, live, token, StageSpec.Timer.bytes,
    StageSpec.Timer.isNotify, stamp_eq] <;> grind

theorem delivery_child (lead lane chunk origin host target payload : Nat) (e : Event) :
    deliveryMatches e host target (origin + lead + lane) payload = true ↔
      (StageSpec.expire (.notify lead lane chunk) origin target payload).requests =
        [.delivery e.target e.payload e.key.time] ∧
      e.kind = "remote_arrival" ∧ e.key.phase = 0 ∧ e.key.origin = host ∧ e.hop = none := by
  simp [deliveryMatches, StageSpec.expire, StageSpec.Timer.duration, StageSpec.Timer.isNotify,
    Nat.add_assoc]
  grind

open private expectedTimerSender
  DerivedStage
  DerivedStage.carrier
  DerivedStage.chunk
  TimerPhase.armed
  TimerPhase.stopped
  TimerPhase.done from LeanGuard.Days.CollectiveWitness

/-- Sender views at release and at completion. The packet table binds the
payload of an armed timer. A stopped timer has no such binding. -/
theorem timer_sender (s : DerivedStage) (t : StageSpec.Timer) (now stop host width cursor : Nat)
    (kind : (DerivedStage.carrier s == "notify") = t.isNotify)
    (size : t.isNotify → DerivedStage.chunk s = t.bytes) :
    let r := StageSpec.release t now stop host width cursor
    let f := StageSpec.expire t now 0 r.payload
    (if now + t.waitNs ≤ stop then
       expectedTimerSender s (TimerPhase.armed (now + t.waitNs) (StageSpec.token host width cursor))
     else expectedTimerSender s (TimerPhase.stopped (now + t.waitNs))) =
      ⟨0, 0, if r.status = .scheduled then "scheduled" else "stopped",
        r.deadline, r.payload, 0, 0, 0, 0, 0⟩ ∧
    (now + t.waitNs ≤ stop → expectedTimerSender s (TimerPhase.done r.deadline r.payload) =
      ⟨f.packets, f.bytes, "finished", r.deadline, r.payload, 0, 0, 0, 0, 0⟩) := by
  cases t <;> simp [StageSpec.release, StageSpec.expire, expectedTimerSender, kind,
    StageSpec.Timer.bytes, StageSpec.Timer.isNotify] at * <;> split <;> simp_all

end StageProof.Replay
