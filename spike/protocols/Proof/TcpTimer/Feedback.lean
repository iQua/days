import Proof.TcpTimer.Ownership

namespace TcpTimerProof

open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar
open LeanGuard.Days.Transport LeanGuard.Days.TcpEventLog
open private Flow Flow.mk Flow.state Flow.sent Flow.ledger Timer State State.mk State.control
  State.next State.ack State.last State.generation State.srtt State.variation State.rto State.timer
  feedback matchesTimer from LeanGuard.Days.TcpWitness

/-- The non-timer columns checked by TcpWitness.feedback on a timeout.
    The separate TCP event-log checker validates the controller itself. -/
def timeoutRow (src : Source) (f : Flow) (step : Step) (r : Row) : Prop :=
  ∃ algorithm, parseAlgorithm src.algorithm = .ok algorithm ∧
    (r.nodeId == src.node && r.flowId == src.flow && r.mssBytes == src.size &&
      r.algorithm == algorithm && r.before == State.control (Flow.state f) &&
      step.row.event.key == ⟨r.timeNs, r.eventPhase, r.eventOriginNode, r.eventOriginSequence⟩ &&
      r.flightBytes == State.next (Flow.state f) - State.ack (Flow.state f)) = true ∧
    (r.kind == .timeout && r.recoveryHighInput == some (State.next (Flow.state f))) = true

/-- The exact witness poststate on expiry. This is a statement about
    LeanGuard. The Rust host's inline RTO backoff is outside this group. -/
def expired (f : Flow) (r : Row) : Flow :=
  let s := Flow.state f
  Flow.mk (State.mk r.after (State.next s) (State.ack s) (State.last s) (State.generation s)
    (State.srtt s) (State.variation s) (min 60000000000 (2 * State.rto s)) none)
    (Flow.sent f) (Flow.ledger f)

private theorem accepted_bind {α β : Type} {m : Except String α} {f : α → Except String β} {x : β} :
    (m >>= f) = .ok x ↔ ∃ y, m = .ok y ∧ f y = .ok x := by
  cases m <;> simp [Bind.bind, Except.bind]

private theorem accepted_guard {line : Nat} {b : Bool} {message : String} {u : Unit} :
    LeanGuard.Shared.require line b message = .ok u ↔ b = true := by
  cases b <;> cases u <;> simp [LeanGuard.Shared.require, throw, throwThe, Pure.pure, Except.pure]

theorem timeout_feedback_iff (src : Source) (f : Flow) (step : Step) (r : Row) (rs : List Row)
    (p : LeanGuard.Shared.Witness.Packet) (hp : step.packet = some p)
    (ht : step.row.event.kind = "timeout") (out : Flow × List Row × Bool × Bool) :
    feedback src f step (r :: rs) = .ok out ↔
      timeoutRow src f step r ∧
      (State.timer (Flow.state f)).any (matchesTimer src · step.row.event) = true ∧
      out = (expired f r, rs, true, false) := by
  simp only [feedback, hp, ht, beq_self_eq_true, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ite_false, ite_true, accepted_bind, accepted_guard, Pure.pure,
    Except.pure, Except.ok.injEq, Bool.and_eq_true, timeoutRow, expired, Nat.add_zero]
  simp [and_assoc]
  intros
  exact eq_comm

theorem head_live_iff {src : Source} {old : Timer} {t : SupersededTimer}
    {x : Entry} {xs : List Entry} (id : Describes t src old)
    (hs : Ordered (x :: xs)) (ix : Indexed (x :: xs)) (ph : Phased (x :: xs)) :
    matchesTimer src old (view x.2) = true ↔
      remove_superseded_timer (x :: xs) t = ok (.Ok x.2, xs) := by
  constructor
  · intro matchEvent
    have req : requested src old x = true := matchEvent
    rw [cancellation_phased id hs ix ph, List.find?_cons_of_pos req, List.eraseP_cons_of_pos req]
    rfl
  · exact fun run => (cancellation_success id hs ix ph run).1

/-- When the witness trigger is the head timeout, the exact decision of
    the extracted Rust cancellation helper supplies the live-timer test
    in the real controller-input check, in both directions. -/
theorem feedback_entry_iff (src : Source) (f : Flow) (step : Step) (r : Row) (rs : List Row)
    (p : LeanGuard.Shared.Witness.Packet) (hp : step.packet = some p) (x : Entry) (xs : List Entry)
    (ht : x.2.kind = .RetransmissionTimeout) (row : step.row.event = view x.2)
    (old : Timer) (live : State.timer (Flow.state f) = some old)
    (t : SupersededTimer) (id : Describes t src old)
    (hs : Ordered (x :: xs)) (ix : Indexed (x :: xs)) (ph : Phased (x :: xs))
    (out : Flow × List Row × Bool × Bool) :
    feedback src f step (r :: rs) = .ok out ↔
      timeoutRow src f step r ∧
      remove_superseded_timer (x :: xs) t = ok (.Ok x.2, xs) ∧
      out = (expired f r, rs, true, false) := by
  have kind : step.row.event.kind = "timeout" := by simp [row, view, ht, label]
  rw [timeout_feedback_iff src f step r rs p hp kind out, live, row, Option.any_some,
    head_live_iff id hs ix ph]

end TcpTimerProof
