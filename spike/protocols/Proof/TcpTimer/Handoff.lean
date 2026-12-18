import Proof.TcpTimer.Witness
import Proof.Words

namespace TcpTimerProof
open Aeneas.Std Result RustTcpTimer.event RustTcpTimer.scalar RustTcpTimer.image RustTcpTimer.fel
open LeanGuard.Days.Transport
open private Timer Timer.mk Timer.attempt Timer.deadline from LeanGuard.Days.TcpWitness

def timerView (a : TcpTimerState) : Timer :=
  Timer.mk a.attempt.val a.sequence.val a.deadline_ns.val a.generation.val a.rto_ns.val

def token (node : NodeId) (a : TcpTimerState) : SupersededTimer :=
  ⟨node, a.attempt, a.deadline_ns⟩

theorem token_describes (node : NodeId) (a : TcpTimerState) (src : Source)
    (h : node.val = src.node) : Describes (token node a) src (timerView a) := by
  exact ⟨h, rfl, rfl⟩

abbrev Tokens := alloc.vec.Vec SupersededTimer

def empty : Tokens := alloc.vec.Vec.from [] (Nat.zero_le _)

theorem record_refines (s : TransitionState) (node : NodeId) (a : TcpTimerState)
    (room : s.superseded_timers.val.length < Usize.max) :
    ∃ q, TransitionState.cancel_superseded_timer s node a =
      ok {s with superseded_timers := q} ∧
      q.val = s.superseded_timers.val ++ [token node a] := by
  obtain ⟨q, push, val⟩ := Protocols.success
    (alloc.vec.Vec.push_spec s.superseded_timers (token node a) room)
  refine ⟨q, ?_, val⟩
  unfold token at push
  simp [TransitionState.cancel_superseded_timer, push]

theorem capture_refines (s : TransitionState) :
    ∃ rows, TransitionState.capture_cancellations s = ok rows ∧
      rows.val = s.superseded_timers.val := by
  exact ⟨_, rfl, by simp [alloc.vec.Vec.deref]⟩

theorem take_refines (s : TransitionState) (sink : Tokens)
    (room : sink.val.length + s.superseded_timers.val.length ≤ Usize.max) :
    ∃ out, TransitionState.take_superseded_timers s sink =
      ok ({s with superseded_timers := empty}, out) ∧
      out.val = sink.val ++ s.superseded_timers.val := by
  have h : (sink.val ++ s.superseded_timers.val).length ≤ Usize.max := by
    rwa [List.length_append]
  refine ⟨alloc.vec.Vec.from _ h, ?_, alloc.vec.Vec.from_val _ h⟩
  simp [TransitionState.take_superseded_timers, RustTcpTimer.alloc.vec.Vec.append, room, empty]

def timers : ScalarFutureEvents → List Entry
  | .Small s => s.timers
  | .Radix s => s.timers

def replace (f : ScalarFutureEvents) (xs : List Entry) : ScalarFutureEvents :=
  match f with
  | .Small s => .Small {s with timers := xs}
  | .Radix s => .Radix {s with timers := xs}

/-- For either queue representation only the timer map can change.
    In particular the radix clock, bucket minima and heap are preserved. -/
theorem future_refines (f : ScalarFutureEvents) (t : SupersededTimer) (src : Source) (old : Timer)
    (id : Describes t src old) (hs : Ordered (timers f)) (ix : Indexed (timers f))
    (ph : Phased (timers f)) :
    ScalarFutureEvents.remove_superseded_timer f t =
      ok (reply t ((timers f).find? (requested src old)),
          replace f ((timers f).eraseP (requested src old))) := by
  have run := cancellation_phased id hs ix ph
  cases f <;> simp only [timers] at run <;>
    simp [ScalarFutureEvents.remove_superseded_timer, FutureEvents.remove_superseded_timer,
      RadixFutureEvents.remove_superseded_timer, timers, run, replace]

/-- One cancellation at a dispatch with an empty pending buffer. Certificate
    and queue owner see the same identity, and the queue consumes the
    earliest event satisfying the witness's live-timer predicate. -/
theorem handoff_refines (s : TransitionState) (node : NodeId) (a : TcpTimerState)
    (src : Source) (f : ScalarFutureEvents)
    (init : s.superseded_timers.val = []) (locality : node.val = src.node)
    (hs : Ordered (timers f)) (ix : Indexed (timers f)) (ph : Phased (timers f)) :
    ∃ q rows out t, TransitionState.cancel_superseded_timer s node a =
        ok {s with superseded_timers := q} ∧
      TransitionState.capture_cancellations {s with superseded_timers := q} = ok rows ∧
      TransitionState.take_superseded_timers {s with superseded_timers := q} empty =
        ok (s, out) ∧ rows.val = [t] ∧ out.val = [t] ∧
      Describes t src (timerView a) ∧
      ScalarFutureEvents.remove_superseded_timer f t =
        ok (reply t ((timers f).find? (requested src (timerView a))),
          replace f ((timers f).eraseP (requested src (timerView a)))) := by
  have room : s.superseded_timers.val.length < Usize.max := by
    rw [init]
    scalar_tac
  obtain ⟨q, recd, qval⟩ := record_refines s node a room
  rw [init, List.nil_append] at qval
  let next := {s with superseded_timers := q}
  obtain ⟨rows, captured, rowsval⟩ := capture_refines next
  obtain ⟨out, drained, outval⟩ := take_refines next empty (by
    change 0 + q.val.length ≤ Usize.max
    rw [Nat.zero_add]
    exact q.property)
  have reset : {next with superseded_timers := empty} = s := by
    have h : empty = s.superseded_timers := alloc.vec.Vec.ext _ _ init.symm
    rw [h]
  rw [reset] at drained
  have desc := token_describes node a src locality
  exact ⟨q, rows, out, token node a, recd, captured, drained, rowsval.trans qval, outval.trans qval,
    desc, future_refines f _ _ _ desc hs ix ph⟩

end TcpTimerProof
