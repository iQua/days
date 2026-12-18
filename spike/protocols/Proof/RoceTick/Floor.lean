import Proof.RoceTick.Checker

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

def storedFloor (l : Landing) : Option Nat :=
  if l.r.window_parked then some l.g.next_emission.departure_time_ns.val else none

/-- A parked tick with a stop query is exactly a send that closed the window. -/
theorem closing_floor (c : SenderConfig) (rate now due : Nat) (inside : Bool)
    (s : SenderState) (hm : 0 < c.mtuBytes) (ho : Ordered s) :
    let out := onTick c rate rate now due inside s
    (if out.emission.isSome && out.state.pacer = .parked && out.state.nextPsn < c.totalBytes
      then some (now + c.pacingIntervalNs) else none) =
    (if out.stopQuery.isSome ∧ out.state.pacer = .parked then out.stopQuery else none) := by
  have ord := (debit_ordered c rate now s hm ho).1
  simp only [factor, finish_cases]
  generalize debit c rate now s = d at ord ⊢
  by_cases hp : d.1.nextPsn < c.totalBytes
  case neg =>
    have stay : (park c rate d.1).nextPsn = d.1.nextPsn := rfl
    simp [hp, stay]
  have hu := ord.progress.trans_lt hp
  cases inside
  · simp [hp, stop_state c rate d.1 _ hu]
  · cases hc : closePark c rate due (now + c.pacingIntervalNs) d.1 d.2
    · simp [hp, (keep_state _ _ _ _).1]
    · have sent : d.2.isSome := by
        simp only [closePark, Bool.and_eq_true] at hc
        exact hc.1.1.1
      have stay : (park c rate d.1).nextPsn = d.1.nextPsn := rfl
      simp [hp, sent, park_state, stay]

/-- Scalar's hidden window bit and departure field encode the exact
    floor saved by the checker's tick branch, including the blocked tick
    itself and the tick after a closing send. -/
theorem record_floor (i : Input) (g : FlowGeneratorState) (r : RoceGenerator)
    (key : event.EventKey) (dataClass : U8) (paused : Bool) (o : Output) (line : Nat)
    (ready : Ready i g r key) (h : Faithful i g r paused o) (hw : r.window_parked = false) :
    restartFloor (row i g r key dataClass o line) = storedFloor o.landing := by
  have sent : o.sent.isSome = (predicted i g r paused).emission.isSome := by
    rw [← h.emissionEq, Option.isSome_map]
  simp only [restartFloor, row, rowKey, storedFloor, h.scheduled.parked,
    h.scheduled.departure, h.reasonEq, sent, h.scheduled.observed.state,
    ready.clock, ready.departure]
  unfold predicted
  match reason g r paused with
  | some .WindowBlocked => rfl
  | some .ClassPaused => simp [reference, onPausedTick, parkFlags, marked, hw]
  | none =>
    have domain := domain_valid _ _ ready.config ready.state
    have floor := closing_floor (senderConfig r) r.controller.current_rate_bps.val i.now.val
      (controllerDue r.controller) (within i (senderConfig r)) (senderState g r)
      domain.mtu domain.ordered
    dsimp only at floor
    simp only [reference, parkFlags, Bool.false_eq_true, ite_false, Bool.not_false,
      Bool.true_and, marked, hw]
    refine Eq.trans floor ?_
    have get (q : Option Nat) (p : Pacer) :
        (if q.isSome ∧ p = .parked then q else none) =
        (if (if q.isSome ∧ p = .parked then true else false) then
          some (q.getD i.now.val) else none) := by
      cases q <;> simp
    exact get _ _

theorem next_timer {i : Input} {g : FlowGeneratorState} {r : RoceGenerator}
    {paused : Bool} {o : Output} (h : Faithful i g r paused o) :
    o.landing.next = if o.landing.r.pacer_armed then
      some o.landing.g.next_emission.departure_time_ns else none := by
  have next := h.scheduled.next
  rw [← h.scheduled.observed.state] at next
  cases hnext : o.landing.next <;> cases ha : o.landing.r.pacer_armed <;>
    simp [hnext, ha, senderState, pacerFor] at next ⊢
  · simp [next.2.1] at next
  · rw [UScalar.eq_equiv]; exact next

end RoceTickProof
