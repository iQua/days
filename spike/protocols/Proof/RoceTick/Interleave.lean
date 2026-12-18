import Proof.RoceTick.Step

namespace RoceTickProof

open Aeneas Aeneas.Std Result Protocols RustRoce RustRoce.image RustRoce.roce
open LeanGuard.Days.Roce RoceProof
open LeanGuard.Days.RoceEventLog
open LeanGuard.Days.DcqcnEventLog (Row)
open LeanGuard.Days

/-- Every successful machine step produces an actual record and a successful
    tracker update. The calling context need not supply a prior rate, payload
    order, generator validity after the first tick, or controller-join result. -/
theorem read_word {d : Network} {s : World} {a : Pair} {k : event.EventKey} {o : Output}
    {p : SenderTrack} (count : 0 < d.count.val) (align : Aligned d s p)
    (line : Nat) (arrival : Arrives d s a k)
    (run : tick (params d s a k) a.g a.r false = ok (.Ok o)) :
    ∃ rec q,
      record (params d s a k) a.g a.r a.r.controller k a.dataClass o = ok (.Roce (.Sender rec)) ∧
      senderRow rec line = projected d s a k o line ∧
      checkSenderItem (some d.stop.val) p (senderRow rec line) none = .ok q ∧
      checkWarrant q (senderRow rec line) = .ok q ∧
      Aligned d (write d s a o) q := by
  have ready := ((align.prior arrival).ready arrival).2
  obtain ⟨h, rec, recordEq, fields⟩ := tick_record _ _ _ a.r.controller _ a.dataClass false ready _ run
  obtain ⟨f, ctrl, follows⟩ := align.follows line arrival h
  have rowEq : senderRow rec line = projected d s a k o line := (fields line).fields
  rw [← rowEq] at follows
  obtain ⟨q, accepted, saved⟩ :=
    (fields line).update p none f _ (quiet_context (fields line).checked follows)
  rw [rowEq, ctrl] at saved
  have updated := align.updated line arrival h count saved
  refine ⟨rec, q, recordEq, rowEq, accepted, ?_, updated⟩
  rw [rowEq]
  exact unpaused_warrant line h updated.quiet

def owner (d : Network) (id : Nat) := (d.owner id).val

def Admissible (d : Network) (w : SenderRow) : Prop :=
  w.kind = .tick ∧ w.nodeId = owner d w.flowId ∧ w.key.timeNs ≤ d.stop.val ∧
  ∀ t, d.horizon = some t → w.key.timeNs < t

/-- Arbitrary interleavings of the raw states and shared payload cursors.
    This result holds for prefixes before the global order and final
    pending-event tests, including a prefix with live timers. -/
theorem History.replay {d : Network} {s z : World} {rows : List SenderRow} {p : SenderTrack}
    (steps : History d s rows z) (count : 0 < d.count.val) (align : Aligned d s p) :
    ∃ q, Replay d.stop.val p rows q ∧ Aligned d z q ∧ ∀ w ∈ rows, Admissible d w := by
  induction steps generalizing p with
  | done => exact ⟨p, .done _, align, by simp⟩
  | @step s z a k o rec ws line arrival run observed _ ih =>
    obtain ⟨actual, q, call, rowEq, accepted, warrant, updated⟩ :=
      read_word count align line arrival run
    simp only [observed, ok.injEq, mechanism_trace.MechanismTransitionRecord.Roce.injEq,
      RoceTransitionRecord.Sender.injEq] at call
    subst actual
    obtain ⟨t, replay, last, valid⟩ := ih updated
    have first : Admissible d (senderRow rec line) := by
      rw [rowEq]
      exact ⟨rfl, rfl, arrival.within, arrival.early⟩
    exact ⟨t, .next first.1 align.idle accepted warrant replay, last,
      List.forall_mem_cons.mpr ⟨first, valid⟩⟩

theorem History.finished {d : Network} {z : World} {rows : List SenderRow}
    {hosts : Nat → Counters} (steps : History d (start hosts) rows z)
    (count : 0 < d.count.val) (ordered : rows.IsChain fun w x => w.key < x.key)
    (ending : Ends d z) :
    Envelope d.stop.val d.horizon (owner d) rows ∧
      ∃ p, Replay d.stop.val {} rows p ∧ Aligned d z p ∧ Closed d.stop.val d.horizon p := by
  obtain ⟨p, run, align, valid⟩ := steps.replay count (Aligned.starting d hosts)
  exact ⟨⟨ordered, fun w mem => (valid w mem).1, fun w mem => (valid w mem).2.1,
    fun w mem => (valid w mem).2.2.1, fun t ht w mem => (valid w mem).2.2.2 t ht⟩,
    p, run, align, align.closed ending⟩

/-- Full sender checker, arbitrary receiver time input. No PFC or DCQCN
    rows. The sender history contains unpaused pacing timers only. -/
theorem History.sender {d : Network} {z : World} {rows : List SenderRow}
    {hosts : Nat → Counters} (steps : History d (start hosts) rows z)
    (count : 0 < d.count.val) (ordered : rows.IsChain fun w x => w.key < x.key)
    (ending : Ends d z) (latest : Nat) :
    checkSenderRows (some d.stop.val) d.horizon rows [] (some []) latest = .ok () := by
  obtain ⟨bounds, p, replay, _, closed⟩ := steps.finished count ordered ending
  exact replay_sender bounds replay closed

/-- The actual complete checker accepts every such finite tick-only trace
    within its stop and prefix horizon. The other input logs are empty. -/
theorem History.trace {d : Network} {z : World} {rows : List SenderRow}
    {hosts : Nat → Counters} (steps : History d (start hosts) rows z)
    (count : 0 < d.count.val) (ordered : rows.IsChain fun w x => w.key < x.key)
    (ending : Ends d z) :
    checkTrace (some d.stop.val) d.horizon rows [] [] (some []) = .ok () := by
  obtain ⟨bounds, p, replay, _, closed⟩ := steps.finished count ordered ending
  exact replay_trace bounds replay closed

end RoceTickProof
