import Proof.Roce.Transit
import Proof.Roce.Stability

/-! The next host event sees a genuine floor only when both the
cursor and cumulative ACK are below the total. Holding such a floor
does not leave an armed tick behind. -/

namespace RoceProof

open Aeneas Aeneas.Std RustTime RustTime.scalar RustTime.event RustTime.image RustTime.dcqcn
open LeanGuard.Days.Roce
open PfcControl.Grid (senderConfig senderState status pacerFor)

variable {g j k : FlowGeneratorState} {r a : RoceGenerator}
  {next sourced count now stop m b : U64} {node : NodeId} {priority : U8} {tick : qp.Tick}
  {h : RoceAckHeader} {nack : Bool} {d : DcqcnController} {t : Option U64}

theorem floor_view (j : FlowGeneratorState) (a : RoceGenerator) :
    floorOk j a ↔
    (a.window_parked = true → (senderState j a).pacer = .parked ∧
      (senderState j a).nextPsn < (senderConfig a).totalBytes ∧
      (senderState j a).sndUna < (senderConfig a).totalBytes) := by
  simp [floorOk, senderState, senderConfig, pacerFor]
  grind

theorem floor_tick {c : SenderConfig} {s : SenderState} {n due rate stop : Nat}
    (park : RoceSpec.tickFloor c n false
      (decide (s.nextPsn < c.totalBytes ∧ windowBound c rate s))
      (RoceSpec.tick c s rate n due stop false) ≠ none) :
    let y := (RoceSpec.tick c s rate n due stop false).state
    y.pacer = .parked ∧ y.nextPsn < c.totalBytes := by
  by_cases held : s.nextPsn < c.totalBytes ∧ windowBound c rate s
  · simp [RoceSpec.tick, held, onWindowBlockedTick, settle]
    grind
  · simp only [RoceSpec.tickFloor, Bool.false_eq_true, ite_false, decide_eq_false held] at park
    split at park
    · assumption
    · contradiction

theorem Paced.floor_ok (order : Prefix (senderConfig r) (senderState g r))
    (step : Paced g r next sourced node count now priority (openTick g r now stop)
      tick j a m b) : floorOk j a := by
  rw [floor_view, step.config, step.view]
  intro parked
  have floor := step.floor
  rw [windowFloor, ite_eq_left parked] at floor
  have present := floor.symm.trans_ne (Option.some_ne_none _)
  have edge := floor_tick (c := senderConfig r) (s := senderState g r)
    (rate := r.controller.current_rate_bps.val) (n := now.val) (due := controllerDue r.controller)
    (stop := stop.val) present
  have ordered := order.tick r.controller.current_rate_bps.val now.val (controllerDue r.controller)
    stop.val false
  exact ⟨edge.1, edge.2, ordered.una.trans_lt edge.2⟩

theorem ack_before {c : SenderConfig} {s : SenderState} {n ack : Nat}
    (cursor : s.nextPsn < c.totalBytes) (unfinished : max s.sndUna ack < c.totalBytes) :
    (ackState c n ack nack s).nextPsn < c.totalBytes := by
  simp only [ackState, afterAck, withDeadline]
  split
  · cases nack <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  · exact cursor

theorem Reacted.floor_ok (entry : floorOk g r)
    (step : Reacted g r h nack now stop d j a t)
    (settled : senderState k a = responseView j a) : floorOk k a := by
  rw [floor_view, settled]
  intro retained
  have keep := step.floor.1
  rw [retained, eq_comm, Bool.and_eq_true] at keep
  obtain ⟨old, wait⟩ := keep
  rw [waiting_view, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at wait
  refine ⟨wait.1, ?_, wait.2⟩
  have cursor : r.next_psn.val < r.pacer.total_bytes.val := (entry old).2.2.1
  have unfinished : a.snd_una.val < (senderConfig a).totalBytes := wait.2
  rw [step.una, step.config] at unfinished
  rw [step.config, step.view, intended, (feedback_data _).cursor]
  exact ack_before cursor unfinished

theorem Expired.floor_ok (step : Expired g r now stop j a m t) : floorOk k a := by
  intro park
  simp [step.clear] at park

end RoceProof
