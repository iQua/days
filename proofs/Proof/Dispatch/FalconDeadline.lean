import Proof.Dispatch.FalconSettled

/-! # The deadline at the next event of a Falcon sender

The event with the saved time is itself pending. At every earlier event the
same clamp therefore gives the same deadline. A tick runs `settle` without
changing the sender, so neither withdrawal nor replacement can occur. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime

variable {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {s : falcon.FalconSender}
  {now stop : U64} {t : scalar.qp.Timers} {start finish : Nat}

/-- The deadline at an event boundary. The raw time is recomputed on the endpoint. -/
def Deadline (s : falcon.FalconSender) (timer : Option U64) (atNs stop : Nat) : Prop :=
  ∃ d, falcon.due_ns s = ok d ∧ timer.map (·.val) = clamped atNs stop (d.map (·.val))

variable {timer : Option U64} {last : Nat}

namespace Deadline

/-- The initial bound is the time of the least pending event. The other
    inequality comes from the presence of the named timeout in the queue. -/
theorem checked {first : U64}
    (run : validate.falcon.timer_agrees timer s first stop = ok true)
    (pending : ∀ time ∈ timer.toList, first.val ≤ time.val) :
    Deadline s timer first.val stop.val := by
  unfold validate.falcon.timer_agrees at run
  obtain ⟨d, raw, run⟩ := CardProof.ran run
  refine ⟨d, raw, ?_⟩
  cases timer with
  | none =>
    cases d with
    | none => rfl
    | some due =>
      have late : stop.val < due.val := of_decide_eq_true (CardProof.same run)
      have over : ¬max first.val due.val ≤ stop.val := by omega
      simp [clamped, Option.filter, over]
  | some time =>
    have first_le := pending time (by simp)
    cases d with
    | none => cases CardProof.same run
    | some due =>
      dsimp only at run
      split at run
      swap; · cases CardProof.same run
      rename_i starts
      split at run
      swap; · cases CardProof.same run
      rename_i stops
      have value : max first.val due.val = time.val := by
        split at run
        · rename_i exactTime
          rw [exactTime, max_eq_right first_le]
        · have cut : time.val ≤ first.val := of_decide_eq_true (CardProof.same run)
          have earlier : due.val ≤ time.val := starts
          omega
      have live : time.val ≤ stop.val := stops
      simp [clamped, Option.filter, value, live]

theorem advance (old : Deadline s timer start last) (order : start ≤ finish)
    (pending : ∀ time ∈ timer.toList, finish ≤ time.val) : Deadline s timer finish last := by
  obtain ⟨d, raw, arm⟩ := old
  refine ⟨d, raw, arm.trans ?_⟩
  cases d with
  | none => rfl
  | some d =>
    by_cases passed : finish ≤ d.val
    · simp [clamped, max_eq_right passed, max_eq_right (order.trans passed)]
    by_cases expired : max start d.val ≤ last
    · cases timer with
      | none => simp [clamped, Option.filter, expired] at arm
      | some time =>
        have early := pending time (by simp)
        simp [clamped, Option.filter, expired] at arm
        simp only [clamped, Option.map_some, max_eq_left (Nat.le_of_not_le passed), show max start d.val = finish by omega]
    · have late : ¬max finish d.val ≤ last := by omega
      simp [clamped, Option.filter, expired, late]

theorem named (old : Deadline s (some now) start last) :
    start ≤ now.val ∧ now.val ≤ last := by
  obtain ⟨d, _, arm⟩ := old
  cases d with
  | none => cases arm
  | some d =>
    simp only [clamped, Option.map_some, Option.filter] at arm
    split at arm
    · rename_i within
      rw [Option.some.inj arm]
      exact ⟨le_max_left _ _, of_decide_eq_true within⟩
    · cases arm

theorem absent (old : Deadline s none start last) (live : start ≤ last) {d : U64}
    (time : falcon.due_ns s = ok (some d)) : last < d.val := by
  obtain ⟨_, raw, arm⟩ := old
  cases CardProof.same (raw.symm.trans time)
  by_contra late
  have inTime : max start d.val ≤ last := by omega
  simp [clamped, Option.filter, inTime] at arm

theorem unique {timer' : Option U64} (left : Deadline s timer start last) (right : Deadline s timer' start last) :
    timer = timer' := by
  obtain ⟨_, raw, arm⟩ := left
  obtain ⟨_, raw', arm'⟩ := right
  cases CardProof.same (raw.symm.trans raw')
  have eq := arm.trans arm'.symm
  cases timer <;> cases timer' <;> simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at eq
  · rfl
  · exact congrArg some (UScalar.eq_of_val_eq eq)

/-- The pacing branch reads the same endpoint when it calls `settle`. -/
theorem kept (old : Deadline s h.timer_ns now.val stop.val)
    (step : FalconSettled g h s now stop t g' h') :
    h'.timer_ns = h.timer_ns ∧ t.superseded_ns = none ∧ t.timer_ns = none := by
  have same := old.unique (timer' := h'.timer_ns) step.due
  exact ⟨same.symm, by simp [step.replaces.superseded, same], by simp [step.replaces.timer, same]⟩

end Deadline

end DispatchProof.HostArm
