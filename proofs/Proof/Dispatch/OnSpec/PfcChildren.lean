import Proof.Dispatch.OnSpec.PfcArrived

/-! # The control prefix and the local wake on arrival -/

namespace DispatchProof.OnSpec.Adaptive.Pause

open Aeneas Aeneas.Std RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady SwitchArrive ControlFrame
open PfcControl.Threshold (Delivery)
open PfcControl.SwitchRole (children)

abbrev FrameCopy := Recorded × image.PacketDescriptor

/-- A present delivery is the actual event at the front of the batch,
    with the descriptor constructed for it from the reverse lane. -/
def Emitted (net : image.SimulationImage) (a : Raw) (seq : U64)
    (events : List DaysExecutor.Event) (delivery : Option Delivery) : Prop :=
  ∀ d, delivery = some d → ∃ plan r tail, frameOf net (some plan) a seq = some r ∧
    MatchesDelivery a.key.time_ns.val seq.val r d ∧ events = r.1.wire :: tail

variable {a : Raw} {seq next : U64} {net : image.SimulationImage}
    {plan : Option scalar.PfcFramePlan} {frame : Option FrameCopy} {control : Option Delivery}
    {mark : Bool}

theorem emitted (matches' : Option.Rel (MatchesDelivery a.key.time_ns.val seq.val)
    (frameOf net plan a seq) control)
    {events : List DaysExecutor.Event}
    (front : events = ((frameOf net plan a seq).map (·.1)).toList.map Recorded.wire ++
      events.drop (frameOf net plan a seq).toList.length) :
    Emitted net a seq events control := by
  intro d sent
  rw [sent] at matches'
  cases plan with
  | none => cases matches'
  | some plan =>
    cases made : frameOf net (some plan) a seq with
    | none => rw [made] at matches'; cases matches'
    | some r =>
      rw [made] at matches' front
      cases matches' with
      | some agree => exact ⟨_, _, _, made, agree, front⟩

theorem beyond_ok (run : beyond plan frame seq = some next) :
    frame.isSome = plan.isSome ∧ next.val = seq.val + frame.toList.length := by
  unfold beyond at run
  split at run
  · refine ⟨by assumption, ?_⟩
    cases frame with
    | none => cases run; rfl
    | some r => exact sum_of run
  · cases run

theorem wakes (wake : Bool) (matches' : Option.Rel (MatchesDelivery a.key.time_ns.val seq.val) frame control)
    (count : next.val = seq.val + frame.toList.length) :
    children (wire a mark) seq.val control (.wake (if wake then some a.payload.val else none)) =
      ((frame.map (·.1)).toList ++ if wake then [Host.wake a next] else []).map Recorded.wire := by
  have tail : (PfcControl.SwitchRole.Suffix.wake (if wake then some a.payload.val else none)).events
      (wire a mark) (seq.val + frame.toList.length) =
      (if wake then [Host.wake a next] else []).map Recorded.wire := by
    rw [← count]
    cases wake <;> rfl
  rw [children, List.map_append]
  cases matches' with
  | none => exact tail
  | some eq =>
    simp only [Option.map_some, Option.toList_some, List.map_singleton, eq.1]
    exact congrArg (_ ++ ·) tail

theorem wake_prefix (wake : Bool) (matches' : Option.Rel (MatchesDelivery a.key.time_ns.val seq.val)
    (frameOf net plan a seq) control) :
    Emitted net a seq ((((frameOf net plan a seq).map (·.1)).toList ++
      if wake then [Host.wake a next] else []).map Recorded.wire) control := by
  apply emitted matches'
  rw [List.map_append]
  cases frameOf net plan a seq <;> rfl

end DispatchProof.OnSpec.Adaptive.Pause
