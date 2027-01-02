import Proof.Dispatch.AdaptiveLanding
import Proof.Dispatch.AdaptiveDelivered
import Proof.Dispatch.OnSpec.SprayMemory
import Proof.Dispatch.SwiftRoutes

/-! # Splitting a real switch call at the decision

The queue handler can remove the rank of a dropped packet. It
preserves the switch table, so the routing decision still counts. -/

namespace DispatchProof.OnSpec.Adaptive

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm SwitchReady AdaptiveArm
open HostArm (kindOf)
open scoped HostArm

variable {A Y : Type} {x w y : Rust} {n : image.NodeDescriptor} {a : Raw} {trim : Bool}
    {old blank out : Children} {d : Driver A Rust Y} {e : StoreSpec.Entry image.PacketDescriptor}

theorem split_call {swift : Bool} (switch : n.kind = .Switch)
    (ops : d.ops = scalar.ScalarRun.Insts.Days_executorScalarScalarDispatch false true swift trim)
    (run : d.ops.dispatch_into x n .SwitchRemoteArrival a old = ok (.Ok (), y, out)) :
    ∃ w blank, scalar.adaptive.TransitionState.adaptive_choice x n a.payload = ok (.Ok (), w) ∧
      scalar.switch.TransitionState.switch_remote_arrival false true trim w n a blank = ok (.Ok (), y, out) ∧
      memories y = memories w := by
  have route : ∃ blank : Children, blank.val = [] ∧ Routing.arrive false true trim x n a blank = ok (.Ok (), y, out) := by
    cases swift with
    | false => exact Into.switch_arrival (Into.enters ops) run
    | true => exact Into.commonly (Into.enters_swift ops) Into.switch_arrival (.switch switch) run
  obtain ⟨blank, _, call⟩ := route
  simp only [Routing.arrive, ↓reduceIte] at call
  obtain ⟨⟨res, w⟩, decision, call⟩ := bound call
  cases res with
  | Err _ => cases same call
  | Ok _ =>
    refine ⟨w, blank, decision, call, ?_⟩
    have moved : SprayMoves a.key.time_ns (Echo x n a.payload) w y :=
      Moved.scalar.switch.TransitionState.switch_remote_arrival w _ _ false true trim w n a blank trivial .refl _ call
    exact moved.memory

theorem Inspection.frame {plan : spray.SprayImage} {d : image.PacketDescriptor} (step : Inspection x w n plan d) :
    ∃ runtime, w = { x with spray := runtime } := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, write⟩⟩ := step
  · exact ⟨_, rfl⟩
  · obtain ⟨_, _, _, eq⟩ := write.changed
    exact ⟨_, eq⟩

theorem selected (whole : w.local_node = none) (off : Uncontrolled w)
    (store : StoreProof.StoreInv StoreProof.payloadOf w.packets) (present : packets w a.payload.val = some e)
    (routed : e.descriptor.kind.is_control_frame = ok false)
    (notice : kindOf e.descriptor.kind ≠ .stageNotify) (token : kindOf e.descriptor.kind ≠ .rocePacingTimer)
    (run : scalar.switch.TransitionState.switch_remote_arrival false true trim w n a blank = ok (.Ok (), y, out)) :
    (factsOf e.descriptor).travels ∧
      ∃ slot index, scalar.TransitionState.switch_port w n a.payload = ok (.Ok (slot, index)) := by
  obtain ⟨pfc, credit, step⟩ := SwitchArrive.unmonitored_queue off whole store present routed run
  obtain ⟨_, _, _, _, _, port, _⟩ := SwitchArrive.arrival_steps_at whole step
  exact ⟨SwitchArrive.queueing_travels pfc credit notice token, _, _, port⟩

end DispatchProof.OnSpec.Adaptive
