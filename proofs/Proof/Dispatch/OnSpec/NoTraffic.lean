import Proof.Dispatch.OnSpec.StageWaits

/-! # Host calls without outgoing data or feedback

Local wakes, stage notices and timers send no data or feedback to a link.
Apply the same test to every protocol that carries a pair history. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly

variable {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}

def NoTraffic (run : Setting HeapT M A Y) (res : TransitionResult Rows .host) : Prop :=
  ∀ e ∈ res.children, e.kind = .remoteArrival → ¬Carrying (run.image.packetIdentity e.payload).kind

theorem NoTraffic.joins {from' to' q busy marks j}
    (joins : Model.Joins run.image (⟨id, .host, slot⟩ : NodeDescriptor) a mark from' to' q busy marks j rows)
    (sent : res.children = rows.map Recorded.wire) : NoTraffic run res := by
  intro c mem remote carries
  rw [sent] at mem
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
  change kind x.event.kind = _ at remote
  rcases joins.children x inside with ⟨_, _, k | ⟨k, _⟩ | k | ⟨k, _⟩⟩ | leaves
  any_goals (rw [k] at remote; cases remote)
  change Carrying (run.image.packetIdentity x.event.payload.val).kind at carries
  rw [leaves.carries, leaves.notice] at carries
  simp [Carrying] at carries

theorem NoTraffic.alarm {step}
    (call : Alarm.Alarms run.image step arm (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res) :
    NoTraffic run res := by
  intro e mem remote
  rcases call.children e mem with ⟨k | k, _⟩ | ⟨k, _⟩ <;> cases k.symm.trans remote

end DispatchProof.OnSpec
