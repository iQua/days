import Proof.Dispatch.OnSpec.FalconCancellation

/-! # The carrier of an armed Falcon timeout -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open FalconProof (senderAt receiverAt endsOf)

variable {g g' g'' : image.FlowGeneratorState} {h : image.FalconHandle}
  {gs hs js : List image.FlowGeneratorState} {stages stages' stages'' : Records}
  {q q' q'' : List Seen} {ps : List image.PacketDescriptor}
  {s s' : image.HostState} {d : image.PacketDescriptor} {i : Nat} {now : U64}
  {net : image.SimulationImage} {a : Raw} {slot : Nat} {input : RoleState Rows .host}
  {plan : Plan HostArm.Kept} {res : TransitionResult Rows .host} {timer : Option ArmedTimer}
  {mark : Bool} {seq : U64} {content : Sent} {carried : Carried}

open FelProof
variable {HeapT M A Y : Type} {run : Setting HeapT M A Y}
  {m u v : MachineState Rows} {id : Nat} {frame : Frame Rows} {frames : List (Frame Rows)}
  {arm : model.TransitionHandler} {rows : List Recorded} {req : Option scalar.SupersededTimer}

variable {pin due node : Nat} {e : DaysExecutor.Event}

def Carrier (id pin due : Nat) (e : DaysExecutor.Event) : Prop :=
  e.target = id ∧ e.kind = .retransmissionTimeout ∧ e.payload = pin ∧ e.key.timeNs = due

def Ringing (m : MachineState Rows) (id pin due : Nat) : Prop :=
  ∃ e ∈ m.pending, Carrier id pin due e

theorem earlier {stop : Nat} {cut : Option Nat}
    (least : IsLeastEligible (FelSpec.Eligible stop cut) e m.pending) : Since m e.key.timeNs := by
  intro b mem
  by_contra late
  have lt := Nat.lt_of_not_le late
  apply late
  apply time_le
  apply least.2.2 b mem
  refine ⟨lt.le.trans least.2.1.1, ?_⟩
  have horizon := least.2.1.2
  cases cut with
  | none => trivial
  | some t => exact (belowConstantTimeBound_iff t b).mpr (lt.trans ((belowConstantTimeBound_iff t e).mp horizon))

theorem Ringing.time (ring : Ringing m id pin due) (past : Since m node) : node ≤ due := by
  obtain ⟨e, mem, _, _, _, rfl⟩ := ring
  exact past e mem

theorem Ringing.away (ring : Ringing m id pin due) (step : Crossing run m frame u)
    (other : id ≠ frame.node.id) : Ringing u id pin due := by
  obtain ⟨e, mem, carries⟩ := ring
  have off : e.target ≠ frame.parent.target := fun eq => other (carries.1.symm.trans (eq.trans step.owner))
  have stays := (List.mem_erase_of_ne (fun eq => off (congrArg DaysExecutor.Event.target eq))).mpr mem
  refine ⟨e, ?_, carries⟩
  rw [step.pending]
  refine (mem_insertEvents_iff ..).mpr (.inr ?_)
  unfold dispatchResidue eraseDispatched
  cases gone : cancelledTimer frame.parent frame.result.supersededTimer m.pending with
  | none => exact stays
  | some stale =>
    obtain ⟨_, _, _, hit⟩ := cancelledTimer_spec gone
    exact (List.mem_erase_of_ne fun eq => off ((congrArg DaysExecutor.Event.target eq).trans hit.1)).mpr stays

theorem Ringing.sent (step : Crossing run m frame u) (mem : e ∈ frame.result.children)
    (carries : Carrier id pin due e) : Ringing u id pin due :=
  ⟨e, step.child mem, carries⟩

theorem Ringing.kept {f : Nat} (ring : Ringing m frame.node.id pin due)
    (step : Crossing run m frame u)
    (action : TimerAction run.image frame.node frame.parent frame.input frame.result)
    (valid : senderTimersValid run.image frame.node frame.input = true)
    (before : run.image.armedTimer frame.node frame.input f = some ⟨.roce pin, due⟩)
    (after : run.image.armedTimer frame.node frame.result.nextState f = some ⟨.roce pin, due⟩)
    (other : ¬Carrier frame.node.id pin due frame.parent) :
    Ringing u frame.node.id pin due := by
  obtain ⟨e, mem, carries⟩ := ring
  have keep : e ≠ frame.parent := fun eq => other (eq ▸ carries)
  by_cases gone : cancelledTimer frame.parent frame.result.supersededTimer m.pending = some e
  · obtain ⟨_, _, retired, hit⟩ := cancelledTimer_spec gone
    obtain ⟨b, sent, active⟩ := replaced action valid before after retired (carries.2.2.1.symm.trans hit.2.2.2.2.1)
    exact .sent step sent ⟨active.1, active.2.2.1, active.2.2.2.2.1, active.2.2.2.2.2⟩
  have there := (List.mem_erase_of_ne keep).mpr mem
  refine ⟨e, ?_, carries⟩
  rw [step.pending]
  refine (mem_insertEvents_iff ..).mpr (.inr ?_)
  unfold dispatchResidue eraseDispatched
  cases eq : cancelledTimer frame.parent frame.result.supersededTimer m.pending with
  | none => exact there
  | some stale => exact (List.mem_erase_of_ne fun h => gone (eq.trans (congrArg some h.symm))).mpr there

end DispatchProof.OnSpec.Falcon
