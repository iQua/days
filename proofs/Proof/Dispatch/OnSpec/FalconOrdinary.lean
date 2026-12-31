import Proof.Dispatch.OnSpec.FalconInitialRows

/-! # Swift images without a Falcon pair -/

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


open Protocols
variable {tx tx' : falcon.FalconSender} {ends ends' : Option image.SwiftHostReceivers}
  {k stop : Nat} {h' : image.FalconHandle} {f : event.FlowId} {time : U64}
  {owner : NodeDescriptor} {node : event.NodeId}


theorem present (before : Prior run (swiftBodies run) m) : ∃ x, Synced run.image run.shape x m := by
  obtain ⟨_, i, _, init, sync, through⟩ := before
  have first : ∃ x, Synced run.image run.shape x i := ⟨_, sync⟩
  clear sync init
  induction through with
  | done => exact first
  | next step _ ih => exact ih step.result

theorem active_at {local' : HostArm.Kept} (now : OccursAt net slot local')
    (gen : g ∈ local'.state.generators.val) (kind : g.kind = .Falcon h) : Active net := by
  obtain ⟨s, first⟩ := now.host
  obtain ⟨j, at'⟩ := List.mem_iff_getElem?.mp gen
  obtain ⟨g₀, was, fixed⟩ := now.fixed_at first at'
  exact ⟨s, List.mem_of_getElem? first, g₀, List.mem_of_getElem? was, fixed_falcon fixed kind⟩

theorem ordinary_ready (absent : ¬ Active run.net) (tokens : Pacing run.net)
    (sources : FalconSources run.net) (boot : ∃ mode, Start.Starts run.net mode run.x₀)
    (one : OneSender run.net) : FalconReady run := by
  constructor
  · intro m prior slot a state g u n mem least loaded tag eq gen flow
    obtain ⟨x, sync⟩ := present prior
    have now := occurs sync mem
    have here : g ∈ (m.localState n).privateState.rest.state.generators.val := by rw [eq]; exact gen
    obtain ⟨h, kind⟩ := pacing_owner boot one tokens (a := a) loaded tag (input := m.localState n) now here flow
    exact (absent (active_at now here kind)).elim
  · exact fun _ => Supported.ordinary fun s ms g mg h kind => absent ⟨s, ms, g, mg, h, kind⟩
  · intro m prior slot a state g h tx n mem least eq gen kind read
    obtain ⟨x, sync⟩ := present prior
    exact (absent (active_at (occurs sync mem) (by rw [eq]; exact gen) kind)).elim
  · intro m prior id slot n mem f r read
    obtain ⟨x, sync⟩ := present prior
    obtain ⟨t, mt, r', mr⟩ := (occurs sync mem).rx (receiver_mem read)
    obtain ⟨s, ms, g, mg, _, fal⟩ := sources t mt (f, r') mr
    exfalso
    apply absent
    refine ⟨s, ms, g, mg, ?_⟩
    cases kind : g.kind <;> simp [fixedOf, kind, Transport.isFalcon] at fal
    exact ⟨_, rfl⟩

end DispatchProof.OnSpec.Falcon
