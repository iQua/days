import Proof.Dispatch.OnSpec.FalconTransit

/-! # Which entry of a live table goes with a frame -/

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


variable {rx rx' : falcon.FalconReceiver} {T at_ : Nat} {cfg : FalconSpec.Config}
  {sender sender' : FalconSpec.Sender} {receiver receiver' : FalconSpec.Receiver} {pending : Option Nat}
  {P Q : Nat → Prop} {awake awake' : Prop} {row row' : Option image.SackReply}
  {reply : FalconSpec.Reply} {e : DaysExecutor.Event} {hdr : falcon.FalconDataHeader}
  {bits : Nat → Option image.SackReply}

variable {stamp : Option Nat} {x : Rust} {n : NodeDescriptor}

theorem queued_id (sync : Synced run.image run.shape x m) (mem : n ∈ run.image.nodes)
    (waits : (m.localState n).privateState.waiting[i]? = some (some (stamp, d))) :
    (m.localState n).serviceQueue[i]? = some d.id.val := by
  have at' := sync.arena _ mem
  change (((hostStorage run.values.sent).rows x n.kind).map (decode ((hostStorage run.values.sent).table x)))[n.stateSlot]? = _ at at'
  obtain ⟨r, _, eq⟩ := Option.map_eq_some_iff.mp (List.getElem?_map .. ▸ at')
  rw [← eq] at waits ⊢
  change (r.queue.map _)[i]? = _ at waits
  rw [List.getElem?_map] at waits
  obtain ⟨j, get, seen⟩ := Option.map_eq_some_iff.mp waits
  obtain ⟨z, stored, is⟩ := Option.map_eq_some_iff.mp seen
  obtain ⟨v, live, rfl⟩ := Option.map_eq_some_iff.mp (show (packets x j).map resident = some z from stored)
  cases is
  have named := stored_id sync.valid.2.2.1.store live
  exact get.trans (congrArg some named.symm)

theorem selected_id (step : Crossing run m frame u)
    (waits : frame.input.privateState.waiting[i]? = some (some (stamp, d)))
    {j : Nat} (selected : frame.input.serviceQueue[i]? = some j) : d.id.val = j := by
  obtain ⟨_, sync⟩ := step.source
  rw [step.input] at waits selected
  exact Option.some.inj ((queued_id sync step.member waits).symm.trans selected)

theorem before_arrival (step : Crossing run m frame u) (arrival : Arrives frame.parent)
    (wait : some (stamp, d) ∈ frame.input.privateState.waiting) : d.id.val ≠ frame.parent.payload := by
  obtain ⟨_, sync⟩ := step.source
  rw [step.input] at wait
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp wait
  have sound : Sound run.image m := sync.valid.2.2.2.2.1
  intro same
  apply sound.coming _ step.live arrival _ step.member step.owner.symm
  rw [← same]
  exact List.mem_append_left _ (List.mem_of_getElem? (queued_id sync step.member at'))

theorem after_service (step : Crossing run m frame u) {j : Nat}
    (busy : frame.result.nextState.committedService = [j])
    (wait : some (stamp, d) ∈ frame.result.nextState.privateState.waiting) : d.id.val ≠ j := by
  obtain ⟨_, sync⟩ := step.result
  rw [← step.here] at wait busy
  obtain ⟨i, at'⟩ := List.mem_iff_getElem?.mp wait
  have sound : Sound run.image u := sync.valid.2.2.2.2.1
  exact (List.nodup_append.mp (sound.copies _ step.member)).2.2 _ (List.mem_of_getElem? (queued_id sync step.member at')) _
    (by rw [busy]; exact .head _)

/-- A packet on a link is indexed by the payload of its pending arrival. -/
theorem incoming_id (sync : Synced run.image run.shape x m) (mem : e ∈ m.pending)
    (remote : e.kind = .remoteArrival) (arrives : Carries run e d) : d.id.val = e.payload := by
  have during : run.During x m := sync.valid.2.2.2.2.2.2.2.2.2
  obtain ⟨c, now, there, _⟩ := during.comes _ mem (.inl remote)
  obtain ⟨_, eq⟩ := arrives
  obtain rfl := Option.some.inj (there.symm.trans eq)
  obtain ⟨entry, stored, is⟩ := Option.bind_eq_some_iff.mp (show (packets x e.payload).bind _ = some _ from now)
  split at is
  · cases is
  · cases is; exact stored_id sync.valid.2.2.1.store stored

/-- At a switch the two fields of the arriving record refer to one table. -/
theorem port_row (step : Crossing run m frame u) (remote : frame.parent.kind = .remoteArrival)
    (port : frame.node.kind = .switch) :
    (run.values.carried frame.parent.payload frame.parent.target).sack =
    (run.values.carried frame.parent.payload frame.parent.target).bitmap := by
  obtain ⟨x, sync⟩ := step.source
  have during : run.During x m := sync.valid.2.2.2.2.2.2.2.2.2
  have read : HostArm.held x frame.node frame.parent.payload = run.values.carried frame.parent.payload frame.node.id :=
    during.flying _ step.live (.inl remote) _ step.member step.owner.symm
  rw [step.owner, ← read]
  unfold HostArm.held
  rw [port]
  rfl

end DispatchProof.OnSpec.Falcon
