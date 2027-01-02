import Proof.Dispatch.OnSpec.PortControl
import Proof.Dispatch.OnSpec.FalconCopies

/-! # Installing the reply row at an arriving switch port -/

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

open SwitchArrive SwitchReady History
variable {p : Pair} {l : Landing SwitchArm.Kept} {via : Paths} {kept : SwitchArm.Kept}
  {wake idle : Bool} {waiting : List Seen} {where_ : Option Content}
  {port : RoleState Rows .switch} {out : TransitionResult Rows .switch}
  {stamp : Option Nat}

theorem options_plain {j : Nat}
    (call : arrivalAt j kept wake idle waiting where_ a seq = some l) : l.rest.options = kept.options := by
  unfold arrivalAt at call
  split at call
  · split at call
    · dsimp only at call
      split at call
      · cases call
      · cases call
        rfl
      · split at call
        · split at call
          · cases call; rfl
          · cases call
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp call
          rfl
    · cases call
  · cases call

theorem options_credit
    (call : creditedArrival via kept wake idle waiting where_ a seq = some l) : l.rest.options = kept.options := by
  unfold creditedArrival at call
  split at call
  · split at call
    · split at call
      · cases call
      · split at call
        · split at call
          · cases call; rfl
          · cases call
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp call
          rfl
    · cases call
  · cases call

theorem options_pfc {j : Nat} {qs : List image.SwitchQueueState}
    (call : meteredArrivalAt j qs via kept wake idle waiting where_ a seq = some l) : l.rest.options = kept.options := by
  unfold meteredArrivalAt at call
  split at call
  · split at call
    · split at call
      · cases call
      · split at call
        · cases call
        · split at call
          · dsimp only at call
            split at call
            · cases call; rfl
            · cases call
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp call
            rfl
    · cases call
  · cases call

theorem options_gate {j : Nat} {qs : List image.SwitchQueueState} {row : PortRow}
    (call : gateAt j qs via content kept row waiting a seq = some l) : l.rest.options = kept.options := by
  simp only [gateAt] at call
  split at call
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := pause_effect call
    rfl
  · unfold queueingAt at call
    split at call
    · exact options_pfc call
    · exact options_plain call

theorem installs (call : landings via content carried .switch port a seq = some l) :
    l.rest.options = match l.place with
      | none => port.privateState.rest.options
      | some _ => brought port.privateState.rest.options a.payload.val (carried a.payload.val a.target.val).sack := by
  simp only [landings] at call
  split at call
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := pause_effect call
    rfl
  · simp only [repays] at call
    split at call
    · split at call
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp call
        rfl
      · cases call
    · cases call
  · obtain ⟨b, joined, rfl⟩ := Option.map_eq_some_iff.mp call
    have same : b.rest.options = port.privateState.rest.options := by
      unfold queueing at joined
      split at joined
      · exact options_credit joined
      · split at joined
        · exact options_pfc joined
        · exact options_plain joined
    rw [← same]
    unfold Landing.bring
    split <;> simp_all only

def AtPort (p : Pair) (awake : Prop) (s : MachineState Rows) (bits : Nat → Option image.SackReply)
    (w : List Seen) : Prop :=
  ∀ t d, some (t, d) ∈ w → Travels p awake (Since s) d (bits d.id.val)

theorem AtPort.later (old : AtPort p awake m bits q) (step : Crossing run m frame u) :
    AtPort p awake u bits q :=
  fun _ _ mem => (old _ _ mem).later (fun a => a) (fun _ t => t.moves step)

theorem landed_id (step : Crossing run m (switchFrame id slot a mark port out) u)
    (remote : a.kind = .RemoteArrival)
    (call : landings via run.values.content run.values.carried .switch port a seq = some l) :
    Shows (fun d => d.id.val = a.payload.val) l.seen := by
  obtain ⟨_, sync⟩ := step.source
  refine Shows.lands (W := fun d => d.id.val = a.payload.val) ?_ ?_ call
  · refine ⟨fun h => h, ?_⟩
    intro d net link size same
    unfold reshaped
    split <;> exact same
  · intro time d read
    exact incoming_id sync step.live (by change EventProof.kind a.kind = _; rw [remote]; rfl) ⟨time, read⟩

theorem AtPort.landing (step : Crossing run m (switchFrame id slot a mark port out) u)
    (old : AtPort p awake m port.privateState.rest.options port.privateState.waiting)
    (remote : a.kind = .RemoteArrival)
    (call : landings via run.values.content run.values.carried .switch port a seq = some l)
    (came : Shows (fun d => Travels p awake (· ≤ a.key.time_ns.val) d
      (run.values.carried a.payload.val a.target.val).bitmap) (run.values.content a.payload.val a.target.val)) :
    AtPort p awake u l.rest.options (l.waiting port.privateState.waiting) := by
  have arrived : (wire a mark).kind = .remoteArrival := by change EventProof.kind a.kind = _; rw [remote]; rfl
  have table : (run.values.carried a.payload.val a.target.val).sack = (run.values.carried a.payload.val a.target.val).bitmap :=
    port_row step arrived rfl
  rw [installs call]
  unfold Landing.waiting
  cases l.place <;> dsimp only
  · exact old.later step
  · intro t d mem
    rcases List.eq_or_mem_of_mem_insertIdx mem with eq | was
    · have named := landed_id step remote call t d eq.symm
      simp only [named, SwitchReady.brought, ite_true, table]
      exact (came.lands (queued ..) call _ _ eq.symm).later (fun a => a)
        (fun _ prev e pending => prev.trans (step.later e pending))
    · have off : d.id.val ≠ a.payload.val := before_arrival step (.inl arrived) was
      simp only [SwitchReady.brought, ite_eq_right off]
      exact old.later step t d was

end DispatchProof.OnSpec.Falcon
