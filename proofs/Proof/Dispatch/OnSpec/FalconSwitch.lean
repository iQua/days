import Proof.Dispatch.OnSpec.FalconLanding

/-! # The handoff of a Falcon reply across a switch

The discipline chooses an index. All policies remove the live row for
that index, and each extended ACK takes its own row to the next LP. -/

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

theorem options_bare (kept : SwitchArm.Kept) (q : List Seen) (i : Nat) (a : Raw) :
    (bare.start kept q i a).options = without kept.options q[i]?.join := by
  simp only [bare]
  split
  · rfl
  · simp only [rounds]; split <;> rfl

theorem options_draining (via : Paths) (kept : SwitchArm.Kept) (q : List Seen) (i : Nat) (a : Raw) :
    (draining via kept q i a).options = without kept.options q[i]?.join := by
  unfold draining; split <;> rfl

theorem options_start (run : Setting HeapT M A Y) (kept : SwitchArm.Kept) (q : List Seen) (i : Nat) (a : Raw) :
    (run.port.start .switch kept q i a).options = without kept.options q[i]?.join := by
  let via := pathsOf run.values.chosen
  have row : ((switched via).start kept q i a).options = without kept.options q[i]?.join := by
    simp only [switched, Policy.by]
    split
    · simp only [SwitchReady.credited]; split <;> exact options_bare ..
    simp only [controlled, Policy.by]
    split
    · split
      · exact options_draining ..
      · simp only [openRounds]; split <;> exact options_draining ..
    · simp only [trimmed]; split
      · exact options_bare ..
      · rfl
  change ((counting run.HPCC (disciplined via)).start kept q i a).options = _
  simp only [counting]; split <;> exact row

theorem options_stepped (kept : SwitchArm.Kept) (q : List Seen) (a : Raw) :
    (stepped kept q a).options = kept.options := by
  unfold SwitchArm.stepped
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

def AcrossLink (p : Pair) (awake : Prop) (r : Setting HeapT M A Y) (e : DaysExecutor.Event) (d : image.PacketDescriptor) : Prop :=
  Travels p awake (· ≤ e.key.timeNs) d (r.values.carried e.payload e.target).bitmap

theorem AtPort.step (step : Crossing run m (switchFrame id slot a mark port out) u)
    (before : AtPort p awake m port.privateState.rest.options port.privateState.waiting)
    (came : ∀ e ∈ m.pending, e.kind = .remoteArrival → ∀ d, Carries run e d → AcrossLink p awake run e d)
    (listed : Listed run.image run.values.identity) (options : run.TRIM = true)
    (call : bodies run arm arm (⟨id, .switch, slot⟩ : NodeDescriptor) a mark port seq rows req out) :
    AtPort p awake u out.nextState.privateState.rest.options out.nextState.privateState.waiting ∧
      ∀ e ∈ out.children, e.kind = .remoteArrival → ∀ d, Carries run e d → AcrossLink p awake run e d := by
  rcases at_switch rfl call with call | call | call
  · obtain ⟨priv, q, marks, _, _, _, _, _, _, rfl, _, _, _, pick⟩ := call
    split at pick
    · obtain ⟨_, eq⟩ := pick
      subst out
      exact ⟨before.later step, fun _ mem => by cases mem⟩
    · rename_i i _
      obtain ⟨service, due, arr, next, leaves, first, _, eq⟩ := pick
      obtain ⟨stamp, packet, there, _⟩ := leaves.packet
      have named : packet.id.val = service.payload.val := selected_id step there leaves.at'
      have busy : out.nextState.committedService = [service.payload.val] := by rw [eq]; rfl
      have seen := before stamp packet (List.mem_of_getElem? there)
      rw [named] at seen
      refine ⟨?_, fun e child remote d carried => ?_⟩
      · intro time d mem
        have off : d.id.val ≠ service.payload.val := after_service step busy mem
        rw [eq] at mem ⊢
        change Travels _ _ _ _ ((run.port.start .switch priv.rest priv.waiting i a).options _)
        rw [options_start run priv.rest priv.waiting i a, there]
        simp only [Option.join, Option.bind_some, id_eq, without, named, ite_eq_right off]
        exact before.later step time d (List.mem_of_mem_eraseIdx mem)
      have sent : e ∈ out.children := child
      rw [eq] at sent
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp sent
      rcases List.mem_append.mp inside with ahead | pair
      · have lane := (first _ (Option.mem_toList.mp ahead)).lane
        exact Travels.control fun data => lane (carrying_lane.mp ((step.identity listed child remote carried).2.mpr data))
      simp only [servicePair, List.mem_cons, List.not_mem_nil, or_false] at pair
      rcases pair with rfl | rfl
      · cases remote
      have onLink : out.nextState.privateState.serving = [some (stamp, packet)] := by
        rw [eq]; change priv.waiting[i]?.toList = _; rw [there]; rfl
      obtain ⟨y, written⟩ := step.served child remote carried busy onLink
      have hand : SackTable.carries packet.kind = true →
          SackTable.Delivered (run.values.carried service.payload.val service.target.val) (priv.rest.options service.payload.val) :=
        leaves.handed.2.1 options (stamp, packet) (by rw [there]; rfl)
      have move := (seen.relay hand).later (fun a => a)
        (Q := fun t => t ≤ arr.val) (fun _ prev => (prev _ step.live).trans (step.later _ (step.child child)))
      rw [written] at move
      exact move.transmitted
  · obtain ⟨priv, q, marks, next, reserve, _, _, _, _, _, _, rfl, _, _, _, _, _, _, rfl⟩ := call
    refine ⟨?_, fun e mem remote => ?_⟩
    · change AtPort _ _ _ (SwitchArm.stepped priv.rest priv.serving a).options priv.waiting
      rw [options_stepped priv.rest priv.serving a]
      exact before.later step
    change e ∈ (if reserve then _ else _) at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; cases remote
    · cases mem
  · obtain ⟨priv, q, busy, marks, l, call⟩ := call
    have seen : Shows (fun d => Travels p awake (· ≤ a.key.time_ns.val) d
        (run.values.carried a.payload.val a.target.val).bitmap) (run.values.content a.payload.val a.target.val) :=
      fun time _ got => came _ step.live (by change EventProof.kind a.kind = _; rw [call.remote]; rfl) _ ⟨time, got⟩
    refine ⟨?_, fun e child remote d carried => ?_⟩
    · have add := before.landing step call.remote call.does seen
      have read := call.read
      subst port
      rw [call.result]
      exact add
    · have sent : e ∈ out.children := child
      rw [call.result] at sent
      obtain ⟨x, inside, rfl⟩ := List.mem_map.mp sent
      rcases call.sends x inside with woken | first
      · change EventProof.kind x.event.kind = _ at remote
        rw [woken.kind] at remote; cases remote
      · exact Travels.control fun data => first.lane (carrying_lane.mp ((step.identity listed child remote carried).2.mpr data))

end DispatchProof.OnSpec.Falcon
