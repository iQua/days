import Proof.Dispatch.OnSpec.FalconQueued

/-! # Service of a Falcon answer at the host port -/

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

variable {p : Pair} {o : Option Ack} {ack : Ack} {bits' : Nat → Option image.SackReply}
  {j : event.PayloadId} {ready : Bool} {stamp : Option Nat}

theorem nscc_neutral {on : Bool} (watched : Watched (nsccKind on now d.kind)) :
    nsccWrite on now d = d := by
  apply nscc_untouched
  cases k : d.kind <;> first | rfl | skip
  rw [k] at watched
  simp only [nsccKind] at watched
  split at watched <;> first | contradiction | (split at watched <;> contradiction)

theorem Awaiting.sent {on : Bool} {priv : HostArm.Kept} {target : SideRecords}
    (old : Awaiting p awake m d (priv.bitmaps d.id.val))
    (step : Crossing run m frame u) (same : frame.parent.key.timeNs = now.val)
    (early : run.net.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs)
    (time : P now.val) (hand : SackTable.carries d.kind = true →
      SackTable.Delivered target (priv.replyAt d.kind d.id.val)) :
    Travels p awake P (stamped now (nsccWrite on now d)) target.bitmap := by
  intro flow watched
  have neutral := nscc_neutral (d := d) (on := on) (now := now) (watched_departed watched)
  rw [neutral] at flow watched ⊢
  have sent := old.departs step same early time
  have stamped_kind : SackTable.carries (stamped now d).kind = SackTable.carries d.kind ∧
      SackTable.bitmap (stamped now d).kind = SackTable.bitmap d.kind := by
    unfold HostArm.stamped; dsimp only
    cases d.kind <;> first | exact ⟨rfl, rfl⟩ | (simp only [departedAt]; split <;> exact ⟨rfl, rfl⟩)
  have next := sent.untagged (row' := priv.replyAt d.kind d.id.val)
    (fun marked => by rw [stamped_kind.2] at marked; simp [HostArm.Kept.replyAt, marked])
  exact next.relay (stamped_kind.1.symm ▸ hand) flow watched

def Departures (p : Pair) (awake : Prop) (run : Setting HeapT M A Y) (res : TransitionResult Rows .host) : Prop :=
  ∀ e ∈ res.children, e.kind = .remoteArrival → ∀ d, Carries run e d → AcrossLink p awake run e d

theorem service (options : run.TRIM = true) (step : Crossing run m (hostFrame id slot a mark input res) u)
    (early : run.net.stop_time_ns.val ≤ SwiftSpec.maxSwiftTimeNs)
    (before : Outbox p awake m input.privateState.rest.bitmaps input.privateState.waiting)
    (call : Serves run.image (writing stamped run.port) arm (⟨id, .host, slot⟩ : NodeDescriptor)
      a mark input seq rows req res) :
    a.kind = .TxReady ∧ Apart a.key.time_ns input.privateState.rest.state res.nextState.privateState.rest.state
      input.privateState.waiting res.nextState.privateState.waiting ∧
    Outbox p awake u res.nextState.privateState.rest.bitmaps res.nextState.privateState.waiting ∧
    Departures p awake run res := by
  have single := serves_host call
  obtain ⟨priv, q, marks, _, _, kind, _, _, _, rfl, _, _, _, pick⟩ := (Serves.one single).mp call
  change priv.layout = none at single
  simp only [idleFrame, Private.spend, single] at pick
  have old := before.later step (fun x => x)
  refine ⟨kind, ?_⟩
  split at pick
  · obtain ⟨_, rfl⟩ := pick
    exact ⟨.same rfl rfl rfl (.refl _), old, fun _ mem => by cases mem⟩
  rename_i i _
  obtain ⟨s, due, arr, next, leaves, _, _, eq⟩ := pick
  obtain ⟨stamp, packet, there, _⟩ := leaves.packet
  have named : packet.id.val = s.payload.val := selected_id step there leaves.at'
  have busy : res.nextState.committedService = [s.payload.val] := by
    rw [eq]; simp only [serveFrame, Private.engage, single]
  refine ⟨?_, ?_, fun e child remote d carried => ?_⟩
  · rw [eq]
    exact .same rfl rfl rfl (fun _ _ mem _ => List.mem_of_mem_eraseIdx mem)
  · intro t d mem
    have off : d.id.val ≠ s.payload.val := after_service step busy mem
    rw [eq] at mem ⊢
    change Awaiting _ _ _ _ (without priv.rest.bitmaps priv.waiting[i]?.join _)
    simp only [there, Option.join, Option.bind_some, id_eq, without, named, ite_eq_right off]
    exact old t d (List.mem_of_mem_eraseIdx mem)
  have sent : e ∈ res.children := child
  rw [eq] at sent
  change e ∈ (servicePair s due arr next).map Recorded.wire at sent
  simp only [servicePair, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at sent
  rcases sent with rfl | rfl
  · cases remote
  have hand : SackTable.carries packet.kind = true →
      SackTable.Delivered (run.values.carried s.payload.val s.target.val) (priv.rest.replyAt packet.kind packet.id.val) := by
    rw [named]
    exact (leaves.handed (stamp, packet) (by rw [there]; rfl)).2 options
  have onLink : res.nextState.privateState.serving =
      [some (stamp, stamped a.key.time_ns (nsccWrite (selectiveOn run.net) a.key.time_ns packet))] := by
    rw [eq]
    change (writing stamped run.port).sends .host priv.waiting[i]?.toList a = _
    rw [there]; rfl
  obtain ⟨y, written⟩ := step.served child remote carried busy onLink
  have move := (before stamp packet (List.mem_of_getElem? there)).sent (on := selectiveOn run.net)
    step (now := a.key.time_ns) rfl early (P := (· ≤ arr.val)) (step.later _ (step.child child)) hand
  rw [written] at move
  exact move.transmitted

end DispatchProof.OnSpec.Falcon
