import Proof.Dispatch.OnSpec.FalconPulseAct

/-! # The receiver's two host plans

The host applies the same allocation and bitmap insertion to an answer
on either path. On data, stage starts can put further (TCP) packets in
the queue after that insertion. -/

namespace DispatchProof.OnSpec.Falcon

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly Protocols FelProof
open FalconProof (senderAt receiverAt endsOf)

variable {HeapT M A Y : Type} {run : Setting HeapT M A Y} {m u : MachineState Rows}
  {p : Pair} {frame : Frame Rows} {stop T at_ : Nat}
  {g g' : image.FlowGeneratorState} {h h' : image.FalconHandle} {gs : List image.FlowGeneratorState}
  {stages : Records} {tx tx' : falcon.FalconSender} {rx rx' : falcon.FalconReceiver}
  {ends ends' : Option image.SwiftHostReceivers} {sender : FalconSpec.Sender}
variable {id slot i : Nat} {b b' : Book} {x x' : Phase} {l l' : Listening}
  {a : Raw} {mark : Bool} {seq : U64} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
  {plan : Plan HostArm.Kept} {timer : Option ArmedTimer} {f : event.FlowId} {d : image.PacketDescriptor}
  {s s' : image.HostState} {k : HostArm.Kept} {owner : NodeDescriptor} {now : U64}

variable {o : Option Ack} {hdr : falcon.FalconDataHeader} {label : U32}
  {arrival : falcon.FalconArrival} {reply : Option falcon.FalconReply}
  {sourced next count : U64} {wake : Bool}

namespace AtCall

variable (c : AtCall run p m u b id slot a mark input res)
include c

theorem answer
    (issued : IssuesAck a.target run.net.nodes.val.length f (HostArm.occupied input) input.privateState.wake
      input.privateState.rest.state.next_payload_seq input.privateState.rest.state.sourced_packets label
      reply next sourced wake o)
    (update : FalconProof.PutReceiver f rx' input.privateState.rest.state.swift_receivers ends)
    (other : f ≠ p.flow → Other run p (wire a mark))
    (action : f = p.flow → receiverAt ends p.flow = some rx' →
      HeardStep run p u b id slot a ends ∧ Answers p b.source.awake a.key.time_ns.val p.flow o) :
    HeardStep run p u b id slot a ends ∧
    Outbox p b.source.awake u (moved input.privateState.rest.bitmaps ((ackPacket o).toList.map (·.id.val)) (ackBits o))
      (line a.key.time_ns (input.serviceQueue, input.privateState.waiting) (ackPacket o).toList).2 := by
  have same := update.receivers p.flow
  have both : HeardStep run p u b id slot a ends ∧ Answers p b.source.awake a.key.time_ns.val f o := by
    by_cases hit : f = p.flow
    · subst f
      exact action rfl (same.trans (ite_eq_left rfl))
    · exact ⟨c.unaltered (other hit) (same.trans (ite_eq_right (Ne.symm hit))), fun _ _ yes => (hit yes).elim⟩
  have size : run.net.nodes.val.length = run.image.nodes.length := by rw [c.pr.nodes, List.length_map]
  rw [size] at issued
  exact ⟨both.1, c.waiting.answered c.step c.small issued both.2⟩

theorem pulse (no : NoTraffic run res) (does : falconAck run.image .host input a plan)
    (follow : Follows input a mark seq plan res) :
    Handled run p u b id slot a mark input res := by
  obtain ⟨f, _, _, named, ⟨r, r', reply, ends, next, sourced, wake, o, put, pin, armed, tick, issued, rfl, rfl⟩, rfl⟩ := does
  rw [c.localFacts.now.occurs.image] at put issued
  obtain ⟨read, update⟩ := rx_update put
  have sent : PulseSent a a.payload (ackDue r' run.net.stop_time_ns.val) res := by
    rw [← c.localFacts.now.occurs.image]
    exact pulse_sent follow fun _ mem => List.mem_append_right _ mem
  obtain ⟨target, queue⟩ := c.answer issued update (Other.atReceiver named) (by
    intro same written
    subst f
    have done := c.pulse_effect read armed tick issued
    have eq : r'.ack_timer_payload = a.payload := (congrArg Prod.fst done.2.2.1).trans pin
    rw [← eq] at sent
    exact c.pulse_step read done sent written)
  apply c.follows no follow _ target queue
  exact fun loc => c.beside loc Beside.same.pair (update.senders _)

theorem data {labelAt} (no : NoTraffic run res) (remote : a.kind = .RemoteArrival)
    (does : falconDataReplies run.values.content labelAt .host input a plan timer)
    (follow : Follows input a mark seq plan res timer) :
    Handled run p u b id slot a mark input res := by
  obtain ⟨d, hdr, rx, arrival, rx', ends, seen, start, size, next, sourced, wake, o, i, ms, board, first,
    came, kind, put, call, _, _, issued, index, made, arrived, rfl, _⟩ := does
  rw [c.localFacts.now.occurs.image] at put issued arrived
  obtain ⟨read, update⟩ := rx_update put
  have sent : PulseSent a rx'.ack_timer_payload (ackDue rx' run.net.stop_time_ns.val) res := by
    rw [← c.localFacts.now.occurs.image]
    refine pulse_sent follow ?_
    rw [made]
    exact fun _ mem => List.mem_append_left _ (List.mem_append_right _ mem)
  have off : Other run p (wire a mark) := .notPacing (by change EventProof.kind a.kind ≠ _; rw [remote]; decide)
  obtain ⟨target, queue⟩ := c.answer issued update (fun _ => off) (by
    intro flow written
    have done := c.data_effect remote came flow kind read call issued
    rw [flow] at read
    exact c.data_step remote read done sent written)
  have feeds := arrived.feeds (hosted_after c.localFacts.now c.pr.one c.pr.first.stages.joined index
    (by rw [made]; rfl) (by rw [made]; rfl)) (by rw [made]; exact c.localFacts.stands.senders) rfl
  obtain ⟨beside, kept⟩ := beside_feeds feeds
  apply c.follows no follow
  · intro loc
    apply c.beside loc
    · rw [made] at beside; exact beside.pair
    · rw [made]; exact update.senders _
  · rw [made]; exact target
  · apply Outbox.subset _ kept
    rw [made]
    cases o <;> exact queue

end AtCall

end DispatchProof.OnSpec.Falcon
