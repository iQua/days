import Proof.Dispatch.OnSpec.NsccData
import Proof.Dispatch.OnSpec.HoleResent

/-! # The selected receiver and the ACK in its final queue -/

namespace DispatchProof.OnSpec.Nscc

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open RustTime.roce_selective (HostSelectiveRoceState RoceSelectiveSenderState)
open SelectiveProof (conf)
open NsccProof (configOf)

variable {p : Pair} {m u : MachineState Rows} {h h' : Book} {node : NodeDescriptor}
    {sel sel' : Option HostSelectiveRoceState} {g : image.FlowGeneratorState}
    {gens : List image.FlowGeneratorState} {stages : Records} {new : Renewal}
    {HeapT M A Y : Type} {run : Setting HeapT M A Y} {f : Frame Rows} {a : Raw}
    {id slot : Nat} {mark : Bool} {input : RoleState Rows .host} {res : TransitionResult Rows .host}
    {seq : U64} {timer : Option ArmedTimer} {plan : Plan HostArm.Kept}
    {rows : List Recorded} {req : Option scalar.SupersededTimer} {arm : model.TransitionHandler}
open RustTime.roce_selective (RoceSelectiveReceiverState)
open SelectiveProof (receiverState)

variable {table : HostSelectiveRoceState} {i : Usize} {r : RoceSelectiveReceiverState}
    {packet : image.PacketDescriptor} {hdr : image.RoceDataHeader}
/-- The chosen table position and count both change as specified, even
    if one or more stages start after the arrival. A positive answer is
    in the actual output queue at this host, waiting for its stamp. -/
def Delivered (p : Pair) (H : Nscc.Sent) (a : Raw) (input after : RoleState Rows .host)
    (table : HostSelectiveRoceState) (i : Usize) (r : RoceSelectiveReceiverState)
    (packet : image.PacketDescriptor) (hdr : image.RoceDataHeader) : Prop :=
  let s := after.privateState.rest.state
  DataArrives p.conf H packet hdr ∧
    ∃ (count count' : U64) (r' : RoceSelectiveReceiverState) (out : SelectiveSpec.ReceiverResult),
      receivedFor input.privateState.rest.state.roce_selective p.flow = some count ∧ Hears p.conf H r count ∧
      SelectiveSpec.onData p.conf.sender.mtuBytes p.conf.sender.totalBytes p.conf.reorderPackets (receiverState r)
        ⟨hdr.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some out ∧
      receiverState r' = out.state ∧ count'.val = NsccSpec.countRcvd count.val packet.size_bytes.val out.action ∧
      s.roce_selective.map (·.receivers) = some (table.receivers.set i r') ∧
      receivedFor s.roce_selective p.flow = some count' ∧ Hears p.conf H r' count' ∧
      s.received_packets.val = input.privateState.rest.state.received_packets.val + 1 ∧
      ∀ ack, out.reply = some ack → ∃ d header,
        some (some a.key.time_ns.val, d) ∈ after.privateState.waiting ∧ d.flow = p.flow ∧ d.kind = .RoceNsccAck header ∧
        d.size_bytes = r.ack_size_bytes ∧ d.ecn_marked = false ∧
        AckWaits r.mtu_bytes r.total_bytes ⟨ack, hdr.sent_time_ns.val, hdr.retransmission, a.key.time_ns.val, count'.val⟩ header ∧
        Trip.Of p.conf H ⟨ack, hdr.sent_time_ns.val, hdr.retransmission, a.key.time_ns.val, count'.val⟩

theorem AtCall.delivered (c : AtCall run p m u h id slot a mark input res) (remote : a.kind = .RemoteArrival)
    (brought : Brings run.values.content a packet) (own : packet.flow = p.flow) (data : packet.kind = .RoceData hdr)
    (has : input.privateState.rest.state.roce_selective = some table) (chosen : Selects table packet.flow i r)
    (does : selectiveDataReplies run.values.content .host input a plan timer)
    (fired : Follows input a mark seq.val plan res timer) :
    Delivered p h.copies a input res.nextState table i r packet hdr := by
  obtain ⟨_, _, counted, counted', _, _, r', _, _, arrival, answer, _, _, _, _, _, out, index, ms, b, _, brings, kind, look,
    _, _, arrive, respond, returned, _, rfl, starts, rfl, _⟩ := does
  obtain rfl := brought.once brings
  cases data.symm.trans kind
  obtain ⟨_, _, some', picked, count, put⟩ := selective_lent look
  cases has.symm.trans some'
  cases same (chosen.1.symm.trans picked.1)
  cases chosen.2.symm.trans picked.2
  obtain ⟨next, wrote, changed⟩ := put r' counted' (answer_packed respond).1
  obtain ⟨_, _, _, _, stages⟩ := starts
  have after := stages.recovery
  obtain ⟨n, got, hears⟩ := c.old.receiver table has i r (own ▸ chosen)
  have some' : counted = some n := by rw [count, own]; rw [has] at got; exact got
  rw [some'] at respond
  have words := c.arrived remote brought own
  rw [data] at words
  have coming : DataArrives p.conf h.copies packet hdr := ⟨data, words⟩
  obtain ⟨n', result, wrote', heard, receives, state, tally, _, total, both⟩ := data_step hears coming arrive respond
  rw [fired.state]
  refine ⟨coming, n, n', r', result, got, hears, receives, state, tally, ?_, ?_, heard, total, ?_⟩
  · refine after.receivers.trans ?_
    change (Option.map (fun h : HostSelectiveRoceState => h.receivers) _) = _
    simp only [boardAfter, settles, wrote, Option.map_some, HostSelectiveRoceState.receivers, changed.rows]
  · refine (after.received _).trans ?_
    simp only [boardAfter, settles, wrote, ← own]
    exact changed.received.trans wrote'
  intro ack offered
  rw [offered] at both
  cases answer with
  | none => exact both.elim
  | some ans =>
    obtain ⟨header, acked, size, _, _, _, wait, trip⟩ := both
    obtain ⟨desc, reply, rfl⟩ := returned
    cases same reply
    refine ⟨{ packet with id := ans.payload, size_bytes := ans.bytes, ecn_marked := false, kind := ans.kind }, header, ?_,
      own, acked, size, rfl, wait, trip⟩
    change _ ∈ b.port.queue.2
    rw [stages.queued.1]
    exact line_shows (.inl (line_shows (.inr ⟨_, List.mem_singleton_self _, rfl⟩)))

end DispatchProof.OnSpec.Nscc
