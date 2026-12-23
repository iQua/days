import Proof.Dispatch.OnSpec.Senders
import Proof.Dispatch.SelectiveData
import Proof.Selective.Receiver

/-! # RoCE data at a receiver with selective recovery

`Received` says that the reaction of the receiver is the one of the specification: it keeps each packet inside its window, moves
its frontier over the packets without a gap, and answers with the bitmap of what it holds. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm Assembly
open SelectiveSpec SelectiveProof

/-- **The reaction of the receiver `r` to a data packet**, for each configuration with the packet size, the length of the message
    and the window of the receiver. -/
def Received (r : roce_selective.RoceSelectiveReceiverState) (packet : image.PacketDescriptor) (header : image.RoceDataHeader)
    (arrival : scalar.selective.SelectiveArrival) (r' : roce_selective.RoceSelectiveReceiverState) : Prop :=
  ∀ c : Config, c.sender.mtuBytes = r.mtu_bytes.val → c.sender.totalBytes = r.total_bytes.val → c.reorderPackets = r.reorder_packets.val →
    ∃ out, onData c (receiverState r) ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some out ∧
      receiverState r' = out.state ∧ receiverAction arrival.outcome.action = out.action ∧
      arrival.outcome.frontier_advance.val = out.frontierAdvance ∧
      match arrival.outcome.reply, out.reply with
      | none, none => True
      | some h, some a => ackMatches out.state.expectedOrd h a
      | _, _ => False

theorem arrive_received {r r' : roce_selective.RoceSelectiveReceiverState} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {arrival : scalar.selective.SelectiveArrival} (inv : ReceiverInv r) (data : packet.kind = .RoceData header)
    (run : scalar.selective.arrive r packet header = ok (.Ok arrival, r')) : Received r packet header arrival r' ∧ ReceiverInv r' := by
  unfold scalar.selective.arrive at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨point, code, run⟩ := bound run
  obtain ⟨ce, mark, run⟩ := bound run
  obtain ⟨⟨o, r1⟩, receive, run⟩ := bound run
  obtain rfl : packet.ecn_marked = ce := by
    unfold image.PacketDescriptor.ecn_codepoint at code
    cases marked : packet.ecn_marked <;> simp [marked, data, image.PacketKind.is_data] at code <;> subst code <;>
      simpa [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq, image.EcnCodepoint.read_discriminant] using mark
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | some o =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, uncurry] at run
  cases same run
  have all : ∀ c : Config, c.sender.mtuBytes = r.mtu_bytes.val → c.sender.totalBytes = r.total_bytes.val →
      c.reorderPackets = r.reorder_packets.val → ReceiverInv r' ∧
        ∃ out, onData c (receiverState r) ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some out ∧
          receiverState r' = out.state ∧ receiverAction o.action = out.action ∧ o.frontier_advance.val = out.frontierAdvance ∧
          match o.reply, out.reply with
          | none, none => True
          | some h, some a => ackMatches out.state.expectedOrd h a
          | _, _ => False := fun c mtu total reorder => by
    obtain ⟨out, r2, run, spec⟩ := receive_selective_refines mtu total reorder inv header.psn packet.size_bytes packet.ecn_marked
    have eq := same (receive.symm.trans run)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    split at spec
    · rename_i eq; cases eq
    · rename_i res out here eq
      obtain rfl := Option.some.inj eq
      obtain ⟨inv, _, state, action, advance, reply⟩ := spec
      exact ⟨inv, res, here, state, action, advance, reply⟩
    · exact spec.elim
  refine ⟨fun c mtu total reorder => (all c mtu total reorder).2, ?_⟩
  exact (all ⟨⟨r.mtu_bytes.val, r.total_bytes.val, 0, 0, 0, false, 0, 0, .none⟩, 0, r.reorder_packets.val, 0⟩
    rfl rfl rfl).1

/-- **The answer of the receiver.** The host counts the packet. An answer gets the next id of the host, carries the header that the
    receiver made, and wakes a transmitter that is idle. -/
def SelectiveAnswered (node : event.NodeId) (count : U64) (r : roce_selective.RoceSelectiveReceiverState)
    (arrival : scalar.selective.SelectiveArrival) (idle pending : Bool) (received next sourced received' next' sourced' : U64)
    (answer : Option scalar.selective.SelectiveFeedback) (ready pending' : Bool) : Prop :=
  received'.val = received.val + 1 ∧ pending' = (pending || ready) ∧
  match arrival.outcome.reply with
  | none => answer = none ∧ ready = false ∧ next' = next ∧ sourced' = sourced
  | some header => ∃ id : event.PayloadId, id.val = idOf count.val node.val next.val ∧ answer = some ⟨id, r.ack_size_bytes, header⟩ ∧
      ready = (idle && !pending) ∧ next'.val = next.val + 1 ∧ sourced'.val = sourced.val + 1

end DispatchProof.OnSpec
