import Proof.Dispatch.Quiet

/-! # Packing the selective receiver's answer

The recovery decision precedes packing. A counter for this flow selects the NSCC
encoding of the same ACK. The transition can update that counter but cannot
install or remove one. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime Completion

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- The actual ACK, including its unencoded header in the NSCC case. -/
def Packed (key : event.EventKey) (packet : image.PacketDescriptor) (header : image.RoceDataHeader)
    (r : roce_selective.RoceSelectiveReceiverState) (arrival : scalar.selective.SelectiveArrival)
    (counted counted' : Option U64) (ack : roce_selective.RoceSelectiveAckHeader) (kind : image.PacketKind) : Prop :=
  match counted with
  | none => counted' = none ∧ kind = .RoceSelectiveAck ack
  | some bytes => ∃ bytes' elapsed h, counted' = some bytes' ∧ kind = .RoceNsccAck h ∧
      nscc.count_received bytes packet.size_bytes arrival.outcome.action = ok bytes' ∧
      key.time_ns - header.sent_time_ns = ok elapsed ∧
      nscc.RoceNsccAckHeader.new ack r.expected_ord bytes' elapsed header.retransmission = ok h

/-- Only a flow with an NSCC counter produces an NSCC ACK. -/
theorem answer_packed {node : event.NodeId} {count received next sourced received' next' sourced' : U64}
    {key : event.EventKey} {packet : image.PacketDescriptor} {header : image.RoceDataHeader}
    {r : roce_selective.RoceSelectiveReceiverState} {arrival : scalar.selective.SelectiveArrival}
    {idle pending ready wake full : Bool} {answer : Option scalar.selective.SelectiveFeedback}
    {counted counted' : Option U64} {record : Option mechanism_trace.MechanismTransitionRecord}
    (run : scalar.selective.answer node count key packet header r arrival counted received next sourced idle pending full =
      ok (.Ok (answer, ready, record), counted', received', next', sourced', wake)) :
    counted'.isSome = counted.isSome ∧
      match answer, arrival.outcome.reply with
      | none, none => counted' = counted
      | some f, some ack => Packed key packet header r arrival counted counted' ack f.kind
      | _, _ => False := by
  unfold scalar.selective.answer at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨q, _, run⟩ := bound run
  cases q with
  | Err e => simp at run
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  cases reply : arrival.outcome.reply with
  | none =>
    rw [reply] at run
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := bound run; cases same run; exact ⟨rfl, rfl⟩
    · cases same run; exact ⟨rfl, rfl⟩
  | some ack =>
  simp only [reply] at run
  obtain ⟨⟨q, _, _⟩, _, run⟩ := bound run
  cases q with
  | Err e => simp at run
  | Ok _ =>
  simp only [uncurry, bind_ok] at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨t, pack, run⟩ := bound run
  cases counted <;> dsimp only at pack
  case' none => cases same pack
  case' some =>
    obtain ⟨bytes, note, pack⟩ := bound pack
    obtain ⟨elapsed, time, pack⟩ := bound pack
    obtain ⟨h, new, pack⟩ := bound pack
    cases same pack
  all_goals
    dsimp only [uncurry] at run
    split at run
    case' isTrue => obtain ⟨_, _, run⟩ := bound run
    all_goals
      cases same run
      first
        | exact ⟨rfl, rfl, rfl⟩
        | exact ⟨rfl, _, _, _, rfl, rfl, by assumption, by assumption, by assumption⟩

end DispatchProof.HostArm
