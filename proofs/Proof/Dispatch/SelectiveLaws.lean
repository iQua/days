import Proof.Dispatch.SelectiveData
import Proof.Dispatch.ReceiverLaws
import Proof.Selective.Receiver

/-! # What the scheduling theorems and the specification take from selective data at a host

The state and the event fix the step (`selective_data_once`). `selective_data_spec` says that the step is the one of the
receiver in the selective-repeat specification. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model
open Completion SwitchArm Sizes

private theorem divided {a b c : U64} (run : a / b = ok c) : c.val = a.val / b.val := by
  have pos : b.val ≠ 0 := fun zero => by
    have : b = 0#u64 := UScalar.eq_of_val_eq zero
    subst this
    simp [HDiv.hDiv, UScalar.div] at run
  obtain ⟨d, run', value⟩ := Protocols.success (U64.div_spec (x := a) (y := b) pos)
  cases same (run.symm.trans run'); exact value

private theorem returned_once {packet : RustTime.image.PacketDescriptor} {ready : Bool}
    {answer : Option scalar.selective.SelectiveFeedback} {out out' : Option (RustTime.image.PacketDescriptor × Bool)}
    (one : Returned packet ready answer out) (two : Returned packet ready answer out') : out = out' := by
  cases answer with
  | none => exact Eq.trans one (Eq.symm two)
  | some answer =>
    obtain ⟨r, made, rfl⟩ := one
    obtain ⟨r', made', rfl⟩ := two
    obtain rfl : r = r' := by simpa using made.symm.trans made'
    rfl

/-- **The state and the event fix the step of data at a selective receiver.** -/
theorem selective_data_once {sent : Sent}
    {k input a plan plan' timer timer'} (one : selectiveDataReplies sent k input a plan timer)
    (two : selectiveDataReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, h, sel, i, r, q, count, busy, arrival, answer, ready, total, next, sourced, wake, out, j, ms, c, _, came, kind, has,
    chosen, nodes, port, arrive, respond, carries, slot, rfl, starts, rfl, rfl⟩ := one
  obtain ⟨p', h', sel', i', r', q', count', busy', arrival', answer', ready', total', next', sourced', wake', out', j',
    ms', c', _, came', kind', has', chosen', nodes', port', arrive', respond', carries', slot', rfl, starts', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl : h = h' := by simpa using kind.symm.trans kind'
  obtain rfl := Option.some.inj (has.symm.trans has')
  obtain rfl : i = i' := by simpa using chosen.1.symm.trans chosen'.1
  obtain rfl := Option.some.inj (chosen.2.symm.trans chosen'.2)
  obtain rfl : count = count' := UScalar.eq_of_val_eq (nodes.trans nodes'.symm)
  obtain rfl := busy_once port port'
  have same := arrive.symm.trans arrive'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have same := respond.symm.trans respond'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, and_true] at same
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := same
  obtain rfl := returned_once carries carries'
  obtain rfl := Option.some.inj (slot.symm.trans slot')
  obtain ⟨rfl, rfl⟩ := starts.once starts'
  exact ⟨rfl, rfl⟩

/-- **Selective data is the step of the specification's receiver.** An answer carries the
    ACK of the specification. -/
theorem selective_data_spec {node : event.NodeId} {count received next sourced received' next' sourced' : U64} {a : Raw}
    {packet : RustTime.image.PacketDescriptor} {header : RustTime.image.RoceDataHeader}
    {receiver r' : roce_selective.RoceSelectiveReceiverState} {arrival : scalar.selective.SelectiveArrival}
    {answer : Option scalar.selective.SelectiveFeedback} {ready idle pending pending' : Bool}
    {c : SelectiveSpec.Config} (mtu : c.sender.mtuBytes = receiver.mtu_bytes.val)
    (total : c.sender.totalBytes = receiver.total_bytes.val) (window : c.reorderPackets = receiver.reorder_packets.val)
    (valid : SelectiveProof.ReceiverInv receiver) (data : packet.kind = .RoceData header)
    (arrive : scalar.selective.arrive receiver packet header = ok (.Ok arrival, r'))
    (respond : scalar.selective.answer node count a.key packet header r' arrival received next sourced idle pending false =
      ok (.Ok (answer, ready, none), received', next', sourced', pending')) :
    ∃ res, SelectiveSpec.onData c.sender.mtuBytes c.sender.totalBytes c.reorderPackets (SelectiveProof.receiverState receiver) ⟨header.psn.val, packet.size_bytes.val, packet.ecn_marked⟩ = some res ∧
      SelectiveProof.ReceiverInv r' ∧ SelectiveProof.receiverState r' = res.state ∧
      SelectiveProof.receiverAction arrival.outcome.action = res.action ∧
      match answer, res.reply with
      | none, none => True
      | some f, some ack => SelectiveProof.ackMatches res.state.expectedOrd f.header ack
      | _, _ => False := by
  unfold scalar.selective.arrive at arrive
  obtain ⟨_, _, arrive⟩ := bound arrive
  obtain ⟨code, mark, arrive⟩ := bound arrive
  obtain ⟨ce, test, arrive⟩ := bound arrive
  obtain rfl : packet.ecn_marked = ce := by
    unfold image.PacketDescriptor.ecn_codepoint at mark
    cases marked : packet.ecn_marked <;> simp [marked, data, image.PacketKind.is_data] at mark <;> subst mark <;>
      simpa [image.EcnCodepoint.Insts.CoreCmpPartialEqEcnCodepoint.eq, image.EcnCodepoint.read_discriminant] using test
  obtain ⟨⟨o, r1⟩, receive, arrive⟩ := bound arrive
  obtain ⟨o', r2, receive', spec⟩ := SelectiveProof.receive_selective_refines mtu total window valid header.psn
    packet.size_bytes packet.ecn_marked
  have e := same (receive.symm.trans receive')
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [uncurry] at arrive
  cases o with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at arrive
  | some outcome =>
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at arrive
  cases same arrive
  split at spec
  · rename_i eq; cases eq
  · rename_i res out here eq
    obtain rfl := Option.some.inj eq
    obtain ⟨inv, _, state, action, _, reply⟩ := spec
    refine ⟨res, here, inv, state, action, ?_⟩
    have shape : answer.map (·.header) = outcome.reply := by
      refine (?_ : Holds _ fun v => ∀ ans ready record, v.1 = .Ok (ans, ready, record) → ans.map (·.header) = outcome.reply) _
        respond _ _ _ rfl
      unfold scalar.selective.answer
      follow
      all_goals intro ans ready record eq
      all_goals cases eq
      all_goals simp_all
    cases answer with
    | none =>
      rw [show outcome.reply = none from shape.symm] at reply
      cases found : res.reply <;> rw [found] at reply <;> exact reply
    | some f =>
      rw [show outcome.reply = some f.header from shape.symm] at reply
      cases found : res.reply <;> rw [found] at reply <;> exact reply
  · exact spec.elim

end DispatchProof.HostArm
