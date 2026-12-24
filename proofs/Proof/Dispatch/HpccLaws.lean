import Proof.Dispatch.HpccData
import Proof.Dispatch.ReceiverLaws
import Proof.Hpcc.Host

/-! # What the scheduling theorems and the specification take from HPCC data at a host

The state and the event fix the step (`hpcc_data_once`). `hpcc_data_spec` says what the receiver does with data that arrives in
order. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live Model
open Completion SwitchArm HpccProof Sizes

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- **The state and the event fix the step of HPCC data.** -/
theorem hpcc_data_once {sent : Sent} {carried : Carried}
    {k input a plan plan' timer timer'} (one : hpccDataReplies sent carried k input a plan timer)
    (two : hpccDataReplies sent carried k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
  obtain ⟨p, h, rs, i, r, q, count, busy, step, total, next, sourced, wake, hops, j, ms, c, _, came, kind, has, found, at', nodes,
    port, run, brings, slot, rfl, starts, rfl, rfl⟩ := one
  obtain ⟨p', h', rs', i', r', q', count', busy', step', total', next', sourced', wake', hops', j', ms', c', _, came', kind', has',
    found', at'', nodes', port', run', brings', slot', rfl, starts', rfl, rfl⟩ := two
  obtain rfl := came.once came'
  obtain rfl : h = h' := by simpa using kind.symm.trans kind'
  obtain rfl := Option.some.inj (has.symm.trans has')
  obtain rfl : i = i' := by simpa using found.symm.trans found'
  obtain rfl := Option.some.inj (at'.symm.trans at'')
  obtain rfl : count = count' := UScalar.eq_of_val_eq (nodes.trans nodes'.symm)
  obtain rfl := busy_once port port'
  obtain rfl := Option.some.inj (brings.symm.trans brings')
  have same := run.symm.trans run'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  obtain rfl := Option.some.inj (slot.symm.trans slot')
  obtain ⟨rfl, rfl⟩ := starts.once starts'
  exact ⟨rfl, rfl⟩

/-- **HPCC data that arrives in order** moves the receiver by its bytes, and an answer is an
    ACK of all bytes so far, with the send time and the CE bit of the data. -/
theorem hpcc_data_spec {node : event.NodeId} {count received next sourced received' next' sourced' : U64} {a : Raw}
    {packet : RustTime.image.PacketDescriptor} {header : hpcc.HpccDataHeader} {r r' : RustTime.image.RoceReceiverState}
    {step : scalar.hpcc.ReceiverStep} {idle pending pending' : Bool} (data : packet.kind = .HpccData header)
    (payload : 0 < header.payload_bytes.val) (wire : header.payload_bytes.val ≤ packet.size_bytes.val)
    (order : header.psn = r.expected_psn) (bound : header.psn.val + header.payload_bytes.val ≤ r.total_bytes.val)
    (room : r.packets_since_ack.val < U64.max) (counts : received.val < U64.max)
    (ids : ∃ id n s, scalar.hpcc.allocate node count next sourced = ok (.Ok id, n, s))
    (run : scalar.hpcc.receive_data node count r packet header a.key.time_ns received next sourced idle pending =
      ok (.Ok step, r', received', next', sourced', pending')) :
    r'.expected_psn.val = r.expected_psn.val + header.payload_bytes.val ∧
      step.advance.val = header.payload_bytes.val ∧ received'.val = received.val + 1 ∧
      ∀ reply, step.feedback = some reply → reply.size_bytes = r.ack_size_bytes ∧ reply.ecn_marked = false ∧
        reply.kind = .HpccAck ⟨r'.expected_psn, header.sent_time_ns, header.payload_bytes, packet.ecn_marked⟩ := by
  obtain ⟨_, _, _, _, _, _, run', spec⟩ := receive_data_in_order_refines node count r packet header a.key.time_ns received
    next sourced idle pending payload wire order bound data room counts ids
  have same := run.symm.trans run'
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at same
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := same
  exact spec

end DispatchProof.HostArm
