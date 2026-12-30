import Proof.Dispatch.ReceiverLaws

/-! # The step of a cut packet at a host

A switch cut the packet, and only its header arrives. The receiver answers with a NACK if it still waits for the packet (`trimmed_reply`).
The window of the receiver, the counter of received packets and the stages do not change. -/

namespace DispatchProof.HostArm

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm

/-- **What a header does to its host.** `next` is the host after the shipped `trimmed_reply`, and `out` the NACK with the word whether it
    wakes the transmitter. -/
def headerReplies (sent : Sent) : Replies (Role Kept)
  | .switch, _, _, _, _ => False
  | .host, input, a, plan, timer =>
    let st := input.privateState.rest.state
    ∃ (packet : RustTime.image.PacketDescriptor) (header : RustTime.image.RoceTrimmedHeader) (count : U64) (busy : Option event.PayloadId)
      (out : Option (RustTime.image.PacketDescriptor × Bool)) (next : RustTime.image.HostState),
      Brings sent a packet ∧ packet.kind = .RoceTrimmed header ∧ count.val = input.privateState.rest.net.nodes.val.length ∧
      (busy.map (·.val)).toList = input.committedService ∧
      scalar.selective.trimmed_reply { st with in_service := busy, tx_ready_pending := input.privateState.wake } a.target count packet header =
        ok (.Ok out, next) ∧
      plan = settles input a { st with next_payload_seq := next.next_payload_seq, sourced_packets := next.sourced_packets }
        next.tx_ready_pending out (ends := some .Trimmed) ∧ timer = none

/-- **The state and the event fix the step of a header.** -/
theorem header_once {sent : Sent} {k input a plan plan' timer timer'} (one : headerReplies sent k input a plan timer)
    (two : headerReplies sent k input a plan' timer') : plan = plan' ∧ timer = timer' := by
  cases k with
  | switch => exact one.elim
  | host =>
    obtain ⟨p, h, count, busy, out, next, came, kind, nodes, port, answers, rfl, rfl⟩ := one
    obtain ⟨p', h', count', busy', out', next', came', kind', nodes', port', answers', rfl, rfl⟩ := two
    obtain rfl := came.once came'
    obtain rfl : h = h' := by simpa using kind.symm.trans kind'
    obtain rfl : count = count' := UScalar.eq_of_val_eq (nodes.trans nodes'.symm)
    obtain rfl := busy_once port port'
    have e := same (answers.symm.trans answers')
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, rfl⟩

/-- The packet of the event is the header of a cut packet. -/
def Header (x : Rust) (_ : RustTime.image.NodeDescriptor) (a : Raw) : Prop :=
  ∃ e header, packets x a.payload.val = some e ∧ e.descriptor.kind = .RoceTrimmed header

end DispatchProof.HostArm
