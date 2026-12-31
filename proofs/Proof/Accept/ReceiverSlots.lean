import Proof.Accept.EndCounts
import Proof.Dispatch.Pins

/-! # Locations and channels of saved Falcon receivers -/

namespace DispatchProof.Accept

open Aeneas Aeneas.Std Result RustTime
open DispatchProof.Start
open HostArm (flowOf receiversOf fixedOf)
open FalconProof (senderAt receiverAt)

variable {im : Image} {s : image.HostState} {g : image.FlowGeneratorState}
  {h : image.FalconHandle} {f : image.FlowDescriptor} {tx : falcon.FalconSender}
  {rx : falcon.FalconReceiver} {id : event.FlowId}

open DispatchProof.SwitchArm

/-- The other end of the flow in `flows_start`. -/
theorem target_host (routed : Routed im) (mem : f ∈ im.flows.val) :
    ∃ n ∈ im.nodes.val, n.id = f.target ∧ n.kind = .Host := by
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := routed
  obtain ⟨s, t, here⟩ := flows_run run f mem
  unfold validate.flows.flow at here
  split at here
  · simp at here
  split at here
  · simp at here
  obtain ⟨⟨r, s'⟩, _, here⟩ := bound here
  cases r with
  | Err e => simp at here
  | Ok _ =>
    obtain ⟨r, ends, here⟩ := bound here
    cases r with
    | Err e => simp at here
    | Ok _ => simpa [slice_val] using (flow_ends ends).2

namespace FalconEnds

theorem Counts.receives (a : Counts im) (lone : Lone im) (placing : Placing im) (routed : Routed im)
    (n : image.NodeDescriptor) (mn : n ∈ im.nodes.val) (kind : n.kind = .Host)
    {s} (slot : im.host_states.val[n.state_slot.val]? = some s) (id : event.FlowId) (r : falcon.FalconReceiver)
    (row : (id, r) ∈ (receiversOf s).falcon) : ∃ f, flowOf im id = some f ∧ f.target = n.id := by
  obtain ⟨_, f, d, look, _, at', same'⟩ := a.returned lone slot row
  obtain ⟨m, mm, eq, host⟩ := target_host (f := f) routed (by simpa [slice_val] using (Wiring.flow_known look).1)
  have read := placing.at' mm
  rw [eq] at read
  cases Option.some.inj (read.symm.trans at')
  refine ⟨f, look, placing.only mn kind ?_⟩
  simp [Completion.placeOf, read, host, same']

theorem owes (r : falcon.FalconReceiver) :
    validate.falcon.owes_ack r = ok r.ack_due_ns.isSome := by
  simp [validate.falcon.owes_ack, core.option.Option.is_some]

/-- The extra disjunct of the `packets::senders` callback, also when
    the retransmitted packet reached its receiver after completion. -/
theorem Counts.held (a : Counts im) (lone : Lone im) (debt : Edges.AckOwed im id) :
    hasData im id = true := by
  obtain ⟨s, ms, r, row, d, due, _⟩ := debt
  obtain ⟨i, slot⟩ := List.getElem?_of_mem ms
  obtain ⟨_, f, _, flow, found, _⟩ := a.returned lone slot row
  have yes : validate.falcon.owes_ack r = ok true := by
    simp [validate.falcon.owes_ack, core.option.Option.is_some, show r.ack_due_ns = some d from due]
  have flagged := same ((owes r).symm.trans yes)
  simp [hasData, flow, found, flagged]

/-- The token belongs to this receiver's flow, even with a stale tick. -/
theorem ack {q : image.PacketDescriptor} (run : validate.falcon.ack_token id q = ok true) :
    q.kind = .FalconAckTimer ∧ q.flow = id := by
  cases k : q.kind <;> simp [validate.falcon.ack_token, k, event.FlowId.Insts.CoreCmpPartialEqFlowId.eq] at run
  split at run <;> simp_all

end FalconEnds

end DispatchProof.Accept
