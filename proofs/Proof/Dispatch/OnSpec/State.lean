import Proof.Dispatch.Open

/-! # The protocol state of a host

A row of `OnSpec` says what a step does to the protocol state of its LP. A step that is no protocol step must keep it.
So the protocol state is defined by what it leaves out, and `protocol_same` lists what is in it: a new field of the
Rust state is in it from the start. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

/-- **The protocol state of a host**: everything that the host keeps, without the two counters of its packets and
    without the telemetry of the packets that wait. The queue, the packet in service, the pending wake-up and the
    event counter are not in `Kept`. -/
def protocol (k : HostArm.Kept) : HostArm.Kept :=
  { k with state := { k.state with received_packets := 0#u64, sourced_packets := 0#u64 }, records := fun _ => none }

/-- The protocol state without the senders, their sent segments and the counter for the names of new packets. -/
def besides (k : HostArm.Kept) : HostArm.Kept :=
  { protocol k with
    state := { (protocol k).state with generators := ⟨Slice.from [] (by simp)⟩, next_payload_seq := 0#u64 }, segments := [] }

/-- **What two hosts with the same protocol state have in common.** -/
theorem protocol_same {k k' : HostArm.Kept} : protocol k' = protocol k ↔
    k'.state.generators = k.state.generators ∧ k'.state.stages = k.state.stages ∧
    k'.state.tcp_receivers = k.state.tcp_receivers ∧ k'.state.dcqcn_receivers = k.state.dcqcn_receivers ∧
    k'.state.roce_receivers = k.state.roce_receivers ∧ k'.state.roce_selective = k.state.roce_selective ∧
    k'.state.swift_receivers = k.state.swift_receivers ∧ k'.state.pfc = k.state.pfc ∧
    k'.state.next_payload_seq = k.state.next_payload_seq ∧ k'.index = k.index ∧ k'.segments = k.segments ∧
    k'.net = k.net ∧ k'.state.egress_link = k.state.egress_link ∧ k'.state.queue = k.state.queue ∧
    k'.state.in_service = k.state.in_service ∧ k'.state.tx_ready_pending = k.state.tx_ready_pending ∧
    k'.state.next_origin_seq = k.state.next_origin_seq ∧ k'.state.departed_packets = k.state.departed_packets := by
  obtain ⟨⟨_⟩, _, _, _, _⟩ := k
  obtain ⟨⟨_⟩, _, _, _, _⟩ := k'
  simp only [protocol, HostArm.Kept.mk.injEq, image.HostState.mk.injEq, true_and, and_true]
  tauto

/-- The host of a step is what `plan` says, and the step sends what `plan` says. -/
structure Follows (a : Raw) (seq : Nat) (plan : Plan HostArm.Kept) (res : TransitionResult (family (Role HostArm.Kept)) .host) :
    Prop where
  rest : res.nextState.privateState.rest = plan.rest
  queue : res.nextState.serviceQueue = plan.join.queue
  sends : res.children = emits a seq plan.ops

end DispatchProof.OnSpec
