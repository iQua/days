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

variable {input : RoleState (family (Role HostArm.Kept)) .host} {a : Raw} {mark : Bool} {seq : Nat} {plan : Plan HostArm.Kept}
  {res : TransitionResult (family (Role HostArm.Kept)) .host} {timer : Option ArmedTimer}

/-- The host after a call that does `plan`: the protocol state, the queue, the waiting packets with their headers, the CE marks,
    the pending wake-up and the event counter. The packet in service and the count of departed packets stay. -/
def follow (input : RoleState (family (Role HostArm.Kept)) .host) (a : Raw) (mark : Bool) (seq : Nat) (plan : Plan HostArm.Kept) :
    RoleState (family (Role HostArm.Kept)) .host :=
  { privateState := { input.privateState with
      rest := plan.rest, wake := plan.wake, waiting := plan.waiting, cursor := seq + plan.ops.length }
    serviceQueue := plan.join.queue
    committedService := input.committedService
    marked := plan.join.marks a mark input.committedService.head? input.marked }

/-- The plan that gives the host the state `rest` and does nothing else. -/
def still (input : RoleState (family (Role HostArm.Kept)) .host) (rest : HostArm.Kept) : Plan HostArm.Kept :=
  { rest := rest, wake := input.privateState.wake, waiting := input.privateState.waiting
    join := ⟨false, [], [], [], input.serviceQueue⟩, ops := [] }

/-- **The step does what `plan` says, and nothing else.** `plan` fixes the whole state after the step, the events that the step sends and
    the armed timer that it cancels. The references and the records of the step are not here: `whole_run` fixes them. -/
structure Follows (input : RoleState (family (Role HostArm.Kept)) .host) (a : Raw) (mark : Bool) (seq : Nat) (plan : Plan HostArm.Kept)
    (res : TransitionResult (family (Role HostArm.Kept)) .host) (timer : Option ArmedTimer := none) : Prop where
  state : res.nextState = follow input a mark seq plan
  sends : res.children = emits a seq plan.ops
  cancels : res.supersededTimer = timer

namespace Follows

theorem rest (f : Follows input a mark seq plan res timer) : res.nextState.privateState.rest = plan.rest := by rw [f.state]; rfl
theorem wake (f : Follows input a mark seq plan res timer) : res.nextState.privateState.wake = plan.wake := by rw [f.state]; rfl
theorem waiting (f : Follows input a mark seq plan res timer) : res.nextState.privateState.waiting = plan.waiting := by rw [f.state]; rfl
theorem queue (f : Follows input a mark seq plan res timer) : res.nextState.serviceQueue = plan.join.queue := by rw [f.state]; rfl

/-- `Follows` fixes these parts of the step. -/
theorem once {res' : TransitionResult (family (Role HostArm.Kept)) .host} (one : Follows input a mark seq plan res timer)
    (two : Follows input a mark seq plan res' timer) :
    res.nextState = res'.nextState ∧ res.children = res'.children ∧ res.supersededTimer = res'.supersededTimer :=
  ⟨one.state.trans two.state.symm, one.sends.trans two.sends.symm, one.cancels.trans two.cancels.symm⟩

end Follows

private theorem busy_of (busy : Option Nat) : busy.toList.head? = busy := by cases busy <;> rfl

section
variable {S : SimulationImage (family (Role HostArm.Kept))} {h : model.TransitionHandler} {id slot : Nat} {seq : U64} {rows : List Recorded}
  {req : Option scalar.SupersededTimer} {p : Private HostArm.Kept} {q : List Nat} {busy : Option Nat} {marks : List Nat} {from' to' : Nat}

/-- A call that queues packets follows its plan. -/
theorem queued_follows {plans : Plans (Role HostArm.Kept)}
    (call : Queued S plans h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res p q busy marks from' to' plan) :
    Follows input a mark seq plan res := by
  obtain rfl := call.read
  obtain rfl := call.result
  exact ⟨by unfold follow; rw [busy_of]; rfl, rfl, rfl⟩

/-- A call that takes a packet from a link follows its plan. -/
theorem answered_follows {replies : Replies (Role HostArm.Kept)}
    (call : Answered S replies h (⟨id, .host, slot⟩ : NodeDescriptor) a mark input seq rows req res p q busy marks from' to' plan timer) :
    Follows input a mark seq plan res timer := by
  obtain rfl := call.read
  obtain rfl := call.result
  exact ⟨by unfold follow; rw [busy_of]; rfl, rfl, rfl⟩

end

/-- **The timer of a queue pair fires.** No packet moves. The host has the protocol state `rest` after the step, the step sends the timers `ops`, and
    everything else stays. -/
structure Fires (input : RoleState (family (Role HostArm.Kept)) .host) (a : Raw) (seq : Nat) (rest : HostArm.Kept)
    (ops : List (event.EventKind × U64)) (res : TransitionResult (family (Role HostArm.Kept)) .host) : Prop where
  state : res.nextState = { input with privateState := { input.privateState with rest := rest, cursor := seq + ops.length } }
  sends : res.children = Alarm.sends a seq ops
  cancels : res.supersededTimer = none

end DispatchProof.OnSpec
