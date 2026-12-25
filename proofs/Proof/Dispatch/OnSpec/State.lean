import Proof.Dispatch.Open

/-! # What a step makes of a host

A row of `OnSpec` names a plan. `Follows` says that the step does what the plan says and nothing else: the whole state after the step, the
events that it sends and the timer that it cancels. -/

namespace DispatchProof.OnSpec

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live
open Model Completion SwitchArm HostArm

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

/-- **The timer of a queue pair fires.** No packet moves. The host has the protocol state `rest` after the step, and the step sends the timers `ops`.
    If the transmitter is idle and the card has something to send, the host also sends itself a wake-up token that names the packet `token`.
    Everything else stays. -/
structure Fires (input : RoleState (family (Role HostArm.Kept)) .host) (a : Raw) (seq : Nat) (rest : HostArm.Kept)
    (ops : List (event.EventKind × U64)) (token : Option Nat) (res : TransitionResult (family (Role HostArm.Kept)) .host) : Prop where
  state : res.nextState = { input with privateState := { input.privateState with
    rest := rest, wake := input.privateState.wake || token.isSome, cursor := seq + ops.length + token.toList.length } }
  sends : res.children = Alarm.sends a seq ops ++ Alarm.ready a (seq + ops.length) token
  cancels : res.supersededTimer = none

end DispatchProof.OnSpec
