import Proof.Queue.Service
import Proof.Pfc.HostRoleCompletion

/-! A host egress without PFC or credit: the queue's head is served,
and a completion raises a request when a packet waits. -/

namespace QueueRole

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar
open PfcControl (maxWord)

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {values : Q → List PayloadId}
  {ctrl : pfc.reception.Controllers C}
  {read : core.ops.function.Fn P PayloadId (core.result.Result PacketDescriptor ExecutionError)}
  {flows : core.ops.function.Fn F FlowId (core.result.Result FlowDescriptor ExecutionError)}

/-- A ready event spends the request. A busy host is an error; an idle
host serves its head if any, on the given link. -/
theorem ready_plain (q : Q) (pops : Pops ops values q) (node : NodeId) (link : LinkId)
    (busy : Option PayloadId) (pending : Bool) (packets : P) (image : F) :
    ∃ q', pfc.host.ready ops ctrl read flows node link q busy pending none packets image =
      ok (match busy with
        | some _ => (.Err (.HostAlreadyTransmitting node), q, busy, false, none)
        | none => (.Ok ((values q).head?.map fun id => (link, id)), q', (values q).head?, false,
            none)) ∧
      (busy.isNone → values q' = (values q).tail) := by
  obtain ⟨q', pop, rest⟩ := pops
  cases busy with
  | some current => exact ⟨q, by simp [pfc.host.ready, core.option.Option.is_some], by simp⟩
  | none =>
    refine ⟨q', ?_, fun _ => rest⟩
    cases h : (values q).head? <;>
      simp [pfc.host.ready, core.option.Option.is_some, pop, h]

/-- Completion of the packet in service: the host becomes idle, the
departure is counted, and a request is reserved when a packet waits and
none is pending. Completing another packet is an error. -/
def Completed (e : Event) (ids : List PayloadId) (busy : Option PayloadId) (pending : Bool)
    (departed : U64)
    (result : core.result.Result pfc.host.Completion ExecutionError × Option PayloadId × Bool ×
      U64) : Prop :=
  if busy = some e.payload then
    if departed.val + 1 ≤ U64.max then
      let reserve := ids.head?.isSome && !pending
      ∃ next : U64, next.val = departed.val + 1 ∧
        result = (.Ok reserve, none, pending || reserve, next)
    else result = (.Err (.CounterOverflow e.target), none, pending, departed)
  else result = (.Err (.UnexpectedTxComplete e.target busy e.payload), busy, pending, departed)

theorem complete_plain (q : Q) (e : Event) (busy : Option PayloadId) (pending : Bool)
    (departed : U64) (packets : P) (image : F) (head : ops.head q = ok (values q).head?) :
    ∃ out busy' pending' departed',
      pfc.host.complete ops ctrl read flows e q busy pending departed none packets image =
        ok (out, busy', pending', departed') ∧
      Completed e (values q) busy pending departed (out, busy', pending', departed') := by
  by_cases same : busy = some e.payload
  case neg =>
    refine ⟨.Err (.UnexpectedTxComplete e.target busy e.payload), busy, pending, departed, ?_,
      by simp [Completed, same]⟩
    cases busy with
    | none => simp [pfc.host.complete]
    | some id =>
      have ne : id ≠ e.payload := fun h => same (congrArg some h)
      have diff := mt (UScalar.eq_equiv id e.payload).mpr ne
      simp [pfc.host.complete, ne, diff, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
  subst busy
  have add := PfcControl.HostRole.increment departed
  have maxv : U64.max = maxWord := by rw [U64.max_eq]; rfl
  split at add
  · rename_i overflow
    refine ⟨.Err (.CounterOverflow e.target), none, pending, departed, ?_, ?_⟩
    · simp [pfc.host.complete, add, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, lift,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [Completed, maxv, overflow]
  rename_i fits
  obtain ⟨next, inc, size⟩ := add
  let reserve := (values q).head?.isSome && !pending
  refine ⟨.Ok reserve, none, pending || reserve, next, ?_, ?_⟩
  · cases pending <;> cases h : (values q).head? <;>
      simp [pfc.host.complete, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, lift, inc,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, head, h, reserve]
  · have b := U64.le_max departed
    have hm := U64.max_eq
    have hw : maxWord = 18446744073709551615 := rfl
    have room : departed.val + 1 ≤ U64.max := by omega
    simp only [Completed, if_true, room, ite_true]
    exact ⟨next, size, rfl⟩

end QueueRole
