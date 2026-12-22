import Proof.Pfc.HostRoleQueue
import Proof.Pfc.Append

/-! Completion consumes the in-service slot before computing eligibility.
The departure operation has its own result and cannot roll back a reservation. -/

namespace PfcControl.HostRole

open Aeneas Aeneas.Std Result RustTime.event RustTime.scalar
open EventProof (Children wire)
open LeanGuard.Days.Semantics Reception

abbrev Status := core.result.Result Unit ExecutionError

def accepted : Status → Bool
  | .Ok _ => true
  | .Err _ => false

def verdict (parent : Event) (busy : Option PayloadId) (departure : Status) :
    Option Fault → Status
  | none => .Ok ()
  | some .wrongCompletion => .Err (.UnexpectedTxComplete parent.target busy parent.payload)
  | some .counter => .Err (.CounterOverflow parent.target)
  | some .departure => departure
  | some .origin => .Err (.OriginSequenceOverflow parent.target)

/-- Encountering an error during reservation skips the departure and issue
stages. Otherwise the reservation and actual departure result flow to the
extracted issuer. Only a successfully issued child spends a sequence number. -/
def Delivered (parent : Event) (busy : Option PayloadId)
    (departure : Status) (seq : U64) (children : Children)
    (reservation : core.result.Result pfc.host.Completion ExecutionError)
    (s : Completion) : Prop :=
  match reservation with
  | .Err e => verdict parent busy departure s.fault = .Err e ∧
      s.port.cursor = seq.val ∧ s.children = []
  | .Ok token => ∃ last out rows,
      pfc.host.Completion.issue token parent departure seq children =
        ok (verdict parent busy departure s.fault, last, out) ∧
      last.val = s.port.cursor ∧ out.val = children.val ++ rows ∧
      rows.map (fun e => wire e false) = s.children

private theorem notify (parent : Event) (seq : U64) (children : Children)
    (phase : parent.key.phase.val = DaysExecutor.eventPhase .txComplete)
    (space : children.val.length < Usize.max) :
    if seq.val = maxWord then
      pfc.host.Completion.issue true parent (.Ok ()) seq children =
        ok (.Err (.OriginSequenceOverflow parent.target), seq, children)
    else ∃ last out e, pfc.host.Completion.issue true parent (.Ok ()) seq children =
      ok (.Ok (), last, out) ∧ last.val = seq.val + 1 ∧ out.val = children.val ++ [e] ∧
        wire e false = continuation (wire parent false) seq.val := by
  let proposal := { parent with kind := EventKind.TxReady }
  have step := Switch.emit_eq parent proposal seq children
  simp only [pfc.host.Completion.issue, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  by_cases full : seq.val = maxWord
  · rw [ite_eq_left full]
    have limit : seq.val = U64.max := full.trans U64.max_eq.symm
    rw [EventProof.overflow parent proposal seq children limit] at step
    dsimp only [proposal] at step
    simp [step, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rw [ite_eq_right full]
  have room : seq.val < U64.max := by
    rw [U64.max_eq]
    exact Nat.lt_of_le_of_ne (U64.le_max seq) full
  obtain ⟨next, ph, size, _, kind, emit⟩ := EventProof.emit_exact parent proposal seq children room
  have later : EventProof.key parent.key <
      EventProof.key (EventProof.stamped parent proposal seq ph).key := by
    refine Or.inr ⟨rfl, Or.inl ?_⟩
    change parent.key.phase.val < ph.val
    rw [phase, kind]
    exact Nat.lt_succ_self _
  dsimp only at emit
  rw [ite_eq_left later, ite_eq_left space] at emit
  obtain ⟨out, done, append⟩ := emit
  rw [done] at step
  refine ⟨next, out, _, ?_, size, append, ?_⟩
  · dsimp only [proposal] at step
    simp [step]
  · simp only [wire, continuation, EventProof.stamped, EventProof.key, kind, proposal,
      EventProof.kind]

variable {Q C P F : Type} {ops : pfc.host.Queue Q} {controllers : pfc.reception.Controllers C}
  {read : PacketRead P} {flows : FlowRead F} {classes : Switch.KindRead F} {packets : P} {image : F}
  {values : Q → List PayloadId} {q : Q} {sets : Sets C} {mask : Pfc.PauseMask} {xs : Packets}

theorem increment (n : U64) :
    if n.val = maxWord then U64.checked_add n 1#u64 = none
    else ∃ next, U64.checked_add n 1#u64 = some next ∧ next.val = n.val + 1 := by
  have add := U64.checked_add_bv_spec n 1#u64
  have bound := U64.le_max n
  rw [show (1#u64).val = 1 from rfl] at add
  simp only [U64.max_eq] at add
  have max : maxWord = 18446744073709551615 := rfl
  rw [max]
  cases h : U64.checked_add n 1#u64 with
  | none =>
    rw [h] at add
    rw [ite_eq_left (by omega)]
  | some c =>
    rw [h] at add
    rw [ite_eq_right (by omega)]
    exact ⟨c, rfl, add.2.1⟩

private theorem claimed (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (labels : Switch.Classified classes image xs)
    (counts : Counts controllers sets mask) (parent : Event)
    (pending : Bool) (n next : U64) (inc : U64.checked_add n 1#u64 = some next) :
    let reserve := !pending && (Host.eligible mask (xs.map Switch.waiter)).isSome
    pfc.host.complete ops controllers read classes parent q (some parent.payload) pending n
      (some (sets, none)) packets image = ok (.Ok reserve, none, pending || reserve, next) := by
  dsimp only
  rcases eligible_refines queue d labels counts with ⟨test, hit, run, same⟩ | ⟨test, same⟩ <;>
    rw [← same]
  · cases pending <;> cases hit <;>
      simp [pfc.host.complete, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, lift, inc, test,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, run]
  · cases pending <;> cases h : (values q).head? <;>
      simp [pfc.host.complete, PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, lift, inc, test,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, queue.head, h]

/-- The publication order and failure prefix of every host completion.
The input is a phase-one event. The departure result belongs to the
packet store and observation layer. No gate or reservation is supplied. -/
theorem complete_refines (queue : Deque ops values q)
    (d : Descriptors read flows packets image (values q) xs)
    (labels : Switch.Classified classes image xs)
    (counts : Counts controllers sets mask) (parent : Event)
    (busy : Option PayloadId) (pending : Bool) (n seq : U64) (children : Children)
    (departure : Status) (phase : parent.key.phase.val = DaysExecutor.eventPhase .txComplete)
    (space : children.val.length < Usize.max) :
    let p : Port := ⟨mask, xs.map Switch.waiter, busy.map UScalar.val, pending, seq.val⟩
    let s := complete p n.val (wire parent false) (accepted departure)
    ∃ token serving count, pfc.host.complete ops controllers read classes parent q
        busy pending n (some (sets, none)) packets image = ok (token, serving, s.port.ready, count) ∧
      serving.map UScalar.val = s.port.busy ∧ count.val = s.departed ∧
      Delivered parent busy departure seq children token s := by
  dsimp only
  by_cases same : busy = some parent.payload
  case neg =>
    refine ⟨.Err (.UnexpectedTxComplete parent.target busy parent.payload), busy, n, ?_⟩
    cases busy with
    | none => simp [complete, Delivered, verdict, pfc.host.complete]
    | some id =>
      have ne : id ≠ parent.payload := fun h => same (congrArg some h)
      have diff := mt (UScalar.eq_equiv id parent.payload).mpr ne
      simp [complete, Delivered, verdict, pfc.host.complete, wire, ne, diff,
        PayloadId.Insts.CoreCmpPartialEqPayloadId.eq]
  subst busy
  have add := increment n
  split at add
  · rename_i overflow
    refine ⟨.Err (.CounterOverflow parent.target), none, n, ?_⟩
    simp [complete, Delivered, verdict, pfc.host.complete, wire, overflow, add,
      PayloadId.Insts.CoreCmpPartialEqPayloadId.eq, lift, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rename_i fits
  obtain ⟨next, inc, size⟩ := add
  let reserve := !pending && (Host.eligible mask (xs.map Switch.waiter)).isSome
  have request := claimed queue d labels counts parent pending n next inc
  change pfc.host.complete ops controllers read classes parent q (some parent.payload) pending n
    (some (sets, none)) packets image = ok (.Ok reserve, none, pending || reserve, next) at request
  refine ⟨.Ok reserve, none, next, ?_⟩
  simp only [complete, wire, Option.map_some, Option.map_none, bne_self_eq_false,
    Bool.false_eq_true, fits, ↓reduceIte, request, size, reserve]
  generalize (!pending && (Host.eligible mask (xs.map Switch.waiter)).isSome) = token
  cases departure with
  | Err e =>
    simp [accepted]
    refine ⟨seq, children, [], ?_, rfl, (List.append_nil _).symm, rfl⟩
    simp [verdict, pfc.host.Completion.issue, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok v =>
    cases v
    cases token with
    | false =>
      simp [accepted]
      refine ⟨seq, children, [], ?_, rfl, (List.append_nil _).symm, rfl⟩
      simp [verdict, pfc.host.Completion.issue, core.result.Result.Insts.CoreOpsTry.branch]
    | true =>
      have issue := notify parent seq children phase space
      split at issue
      · rename_i full
        simp [accepted, full]
        exact ⟨seq, children, [], issue, full, (List.append_nil _).symm, rfl⟩
      · rename_i room
        obtain ⟨last, out, e, run, final, append, written⟩ := issue
        simp [accepted, room]
        exact ⟨last, out, [e], run, final, append, by simpa [wire] using written⟩

end PfcControl.HostRole
