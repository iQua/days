module
public import Proof.Wakeup.Types
@[expose] public section

/- Aeneas's immutable standard operations do the forward work. Only calls
   taking a mutable reference require these additional writeback functions. -/
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace RustWakeup

abbrev Outcome (T : Type) := core.result.Result T scalar.ExecutionError
abbrev Carry := core.ops.control_flow.ControlFlow (Outcome Never) image.HostState

def core.result.Result.Insts.CoreOpsTry.RustWakeup.branch (r : Outcome image.HostState) :
    Result (Carry × (Carry → Outcome image.HostState)) := do
  let value ← Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch r
  ok (value, fun next => match r, next with
    | .Ok _, .Continue h => .Ok h
    | _, _ => r)

def core.option.Option.RustWakeup.ok_or (o : Option image.HostState) (e : scalar.ExecutionError) :
    Result (Outcome image.HostState × (Outcome image.HostState → Option image.HostState)) := do
  let value ← Aeneas.Std.core.option.Option.ok_or o e
  ok (value, fun next => match o, next with
    | some _, .Ok h => some h
    | _, _ => o)

def core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.RustWakeup.from_residual
    (T : Type) (conv : core.convert.From scalar.ExecutionError scalar.ExecutionError)
    (r : Outcome Never) : Result (Outcome T × (Outcome T → Unit)) := do
  let value ← Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T conv r
  ok (value, fun _ => ())

def alloc.collections.btree.set.BTreeSet.is_empty {T A : Type} (_ : core.alloc.AllocatorClone A)
    (s : alloc.collections.btree.set.BTreeSet T A) : Result Bool := ok s.isEmpty

/- Explicit boundary at scalar.rs:1177. Valid slice writebacks preserve
   both lengths. The local case exposes one state and one index. -/
def scalar.HostStore.slices_mut (store : scalar.HostStore) :
    Result (((Slice image.HostState) × (Slice stage_index.HostStageSlot)) ×
      (((Slice image.HostState) × (Slice stage_index.HostStageSlot)) → scalar.HostStore)) :=
  match store with
  | .Empty => ok ((.from [] (by simp), .from [] (by simp)), fun _ => .Empty)
  | .Local x =>
    ok ((.from [x.state] (by simp; scalar_tac), .from [x.index] (by simp; scalar_tac)),
      fun (hs, is) => .Local ⟨hs.val.head?.getD x.state, is.val.head?.getD x.index⟩)
  | .Table t => ok ((t.states.slice, t.indices.slice), fun (hs, is) => .Table ⟨⟨hs⟩, ⟨is⟩⟩)

namespace View

open scalar image

def hosts (store : HostStore) : List HostState :=
  match store with
  | .Empty => []
  | .Local x => [x.state]
  | .Table t => t.states.val

/-- The abstract lookup assumes distinct, accessible packet and flow IDs.
    Large uses the occupied slots, without a hash probe proof. -/
def packets (s : TransitionState) : List ResidentPacket :=
  match s.packets with
  | .Small xs => xs.val
  | .Large slab => slab.slots.val.filterMap fun
    | .Full x => some x
    | .Vacant _ => none

def packet (s : TransitionState) (id : U64) :=
  (packets s).find? (fun x => decide (x.descriptor.id = id))

def priority (f : FlowDescriptor) (k : PacketKind) : U8 :=
  match k with
  | .RoceAck _ | .RoceNack _ | .DcqcnCnp _ => f.feedback_priority
  | _ => f.priority

def test (s : TransitionState) (pfc : HostPfcState) (id : U64) :
    Result (Outcome Bool) :=
  match packet s id with
  | none => ok (.Err (.UnknownPacket id))
  | some x =>
    let p := x.descriptor
    match s.image.flows.val.find? (fun f => decide (f.id = p.flow)) with
    | none => ok (.Err (.UnknownFlow p.flow))
    | some f =>
      let i := priority f p.kind
      match pfc.paused_by_controller.val[i.val]? with
      | none => fail .arrayOutOfBounds
      | some xs => ok (.Ok xs.isEmpty)

/-- Explicit model of the early-return loop at scalar.rs:2994–3001. -/
def scan (f : U64 → Result (Outcome Bool)) (i : Nat) :
    List U64 → Result (Outcome (Option Usize))
  | [] => ok (.Ok none)
  | id :: rest => do
    let b ← f id
    match b with
    | .Err e => ok (.Err e)
    | .Ok false => scan f (i + 1) rest
    | .Ok true =>
      if h : i < 2 ^ UScalarTy.Usize.numBits then
        ok (.Ok (some (Usize.ofNatCore i h))) else fail .integerOverflow

def first (s : TransitionState) (h : HostState) : Result (Outcome (Option Usize)) :=
  match h.pfc with
  | none => ok (.Ok (if h.queue.isEmpty then none else some 0#usize))
  | some pfc =>
    match pfc.credit with
    | none => scan (test s pfc) 0 h.queue
    | some c =>
      match h.queue.head? with
      | none => ok (.Ok none)
      | some id =>
        match packet s id with
        | none => ok (.Err (.UnknownPacket id))
        | some p => do
          let bytes := p.descriptor.size_bytes
          let units ← if bytes = 0#u64 then ok 0#u64 else core.num.U64.div_ceil bytes c.unit_bytes
          ok (.Ok (if units ≤ c.available_credits then some 0#usize else none))

end View

/-- Host resolution and eligibility are explicit interfaces. The Rust
    caller and its writeback are generated in Funs.lean. -/
def scalar.TransitionState.host_pfc_first_eligible (s : scalar.TransitionState)
    (n : image.NodeDescriptor) : Result (Outcome (Option Usize)) :=
  let i := match s.local_node with
    | none => some n.state_slot.val
    | some m =>
      if m.id = n.id ∧ m.state_slot = n.state_slot ∧ read_discriminant m.kind = read_discriminant n.kind
      then some 0 else none
  match i with
  | none => ok (.Err (.UnknownNode n.id))
  | some j =>
    match (View.hosts s.hosts)[j]? with
    | none => ok (.Err (.InvalidStateSlot n.id n.kind n.state_slot))
    | some h => View.first s h

end RustWakeup
