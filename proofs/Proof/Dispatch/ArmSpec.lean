import Proof.Dispatch.Adapter
import Proof.Dispatch.Pinned

/-! # D1g specification: one arm of `dispatch_selected`, and a decoded cursor

Statements only. The proofs are in `Arms.lean` and `Initial.lean`.

* `HandlesAt` is D1e's `Handles` restricted to the calls that
  `dispatch_selected` (`executor/src/scalar.rs`) routes to one arm.
  `Arm` is what a protocol row must supply for its arm: `Protocol` for
  its body and `HandlesAt` on the shared driver and timer buffer.
  `Arms.binding` assembles D1c's `Binding` of the union `Dispatched`
  from the nine arms.
* `Decoded` is a view whose cursor is read from the stored role states,
  as Rust stores `next_origin_seq` in each `HostState` and `SwitchState`
  (`executor/src/image.rs`). A node ID outside the image has no Rust
  storage; the view keeps the image's initial value there.
* `OriginsStored` is the image fact that each declared LP's stored role
  state carries the image's initial cursor for that LP.
* `Advances` is the per-call fact an arm must establish: the role state
  it writes carries its cursor plus the number of records it emitted. -/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof FelProof.Live

variable {H M A X Y : Type} {S : StateFamily} {d : Driver A X Y} {v : View S X}

/-- `Handles` on the calls routed to arm `arm` only. -/
def HandlesAt (buf : TimerBuffer d v) (image : SimulationImage S) (body : Body S)
    (marks : Mark) (arm : model.TransitionHandler) : Prop :=
  ∀ {x shown before n h a old children slot}, h = arm →
    Synced image v x before → MachineWellFormed image before →
    IsLeastEligible (FelSpec.Eligible image.stopTimeNs d.cut) (project marks a) before.pending →
    descriptor n ∈ image.nodes → (descriptor n).id = a.target.val →
    handler h = ((descriptor n).kind, kind a.kind) →
    scalar.state_slot none n = ok (.Ok slot) →
    (v.arena x (descriptor n).kind)[slot.val]? = some (before.localState (descriptor n)) →
    d.ops.dispatch_into x n h a old = ok (.Ok (), shown, children) →
    ∃ seq rows req r, Shown buf image body marks before x shown (descriptor n) h a
      children seq rows req r

/-- What one protocol row supplies for its arm. -/
structure Arm (buf : TimerBuffer d v) (image : SimulationImage S) (body : Body S)
    (marks : Mark) (arm : model.TransitionHandler) : Prop where
  protocol : Protocol image body
  handles : HandlesAt buf image body marks arm

/-- The view's cursor at `x` is decoded from the stored role states. -/
structure Decoded (image : SimulationImage S) (v : View S X)
    (cursor : ∀ {k : NodeKind}, RoleState S k → Nat) (x : X) : Prop where
  stored : ∀ n ∈ image.nodes, ∃ st, (v.arena x n.kind)[n.stateSlot]? = some st ∧
    v.cursor x n.id = cursor st
  ghost : ∀ id, (∀ n ∈ image.nodes, n.id ≠ id) → v.cursor x id = image.initialNextOriginSeq id

/-- Each declared LP's stored role state carries the image's initial cursor. -/
def OriginsStored (image : SimulationImage S) (cursor : ∀ {k : NodeKind}, RoleState S k → Nat) :
    Prop :=
  ∀ n ∈ image.nodes, ∃ st, (image.stateArena n.kind)[n.stateSlot]? = some st ∧
    cursor st = image.initialNextOriginSeq n.id

/-- One call's written role state carries the advanced cursor. -/
def Advances (body : Body S) (cursor : ∀ {k : NodeKind}, RoleState S k → Nat) : Prop :=
  ∀ {h n a mark input seq rows req r}, body h n a mark input seq rows req r →
    cursor r.nextState = seq.val + rows.length

end DispatchProof
