import Proof.Dispatch.Results

/-! # Specification: the cursor-pinned body and the dispatched union

The scheduling model's `TransitionRelation` sees a role state, not the
machine's `nextOriginSeq`. `graph body` keeps the cursor of a call as a
field of its existential reply. Every emitted child carries that cursor
in its key. F2 and F3 need a deterministic relation and F4 needs one
whose `TxReady` results do not depend on the private state. No single
relation with the cursor in the role state meets both.

The design separates them. The production body is cursor free, as in
D1c, and carries F4. `pinned body cursor` restricts it to calls whose
cursor is the one decoded from the role input. A run is executed with
the pinned body. Its frames are also transitions of the cursor-free
body, so F4 transfers to them.

`Dispatched` assembles one body per handler arm of `dispatch_selected`.
-/

namespace DispatchProof

open Aeneas Aeneas.Std Result RustTime DaysExecutor DispatchSpec EventProof FelProof.Live

variable {S : StateFamily} {X : Type}

/-- The calls of `body` whose cursor is the one decoded from the input. -/
def pinned (body : Body S) (cursor : ∀ {k : NodeKind}, RoleState S k → Nat) : Body S :=
  fun h n a mark input seq rows req r =>
    body h n a mark input seq rows req r ∧ seq.val = cursor input

/-- Local determinism contract, stated per call like `Implements`. The
    cursor is a function of the role input and the result a function
    of the handler, descriptor, raw event, mark, input and cursor. -/
structure Functional (body : Body S) (cursor : ∀ {k : NodeKind}, RoleState S k → Nat) : Prop where
  start : ∀ {h n a mark input seq rows req r},
    body h n a mark input seq rows req r → seq.val = cursor input
  unique : ∀ {h n a mark input seq rows rows' req req' r r'},
    body h n a mark input seq rows req r → body h n a mark input seq rows' req' r' → r = r'

/-- The result of a cursor-free body is a function of its inputs and cursor. -/
def Determinate (body : Body S) : Prop :=
  ∀ {h n a mark input seq rows rows' req req' r r'},
    body h n a mark input seq rows req r → body h n a mark input seq rows' req' r' → r = r'

/-- The view's private invariant keeps the decoded cursor equal to the
    machine's cursor on every declared LP. -/
def CursorLinked (image : SimulationImage S) (v : View S X)
    (cursor : ∀ {k : NodeKind}, RoleState S k → Nat) : Prop :=
  ∀ x s, v.valid x s → ∀ n ∈ image.nodes, cursor (s.localState n) = s.nextOriginSeq n.id

/-- Arm `h` decides the calls made through handler `h`. -/
def Dispatched (arms : model.TransitionHandler → Body S) : Body S :=
  fun h => arms h h

end DispatchProof
