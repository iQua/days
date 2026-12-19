import Proof.Endpoints.GridSpec
import Proof.Endpoints.OrderSpec

/-!
# Flow declarations and their members

PostgreSQL 18 §9.22, `row_number` within a partition
(https://www.postgresql.org/docs/18/functions-window.html), and §7.2.1.4,
`UNNEST ... WITH ORDINALITY`
(https://www.postgresql.org/docs/18/queries-table-expressions.html#QUERIES-TABLEFUNCTIONS),
specify the two numberings here. Duplicate ordinals count earlier declarations
with the same semantic key. Member ordinals count earlier pairs in one expansion.
The traffic patterns and vendor draw contracts are specified in
`GridSpec.lean` and `Spec.lean`. `OrderSpec.lean` specifies the comparison fields.

## Differences from the standard

* Days uses zero-based ordinals and dense flow IDs. Explicit flows precede
  set members, which precede collective and compute stages. An ID is the
  position of its row in this concatenation. The declaration key includes
  the resolved traffic parameters. Each member inherits the priority and
  traffic of its declaration.
* Ordering precedes expansion. All declarations count, including empty ones.
  Set declarations require two hosts even when they have no members.
  A structural request must satisfy its grid constraints even at count zero.
* Random declarations share a single state. A shuffled prefix consumes one
  permutation even at count zero. Independent sampling consumes one draw
  per member. A structural declaration preserves the state. Every possible
  initial state and every sequence of permitted draws is in scope.

Days conventions: `docs/content/docs/configuration/flows.mdx`, “Flow set”,
and `lean/LeanGuard/Days/EcmpEventLog.lean`, `checkFlowSets`.
-/

namespace FlowSpec

open LeanGuard.Days.MechanismEventLog.EcmpLog EndpointSpec

/-- Equal declarations remain present with their full multiplicity. -/
def Ordered {α : Type} (words : α → List Nat) (input output : List α) : Prop :=
  output.Perm input ∧ output.Pairwise (fun a b => words a ≤ words b)

/-- Count the whole partition in the history, irrespective of input order. -/
def numbered {α : Type} [DecidableEq α] (history : List α) : List α → List (α × Nat)
  | [] => []
  | k :: ks => (k, history.count k) :: numbered (k :: history) ks

inductive Row where
  | explicit (key : ExplicitKey) (duplicate : Nat)
  | member (key : SetKey) (duplicate ordinal : Nat) (pair : Pair)
  deriving DecidableEq, Repr

def explicitRows (ks : List ExplicitKey) : List Row :=
  (numbered [] ks).map fun (k, d) => .explicit k d

def memberRows (k : SetKey) (duplicate : Nat) (pairs : List Pair) : List Row :=
  pairs.mapIdx (fun i p => .member k duplicate i p)

structure Calls (State : Type) where
  shuffle : State → List Nat → State → List Nat → Prop
  draw : State → Nat → Nat → Nat → State → Prop

/-- The population is in global identity order. Attachments retain the
switch information used by the two coordinate shifts. -/
structure Population where
  entries : List GridSpec.Entry
  hosts : List Nat
  distinct : Bool

structure Configured (p : Population) : Prop where
  same : p.hosts.Perm (p.entries.map Prod.snd)
  ordered : p.hosts.Pairwise (· < ·)

def policy : Pairing → GridSpec.Policy
  | .random => .random
  | .switchOffsetHalf => .switchOffsetHalf
  | .sameSwitchNext => .sameSwitchNext

variable {State : Type}

inductive Endpoints (c : Calls State) (p : Population) (k : SetKey) :
    State → List Pair → State → Prop where
  | shuffled {s t order pairs} : k.pairing = .random → p.distinct = true →
      c.shuffle s p.hosts t order → Distinct p.hosts order k.count pairs →
      Endpoints c p k s pairs t
  | independent {s t pairs} : k.pairing = .random → p.distinct = false →
      Samples c.draw p.hosts s pairs t → Batch p.hosts k.count pairs →
      Endpoints c p k s pairs t
  | structural {s pairs} : k.pairing ≠ .random →
      GridSpec.Structural p.entries (policy k.pairing) k.count pairs →
      Endpoints c p k s pairs s

/-- The successor of one declaration is the predecessor of the next.
Even a declaration without member rows must link the two states. -/
inductive Stream (c : Calls State) (p : Population) :
    List (SetKey × Nat) → State → List Row → State → Prop where
  | empty {s} : Stream c p [] s [] s
  | next {s t u k d pairs ks rows} : Endpoints c p k s pairs t →
      Stream c p ks t rows u →
      Stream c p ((k, d) :: ks) s (memberRows k d pairs ++ rows) u

structure Assembly (c : Calls State) (p : Population)
    (explicit : List ExplicitKey) (sets : List SetKey)
    (start : State) (rows : List Row) (finish : State) : Prop where
  configured : Configured p
  attached : ∀ k ∈ explicit, k.source ∈ p.hosts ∧ k.target ∈ p.hosts
  enough : sets ≠ [] → 2 ≤ p.hosts.length
  publication : ∃ es ks members,
    Ordered ExplicitKey.words explicit es ∧ Ordered SetKey.words sets ks ∧
    Stream c p (numbered [] ks) start members finish ∧ rows = explicitRows es ++ members

/-- The first rejected request follows a completed prefix. No drawing for
the rejected request can change the state reached by that prefix. -/
def InvalidRequest (p : Population) (limit : Nat) (k : SetKey) : Prop :=
  limit < k.count ∨
  match k.pairing with
  | .random => (refusal p.hosts.length k.count p.distinct).isSome
  | _ => ∃ why, GridSpec.Refused p.entries (policy k.pairing) k.count why

def Rejected (c : Calls State) (p : Population) (limit : Nat)
    (sets : List (SetKey × Nat)) (start finish : State) : Prop :=
  ∃ before k d after rows, sets = before ++ (k, d) :: after ∧
    Stream c p before start rows finish ∧ InvalidRequest p limit k

end FlowSpec
