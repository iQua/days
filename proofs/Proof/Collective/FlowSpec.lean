import Proof.Collective.DependencySpec

/-!
# Flow identities, collective identities, stage joins and the single-server fold

Lowering numbers every flow, every collective and every compute group of a scenario, records the
seeded matrices and issue streams its image carries, and stores each stage's predecessors by
flow identity. A collective whose ranks all share one server becomes a compute group first. This
file states what those numbers, tables and groups are.

* **Identities and dependency sets.** The MLCommons Chakra execution trace gives every node a
  unique identifier and names its dependencies by identifier (`mlcommons/chakra`
  `1ade0e1f0ad0295a3173d671c3b06ada28a431c1`, `schema/protobuf/et_def.proto` lines 143–150:
  `uint64 id`, `repeated uint64 ctrl_deps`, `repeated uint64 data_deps`). ASTRA-sim's Chakra
  feeder keeps a node's parents as a set and frees the node when that set is empty
  (`astra-sim/chakra` `0e3cd40c569f0a4cacb6d961bb56be53407abd2f`,
  `src/feeder_v3/dependancy_solver.cpp` lines 66–76 and 141–149,
  `std::unordered_set<NodeId> parents`), so a parent named twice counts once.
* **Days' semantics.** `docs/content/docs/workloads/order.mdx`, "Keys" (`stream`);
  `docs/content/docs/reference/transitions.mdx`, "collective.csv" (a stage's
  `local_predecessors` and `inbound_predecessors`, and `seeded_matrix`);
  `docs/content/docs/network/rail-fabrics.mdx`, "Within a server" (a message within a server
  only takes time). Further rules of Days: flow identity comes from the collective stage key;
  the image records `stream` when it is not 0, and names each seeded all-to-all's matrix; a
  join counts each stage once; the predecessors are flow identities; a ring collective whose
  ranks all share one server lowers to one delay stage per rank, which starts at its release
  by the groups its `after` lists.

## Differences from the standard

* Identities are dense: flow `i` of the canonical table, ordered by a total order on stage keys,
  has identity `i`; collective `i` of the declarations in key order has identity `i`, also when
  it has no stages; compute group `j` of the compute groups in key order has identity `j`.
  Chakra requires only unique identifiers.
* Equal declarations stay distinct collectives: each takes the next duplicate ordinal of its key.
* A stage stores the predecessors of each kind (local and inbound) as nothing, one flow, or a
  run of a shared join table holding their distinct identities in ascending order. The run's
  start and length are 32-bit numbers.
* The image lists the seeded matrix of every seeded all-to-all with stages, and the issue stream
  of every stage group with stages on a stream other than 0, in identity order, collectives
  before compute groups.
* A folded ring keeps its name, hosts, rank order and `after` list. An unnamed one is named
  internally; `after` lists cannot name it.
-/

namespace FlowSpec

/-! ## Flow identities -/

/-- A canonical flow table: each key is below the next. Flow `i` has identity `i`. -/
def Canonical {κ : Type} (lt : κ → κ → Prop) (keys : List κ) : Prop :=
  ∀ i (h : i + 1 < keys.length), lt keys[i] keys[i + 1]

/-- The identity of the flow whose key is `k`: its position in the table. -/
def idOf {κ : Type} [DecidableEq κ] (keys : List κ) (k : κ) : Nat := keys.idxOf k

/-! ## Stage joins -/

/-- How a stage stores its predecessors of one kind. -/
inductive Pred
  | none
  | one (id : Nat)
  | join (first count : Nat)
  deriving DecidableEq, Repr

/-- The predecessors `p` stands for, in the join table `J`. -/
def Pred.members (J : List Nat) : Pred → List Nat
  | .none => []
  | .one id => [id]
  | .join first count => (J.drop first).take count

/-- `s` lists the distinct identities of `ids`, ascending. -/
def Ascending (ids s : List Nat) : Prop := s.Pairwise (· < ·) ∧ ∀ x, x ∈ s ↔ x ∈ ids

/-- Storing the predecessor identities `ids` with the join table `J` gives `p` and the table `J'`:
nothing for no predecessor, the flow itself for one distinct predecessor, and otherwise the
distinct identities, ascending, appended to the table as one run. -/
def Stored (ids J : List Nat) (p : Pred) (J' : List Nat) : Prop :=
  ∃ s, Ascending ids s ∧
    match s with
    | [] => p = .none ∧ J' = J
    | [x] => p = .one x ∧ J' = J
    | _ => p = .join J.length s.length ∧ J' = J ++ s

/-! ## Collective and compute identities, and the image's tables -/

/-- The duplicate ordinal of declaration `i` of `cs`: how many earlier declarations are equal. -/
def duplicate {κ : Type} [DecidableEq κ] (cs : List κ) (i : Nat) : Nat :=
  match cs[i]? with
  | some c => (cs.take i).count c
  | none => 0

/-- What the image records for a stage group: a collective's or a compute group's identity. -/
inductive Operation
  | collective (id : Nat)
  | compute (id : Nat)
  deriving DecidableEq, Repr

/-- The seeded matrix table: `(i, m)` for every collective `i < count` with stages whose seeded
matrix is `m`, ascending by identity. -/
def seededTable {μ : Type} (count : Nat) (staged : Nat → Bool) (matrix : Nat → Option μ) :
    List (Nat × μ) :=
  (List.range count).filterMap fun i => if staged i then (matrix i).map (i, ·) else none

/-- The stream table: each collective with stages, then each compute group, on a stream other
than 0 (`stream` is `none` on stream 0), ascending by identity. -/
def streamTable (count : Nat) (staged : Nat → Bool) (stream : Nat → Option Nat) (computes : Nat)
    (computeStream : Nat → Option Nat) : List (Operation × Nat) :=
  ((List.range count).filterMap fun i =>
    if staged i then (stream i).map (.collective i, ·) else none) ++
  (List.range computes).filterMap fun j => (computeStream j).map (.compute j, ·)

/-! ## The single-server fold -/

/-- A ring folded into a compute group: its name, or the internal name `fresh i` when it has
none, its hosts in rank order, its delay and its `after` list. -/
structure Folded where
  name : String
  hosts : List Nat
  delay : Nat
  after : List String
  deriving DecidableEq, Repr

/-- The fold of the collectives `cs` (`delay i` is `some d` for a ring folded into delay `d`): the
collectives that stay, in order, and the compute groups the folded ones become, in order. -/
def fold {α : Type} (name : α → Option String) (hosts : α → List Nat) (after : α → List String)
    (fresh : Nat → String) (cs : List α) (delay : Nat → Option Nat) : List α × List Folded :=
  ((List.range cs.length).filterMap fun i => if delay i = none then cs[i]? else none,
   (List.range cs.length).filterMap fun i =>
     (delay i).bind fun d => cs[i]?.map fun c => ⟨(name c).getD (fresh i), hosts c, d, after c⟩)

/-! ## Facts about the definitions -/

/-- A stored predecessor set stands for exactly the predecessors. -/
theorem stored_members {ids J : List Nat} {p : Pred} {J' : List Nat} (h : Stored ids J p J') :
    ∀ x, x ∈ p.members J' ↔ x ∈ ids := by
  obtain ⟨s, ⟨-, hs⟩, hm⟩ := h
  intro x
  rw [← hs x]
  match s, hm with
  | [], hm => rw [hm.1]; simp [Pred.members]
  | [y], hm => rw [hm.1]; simp [Pred.members]
  | a :: b :: t, hm => rw [hm.1, hm.2]; simp [Pred.members]

end FlowSpec
