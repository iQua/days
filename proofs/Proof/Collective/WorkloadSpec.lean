import Proof.Collective.AdmissionSpec

/-!
# What a typed workload and a collective set declare

A typed workload (the AICB adapter's output) is a list of operations over rank groups, each
following earlier operations by index. A `[[collective_set]]` declares several collectives that
differ only in their endpoints. This file states the stage groups and the collective
declarations (`AdmissionSpec.Declaration`) each one stands for, so that the admission, stage and
dependency specifications apply to them.

* **Operations and their dependencies.** A Chakra execution trace is a list of nodes, each a
  compute or communication operation with a unique identifier, that name the nodes they depend
  on by identifier (`mlcommons/chakra` `1ade0e1f0ad0295a3173d671c3b06ada28a431c1`,
  `schema/protobuf/et_def.proto` lines 110–121, `NodeType` with `COMP_NODE` and
  `COMM_COLL_NODE`, and 143–150, `id` and `data_deps`). An operation's rank group lists its ranks'
  hosts in rank order (MPI 4.1, §7.2.1 "Groups": ranks are consecutive and start from zero).
* **Days' semantics.** `src/scenario/workload.rs` documents the typed workload: `groups` (each
  the hosts of its ranks, in rank order), `transports`, and `operations`, whose `after` lists are
  indices into the operations and whose `stream` is SimAI's issue queue (0 the compute stream).
  `docs/content/docs/configuration/workloads.mdx` ("A scenario", "Fidelity", "Issue order")
  describes how the AICB adapter fills them. `docs/content/docs/configuration/collectives.mdx`
  (the `[[collective_set]]` paragraph of "Days collectives"): a set declares
  `collective_count` members with per-member `sources` and `sinks` lists, each member lowering
  as the same `[[collective]]` would; a set has no `name`, `after`, `stream`, `channels`,
  `chunk` or `alltoall`.

## Differences from the standard

* Operation `i` is the stage group named `@i`, and its `after` lists those names. The names are
  internal: a TOML scenario cannot load a workload and its own stage groups together.
* A ring collective without channels is declared with ring-next sinks: rank `r` sends to rank
  `r + 1`, the last to rank 0.
* A collective takes `UniformFloor` or `EqualRemainderLast` as declared, except that a send/recv
  and a seeded all-to-all take their own (no chunk name).
* The issue stream of operation `i` is recorded under its name when it is not 0.
* A set member takes row `i` of each endpoint list that the set declares, and nothing else
  differs between members; a set with no members declares nothing.
-/

namespace WorkloadSpec

open CollectiveSpec AdmissionSpec

/-- The name of operation `i`. -/
def opName (i : Nat) : String := "@" ++ toString i

/-- What an operation does: a compute delay, or a collective with its algorithm, byte size,
channels (host orders, `none` when omitted), chunk choice, seeded table and issue ordinal. -/
inductive Kind
  | compute (duration : Nat)
  | collective (algorithm : Algorithm) (bytes : Nat) (channels : Option (List (List Nat)))
      (uniformFloor : Bool) (seeded : Option SeededSpec.Params) (issue : Option Nat)

/-- One operation over the rank group `group`, following the operations `after`. -/
structure Operation where
  group : Nat
  after : List Nat
  stream : Nat
  kind : Kind

/-- A typed workload: rank groups (hosts in rank order) and operations. -/
structure Workload where
  groups : List (List Nat)
  operations : List Operation

/-- Every operation names a rank group, and every operation it follows exists. -/
def Workload.Known (w : Workload) : Prop :=
  ∀ op ∈ w.operations, op.group < w.groups.length ∧ ∀ j ∈ op.after, j < w.operations.length

/-- The collective declaration of a collective operation over the hosts `hosts`. -/
def declaration (hosts : List Nat) (a : Algorithm) (bytes : Nat)
    (channels : Option (List (List Nat))) (uniformFloor : Bool)
    (seeded : Option SeededSpec.Params) : Declaration :=
  ⟨a, hosts.length, some bytes, some hosts,
    if a.ring ∧ channels = none then some (ringNext hosts) else none, channels,
    if a = .sendRecv ∨ seeded ≠ none then none
    else some (if uniformFloor then .uniformFloor else .equalRemainderLast),
    seeded⟩

/-- What an operation declares: a compute delay, or a collective declaration with its issue
ordinal. -/
inductive Decl
  | compute (duration : Nat)
  | collective (d : Declaration) (issue : Option Nat)

/-- The declaration of an operation of kind `k` over the hosts `hosts`. -/
def declares (hosts : List Nat) : Kind → Decl
  | .compute d => .compute d
  | .collective a bytes ch uf seeded issue =>
      .collective (declaration hosts a bytes ch uf seeded) issue

/-- A stage group a workload declares: its name, hosts in rank order, `after` names and
declaration. -/
structure Group where
  name : String
  hosts : List Nat
  after : List String
  decl : Decl

/-- The `after` names of operation `op`. -/
def afterNames (op : Operation) : List String := op.after.map opName

/-- The issue streams a workload records: `(@i, s)` for every operation `i` on a stream `s`
other than 0. -/
def streams (w : Workload) : List (String × Nat) :=
  (List.range w.operations.length).filterMap fun i =>
    w.operations[i]?.bind fun op => if op.stream = 0 then none else some (opName i, op.stream)

/-- Operation `i` of a known workload is the stage group `@i` on its rank group's hosts, following
the names of the operations it lists. -/
def groupOf (w : Workload) (i : Nat) (op : Operation) : Group :=
  let hosts := w.groups.getD op.group []
  ⟨opName i, hosts, afterNames op, declares hosts op.kind⟩

/-- The stage groups of a known workload, in operation order. -/
def groups (w : Workload) : List Group :=
  (List.range w.operations.length).filterMap fun i => w.operations[i]?.map (groupOf w i)

/-! ## Collective sets -/

/-- A collective set: its member count and its per-member endpoint lists (`none` when the set
declares none). Every other field is the members' common declaration. -/
structure CollectiveSet where
  count : Nat
  sources : Option (List (List Nat))
  sinks : Option (List (List Nat))

/-- Each declared endpoint list has one row per member. -/
def CollectiveSet.Rows (s : CollectiveSet) : Prop :=
  (∀ rows, s.sources = some rows → rows.length = s.count) ∧
    (∀ rows, s.sinks = some rows → rows.length = s.count)

/-- Member `i` of a set with the common declaration `d`: `d` with row `i` of each declared
endpoint list, and no channels, chunk name or seeded table. -/
def member (d : Declaration) (s : CollectiveSet) (i : Nat) : Declaration :=
  { d with sources := s.sources.bind (·[i]?), sinks := s.sinks.bind (·[i]?), channels := none,
           chunk := none, seeded := none }

/-- The members of a set, in order. -/
def members (d : Declaration) (s : CollectiveSet) : List Declaration :=
  (List.range s.count).map (member d s)

/-! ## Facts about the definitions -/

/-- A set's members are as many as it declares. -/
theorem members_length (d : Declaration) (s : CollectiveSet) : (members d s).length = s.count := by
  simp [members]

end WorkloadSpec
