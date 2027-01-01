import Proof.Trees.Spec

/-!
# Stage groups: the `after` rules, and what each stage waits for

A scenario's collectives and compute groups are its stage groups. A group may list, by name, the
groups it follows (`after`). This file states the rules a scenario's `after` lists must meet,
and, for a group that meets them, what its first stage at each host waits for: the listed
groups' work at that host. The waits inside one collective (a later ring step after the step
before it) are `CollectiveSpec.Waits.previous`; this file defines `CollectiveSpec.Waits.entry`.

* **Dependency graphs.** A training or inference step is a graph of compute and communication
  operations in which an operation is issued once every operation it depends on has finished.
  The MLCommons Chakra execution trace gives each node data and control dependencies
  (`mlcommons/chakra` `1ade0e1f0ad0295a3173d671c3b06ada28a431c1`, `schema/protobuf/et_def.proto`
  lines 143–165, `ctrl_deps` and `data_deps` at 148–150). ASTRA-sim's Chakra feeder makes both
  lists a node's parents, starts nodes without parents and frees a child when its last parent
  finishes (`astra-sim/chakra` `0e3cd40c569f0a4cacb6d961bb56be53407abd2f`,
  `src/feeder_v3/dependancy_solver.cpp` lines 56–80, 95–110 and 141–161), and its workload
  layer issues the freed nodes (`astra-sim/astra-sim` `4ce9ecfe746a3ee5fe47559a11d91644d641fa7f`,
  `astra-sim/workload/Workload.cc`, `Workload::issue_dep_free_nodes` lines 136–150, called from
  `Workload::call` at 496–498 and 544–546), as SimAI's fork of it does. A dependency graph has
  no cycle.
* **Collective completion is local.** MPI Forum, *MPI: A Message-Passing Interface Standard*,
  version 4.1, 2023, §6.1 "Introduction and Overview": "Collective operations can (but are not
  required to) complete as soon as the caller's participation in the collective communication
  is finished. … It does not indicate that other MPI processes in the group have completed or
  even started the operation." A group that follows a collective at a host therefore waits for
  the collective's completion at that host only: the rank's own last sends, acknowledged, and
  the last messages to the rank, delivered.
* **Days' semantics.** `docs/content/docs/workloads/order.mdx`, "Keys" and "What waits for
  what" (a collective's name is optional, names are unique across both tables, lowering rejects
  an unknown or duplicate name and a cycle; rank `r` of a group waits, at its host, for each
  listed group that runs on that host; a send/recv starts at its sender only; the coverage
  rules; a collective is complete at a host when the host's messages are acknowledged and the
  messages to it have arrived), and `docs/content/docs/workloads/collectives.mdx`, "Several
  groups at once" (a set supplies neither a name nor an `after` list). Further rules of Days:
  a ring's completion at a rank is its final step on each channel, local, and the final step
  that targets it on each channel, inbound; an all-to-all's is every message the rank sends and
  every message to it; a send/recv's is the message at each endpoint; an all-to-all rank that
  sends nothing completes at its own release and its arrivals, and a group listed both by the
  all-to-all and by the dependent counts once.

## Differences from the standard

* Only named groups can be parents. A collective can depend on them without having a name
  of its own. At a given host its entry waits depend only on its parent list. In particular,
  each collective-set member starts without a dependency gate.
* Ranks are hosts, and groups are matched by host: a dependent at host `h` waits for each
  listed group at its rank on `h`. Groups of different sizes and rank orders may follow each
  other. A listed group that does not run at `h` contributes nothing there.
* A compute group is a delay, with no queue for the GPU. Two ready groups can
  overlap even on one stream. A stream number affects device sizing. Use `after`
  to order the groups. ASTRA-sim's `Workload.cc` and `HardwareResource.cc` serialize
  work that uses the same compute resource.
* On the network, the sender completes at the acknowledgement of the last byte
  and the receiver at its in-order delivery. For an NVLink stage notification,
  the sender completes when its timer fires. That timer covers the message delay
  minus the lane latency, just 1 ns for the shortest message on the lane. A
  dependent send can start while the notification is still on its way. The
  receiver waits for delivery. A join counts each distinct inbound stage once.
* An all-to-all rank with nothing to send has no local send to wait for, so its completion
  also takes its own release: the waits its all-to-all has at that host.
* A collective that follows other groups follows at least one compute group, and a listed
  collective has at least two ranks. Chakra and MPI have no such rules.
* A send/recv starts at its sender and a broadcast at its root. Other collectives
  start at all ranks. Only the starting hosts import the `after` waits. A relay
  can forward a broadcast stripe and finish before the group named at its own
  host finishes. Every starting host must run a listed group when the list is
  nonempty, and every listed group must run at a starting host.
-/

namespace DependencySpec

open CollectiveSpec

/-- A stage group: a compute group (one delay stage per host) or a collective. -/
inductive Kind
  | compute
  | collective (C : Collective)

/-- One stage group: its name, its hosts in rank order, the names it follows, and its kind. -/
structure Group where
  name : String
  hosts : List Nat
  after : List String
  kind : Kind

/-- The named stage groups available as parents. -/
abbrev Plan := List Group

/-- The group named `name`. -/
def find (P : Plan) (name : String) : Option Group := P.find? (·.name = name)

/-- The broadcast root is the only participant that imports group waits.
The full host table remains available to dependent groups. -/
def Group.entryHosts (g : Group) : List Nat :=
  match g.kind with
  | .collective C => if C.algorithm = .broadcast then
      (g.hosts.drop (C.pairs.headD 0)).take 1 else g.hosts
  | .compute => g.hosts

/-- A send/recv starts at its sender, a broadcast at its root. -/
def Group.starts (g : Group) : List Nat :=
  match g.kind with
  | .collective C => if C.algorithm = .sendRecv then g.hosts.take 1 else g.entryHosts
  | .compute => g.hosts

/-- The rank count a listed collective must exceed one: `n`, or none for a compute group. -/
def Group.ranks (g : Group) : Option Nat :=
  match g.kind with
  | .collective C => some C.n
  | .compute => none

def Group.isCompute (g : Group) : Bool :=
  match g.kind with
  | .compute => true
  | .collective _ => false

/-! ## The `after` rules -/

/-- The rules one dependent's `after` list must meet. -/
structure Follows (P : Plan) (g : Group) : Prop where
  /-- Each name is listed once. -/
  once : g.after.Nodup
  /-- Each listed name names a group, and a listed collective has at least two ranks. -/
  known : ∀ name ∈ g.after, ∃ q, find P name = some q ∧ ∀ n, q.ranks = some n → 2 ≤ n
  /-- Each listed group runs on a host where the dependent starts. -/
  meets : ∀ name ∈ g.after, ∀ q, find P name = some q → ∃ h ∈ g.starts, h ∈ q.hosts
  /-- With any list, each host where the dependent starts runs a listed group. -/
  covers : g.after ≠ [] → ∀ h ∈ g.starts, ∃ name ∈ g.after, ∃ q, find P name = some q ∧
    h ∈ q.hosts
  /-- A collective that follows other groups follows a compute group. -/
  gated : g.isCompute = false → g.after ≠ [] →
    ∃ name ∈ g.after, ∃ q, find P name = some q ∧ q.isCompute = true

/-- A scenario's `after` lists are admissible: the names are unique, every group's list meets
the rules, and the lists form no cycle (some depth decreases along every edge). -/
structure Admissible (P : Plan) : Prop where
  unique : (P.map (·.name)).Nodup
  follows : ∀ g ∈ P, Follows P g
  acyclic : ∃ depth : String → Nat, ∀ g ∈ P, ∀ name ∈ g.after, depth name < depth g.name

/-- A directed graph on `0 … count − 1`, by successor lists, has no cycle exactly when some
depth decreases along every edge. -/
def Acyclic (count : Nat) (edges : Nat → List Nat) : Prop :=
  ∃ depth : Nat → Nat, ∀ u < count, ∀ v ∈ edges u, depth v < depth u

/-- A cycle through `v`: a nonempty path from `v` back to `v`. -/
inductive Path (edges : Nat → List Nat) : Nat → Nat → Prop
  | edge {u v} : v ∈ edges u → Path edges u v
  | step {u v w} : v ∈ edges u → Path edges v w → Path edges u w

/-! ## What a group's stage at a host waits for -/

/-- A stage, named by its group: a compute group's stage at a rank, or a collective's stage at a
position. -/
inductive Key
  | compute (group : String) (rank : Nat)
  | stage (group : String) (pos : Position)
  deriving DecidableEq, Repr

/-- The rank of host `h` in a group: its position in the host list. -/
def rankOf (q : Group) (h : Nat) : Nat := q.hosts.idxOf h

/-- A ring's last phase. -/
def lastPhase (C : Collective) : Phase := C.algorithm.phases.getD (C.algorithm.phases.length - 1)
  .allGather

/-- For trees the schedule-specific payload is the channel count followed
by the ranks at the heads of the nodes, in declared order. -/
def treeProfile (C : Collective) : TreeSpec.Profile :=
  ⟨C.n, C.pairs.drop 1, C.pairs.headD 0, C.total⟩

def treePosition (p : TreeSpec.Profile) (e : TreeSpec.Edge) : Position :=
  ⟨if e.down then .broadcast else .reduce, e.channel, e.source p, e.step p⟩

/-- Per stripe, a non-root sends to its parent. Every rank sends to all its
children. Only a non-root waits to receive the result. -/
def treeSentOn (p : TreeSpec.Profile) (k r : Nat) : List TreeSpec.Edge :=
  (if TreeSpec.parent p k r = r then [] else [⟨false, k, r⟩]) ++
    (TreeSpec.children p k r).map (TreeSpec.Edge.mk true k)

def treeReceivedOn (p : TreeSpec.Profile) (k r : Nat) : List TreeSpec.Edge :=
  if TreeSpec.parent p k r = r then [] else [⟨true, k, r⟩]

def treeSentAt (name : String) (C : Collective) (r : Nat) : List Key :=
  let p := treeProfile C
  if r < C.n then
    (List.range p.channels).flatMap fun k =>
      (treeSentOn p k r).map fun e => .stage name (treePosition p e)
  else []

def treeReceivedAt (name : String) (C : Collective) (r : Nat) : List (Key × Nat) :=
  let p := treeProfile C
  if r < C.n then
    (List.range p.channels).flatMap fun k =>
      (treeReceivedOn p k r).map fun e => (.stage name (treePosition p e), (e.stripe p).2)
  else []

/-- The recursive group has one final ACK and the opposite delivery. -/
def recursivePosition (e : RecursiveSpec.Edge) : Position :=
  ⟨if e.gather then .allGather else .reduceScatter, 0, e.rank, e.step⟩

def recursiveSentAt (name : String) (p : RecursiveSpec.Profile) (r : Nat) : List Key :=
  match RecursiveSpec.last p r with
  | some (e, _) => [.stage name (recursivePosition e)]
  | none => []

def recursiveReceivedAt (name : String) (p : RecursiveSpec.Profile) (r : Nat) : List (Key × Nat) :=
  match RecursiveSpec.last p r with
  | some (_, e) => [(.stage name (recursivePosition e), (e.chunk p).2)]
  | none => []

/-- The final ring of a hierarchy is local unless there is just one lane. -/
def hierarchyProfile (C : Collective) : HierarchySpec.Profile :=
  ⟨C.pairs[0]?.getD 0, C.pairs[1]?.getD 0, C.total⟩

def hierarchyStride (C : Collective) : Nat := C.pairs[2]?.getD 0

def hierarchyPosition (p : HierarchySpec.Profile) (stride : Nat) (e : HierarchySpec.Edge) :
    Position :=
  ⟨if e.gather then .allGather else .reduceScatter, p.channel stride, e.rank, e.step⟩

def hierarchySentAt (name : String) (p : HierarchySpec.Profile) (stride r : Nat) : List Key :=
  match HierarchySpec.last p r with
  | some (e, _) => [.stage name (hierarchyPosition p stride e)]
  | none => []

def hierarchyReceivedAt (name : String) (p : HierarchySpec.Profile) (stride r : Nat) :
    List (Key × Nat) :=
  match HierarchySpec.last p r with
  | some (_, e) => [(.stage name (hierarchyPosition p stride e), (e.chunk p).2)]
  | none => []

/-- Root and normalized channel orders, independent of the shared ring layout. -/
def broadcastProfile (C : Collective) : BroadcastSpec.Profile :=
  let rows := C.pairs.tail
  let rings := (List.range (rows.length / C.n)).map fun k => (rows.drop (k * C.n)).take C.n
  ⟨C.n, C.total, C.pairs.headD 0, rings⟩

def broadcastPosition (e : BroadcastSpec.Edge) : Position :=
  ⟨.broadcast, e.channel, e.rank, e.step⟩

def broadcastSentAt (name : String) (p : BroadcastSpec.Profile) (r : Nat) : List Key :=
  (BroadcastSpec.sends p r).map fun e => .stage name (broadcastPosition e)

def broadcastReceivedAt (name : String) (p : BroadcastSpec.Profile) (r : Nat) : List (Key × Nat) :=
  (BroadcastSpec.receipts p r).map fun e => (.stage name (broadcastPosition e), (e.chunk p).2)

/-- Only the physical channel origin and stripe geometry affect completion. -/
def nvlsProfile (C : Collective) : NvlsSpec.Profile :=
  ⟨C.n, C.total, C.pairs.drop 3, C.pairs[1]?.getD 0, C.pairs[2]?.getD 0⟩

def nvlsWidth (C : Collective) : Nat := C.pairs.headD 0

def nvlsPosition (p : NvlsSpec.Profile) (width : Nat) : NvlsSpec.Action → Position
  | .send j r => ⟨.reduce, width + j, r, NvlsSpec.step (p.head j) r⟩
  | .reduce j => ⟨.reduce, width + j, p.head j, 1⟩
  | .deliver j r => ⟨.broadcast, width + j, p.head j, NvlsSpec.step (p.head j) r⟩

def nvlsSentAt (name : String) (p : NvlsSpec.Profile) (width r : Nat) : List Key :=
  (p.sends r).map fun e => .stage name (nvlsPosition p width e)

def nvlsReceivedAt (name : String) (p : NvlsSpec.Profile) (width r : Nat) : List (Key × Nat) :=
  (p.receipts r).map fun e => (.stage name (nvlsPosition p width e), (p.range e.index).2)

/-- The stages a collective's rank `r` must have sent, acknowledged, to complete. -/
def sentAt (name : String) (C : Collective) (r : Nat) : List Key :=
  match C.algorithm with
  | .allToAll => (SeededSpec.sends C.pairs C.n r).map fun (r, s, _, _) =>
      .stage name ⟨.allToAll, 0, r, s⟩
  | .sendRecv => if r = 0 then [.stage name ⟨.sendRecv, 0, 0, 1⟩] else []
  | .treeAllReduce => treeSentAt name C r
  | .recursive op => recursiveSentAt name ⟨op, C.n, C.total⟩ r
  | .hierarchy => hierarchySentAt name (hierarchyProfile C) (hierarchyStride C) r
  | .broadcast => broadcastSentAt name (broadcastProfile C) r
  | .nvls => nvlsSentAt name (nvlsProfile C) (nvlsWidth C) r
  | _ => (List.range C.c).map fun k => .stage name ⟨lastPhase C, k, r, C.n - 1⟩

/-- The stages a collective's rank `r` must have received, delivered, to complete, with their
bytes. -/
def receivedAt (name : String) (C : Collective) (r : Nat) : List (Key × Nat) :=
  match C.algorithm with
  | .allToAll => (SeededSpec.receipts C.pairs C.n r).map fun (src, s, _, b) =>
      (.stage name ⟨.allToAll, 0, src, s⟩, b)
  | .sendRecv => if r = 1 then [(.stage name ⟨.sendRecv, 0, 0, 1⟩, C.total)] else []
  | .treeAllReduce => treeReceivedAt name C r
  | .recursive op => recursiveReceivedAt name ⟨op, C.n, C.total⟩ r
  | .hierarchy => hierarchyReceivedAt name (hierarchyProfile C) (hierarchyStride C) r
  | .broadcast => broadcastReceivedAt name (broadcastProfile C) r
  | .nvls => nvlsReceivedAt name (nvlsProfile C) (nvlsWidth C) r
  | _ => (List.range C.c).map fun k =>
      let before := prev (C.rings.getD k []) C.n r
      (.stage name ⟨lastPhase C, k, before, C.n - 1⟩,
        (ringStage C (C.algorithm.phases.length - 1) k before (C.n - 1)).bytes)

/-- An all-to-all rank that sends nothing: its completion also takes its own release. -/
def silent (C : Collective) (r : Nat) : Prop :=
  C.algorithm = .allToAll ∧ SeededSpec.sends C.pairs C.n r = []

/-- `q` is a group `g` lists, running at `h`. -/
def ListedAt (P : Plan) (g q : Group) (h : Nat) : Prop :=
  q.name ∈ g.after ∧ find P q.name = some q ∧ h ∈ q.hosts

/-- The stages `g`'s stage at host `h` waits for locally (sent and acknowledged at `h`). -/
inductive Local (P : Plan) : Group → Nat → Key → Prop
  | compute {g q h} : ListedAt P g q h → q.kind = .compute →
      Local P g h (.compute q.name (rankOf q h))
  | sent {g q h C k} : ListedAt P g q h → q.kind = .collective C →
      k ∈ sentAt q.name C (rankOf q h) → Local P g h k
  | release {g q h C k} : ListedAt P g q h → q.kind = .collective C → silent C (rankOf q h) →
      Local P q h k → Local P g h k

/-- The stages `g`'s stage at host `h` waits for to arrive (delivered to `h`), with their
bytes. -/
inductive Inbound (P : Plan) : Group → Nat → Key × Nat → Prop
  | received {g q h C m} : ListedAt P g q h → q.kind = .collective C →
      m ∈ receivedAt q.name C (rankOf q h) → Inbound P g h m
  | release {g q h C m} : ListedAt P g q h → q.kind = .collective C → silent C (rankOf q h) →
      Inbound P q h m → Inbound P g h m

/-- What a stage waits for: its local stages and inbound stages, each listed once, and the
inbound bytes, the sum over its distinct inbound stages. -/
structure Waits (P : Plan) (g : Group) (h : Nat) (locals : List Key) (inbound : List (Key × Nat))
    (bytes : Nat) : Prop where
  local_nodup : locals.Nodup
  local_mem : ∀ k, k ∈ locals ↔ Local P g h k
  inbound_nodup : (inbound.map (·.1)).Nodup
  inbound_mem : ∀ m, m ∈ inbound ↔ Inbound P g h m
  bytes_sum : bytes = (inbound.map (·.2)).sum

/-- Entry at a host, specified without a name for the dependent. The same list of parents
gives the same waits for every dependent at that host, including one outside the named plan.
An empty list leaves no local or inbound work to wait for. -/
structure EntryWaits (P : Plan) (after : List String) (h : Nat) (locals : List Key)
    (inbound : List (Key × Nat)) (bytes : Nat) : Prop where
  waits : ∀ g : Group, g.after = after → Waits P g h locals inbound bytes
  ungated : after = [] → locals = [] ∧ inbound = [] ∧ bytes = 0

/-! ## Facts about the definitions -/

/-- A graph with a decreasing depth has no cycle. -/
theorem acyclic_no_path {count : Nat} {edges : Nat → List Nat}
    (closed : ∀ u < count, ∀ v ∈ edges u, v < count) (h : Acyclic count edges) :
    ∀ u < count, ¬ Path edges u u := by
  obtain ⟨depth, hd⟩ := h
  have key : ∀ u v, Path edges u v → u < count → depth v < depth u ∧ v < count := by
    intro u v p
    induction p with
    | edge hv => intro hu; exact ⟨hd _ hu _ hv, closed _ hu _ hv⟩
    | step hv _ ih =>
      intro hu
      obtain ⟨h1, h2⟩ := ih (closed _ hu _ hv)
      exact ⟨Nat.lt_trans h1 (hd _ hu _ hv), h2⟩
  intro u hu p
  exact Nat.lt_irrefl _ (key u u p hu).1

/-- A dependent with an empty list waits for nothing. -/
theorem no_after_local (P : Plan) (g : Group) (h : Nat) (k : Key) (hg : g.after = []) :
    ¬ Local P g h k := by
  intro hl
  cases hl with
  | compute hq _ => simp [ListedAt, hg] at hq
  | sent hq _ _ => simp [ListedAt, hg] at hq
  | release hq _ _ _ => simp [ListedAt, hg] at hq

end DependencySpec
