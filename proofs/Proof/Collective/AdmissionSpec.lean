import Proof.Collective.Spec

/-!
# Which collective declarations Days admits, and what each one means

A `[[collective]]` table (or a `[[collective_set]]` member, or an operation of a typed AICB
workload) declares an algorithm, a rank count `n`, the ranks' hosts, optionally its ring
channels, its chunk policy and a seeded all-to-all table, and a byte size. This file states the
documented admission rules and the collective (`CollectiveSpec.Collective`) an admitted
declaration denotes, so that the stage specification of `Spec.lean` applies to it.

* **Ranks.** MPI 4.1, chapter 7 "Groups, Contexts, Communicators, and Caching", §7.2.1
  "Groups": "A group is an ordered set of MPI process identifiers … Each MPI process in a group
  is associated with an integer rank. Ranks are consecutive and start from zero." A
  collective's ranks are its hosts in declared order.
* **Ring channels.** NCCL runs a ring collective over several channels, each a ring through all
  ranks of the communicator; SimAI's `MockNcclGroup` builds them as rank orders (`gen_local_ring`,
  lines 197–227, and `genringchannels`, lines 229–279, of `MockNcclGroup.cc` at SimAI
  `f5efb5a93ea9be7db25a8843f9f7ff54044f6062`, pinned in `evidence/proof/coverage/C5/spec/vendor`).
  Each channel is a permutation of the ranks.
* **Seeded all-to-all.** The table's own admission is the Seeded row's `SeededSpec.admission`.
* **Days' semantics.** `docs/content/docs/workloads/collectives.mdx`, "Keys" (`flow_count`
  and `sources`: participants are distinct hosts, and omitted endpoints are every host in
  ascending order; `sinks` in ring-next order `sinks[i] == sources[(i + 1) % n]`), and
  `docs/content/docs/workloads/algorithms.mdx`, "Ring" (`channels`, `chunk`). Further rules of
  Days: `flow_count` is at least 2 for `RingAllReduce`, exactly 2 for `SendRecv` and at least 1
  otherwise, and equals the host count when the endpoints are omitted; duration-terminated
  traffic and explicitly empty lists are refused; `S ≥ n` except for a seeded all-to-all, and
  every message has at least one byte.

## Differences from the standard

* Ranks are hosts (one GPU per host); MPI ranks are processes.
* `sinks` restate the ring order of a ring without channels: each rank's sink is the next rank's
  host. Days requires them to agree with `sources`, or both to be omitted. A ring with
  channels, an all-to-all and a send/recv take no sinks.
* Omitted endpoints select every configured host in ascending order; MPI has no default group.
* A channel is declared as an order of hosts and denotes the order of their ranks.
* Several channels require `UniformFloor` (SimAI's sizes); an all-to-all takes `UniformFloor`
  (its default) and a send/recv no chunk policy at all.
-/

namespace AdmissionSpec

open CollectiveSpec

/-- A declared chunk policy: one of the two names, or any other name. -/
inductive Declared
  | equalRemainderLast
  | uniformFloor
  | other
  deriving DecidableEq, Repr

/-- One collective declaration. Hosts are host IDs; `sources`, `sinks` and `channels` are `none`
when omitted. `total` is the byte size, `none` for duration-terminated traffic. -/
structure Declaration where
  algorithm : Algorithm
  n : Nat
  total : Option Nat
  sources : Option (List Nat)
  sinks : Option (List Nat)
  channels : Option (List (List Nat))
  chunk : Option Declared
  seeded : Option SeededSpec.Params

/-- The ranks' hosts, in rank order: the declared sources, or every configured host. -/
def Declaration.ranks (d : Declaration) (hosts : List Nat) : List Nat := d.sources.getD hosts

/-- A ring of hosts as the order of their ranks. -/
def rankOrder (ranks ring : List Nat) : List Nat := ring.map ranks.idxOf

/-- The chunk policy: seeded sizes, the declared policy, or the algorithm's default. -/
def Declaration.policy (d : Declaration) : Chunk :=
  match d.seeded, d.chunk with
  | some _, _ => .seeded
  | none, some .uniformFloor => .uniformFloor
  | none, some _ => .equalRemainderLast
  | none, none => if d.algorithm = .allToAll then .uniformFloor else .equalRemainderLast

/-- The collective an admitted declaration denotes, with an all-to-all's pair sizes `pairs`. -/
def Declaration.collective (d : Declaration) (hosts : List Nat) (pairs : List Nat) : Collective :=
  ⟨d.algorithm, d.n, d.total.getD 0, d.policy, (d.channels.getD []).map
    (rankOrder (d.ranks hosts)), pairs⟩

/-- Each rank's successor on a ring: the next rank's host, the first after the last. -/
def ringNext (ranks : List Nat) : List Nat := ranks.drop 1 ++ ranks.take 1

/-- The sinks a declaration's ranks have: the next rank's host on a ring without channels, none
otherwise. -/
def Declaration.sinksOf (d : Declaration) (hosts : List Nat) : List Nat :=
  if d.algorithm.ring ∧ d.channels = none then ringNext (d.ranks hosts) else []

/-- The documented admission rules, for the configured hosts `hosts`. -/
structure Declaration.Admissible (d : Declaration) (hosts : List Nat) : Prop where
  /-- Byte-terminated traffic. -/
  bytes : d.total ≠ none
  /-- The rank count rules. -/
  count : 1 ≤ d.n ∧ (d.algorithm = .allReduce → 2 ≤ d.n) ∧ (d.algorithm = .sendRecv → d.n = 2)
  /-- Lists written out are not empty. -/
  nonempty : d.sources ≠ some [] ∧ d.sinks ≠ some []
  /-- `n` distinct configured hosts. -/
  ranks : (d.ranks hosts).length = d.n ∧ (d.ranks hosts).Nodup ∧ ∀ h ∈ d.ranks hosts, h ∈ hosts
  /-- A send/recv names its sender and receiver. -/
  sendRecv : d.algorithm = .sendRecv → d.sources ≠ none
  /-- Declared sinks are the ring-next hosts of the declared sources. -/
  sinks : d.sinks = none ∨ (d.algorithm.ring ∧ d.channels = none ∧ d.sources ≠ none ∧
    d.sinks = some (d.sinksOf hosts))
  /-- A ring without channels declares both lists or neither. -/
  both : d.algorithm.ring → d.channels = none → (d.sources = none ↔ d.sinks = none)
  /-- Channels: on a ring with declared sources, at least one, each an order of the sources. -/
  channels : ∀ cs, d.channels = some cs → d.algorithm.ring ∧ d.sources ≠ none ∧ cs ≠ [] ∧
    ∀ ring ∈ cs, ring.Perm (d.ranks hosts)
  /-- Several channels need `UniformFloor`. -/
  several : 1 < (d.channels.getD []).length → d.chunk = some .uniformFloor
  /-- `EqualRemainderLast` on rings, `UniformFloor` on all but a send/recv, no other name. -/
  chunk : (d.chunk = some .equalRemainderLast → d.algorithm.ring) ∧
    (d.chunk = some .uniformFloor → d.algorithm ≠ .sendRecv) ∧ d.chunk ≠ some .other
  /-- Seeded sizes on an all-to-all only, admitted by their own rules. -/
  seeded : ∀ p, d.seeded = some p → d.algorithm = .allToAll ∧
    SeededSpec.admission p d.n (d.total.getD 0) = none
  /-- At least a byte per rank, except for a seeded all-to-all. -/
  size : d.seeded ≠ none ∨ d.n ≤ d.total.getD 0
  /-- At least one byte per message. -/
  message : 1 < d.n → 0 < message (d.collective hosts [])

/-- The ring channels of an admissible declaration order the ranks `0 … n − 1`. -/
theorem rankOrder_orders (ranks ring : List Nat) (hnd : ranks.Nodup) (hp : ring.Perm ranks) :
    orders ranks.length (rankOrder ranks ring) := by
  unfold orders rankOrder
  have h1 : ranks.map ranks.idxOf = List.range ranks.length := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hnd.idxOf_getElem i (by simpa using h1)
  rw [← h1]
  exact hp.map _

end AdmissionSpec
