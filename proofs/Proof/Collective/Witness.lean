import Proof.Collective.Admission

/-! CI lowers `tests/fixtures/collective_witness.toml` and compares every collective's
declaration and lowered stages with this instance: their positions, targets, chunks and
in-collective predecessors equal the spec's stages, and the spec's admission holds. It also
compares every declaration as the fixture writes it, which meets the documented admission rules
and whose denoted collective is a lowered group's, and every flow's descriptor fields. -/

namespace CollectiveWitness

open CollectiveSpec

/-- One collective's declaration and lowered stages. `algorithm` counts AllGather,
ReduceScatter, all-reduce, all-to-all and send/recv from 0; a stage is its phase (reduce-scatter,
all-gather, all-to-all, send/recv from 0), channel, rank, step, target rank, offset and bytes, then
0 for a root or 1, the local and inbound predecessors' (phase, rank, step) and the inbound bytes. -/
structure Group where
  algorithm : Nat
  n : Nat
  total : Nat
  uniform : Bool
  channels : List (List Nat)
  stages : List (List Nat)
  deriving Repr, DecidableEq

/-- One declaration as the fixture writes it: algorithm (as for `Group`), rank count, size, and
the declared sources, sinks, channels (host orders) and chunk policy (0 `EqualRemainderLast`, 1
`UniformFloor`), each `none` when omitted. -/
structure Decl where
  algorithm : Nat
  n : Nat
  total : Nat
  sources : Option (List Nat)
  sinks : Option (List Nat)
  channels : Option (List (List Nat))
  chunk : Option Nat
  deriving Repr, DecidableEq

/-- The captured groups, the configured hosts, every declaration, every flow's descriptor row
(source host, target host, priority, routed, then identity, source node, target node, priority
and feedback priority) and each host's node. -/
structure Capture where
  groups : List Group
  hosts : List Nat
  declarations : List Decl
  descriptors : List (List Nat)
  nodes : List (List Nat)
  deriving Repr, DecidableEq

def algorithmOf : Nat → Algorithm
  | 0 => .allGather
  | 1 => .reduceScatter
  | 2 => .allReduce
  | 3 => .allToAll
  | _ => .sendRecv

def phaseCode : Phase → Nat
  | .reduceScatter => 0
  | .allGather => 1
  | .allToAll => 2
  | .sendRecv => 3
  | .reduce => 4
  | .broadcast => 5

/-- The spec collective a declaration describes. -/
def specOf (g : Group) : Collective :=
  let a := algorithmOf g.algorithm
  ⟨a, g.n, g.total,
    if a = .allToAll ∨ g.uniform then .uniformFloor else .equalRemainderLast,
    g.channels, if a = .allToAll then uniformPairs g.total g.n else []⟩

def encode (st : Stage) : List Nat :=
  [phaseCode st.pos.phase, st.pos.channel, st.pos.rank, st.pos.step, st.target, st.offset,
    st.bytes] ++
  match st.waits with
  | .entry => [0]
  | .receipt inb b => [2, phaseCode inb.phase, inb.channel, inb.rank, inb.step, b]
  | .previous own inb b =>
    [1, phaseCode own.phase, own.rank, own.step, phaseCode inb.phase, inb.rank, inb.step, b]

/-- Every captured collective satisfies the spec's admission rules, within the documented
limits, and its lowered stages are the spec's. -/
def StagesMatch (c : Capture) : Prop :=
  ∀ g ∈ c.groups, admits (specOf g) ∧ g.n ≤ 2 ^ 31 ∧ (specOf g).c ≤ 2 ^ 31 ∧
    (stages (specOf g)).map encode = g.stages

def captured : Capture where
  groups := [
    { algorithm := 2, n := 4, total := 8003, uniform := true,
      channels := [[0, 1, 2, 3], [0, 3, 2, 1]],
      stages := [[0, 0, 0, 1, 1, 0, 1000, 0],
        [0, 0, 0, 2, 1, 6000, 1000, 1, 0, 0, 1, 0, 3, 1, 1000],
        [0, 0, 0, 3, 1, 4000, 1000, 1, 0, 0, 2, 0, 3, 2, 1000],
        [0, 0, 1, 1, 2, 2000, 1000, 0],
        [0, 0, 1, 2, 2, 0, 1000, 1, 0, 1, 1, 0, 0, 1, 1000],
        [0, 0, 1, 3, 2, 6000, 1000, 1, 0, 1, 2, 0, 0, 2, 1000],
        [0, 0, 2, 1, 3, 4000, 1000, 0],
        [0, 0, 2, 2, 3, 2000, 1000, 1, 0, 2, 1, 0, 1, 1, 1000],
        [0, 0, 2, 3, 3, 0, 1000, 1, 0, 2, 2, 0, 1, 2, 1000],
        [0, 0, 3, 1, 0, 6000, 1000, 0],
        [0, 0, 3, 2, 0, 4000, 1000, 1, 0, 3, 1, 0, 2, 1, 1000],
        [0, 0, 3, 3, 0, 2000, 1000, 1, 0, 3, 2, 0, 2, 2, 1000],
        [0, 1, 0, 1, 3, 1000, 1000, 0],
        [0, 1, 0, 2, 3, 3000, 1000, 1, 0, 0, 1, 0, 1, 1, 1000],
        [0, 1, 0, 3, 3, 5000, 1000, 1, 0, 0, 2, 0, 1, 2, 1000],
        [0, 1, 1, 1, 0, 3000, 1000, 0],
        [0, 1, 1, 2, 0, 5000, 1000, 1, 0, 1, 1, 0, 2, 1, 1000],
        [0, 1, 1, 3, 0, 7000, 1000, 1, 0, 1, 2, 0, 2, 2, 1000],
        [0, 1, 2, 1, 1, 5000, 1000, 0],
        [0, 1, 2, 2, 1, 7000, 1000, 1, 0, 2, 1, 0, 3, 1, 1000],
        [0, 1, 2, 3, 1, 1000, 1000, 1, 0, 2, 2, 0, 3, 2, 1000],
        [0, 1, 3, 1, 2, 7000, 1000, 0],
        [0, 1, 3, 2, 2, 1000, 1000, 1, 0, 3, 1, 0, 0, 1, 1000],
        [0, 1, 3, 3, 2, 3000, 1000, 1, 0, 3, 2, 0, 0, 2, 1000],
        [1, 0, 0, 1, 1, 2000, 1000, 1, 0, 0, 3, 0, 3, 3, 1000],
        [1, 0, 0, 2, 1, 0, 1000, 1, 1, 0, 1, 1, 3, 1, 1000],
        [1, 0, 0, 3, 1, 6000, 1000, 1, 1, 0, 2, 1, 3, 2, 1000],
        [1, 0, 1, 1, 2, 4000, 1000, 1, 0, 1, 3, 0, 0, 3, 1000],
        [1, 0, 1, 2, 2, 2000, 1000, 1, 1, 1, 1, 1, 0, 1, 1000],
        [1, 0, 1, 3, 2, 0, 1000, 1, 1, 1, 2, 1, 0, 2, 1000],
        [1, 0, 2, 1, 3, 6000, 1000, 1, 0, 2, 3, 0, 1, 3, 1000],
        [1, 0, 2, 2, 3, 4000, 1000, 1, 1, 2, 1, 1, 1, 1, 1000],
        [1, 0, 2, 3, 3, 2000, 1000, 1, 1, 2, 2, 1, 1, 2, 1000],
        [1, 0, 3, 1, 0, 0, 1000, 1, 0, 3, 3, 0, 2, 3, 1000],
        [1, 0, 3, 2, 0, 6000, 1000, 1, 1, 3, 1, 1, 2, 1, 1000],
        [1, 0, 3, 3, 0, 4000, 1000, 1, 1, 3, 2, 1, 2, 2, 1000],
        [1, 1, 0, 1, 3, 7000, 1000, 1, 0, 0, 3, 0, 1, 3, 1000],
        [1, 1, 0, 2, 3, 1000, 1000, 1, 1, 0, 1, 1, 1, 1, 1000],
        [1, 1, 0, 3, 3, 3000, 1000, 1, 1, 0, 2, 1, 1, 2, 1000],
        [1, 1, 1, 1, 0, 1000, 1000, 1, 0, 1, 3, 0, 2, 3, 1000],
        [1, 1, 1, 2, 0, 3000, 1000, 1, 1, 1, 1, 1, 2, 1, 1000],
        [1, 1, 1, 3, 0, 5000, 1000, 1, 1, 1, 2, 1, 2, 2, 1000],
        [1, 1, 2, 1, 1, 3000, 1000, 1, 0, 2, 3, 0, 3, 3, 1000],
        [1, 1, 2, 2, 1, 5000, 1000, 1, 1, 2, 1, 1, 3, 1, 1000],
        [1, 1, 2, 3, 1, 7000, 1000, 1, 1, 2, 2, 1, 3, 2, 1000],
        [1, 1, 3, 1, 2, 5000, 1000, 1, 0, 3, 3, 0, 0, 3, 1000],
        [1, 1, 3, 2, 2, 7000, 1000, 1, 1, 3, 1, 1, 0, 1, 1000],
        [1, 1, 3, 3, 2, 1000, 1000, 1, 1, 3, 2, 1, 0, 2, 1000]] },
    { algorithm := 0, n := 1, total := 10, uniform := false,
      channels := [[0]],
      stages := [] },
    { algorithm := 0, n := 2, total := 2001, uniform := false,
      channels := [],
      stages := [[1, 0, 0, 1, 1, 0, 1000, 0],
        [1, 0, 1, 1, 0, 1000, 1001, 0]] },
    { algorithm := 0, n := 2, total := 2001, uniform := false,
      channels := [],
      stages := [[1, 0, 0, 1, 1, 0, 1000, 0],
        [1, 0, 1, 1, 0, 1000, 1001, 0]] },
    { algorithm := 1, n := 5, total := 5003, uniform := false,
      channels := [],
      stages := [[0, 0, 0, 1, 1, 0, 1000, 0],
        [0, 0, 0, 2, 1, 4000, 1003, 1, 0, 0, 1, 0, 4, 1, 1003],
        [0, 0, 0, 3, 1, 3000, 1000, 1, 0, 0, 2, 0, 4, 2, 1000],
        [0, 0, 0, 4, 1, 2000, 1000, 1, 0, 0, 3, 0, 4, 3, 1000],
        [0, 0, 1, 1, 2, 1000, 1000, 0],
        [0, 0, 1, 2, 2, 0, 1000, 1, 0, 1, 1, 0, 0, 1, 1000],
        [0, 0, 1, 3, 2, 4000, 1003, 1, 0, 1, 2, 0, 0, 2, 1003],
        [0, 0, 1, 4, 2, 3000, 1000, 1, 0, 1, 3, 0, 0, 3, 1000],
        [0, 0, 2, 1, 3, 2000, 1000, 0],
        [0, 0, 2, 2, 3, 1000, 1000, 1, 0, 2, 1, 0, 1, 1, 1000],
        [0, 0, 2, 3, 3, 0, 1000, 1, 0, 2, 2, 0, 1, 2, 1000],
        [0, 0, 2, 4, 3, 4000, 1003, 1, 0, 2, 3, 0, 1, 3, 1003],
        [0, 0, 3, 1, 4, 3000, 1000, 0],
        [0, 0, 3, 2, 4, 2000, 1000, 1, 0, 3, 1, 0, 2, 1, 1000],
        [0, 0, 3, 3, 4, 1000, 1000, 1, 0, 3, 2, 0, 2, 2, 1000],
        [0, 0, 3, 4, 4, 0, 1000, 1, 0, 3, 3, 0, 2, 3, 1000],
        [0, 0, 4, 1, 0, 4000, 1003, 0],
        [0, 0, 4, 2, 0, 3000, 1000, 1, 0, 4, 1, 0, 3, 1, 1000],
        [0, 0, 4, 3, 0, 2000, 1000, 1, 0, 4, 2, 0, 3, 2, 1000],
        [0, 0, 4, 4, 0, 1000, 1000, 1, 0, 4, 3, 0, 3, 3, 1000]] },
    { algorithm := 3, n := 4, total := 4001, uniform := true,
      channels := [],
      stages := [[2, 0, 0, 1, 1, 0, 1000, 0],
        [2, 0, 0, 2, 2, 0, 1000, 0],
        [2, 0, 0, 3, 3, 0, 1000, 0],
        [2, 0, 1, 1, 2, 0, 1000, 0],
        [2, 0, 1, 2, 3, 0, 1000, 0],
        [2, 0, 1, 3, 0, 0, 1000, 0],
        [2, 0, 2, 1, 3, 0, 1000, 0],
        [2, 0, 2, 2, 0, 0, 1000, 0],
        [2, 0, 2, 3, 1, 0, 1000, 0],
        [2, 0, 3, 1, 0, 0, 1000, 0],
        [2, 0, 3, 2, 1, 0, 1000, 0],
        [2, 0, 3, 3, 2, 0, 1000, 0]] },
    { algorithm := 4, n := 2, total := 3000, uniform := false,
      channels := [],
      stages := [[3, 0, 0, 1, 1, 0, 3000, 0]] }]
  hosts := [0, 1, 2, 3, 4, 5]
  declarations := [
    { algorithm := 2, n := 4, total := 8003, sources := (some [0, 1, 2, 3]), sinks := none,
      channels := (some [[0, 1, 2, 3], [0, 3, 2, 1]]), chunk := (some 1) },
    { algorithm := 1, n := 5, total := 5003, sources := (some [5, 3, 1, 0, 2]), sinks := (some [3, 1, 0, 2, 5]),
      channels := none, chunk := none },
    { algorithm := 3, n := 4, total := 4001, sources := (some [3, 2, 1, 0]), sinks := none,
      channels := none, chunk := none },
    { algorithm := 4, n := 2, total := 3000, sources := (some [4, 1]), sinks := none,
      channels := none, chunk := none },
    { algorithm := 0, n := 1, total := 10, sources := (some [2]), sinks := none,
      channels := (some [[2]]), chunk := none },
    { algorithm := 0, n := 2, total := 2001, sources := (some [0, 5]), sinks := (some [5, 0]),
      channels := none, chunk := none },
    { algorithm := 0, n := 2, total := 2001, sources := (some [4, 3]), sinks := (some [3, 4]),
      channels := none, chunk := none }]
  descriptors := [
    [0, 1, 0, 1, 0, 0, 1, 0, 0], [0, 1, 0, 1, 1, 0, 1, 0, 0], [0, 1, 0, 1, 2, 0, 1, 0, 0],
    [1, 2, 0, 1, 3, 1, 2, 0, 0], [1, 2, 0, 1, 4, 1, 2, 0, 0], [1, 2, 0, 1, 5, 1, 2, 0, 0],
    [2, 3, 0, 1, 6, 2, 3, 0, 0], [2, 3, 0, 1, 7, 2, 3, 0, 0], [2, 3, 0, 1, 8, 2, 3, 0, 0],
    [3, 0, 0, 1, 9, 3, 0, 0, 0], [3, 0, 0, 1, 10, 3, 0, 0, 0], [3, 0, 0, 1, 11, 3, 0, 0, 0],
    [0, 3, 0, 1, 12, 0, 3, 0, 0], [0, 3, 0, 1, 13, 0, 3, 0, 0], [0, 3, 0, 1, 14, 0, 3, 0, 0],
    [1, 0, 0, 1, 15, 1, 0, 0, 0], [1, 0, 0, 1, 16, 1, 0, 0, 0], [1, 0, 0, 1, 17, 1, 0, 0, 0],
    [2, 1, 0, 1, 18, 2, 1, 0, 0], [2, 1, 0, 1, 19, 2, 1, 0, 0], [2, 1, 0, 1, 20, 2, 1, 0, 0],
    [3, 2, 0, 1, 21, 3, 2, 0, 0], [3, 2, 0, 1, 22, 3, 2, 0, 0], [3, 2, 0, 1, 23, 3, 2, 0, 0],
    [0, 1, 0, 1, 24, 0, 1, 0, 0], [0, 1, 0, 1, 25, 0, 1, 0, 0], [0, 1, 0, 1, 26, 0, 1, 0, 0],
    [1, 2, 0, 1, 27, 1, 2, 0, 0], [1, 2, 0, 1, 28, 1, 2, 0, 0], [1, 2, 0, 1, 29, 1, 2, 0, 0],
    [2, 3, 0, 1, 30, 2, 3, 0, 0], [2, 3, 0, 1, 31, 2, 3, 0, 0], [2, 3, 0, 1, 32, 2, 3, 0, 0],
    [3, 0, 0, 1, 33, 3, 0, 0, 0], [3, 0, 0, 1, 34, 3, 0, 0, 0], [3, 0, 0, 1, 35, 3, 0, 0, 0],
    [0, 3, 0, 1, 36, 0, 3, 0, 0], [0, 3, 0, 1, 37, 0, 3, 0, 0], [0, 3, 0, 1, 38, 0, 3, 0, 0],
    [1, 0, 0, 1, 39, 1, 0, 0, 0], [1, 0, 0, 1, 40, 1, 0, 0, 0], [1, 0, 0, 1, 41, 1, 0, 0, 0],
    [2, 1, 0, 1, 42, 2, 1, 0, 0], [2, 1, 0, 1, 43, 2, 1, 0, 0], [2, 1, 0, 1, 44, 2, 1, 0, 0],
    [3, 2, 0, 1, 45, 3, 2, 0, 0], [3, 2, 0, 1, 46, 3, 2, 0, 0], [3, 2, 0, 1, 47, 3, 2, 0, 0],
    [0, 5, 0, 1, 48, 0, 5, 0, 0], [5, 0, 0, 1, 49, 5, 0, 0, 0], [4, 3, 0, 1, 50, 4, 3, 0, 0],
    [3, 4, 0, 1, 51, 3, 4, 0, 0], [5, 3, 0, 1, 52, 5, 3, 0, 0], [5, 3, 0, 1, 53, 5, 3, 0, 0],
    [5, 3, 0, 1, 54, 5, 3, 0, 0], [5, 3, 0, 1, 55, 5, 3, 0, 0], [3, 1, 0, 1, 56, 3, 1, 0, 0],
    [3, 1, 0, 1, 57, 3, 1, 0, 0], [3, 1, 0, 1, 58, 3, 1, 0, 0], [3, 1, 0, 1, 59, 3, 1, 0, 0],
    [1, 0, 0, 1, 60, 1, 0, 0, 0], [1, 0, 0, 1, 61, 1, 0, 0, 0], [1, 0, 0, 1, 62, 1, 0, 0, 0],
    [1, 0, 0, 1, 63, 1, 0, 0, 0], [0, 2, 0, 1, 64, 0, 2, 0, 0], [0, 2, 0, 1, 65, 0, 2, 0, 0],
    [0, 2, 0, 1, 66, 0, 2, 0, 0], [0, 2, 0, 1, 67, 0, 2, 0, 0], [2, 5, 0, 1, 68, 2, 5, 0, 0],
    [2, 5, 0, 1, 69, 2, 5, 0, 0], [2, 5, 0, 1, 70, 2, 5, 0, 0], [2, 5, 0, 1, 71, 2, 5, 0, 0],
    [3, 2, 0, 1, 72, 3, 2, 0, 0], [3, 1, 0, 1, 73, 3, 1, 0, 0], [3, 0, 0, 1, 74, 3, 0, 0, 0],
    [2, 1, 0, 1, 75, 2, 1, 0, 0], [2, 0, 0, 1, 76, 2, 0, 0, 0], [2, 3, 0, 1, 77, 2, 3, 0, 0],
    [1, 0, 0, 1, 78, 1, 0, 0, 0], [1, 3, 0, 1, 79, 1, 3, 0, 0], [1, 2, 0, 1, 80, 1, 2, 0, 0],
    [0, 3, 0, 1, 81, 0, 3, 0, 0], [0, 2, 0, 1, 82, 0, 2, 0, 0], [0, 1, 0, 1, 83, 0, 1, 0, 0],
    [4, 1, 0, 1, 84, 4, 1, 0, 0], [0, 0, 0, 0, 85, 0, 0, 0, 0], [1, 1, 0, 0, 86, 1, 1, 0, 0],
    [2, 2, 0, 0, 87, 2, 2, 0, 0], [3, 3, 0, 0, 88, 3, 3, 0, 0]]
  nodes := [[0, 0], [1, 1], [2, 2], [3, 3], [4, 4], [5, 5]]

set_option maxRecDepth 100000 in
theorem stages_match : StagesMatch captured := by
  unfold StagesMatch admits orders; decide


/-! ## The captured declarations as compiler keys

Each declaration becomes the compiler key it describes: its algorithm, rank count, declared total,
chunk policy and channels. Host identities do not enter admission or the stage structure; the
stages above name their endpoints by rank, so the key's sources are the ranks themselves. -/

open Aeneas Aeneas.Std RustEndpoints CollectiveProof

theorem usize_ge : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]

/-- A small natural number as a word. -/
def w64 (x : Nat) : U64 := UScalar.ofNatCore (x % 2 ^ 64) (Nat.mod_lt _ (by decide))

def w32 (x : Nat) : U32 := UScalar.ofNatCore (x % 2 ^ 32) (Nat.mod_lt _ (by decide))

def w8 (x : Nat) : U8 := UScalar.ofNatCore (x % 2 ^ 8) (Nat.mod_lt _ (by decide))

def plainTraffic (total : Nat) : scenario.compile.TrafficKey where
  initial_delay_ns := w64 0
  interval_ns := w64 1
  packet_size_bytes := w64 500
  termination := .Bytes (w64 total)
  kind := .Tcp .Reno false

def vec {α : Type} (l : List α) : alloc.vec.Vec α :=
  if h : l.length ≤ 4294967295 then alloc.vec.Vec.from l (le_trans h usize_ge)
  else alloc.vec.Vec.from [] (by simp)

def rustAlgorithm : Nat → days_executor.image.CollectiveAlgorithm
  | 0 => .AllGather
  | 1 => .ReduceScatter
  | 2 => .RingAllReduce
  | 3 => .AllToAll
  | _ => .SendRecv

/-- The compiler key of a captured declaration. -/
def keyOf (g : Group) : Key where
  issue_order := w32 0
  algorithm := rustAlgorithm g.algorithm
  flow_count := w64 g.n
  sources := vec ((List.range g.n).map w64)
  sinks := vec []
  priority := w8 0
  traffic := plainTraffic g.total
  «name» := none
  after := none
  shape := if g.channels = [] then none else
    some (.Rings (vec (g.channels.map fun ring => vec (ring.map w32))))
  chunk := if g.algorithm = 3 ∨ g.uniform then .UniformFloor else .EqualRemainderLast
  rendezvous := none

/-- A captured all-to-all's uniform pair table; no pairs otherwise. -/
def pairsOf (g : Group) : List Nat := if g.algorithm = 3 then uniformPairs g.total g.n else []

/-- The facts each captured key's lowering theorem needs: the key's spec is the declaration's, the
key is admitted, and it is a ring, a uniform all-to-all or a send/recv without channels. -/
def Lowers (g : Group) : Prop :=
  let k := keyOf g
  CollectiveProof.specOf k (w64 g.total).val (pairsOf g) = specOf g ∧
    Admitted k (w64 g.total) ∧
    ((algOf k.algorithm).phases ≠ [] ∨
      (k.algorithm = .AllToAll ∧ scenario.compile.CollectiveKey.seeded k = .ok none ∧
        channelsOf k = [] ∧ 0 < k.flow_count.val) ∨
      (k.algorithm = .SendRecv ∧ channelsOf k = []))

theorem lowers_of (g : Group)
    (hspec : CollectiveProof.specOf (keyOf g) (w64 g.total).val (pairsOf g) = specOf g)
    (hadm : admits (specOf g)) (h1 : (keyOf g).flow_count.val ≤ 2 ^ 31)
    (h2 : (keyOf g).sources.length = (keyOf g).flow_count.val)
    (h3 : (channelsOf (keyOf g)).length ≤ 2 ^ 31)
    (h4 : (keyOf g).flow_count.val * (keyOf g).flow_count.val ≤ Usize.max)
    (h5 : (algOf (keyOf g).algorithm).phases ≠ [] ∨
      ((keyOf g).algorithm = .AllToAll ∧ scenario.compile.CollectiveKey.seeded (keyOf g) = .ok none ∧
        channelsOf (keyOf g) = [] ∧ 0 < (keyOf g).flow_count.val) ∨
      ((keyOf g).algorithm = .SendRecv ∧ channelsOf (keyOf g) = [])) : Lowers g :=
  ⟨hspec, admitted_of_admits _ _ _ rfl (hspec ▸ hadm) h1 h2 h3 h4, h5⟩

set_option maxRecDepth 100000 in
theorem lowers : ∀ g ∈ captured.groups, Lowers g := by
  intro g hg
  have hadm := (stages_match g hg).1
  have hsq : ∀ n : Nat, n ≤ 8 → n * n ≤ Usize.max := fun n hn => by
    have := usize_ge; have : n * n ≤ 64 := Nat.mul_le_mul hn hn |>.trans (by decide); omega
  simp only [captured, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · refine lowers_of _ rfl hadm (by decide) (by decide) (by decide) (hsq _ (by decide)) ?_
    simp (config := { decide := true }) [keyOf, rustAlgorithm, algOf, Algorithm.phases,
      scenario.compile.CollectiveKey.seeded, channelsOf, w64, UScalar.val]

/-- Each captured ring key lowers as `ring_lowers` states: `of` agrees with the spec, the count is
exact and `expand` appends the spec's stages, for every entry boundary and stamp. -/
theorem ring_instance (g : Group) (hg : g ∈ captured.groups)
    (hring : (algOf (keyOf g).algorithm).phases ≠ []) {E T0 T1 : Type}
    (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (EntriesInst : scenario.compile.stages.Entries T1 E) (entries : T1)
    (ent : Nat → core.result.Result CollectiveProof.Waits E)
    (hE : ∀ r : U32, r.val < (keyOf g).flow_count.val → EntriesInst.entry entries r = .ok (ent r.val)) (stamp : CollectiveProof.Stamp)
    (hstamp : stamp.group_size.val = (keyOf g).flow_count.val) (flows : alloc.vec.Vec CollectiveProof.Flow)
    (hcap : flows.val.length + (stages (specOf g)).length ≤ Usize.max) :
    ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst (keyOf g) matrices =
        .ok (.Ok layout) ∧
      ((stages (specOf g)).length ≤ U64.max →
        ∃ c, scenario.compile.stages.collective_stage_count (keyOf g) layout = .ok c ∧
          c.val = (stages (specOf g)).length) ∧
      ∃ res, scenario.compile.stages.expand EntriesInst flows ((keyOf g), layout, stamp) entries =
        .ok res ∧ Expands (keyOf g) (w64 g.total) [] stamp ent flows.val (vals res) := by
  have hspec := (lowers g hg).1
  have hp : pairsOf g = [] := by
    simp only [pairsOf]; split
    · rename_i h; exfalso; apply hring; simp [keyOf, h, rustAlgorithm, algOf, Algorithm.phases]
    · rfl
  rw [hp] at hspec
  rw [← hspec] at hcap ⊢
  exact ring_lowers MatricesInst matrices EntriesInst entries ent (keyOf g) (w64 g.total)
    (lowers g hg).2.1 hE hring stamp hstamp flows hcap

/-- Each captured uniform all-to-all key lowers as `uniform_lowers` states. -/
theorem uniform_instance (g : Group) (hg : g ∈ captured.groups)
    (ha : (keyOf g).algorithm = .AllToAll) {E T0 T1 : Type}
    (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (EntriesInst : scenario.compile.stages.Entries T1 E) (entries : T1)
    (ent : Nat → core.result.Result CollectiveProof.Waits E)
    (hE : ∀ r : U32, r.val < (keyOf g).flow_count.val → EntriesInst.entry entries r = .ok (ent r.val))
    (stamp : CollectiveProof.Stamp) (hstamp : stamp.group_size.val = (keyOf g).flow_count.val)
    (flows : alloc.vec.Vec CollectiveProof.Flow)
    (hcap : flows.val.length + (stages (CollectiveProof.specOf (keyOf g) (w64 g.total).val
      (uniformPairs (w64 g.total).val (keyOf g).flow_count.val))).length ≤ Usize.max) :
    ∃ layout, scenario.compile.stages.CollectiveLayout.of MatricesInst (keyOf g) matrices =
        .ok (.Ok layout) ∧
      ((stages (CollectiveProof.specOf (keyOf g) (w64 g.total).val
          (uniformPairs (w64 g.total).val (keyOf g).flow_count.val))).length ≤ U64.max →
        ∃ c, scenario.compile.stages.collective_stage_count (keyOf g) layout = .ok c ∧
          c.val = (stages (CollectiveProof.specOf (keyOf g) (w64 g.total).val
            (uniformPairs (w64 g.total).val (keyOf g).flow_count.val))).length) ∧
      ∃ res, scenario.compile.stages.expand EntriesInst flows ((keyOf g), layout, stamp) entries =
        .ok res ∧ Expands (keyOf g) (w64 g.total)
          (uniformPairs (w64 g.total).val (keyOf g).flow_count.val) stamp ent flows.val (vals res) := by
  obtain ⟨-, hadm, hcls⟩ := lowers g hg
  have hcls' : scenario.compile.CollectiveKey.seeded (keyOf g) = .ok none ∧ channelsOf (keyOf g) = [] ∧
      0 < (keyOf g).flow_count.val := by
    rcases hcls with h | ⟨-, h⟩ | ⟨h, -⟩
    · exfalso; apply h; rw [ha]; rfl
    · exact h
    · rw [ha] at h; cases h
  exact uniform_lowers MatricesInst matrices EntriesInst entries ent (keyOf g) (w64 g.total) hadm hE
    ha hcls'.1 hcls'.2.1 hcls'.2.2 stamp hstamp flows hcap

/-- Each captured send/recv key lowers as `send_recv_lowers` states. -/
theorem send_recv_instance (g : Group) (hg : g ∈ captured.groups)
    (ha : (keyOf g).algorithm = .SendRecv) {E T0 T1 : Type}
    (MatricesInst : scenario.compile.stages.Matrices T0) (matrices : T0)
    (EntriesInst : scenario.compile.stages.Entries T1 E) (entries : T1)
    (ent : Nat → core.result.Result CollectiveProof.Waits E)
    (hE : ∀ r : U32, r.val < (keyOf g).flow_count.val → EntriesInst.entry entries r = .ok (ent r.val))
    (stamp : CollectiveProof.Stamp) (hstamp : stamp.group_size.val = (keyOf g).flow_count.val)
    (flows : alloc.vec.Vec CollectiveProof.Flow)
    (hcap : flows.val.length + (stages (CollectiveProof.specOf (keyOf g) (w64 g.total).val [])).length ≤
      Usize.max) :
    scenario.compile.stages.CollectiveLayout.of MatricesInst (keyOf g) matrices =
        .ok (.Ok scenario.compile.stages.CollectiveLayout.IDENTITY) ∧
      ((stages (CollectiveProof.specOf (keyOf g) (w64 g.total).val [])).length ≤ U64.max →
        ∃ c, scenario.compile.stages.collective_stage_count (keyOf g)
          scenario.compile.stages.CollectiveLayout.IDENTITY = .ok c ∧
          c.val = (stages (CollectiveProof.specOf (keyOf g) (w64 g.total).val [])).length) ∧
      ∃ res, scenario.compile.stages.expand EntriesInst flows
          ((keyOf g), scenario.compile.stages.CollectiveLayout.IDENTITY, stamp) entries =
        .ok res ∧ Expands (keyOf g) (w64 g.total) [] stamp ent flows.val (vals res) := by
  obtain ⟨-, hadm, hcls⟩ := lowers g hg
  have hch : channelsOf (keyOf g) = [] := by
    rcases hcls with h | ⟨h, -⟩ | ⟨-, h⟩
    · exfalso; apply h; rw [ha]; rfl
    · rw [ha] at h; cases h
    · exact h
  exact send_recv_lowers MatricesInst matrices EntriesInst entries ent (keyOf g) (w64 g.total) hadm
    hE ha hch stamp hstamp flows hcap

/-! ## The declarations and the descriptors -/

/-- The spec declaration a captured declaration is (no seeded table in the fixture). -/
def declOf (d : Decl) : AdmissionSpec.Declaration :=
  ⟨algorithmOf d.algorithm, d.n, some d.total, d.sources, d.sinks, d.channels,
    d.chunk.map (fun | 0 => .equalRemainderLast | 1 => .uniformFloor | _ => .other), none⟩

/-- An all-to-all's uniform pair sizes, as the lowered groups use them. -/
def declPairs (d : Decl) : List Nat := if d.algorithm = 3 then uniformPairs d.total d.n else []

/-- Two spec collectives agree field by field. -/
def same (a b : Collective) : Bool :=
  a.algorithm == b.algorithm && a.n == b.n && a.total == b.total && a.chunk == b.chunk &&
    a.channels == b.channels && a.pairs == b.pairs

theorem same_eq {a b : Collective} (h : same a b = true) : a = b := by
  cases a; cases b; simp [same] at h; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; subst h1 h2 h3 h4 h5 h6; rfl

/-- Every declaration is admissible by the documented rules over the fixture's hosts, and the
collective it denotes is one whose lowered stages `stages_match` checks. -/
def DeclarationsMatch (c : Capture) : Prop :=
  ∀ d ∈ c.declarations, (declOf d).Admissible c.hosts ∧
    ∃ g ∈ c.groups, same ((declOf d).collective c.hosts (declPairs d)) (specOf g) = true

theorem declarations_denote : ∀ d ∈ captured.declarations,
    ∃ g ∈ captured.groups, same ((declOf d).collective captured.hosts (declPairs d)) (specOf g) = true := by
  decide

set_option maxRecDepth 100000 in
theorem declarations_admissible : ∀ d ∈ captured.declarations, (declOf d).Admissible captured.hosts := by
  intro d hd
  simp only [captured, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp [declOf, AdmissionSpec.Declaration.ranks, AdmissionSpec.Declaration.sinksOf,
    AdmissionSpec.Declaration.collective, AdmissionSpec.Declaration.policy, AdmissionSpec.ringNext,
    AdmissionSpec.rankOrder, algorithmOf, Algorithm.ring, Algorithm.phases,
    CollectiveSpec.message, Collective.c, Collective.rings, uniform]; try decide)

theorem declarations_match : DeclarationsMatch captured := fun d hd =>
  ⟨declarations_admissible d hd, declarations_denote d hd⟩

/-- Each host's node, as the image numbers them. -/
def nodeOf (c : Capture) (h : Nat) : Nat :=
  ((c.nodes.find? fun row => row.headD 0 = h).map fun row => row.getD 1 0).getD 0

/-- A captured descriptor row's flow: every flow of the fixture is a TCP flow or a compute stage,
so its feedback rides its data class. -/
def flowOfRow (row : List Nat) : DescriptorSpec.Flow :=
  ⟨row.getD 0 0, row.getD 1 0, row.getD 2 0, row.getD 3 0 == 1, .data⟩

def fieldsOfRow (row : List Nat) : DescriptorSpec.Fields :=
  ⟨row.getD 4 0, row.getD 5 0, row.getD 6 0, row.getD 7 0, row.getD 8 0⟩

/-- Every flow's descriptor is the spec's: identity `i` for flow `i`, its hosts' nodes, its
priority and its feedback class. -/
def DescriptorsMatch (c : Capture) : Prop :=
  DescriptorSpec.descriptors (nodeOf c) (c.descriptors.map flowOfRow) = c.descriptors.map fieldsOfRow

set_option maxRecDepth 100000 in
theorem descriptors_match : DescriptorsMatch captured := by
  unfold DescriptorsMatch; decide

/-- Everything the row's theorems say about the captured collectives: the spec's stages are the
lowered ones, each captured key is admitted, so the lowering theorems apply to it, every
declaration is admissible and denotes a lowered group, and every descriptor is the spec's. -/
def Realized (c : Capture) : Prop :=
  StagesMatch c ∧ (∀ g ∈ c.groups, Lowers g) ∧ DeclarationsMatch c ∧ DescriptorsMatch c

theorem applies : Realized captured := ⟨stages_match, lowers, declarations_match, descriptors_match⟩

end CollectiveWitness
