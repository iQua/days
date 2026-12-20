import Proof.Collective.Lowering

/-! CI lowers `tests/fixtures/collective_witness.toml` and compares every collective's
declaration and lowered stages with this instance: their positions, targets, chunks and
in-collective predecessors equal the spec's stages, and the spec's admission holds. -/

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

structure Capture where
  groups : List Group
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
  | .previous own inb b =>
    [1, phaseCode own.phase, own.rank, own.step, phaseCode inb.phase, inb.rank, inb.step, b]

/-- Every captured collective satisfies the spec's admission rules, within the documented
limits, and its lowered stages are the spec's. -/
def Realized (c : Capture) : Prop :=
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

set_option maxRecDepth 100000 in
theorem applies : Realized captured := by
  unfold Realized admits orders; decide

end CollectiveWitness
