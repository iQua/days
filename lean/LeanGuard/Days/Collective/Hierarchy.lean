import LeanGuard.Days.Collective.Recursive

/-! A local scatter, one all-reduce per rail, then a local gather. Reuse the
phase, rank and step coordinates of a recursive exchange. The incoming rank
is now the previous rank on a ring, not necessarily the outgoing target. -/

namespace LeanGuard.Days.Collective.Hierarchy

open Recursive (Edge Waits)

structure Layout where
  stride : Nat
  localRanks : Nat
  servers : Nat
  total : Nat
  deriving Inhabited, DecidableEq

def decode (channel ranks total : Nat) : Layout :=
  let g := channel % 65536
  ⟨channel / 65536, g, ranks / g, total⟩

namespace Layout

def channel (p : Layout) := p.stride * 65536 + p.localRanks

def ranks (p : Layout) := p.localRanks * p.servers

def steps (p : Layout) := (p.localRanks - 1) + (p.servers - 1)

def count (p : Layout) := 2 * p.ranks * p.steps

def fits (p : Layout) (n : Nat) : Bool :=
  0 < p.localRanks && p.localRanks ≤ p.stride && p.stride ≤ maxU16 &&
  0 < p.servers && p.ranks == n && n ≤ maxU32 &&
  0 < p.total && p.total ≤ maxU64 && p.total % n == 0 && p.count ≤ maxU32

/-- Each row is one physical server. Columns must reproduce the first row's
ordered subset of rails, including when there are gaps between servers. -/
def placement (p : Layout) (hosts : Array Nat) : Bool :=
  let host := fun i : Nat => hosts[i]?.getD 0
  (List.range hosts.size).all fun i =>
    (i == 0 || host (i-1) < host i) &&
    host i / p.stride == host (i - i % p.localRanks) / p.stride &&
    host i % p.stride == host (i % p.localRanks) % p.stride

def stages (p : Layout) : List Edge :=
  [Phase.reduceScatter, .allGather].flatMap fun phase =>
    (List.range p.ranks).flatMap fun rank =>
      (List.range p.steps).map fun i => ⟨phase, rank, i + 1⟩

def ordinal (p : Layout) (e : Edge) :=
  let before := if e.phase == .allGather then p.ranks else 0
  (before + e.rank) * p.steps + (e.step - 1)

def rail (p : Layout) (e : Edge) : Bool :=
  if e.phase == .allGather then e.step < p.servers else p.localRanks ≤ e.step

def width (p : Layout) (e : Edge) :=
  if p.rail e then p.servers else p.localRanks

def coord (p : Layout) (e : Edge) :=
  if p.rail e then e.rank / p.localRanks else e.rank % p.localRanks

def rotate (p : Layout) (e : Edge) (delta : Nat) :=
  let j := (p.coord e + delta) % p.width e
  if p.rail e then j * p.localRanks + e.rank % p.localRanks
  else e.rank / p.localRanks * p.localRanks + j

def target (p : Layout) (e : Edge) := p.rotate e 1

def incoming (p : Layout) (e : Edge) : Edge :=
  { e with rank := p.rotate e (p.width e - 1) }

/-- Number the steps within the current dimension. The first gather sends
this rank's own block. The first scatter sends its predecessor's block. -/
def chunk (p : Layout) (e : Edge) : Nat × Nat :=
  let gather := e.phase == .allGather
  let skipped := if gather then
      if p.rail e then 0 else p.servers - 1
    else if p.rail e then p.localRanks - 1 else 0
  let step := e.step - skipped
  let owner := (p.coord e + p.width e + gather.toNat - step) % p.width e
  if p.rail e then
    let bytes := p.total / p.ranks
    ((e.rank % p.localRanks * p.servers + owner) * bytes, bytes)
  else
    let bytes := p.total / p.localRanks
    (owner * bytes, bytes)

def previous (p : Layout) (e : Edge) : Option Edge :=
  if e.step > 1 then some { e with step := e.step - 1 }
  else if e.phase == .allGather then some ⟨.reduceScatter, e.rank, p.steps⟩
  else none

/-- Both the incoming rank and the required bytes are determined by the
completed dimension, including at either local/rail boundary. -/
def completion (p : Layout) (e : Edge) : Edge × Edge × Nat :=
  let delivery := p.incoming e
  (e, delivery, (p.chunk delivery).2)

def last (p : Layout) (rank : Nat) : Option (Edge × Edge × Nat) :=
  if p.steps == 0 then none else some (p.completion ⟨.allGather, rank, p.steps⟩)

def gate {α : Type} (p : Layout) (e : Edge) (key : Edge → α) (entry : Waits α) : Waits α :=
  match p.previous e with
  | none => entry
  | some prior =>
    let (sent, delivery, bytes) := p.completion prior
    ([key sent], [key delivery], bytes)

def matchesLog (p : Layout) (e : Edge) (flow : Nat) (waits : Waits Nat) : Bool :=
  let idx := p.ordinal e
  let base := flow - idx
  let stop := base + p.count
  let outside := fun id => id < base || stop ≤ id
  idx ≤ flow && stop ≤ maxU64 + 1 &&
    match p.previous e with
    | none =>
      let (acks, incoming, bytes) := waits
      !(acks.isEmpty && incoming.isEmpty) && acks.all outside && incoming.all outside &&
        incoming.isEmpty == (bytes == 0)
    | some _ => waits == p.gate e (fun x => base + p.ordinal x) waits

end Layout

end LeanGuard.Days.Collective.Hierarchy
