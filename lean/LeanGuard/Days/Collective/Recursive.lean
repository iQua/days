import LeanGuard.Days.Collective.Semantics

/-! Recursive exchanges in the collective declaration and progress checkers.
The single channel uses a bit-reversed buffer. A scatter sends the sibling
interval and a gather sends the retained interval. -/

namespace LeanGuard.Days.Collective.Recursive

def count (a : Algorithm) (n : Nat) := a.phases * n * n.log2

def fits (a : Algorithm) (n bytes : Nat) : Bool :=
  a.isRecursive && 0 < n && n ≤ maxU32 && n == 2 ^ n.log2 &&
    0 < bytes && bytes ≤ maxU64 && bytes % n == 0 && count a n ≤ maxU32

structure Edge where
  phase : Phase
  rank : Nat
  step : Nat
  deriving DecidableEq, Repr

/-- The stage order in the flow table, ignoring the preceding groups. -/
def stages (a : Algorithm) (n : Nat) : List Edge :=
  let phases := if a.phases == 2 then [.reduceScatter, .allGather] else [a.firstPhase]
  phases.flatMap fun phase =>
    (List.range n).flatMap fun rank =>
      (List.range n.log2).map fun i => ⟨phase, rank, i + 1⟩

def Edge.ordinal (e : Edge) (a : Algorithm) (n : Nat) : Nat :=
  let before := if e.phase == a.firstPhase then 0 else n
  (before + e.rank) * n.log2 + (e.step - 1)

def Edge.level (e : Edge) (n : Nat) : Nat :=
  if e.phase == .allGather then n.log2 - e.step else e.step - 1

def Edge.peer (e : Edge) (n : Nat) : Nat := e.rank ^^^ 2 ^ e.level n

/-- Only the low bits of the rank decide which interval it currently holds. -/
def interval : Nat → Nat → Nat
  | 0, _ => 0
  | bits + 1, rank => 2 * interval bits rank + (rank >>> bits) % 2

def Edge.chunk (e : Edge) (n total : Nat) : Nat × Nat :=
  let level := e.level n
  let bytes := total / (2 * 2 ^ level)
  let own := interval (level + 1) e.rank
  let sent := if e.phase == .allGather then own else own ^^^ 1
  (sent * bytes, bytes)

def Edge.previous (e : Edge) (a : Algorithm) (n : Nat) : Option Edge :=
  if e.step > 1 then some { e with step := e.step - 1 }
  else if a == .recursiveAllReduce && e.phase == .allGather then
    some ⟨.reduceScatter, e.rank, n.log2⟩
  else none

/-- Both local completion and inbound delivery of this exchange are needed.
The previous payload generally differs from that of the step it releases. -/
def Edge.completion (e : Edge) (n total : Nat) : Edge × Edge × Nat :=
  (e, { e with rank := e.peer n }, (e.chunk n total).2)

def last (a : Algorithm) (n total rank : Nat) : Option (Edge × Edge × Nat) :=
  if n.log2 == 0 then none
  else some ((Edge.mk a.lastPhase rank n.log2).completion n total)

abbrev Waits (α : Type) := List α × List α × Nat

def Edge.gate {α : Type} (e : Edge) (a : Algorithm) (n total : Nat)
    (key : Edge → α) (entry : Waits α) : Waits α :=
  match e.previous a n with
  | none => entry
  | some prior =>
    let (sent, incoming, bytes) := prior.completion n total
    ([key sent], [key incoming], bytes)

/-- A complete release trace omits ungated first sends. The canonical flow
interval still identifies their IDs. Without declarations, a first send may
name only external waits, and the log must include a cause for its gate. -/
def Edge.matchesLog (e : Edge) (a : Algorithm) (n total flow : Nat) (waits : Waits Nat) : Bool :=
  let idx := e.ordinal a n
  let base := flow - idx
  let stop := base + count a n
  let outside := fun id => id < base || stop ≤ id
  idx ≤ flow && stop ≤ maxU64 + 1 &&
    match e.previous a n with
    | none =>
      let (acks, incoming, bytes) := waits
      !(acks.isEmpty && incoming.isEmpty) && acks.all outside && incoming.all outside &&
        incoming.isEmpty == (bytes == 0)
    | some _ => waits == e.gate a n total (fun x => base + x.ordinal a n) waits

end LeanGuard.Days.Collective.Recursive
