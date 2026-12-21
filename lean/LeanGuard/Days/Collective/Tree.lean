import LeanGuard.Days.Collective.Semantics

/-! Rebuild the two complementary trees from node boundaries. Each node's
first rank connects to the other nodes. Local ranks form chains in rank order.
The progress log has no server labels, but its downward notifications identify
all local edges. The full witness gets the labels from the rail profile. -/

namespace LeanGuard.Days.Collective.Tree

def fits (n channels total : Nat) : Bool :=
  2 ≤ n && n ≤ maxU32 && 2 ≤ channels && channels % 2 == 0 && channels ≤ total &&
    2 * (n - 1) * channels ≤ maxU32

/-- A root is its own parent. Contract the even labels onto the smaller
binary tree. Odd labels attach to the adjacent even parent. -/
private def binaryParent (n r : Nat) : Nat :=
  if r = 0 then 0
  else if r % 2 == 0 then 2 * binaryParent ((n + 1) / 2) (r / 2)
  else if r % 4 == 1 && r + 1 < n then r + 1 else r - 1
termination_by r

private def nodeParent (n ch j : Nat) : Nat :=
  if ch == 0 then binaryParent n j
  else if n % 2 == 0 then n - 1 - binaryParent n (n - 1 - j)
  else (binaryParent n ((j + n - 1) % n) + 1) % n

structure Branch where
  parent : Nat
  children : List Nat := []
deriving Inhabited

structure Layout where
  channels : Nat := 0
  pair : Array (Array Branch) := #[]
deriving Inhabited

/-- The caller marks rank zero and the first rank of each subsequent node. -/
def build (starts : Array Bool) (channels : Nat) : Layout := Id.run do
  let n := starts.size
  let heads := (Array.range n).filter fun r => starts[r]!
  let mut pair := #[]
  for ch in [0:2] do
    let mut branches : Array Branch := #[]
    let mut node := 0
    for r in [0:n] do
      if starts[r]! then
        branches := branches.push { parent := heads[nodeParent heads.size ch node]! }
        node := node + 1
      else
        branches := branches.push { parent := r - 1 }
    for r in [0:n] do
      let parent := branches[r]!.parent
      if r != parent then
        branches := branches.modify parent fun b => { b with children := r :: b.children }
    pair := pair.push branches
  return ⟨channels, pair⟩

/-- Each server occupies a single run of ranks. -/
def ofServers (servers : Array Nat) (channels : Nat) : Option Layout := do
  let mut seen : Std.HashSet Nat := ∅
  let mut starts := #[]
  for r in [0:servers.size] do
    let server := servers[r]!
    let head := r == 0 || servers[r - 1]! != server
    if head then
      guard (!seen.contains server)
      seen := seen.insert server
    starts := starts.push head
  return build starts channels

def Layout.atRank (t : Layout) (ch r : Nat) : Branch :=
  t.pair[ch % 2]![r]!

structure Edge where
  phase : Phase
  channel : Nat
  source : Nat
  target : Nat
deriving DecidableEq, Hashable, Repr

def Edge.step (e : Edge) (n : Nat) : Nat := (e.target + n - e.source) % n

/-- Exactly the sends whose completion is local to rank r on this stripe. -/
def Layout.sends (t : Layout) (ch r : Nat) : List Edge :=
  let b := t.atRank ch r
  let down := b.children.map fun c => Edge.mk .broadcast ch r c
  if b.parent == r then down else ⟨.reduce, ch, r, b.parent⟩ :: down

/-- The only inbound exit wait is delivery of the result from the parent. -/
def Layout.delivery (t : Layout) (ch r : Nat) : Option Edge :=
  let p := (t.atRank ch r).parent
  if p == r then none else some ⟨.broadcast, ch, p, r⟩

/-- Reductions and root broadcasts also need the rank's entry predecessors.
An intermediate broadcast only waits for delivery from the parent. -/
def Layout.waits (t : Layout) (e : Edge) : Bool × List Edge :=
  let b := t.atRank e.channel e.source
  if e.phase == .broadcast && b.parent != e.source then
    (false, [⟨.broadcast, e.channel, b.parent, e.source⟩])
  else
    (true, b.children.map fun c => ⟨.reduce, e.channel, c, e.source⟩)

/-- Flow order is phase, channel, source, then cyclic distance. A rank
has at most three children. Only a sibling list needs sorting. -/
def Layout.order (t : Layout) (n : Nat) : Array Edge := Id.run do
  let mut up := #[]
  let mut down := #[]
  for ch in [0:t.channels] do
    for r in [0:n] do
      let sorted := (t.sends ch r).mergeSort fun a b => a.step n ≤ b.step n
      for e in sorted do
        if e.phase == .reduce then up := up.push e
        else down := down.push e
  return up ++ down

end LeanGuard.Days.Collective.Tree
