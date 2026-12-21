import LeanGuard.Days.Collective.Recursive

/-! One chain per channel, starting at the declared rank. Only the root
uses the external gate. A relay needs the arrival of its own stripe. -/

namespace LeanGuard.Days.Collective.Broadcast

structure Edge where
  channel : Nat
  rank : Nat
  step : Nat
  deriving DecidableEq, Repr

structure Ring where
  order : Array Nat
  pos : Array Nat
  deriving Inhabited, DecidableEq

/-- An unfilled inverse slot marks a missing rank. Thus checking length
and every slot also rules out duplicates and out-of-range ranks. -/
def ofRing (xs : List Nat) : Ring :=
  let pos := xs.zipIdx.foldr (fun (r, i) (a : Array Nat) => a.setIfInBounds r i)
    (Array.replicate xs.length xs.length)
  ⟨xs.toArray, pos⟩

def Ring.valid (ring : Ring) (n : Nat) : Bool :=
  ring.order.size == n && ring.pos.all (· < n)

structure Layout where
  ranks : Nat
  total : Nat
  root : Nat
  rings : Array Ring
  deriving Inhabited, DecidableEq

def layout (n total root : Nat) (rings : List (List Nat)) : Layout :=
  ⟨n, total, root, (rings.map ofRing).toArray⟩

def decode (n total : Nat) : List (List Nat) → Option Layout
  | [root] :: rings =>
    some (layout n total root (if rings.isEmpty then [List.range n] else rings))
  | _ => none

/-- Canonical flow order skips the terminal rank: it receives but cannot send. -/
def ordinal (n terminal channel rank : Nat) :=
  channel * (n - 1) + rank - (if terminal < rank then 1 else 0)

/-- Replaying in hop order, all first sends use the same external gate.
The other sends depend only on the immediately preceding flow. -/
def matchesLog (root rank base count bytes : Nat) (entry : Option (Recursive.Waits Nat))
    (previous : Option Nat) (actual : Recursive.Waits Nat) : Bool :=
  match previous with
  | none =>
    let outside := fun id => id < base || base + count ≤ id
    rank == root && entry == some actual && actual.1.all outside && actual.2.1.all outside
  | some flow => actual == ([], [flow], bytes)

namespace Layout

def count (p : Layout) := p.rings.size * (p.ranks - 1)

def fits (p : Layout) : Bool :=
  p.root < p.ranks && p.ranks < 2^32 && 0 < p.rings.size && p.rings.size < 2^32 &&
  p.rings.size ≤ p.total && p.total < 2^64 && p.count < 2^32 &&
  p.rings.all (·.valid p.ranks)

def move (p : Layout) (k r delta : Nat) : Nat :=
  let ring := p.rings.getD k default
  let i := (ring.pos.getD r p.ranks + delta) % p.ranks
  ring.order.getD i i

def distance (p : Layout) (k r : Nat) : Nat :=
  let pos := (p.rings.getD k default).pos
  (pos.getD r p.ranks + p.ranks - pos.getD p.root p.ranks) % p.ranks

def target (p : Layout) (e : Edge) := p.move e.channel e.rank 1

def sent (p : Layout) (k r : Nat) : Option Edge :=
  if p.move k r 1 = p.root then none else some ⟨k, r, p.distance k r + 1⟩

def received (p : Layout) (k r : Nat) : Option Edge :=
  if r = p.root then none
  else some ⟨k, p.move k r (p.ranks - 1), p.distance k r⟩

def stages (p : Layout) : List Edge :=
  (List.range p.rings.size).flatMap fun k =>
    (List.range p.ranks).filterMap (p.sent k)

def sends (p : Layout) (r : Nat) : List Edge :=
  (List.range p.rings.size).filterMap fun k => p.sent k r

def receipts (p : Layout) (r : Nat) : List Edge :=
  (List.range p.rings.size).filterMap fun k => p.received k r

def chunk (p : Layout) (e : Edge) := chunkBounds p.total p.rings.size e.channel

def gate {α : Type} (p : Layout) (e : Edge) (key : Edge → α) (entry : Recursive.Waits α) :
    Recursive.Waits α :=
  match p.received e.channel e.rank with
  | none => entry
  | some prior => ([], [key prior], (p.chunk prior).2)

end Layout

end LeanGuard.Days.Collective.Broadcast
