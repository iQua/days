import LeanGuard.Days.Collective.Recursive

/-! One NVLS stripe occupies one channel. At the head the gather slot
contains a compute timer. All other ranks send a contribution and wait
for the head's multicast. The timer charges sender serialization once. -/

namespace LeanGuard.Days.Collective.Nvls

open Recursive (Waits)

structure Layout where
  ranks : Nat
  total : Nat
  heads : Array Nat
  chunk : Nat
  reduceNs : Nat
  width : Nat
  deriving Inhabited, DecidableEq

def decode (ranks total width : Nat) : List (List Nat) → Option Layout
  | [heads, [chunk], [delay]] => some ⟨ranks, total, heads.toArray, chunk, delay, width⟩
  | _ => none

def timerId (gid j : Nat) := 2^62 + gid * 2^32 + j

def timerGroup (id : Nat) : Option Nat :=
  if 2^62 ≤ id && id < 2^63 then some ((id - 2^62) / 2^32) else none

/-- Both directions skip the head's own rank. -/
def step (head r : Nat) := if r < head then r + 1 else r

def peer (head i : Nat) := if i ≤ head then i - 1 else i

def distinct : List Nat → Std.HashSet Nat → Bool
  | [], _ => true
  | r :: rest, seen => !seen.contains r && distinct rest (seen.insert r)

def ceilDiv (a b : Nat) := (a + b - 1) / b

inductive Stage where
  | gather (j rank : Nat)
  | timer (j : Nat)
  | multicast (j rank : Nat)
  deriving DecidableEq, Repr

def Stage.stripe : Stage → Nat
  | .gather j _ | .timer j | .multicast j _ => j

def Stage.entry : Stage → Bool
  | .multicast .. => false
  | _ => true

namespace Layout

def full (p : Layout) := p.total / (p.heads.size * p.chunk) * p.heads.size

def remainder (p : Layout) := p.total - p.full * p.chunk

/-- The last round redistributes the remaining bytes in 16 KiB units. -/
def tail (p : Layout) :=
  min p.remainder (ceilDiv (ceilDiv p.remainder p.heads.size) 16384 * 16384)

def stripes (p : Layout) := p.full + ceilDiv p.remainder p.tail

def count (p : Layout) := p.stripes * (2 * p.ranks - 1)

def head (p : Layout) (j : Nat) := p.heads.getD (j % p.heads.size) 0

def bounds (p : Layout) (j : Nat) : Nat × Nat :=
  if j < p.full then (j * p.chunk, p.chunk)
  else
    let off := p.full * p.chunk + (j - p.full) * p.tail
    (off, min p.tail (p.total - off))

def duration (p : Layout) (rate j : Nat) :=
  let sharing := 1 + (p.stripes - 1 - j % p.heads.size) / p.heads.size
  p.reduceNs + ceilDiv (8000000000 * (sharing * (p.bounds j).2)) rate

def fits (p : Layout) : Bool :=
  2 ≤ p.ranks && p.ranks < 2^32 && 0 < p.total && p.total < 2^64 &&
    0 < p.heads.size && p.heads.size ≤ p.ranks && 0 < p.chunk && p.chunk < 2^64 &&
    0 < p.reduceNs && p.reduceNs < 2^64 && p.count < 2^32 &&
    distinct p.heads.toList ∅ && p.heads.all (· < p.ranks)

def placed (p : Layout) (hosts : Array Nat) : Bool :=
  0 < p.width && hosts.all (fun h => h / p.width == hosts.getD 0 0 / p.width) &&
    p.width + p.stripes ≤ 2^32

def source (p : Layout) : Stage → Nat
  | .gather _ r => r
  | .timer j | .multicast j _ => p.head j

def target (p : Layout) : Stage → Nat
  | .multicast _ r => r
  | .timer j | .gather j _ => p.head j

def ordinal (p : Layout) : Stage → Nat
  | .gather j r => j * p.ranks + r
  | .timer j => j * p.ranks + p.head j
  | .multicast j r =>
    p.stripes * p.ranks + j * (p.ranks - 1) + (step (p.head j) r - 1)

def peers (p : Layout) (j : Nat) :=
  (List.range p.ranks).filter (· != p.head j)

def returns (p : Layout) (j : Nat) := (p.peers j).map (Stage.multicast j)

def stages (p : Layout) : List Stage :=
  let js := List.range p.stripes
  (js.flatMap fun j => (List.range p.ranks).map fun r =>
    if r = p.head j then Stage.timer j else .gather j r) ++ js.flatMap p.returns

def sends (p : Layout) (r : Nat) : List Stage :=
  (List.range p.stripes).flatMap fun j => if r = p.head j then p.returns j else []

def receipts (p : Layout) (r : Nat) : List Stage :=
  (List.range p.stripes).filterMap fun j =>
    if r = p.head j then none else some (.multicast j r)

def gate {α : Type} (p : Layout) (s : Stage) (key : Stage → α) (entry : Waits α) : Waits α :=
  match s with
  | .gather .. => entry
  | .timer j =>
    (entry.1, entry.2.1 ++ (p.peers j).map (fun r => key (.gather j r)),
      entry.2.2 + (p.ranks - 1) * (p.bounds j).2)
  | .multicast j _ => ([key (.timer j)], [], 0)

/-- The raw progress log omits the groups table. Split off the part of
the join supplied by other groups. The internal IDs are in flow order. -/
def entry? (p : Layout) (s : Stage) (base : Nat) (actual : Waits Nat) : Option (Waits Nat) :=
  let own := fun id => base ≤ id && id < base + p.count
  let key := fun t => base + p.ordinal t
  match s with
  | .multicast j _ =>
    if actual == ([key (.timer j)], [], 0) then some ([],[],0) else none
  | _ =>
    let (inside, outside) := actual.2.1.partition own
    let need := p.gate s key ([],[],0)
    let extra := actual.2.2 - need.2.2
    if inside == need.2.1 && actual.1.all (fun k => !own k) &&
        actual.2.2 ≥ need.2.2 && outside.isEmpty == (extra == 0) then
      some (actual.1, outside, extra)
    else none

end Layout

end LeanGuard.Days.Collective.Nvls
