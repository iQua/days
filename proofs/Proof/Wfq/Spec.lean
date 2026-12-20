import LeanGuard.Days.Semantics

/-!
# Weighted fair queueing at one Days switch egress

A. K. Parekh and R. G. Gallager, *A Generalized Processor Sharing Approach
to Flow Control in Integrated Services Networks: The Single-Node Case*,
IEEE/ACM Trans. Networking 1(3), 1993, [§III-A, p. 348](https://www.cse.iitb.ac.in/~varsha/allpapers/packet-scheduling/parekh-gallager.pdf#page=5).

* Equation (10) divides the work offered between fluid events by the sum
  of the backlogged sessions' weights. A session leaves that set at its
  last finish, independently of its physical departures.
* Equation (11) assigns start max(previous finish, virtual arrival time)
  and finish start + length / weight. PGPS transmits in increasing order
  of those finishes.

We use the executable LeanGuard definitions `Wfq.advance` (a sorted list
of fluid departures), `Wfq.enqueue`, `Wfq.least` and `Wfq.complete`.
Their nonnegative rationals use bits as the unit of work. The packet and
queue conventions below come from Days, `components/schedulers.mdx`
("Service sequence" and "Disciplines"), `verification/leanguard.mdx`
("Days WFQ and SP rows") and `internals/index.mdx` (checkpoint invariants).
For the priority gate see IEEE 802.1Qbb-2011 §8.6.8 and `Proof.Pfc.SwitchRole`.

## Differences from the standard

* A session is a class, flow ID modulo the nonempty positive weight vector.
  Elapsed work is elapsed nanoseconds times link bits/s divided by 10⁹.
  When no fluid session remains, unused work expires.
* Service is nonpreemptive. Selection omits paused priorities. Among
  equal finishes it respects arrival order, or the imported order at a cut.
  A ready event can name a different packet. Selection retains the winner's
  tag and leaves the clock and class counts unchanged until completion.
* Physical counts include the packet in service. The final completion zeros
  virtual time and its class finish. The first arrival after an idle gap
  clears every old class finish. Individual physical departures otherwise
  leave the fluid finish history intact.
* A checkpoint can contain earlier tags of a class whose last packet
  passed them at another priority. The import test below checks necessary
  evidence of bypass. It does not reconstruct a unique past.
* Admission precedes tagging. The host uses exact, unbounded fractions.
  Devices refuse this discipline. Full observations retain the selected
  packet followed by the remaining physical queue. The exported completion
  obtains its tag from the selection or the initial packet in service.
-/

namespace WfqSpec

open LeanGuard.Days.Semantics

abbrev Tags := Nat → Option Rat

/-- The clock and tag inventory of one port. IDs are physical payload
identities. Packet descriptors come from the owner's resident inventory. -/
structure Port where
  weights : List Nat
  clock : Wfq.State
  tags : Tags
  waiting : List Nat
  serving : Option Nat

def fresh (weights : List Nat) : Port :=
  ⟨weights, Wfq.initial weights.length, fun _ => none, [], none⟩

def Inventory (p : Port) : Prop :=
  (p.waiting ++ p.serving.toList).Nodup ∧
  ∀ id, (p.tags id).isSome = true ↔ id ∈ p.waiting ++ p.serving.toList

def Ordered (tags : Tags) (ids : List Nat) : Prop :=
  ids.Pairwise fun a b => (tags a).getD 0 ≤ (tags b).getD 0

/-- Insert after all earlier and equal stamps, as in LeanGuard's
`Scheduler.State.enqueue`. The actual tag inventory is total on waiters. -/
def rank (tags : Tags) (ids : List Nat) (finish : Rat) : Nat :=
  ids.findIdx fun id => finish < (tags id).getD 0

def put (tags : Tags) (id : Nat) (tag : Option Rat) : Tags :=
  fun k => if k = id then tag else tags k

/-- One arrival retained by queue admission. Returns both stamps as well
as the new port. The line number only locates a failed input. -/
def enqueue (p : Port) (rate now : Nat) (x : Packet) : Except String (Port × Rat × Rat) := do
  let (clock, start, finish) ← Wfq.enqueue 0 rate p.weights p.clock
    (packetClass x p.weights.length) x.sizeBytes now
  let waiting := p.waiting.insertIdx (rank p.tags p.waiting finish) x.id
  return ({ p with clock, waiting, tags := put p.tags x.id (some finish) }, start, finish)

/-- The first minimum by tag. An ordinal in the eligible subsequence
breaks ties exactly as the original order does. -/
def winner (tags : Tags) (eligible : List Nat) : Option Nat :=
  let packets := eligible.zipIdx.map fun (id, i) =>
    (⟨id, (tags id).getD 0, i⟩ : Wfq.Waiting)
  (Wfq.least packets).map Wfq.Waiting.payload

def select (p : Port) (eligible : Nat → Bool) : Port :=
  match winner p.tags (p.waiting.filter eligible) with
  | none => p
  | some id => { p with waiting := p.waiting.erase id, serving := some id }

/-- Nonpreemptive completion can retire only the packet in service. -/
def complete (p : Port) (rate now : Nat) (x : Packet) : Except String Port := do
  unless p.serving == some x.id do throw "unexpected completion"
  let clock ← Wfq.complete 0 rate p.weights p.clock (packetClass x p.weights.length) now
  return { p with clock, tags := put p.tags x.id none, serving := none }

/-- A descriptor in an initial or selection listing. -/
structure Listed where
  packet : Packet
  priority : Nat
  finish : Rat
  deriving DecidableEq, Repr

def listing (tags : Tags) (descriptor : Nat → Packet) (priority : Nat → Nat)
    (ids : List Nat) : List Listed :=
  ids.map fun id => ⟨descriptor id, priority id, (tags id).getD 0⟩

inductive Action
  | enqueue (priority : Nat) (start finish : Rat)
  | select (finish : Rat) (packets : List Listed) (paused : List Nat)
  | complete
  deriving DecidableEq, Repr

/-- Full observation at the parent event, before CSV encoding. -/
structure Observation where
  time : Nat
  phase : Nat
  origin : Nat
  sequenceNo : Nat
  node : Nat
  queue : Nat
  rate : Nat
  weights : List Nat
  packet : Packet
  action : Action
  after : Wfq.State
  deriving DecidableEq, Repr

/-- One imported resident relative to its class's last finish. The
validator has already bounded each tag by that finish. -/
structure Resident where
  classId : Nat
  priority : Nat
  older : Bool
  deriving DecidableEq, Repr

abbrev Mask := BitVec 8

def bit (priority : Nat) : Mask := 1#8 <<< priority

/-- A waiting maximum explains all earlier residents of its class.
Otherwise each older resident had to be bypassable, even if now resumed. -/
def skipped (busy : Option Resident) (waiting : List Resident) (c : Nat) : Mask :=
  if waiting.any (fun x => x.classId == c && !x.older) then 0
  else ((busy.toList ++ waiting).filter fun x => x.classId == c && x.older).foldl
    (fun mask x => mask ||| bit x.priority) 0

/-- A maximum in service needs no departure. Other nonempty masks each
require a departure and a route at some priority outside the mask. -/
def outstanding (busy : Option Resident) (c : Nat) (mask : Mask) : Mask :=
  if busy.any (fun x => x.classId == c && !x.older) then 0 else mask

inductive Refusal
  | uncontrolled (classId : Nat)
  | departures (required : Nat)
  deriving DecidableEq, Repr

def history (n : Nat) (busy : Option Resident) (waiting : List Resident)
    (controlled : Nat → Bool) (departures : Nat) : Except Refusal (Option (List Mask)) := do
  let classes := List.range n
  let masks := skipped busy waiting
  if let some c := classes.find? (fun c =>
      (List.range 8).any fun i => (masks c).getLsbD i && !controlled i) then
    throw (.uncontrolled c)
  let missing := classes.map fun c => outstanding busy c (masks c)
  let needed := (missing.filter (· != 0)).length
  if departures < needed then throw (.departures needed)
  return if needed = 0 then none else some missing

end WfqSpec
