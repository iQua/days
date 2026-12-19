import LeanGuard.Days.Semantics
import Proof.Pfc.SwitchRole

/-!
# One round-robin service opportunity at a Days switch

* M. Shreedhar and G. Varghese, [Efficient Fair Queuing Using Deficit
  Round-Robin](https://web.stanford.edu/class/ee384x/EE384X/papers/DRR.pdf),
  IEEE/ACM Transactions on Networking 4(3), 1996, §III and Fig. 4.
  Each class receives byte quanta. A whole packet spends its size, unused
  bytes carry forward, and an empty class loses its remaining credit.
* S. M. Tabatabaee, J.-Y. Le Boudec and M. Boyer, [Interleaved Weighted
  Round-Robin](https://arxiv.org/pdf/2003.08372), §I, definition of
  **classical WRR**. A visit lets a queue send up to its positive integer
  weight in consecutive packets. Unused opportunities expire on departure
  from that queue.
* IEEE 802.1Qbb-2011 §8.6.8 and `Proof/Pfc/SwitchRole.lean` give the
  transmission gate. See `docs/content/docs/components/schedulers.mdx`,
  “Service sequence” and “Disciplines”, and `configuration/switches.mdx`
  for the Days conventions. LeanGuard's `Semantics.Drr.schedule` gives the
  minimum payable absolute visit by ceiling division of each shortfall.
  `Semantics.Wrr.schedule` enumerates at most two cycles of opportunities.
  Both use the first eligible packet of each class.

## Differences from the standard

* The classes are fixed in index order. A packet's scheduler class is its
  flow ID modulo the class count, independent of its PFC priority. The
  physical queue is shared and preserves arrival order. A PAUSE may hide
  the first member of a class while leaving another member eligible.
* Selection is nonpreemptive, one packet per ready event. The cursor stays
  on the winning class. A delayed wake token identifies the port only.
  With no eligible packets there is no visit and no service record.
* DRR grants at a wrap to every eligible class whose current head still
  costs more than its credit. An entirely paused class keeps its balance
  without a grant. Only physical drain cancels a residual balance.
  The initial quantum is floor(1500 × weight / minimum weight) bytes.
  Products and balances must fit 64 bits. The observation counts every
  skipped class, including empty and paused classes, in a 128-bit word.
* WRR charges one opportunity regardless of size. Skipping an ineligible
  class ends its visit. Packet counts can survive across service events
  and through a checkpoint. Full observations carry both counter vectors,
  the two cursors and the ordered eligible packets. They do not expose
  every paused waiter.
-/

namespace RoundSpec

open LeanGuard.Days.Semantics PfcControl.SwitchRole

inductive Kind where
  | drr
  | wrr
  deriving DecidableEq, Repr

/-- Shares are byte quanta for DRR and packet quotas for WRR. -/
structure State where
  kind : Kind
  shares : List Nat
  cursor : Nat
  counters : List Nat
  deriving DecidableEq, Repr

def fresh (kind : Kind) (shares : List Nat) : State :=
  ⟨kind, shares, 0, List.replicate shares.length 0⟩

/-- Configuration supplies nonempty positive weights. Multiplication
must fit before division, even if the final quotient would fit. -/
def quanta (weights : List Nat) : Option (List Nat) :=
  if weights.all (fun w => 1500 * w < 2^64) then
    some (weights.map (fun w => 1500 * w / weights.min?.getD 0))
  else none

def classOf (flow n : Nat) : Option Nat :=
  if n = 0 then none else some (flow % n)

def packet (t : Traffic) : Packet := ⟨t.payload, t.flow, t.bytes⟩

def offered (mask : Pfc.PauseMask) (waiting : List Traffic) : List Packet :=
  (contenders mask waiting).map (fun x => packet x.1)

structure Service where
  selected : Packet
  after : State
  skipped : Nat
  deriving DecidableEq, Repr

/-- `waiting` contains the whole physical queue, including the winner.
Only `eligible` competes. The line number labels a diagnostic. -/
def choose (s : State) (waiting eligible : List Packet) :
    Except String (Option Service) := do
  if eligible.isEmpty then return none
  match s.kind with
  | .drr =>
    let (p, i, credit, skips) ← Drr.schedule 0 s.shares s.counters s.cursor waiting eligible
    return some ⟨p, { s with cursor := i, counters := credit }, skips⟩
  | .wrr =>
    let (p, i, sent) ← Wrr.schedule 0 s.shares s.counters s.cursor eligible
    return some ⟨p, { s with cursor := i, counters := sent }, 0⟩

def ready (s : State) (mask : Pfc.PauseMask) (waiting : List Traffic) :=
  choose s (waiting.map packet) (offered mask waiting)

/-- A service has two positions. The eligible rank recovers the physical
slot, including its priority and predecessor link. Exactly that slot leaves. -/
def Removal (mask : Pfc.PauseMask) (waiting : List Traffic) (served : Service)
    (rank position : Nat) (t : Traffic) (remaining : List Nat) : Prop :=
  (contenders mask waiting)[rank]? = some (t, position) ∧
  waiting[position]? = some t ∧ packet t = served.selected ∧
  remaining = (waiting.map Traffic.payload).eraseIdx position

structure Row where
  key : DaysExecutor.EventKey
  node : Nat
  queue : Nat
  classes : Nat
  before : State
  eligible : List Packet
  selected : Nat
  cursor : Nat
  counters : List Nat
  skipped : Option Nat
  deriving DecidableEq, Repr

/-- A row records the state after physical drain. WRR has no scan column. -/
def observation (full : Bool) (key : DaysExecutor.EventKey) (node queue : Nat)
    (s : State) (eligible : List Packet) (result : Service) : Option Row :=
  if full then
    some ⟨key, node, queue, s.shares.length, s, eligible, result.selected.id,
      result.after.cursor, result.after.counters,
      if s.kind = .drr then some result.skipped else none⟩
  else none

end RoundSpec
