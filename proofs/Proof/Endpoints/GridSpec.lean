import Proof.Endpoints.Spec

/-!
# Structural traffic endpoints

GeDES, `Topology::InitializeFtNodeAndSwitch`, `BuildTopology` and `BuildTCPConnections`:
https://github.com/mobinets/GeDES/blob/1376c638a0ae66116430f953da137d0c536675ad/GeDES_code/code/c%2B%2B/src/components/topology.cc#L97-L109
https://github.com/mobinets/GeDES/blob/1376c638a0ae66116430f953da137d0c536675ad/GeDES_code/code/c%2B%2B/src/components/topology.cc#L603-L619
https://github.com/mobinets/GeDES/blob/1376c638a0ae66116430f953da137d0c536675ad/GeDES_code/code/c%2B%2B/src/components/topology.cc#L162-L180
With S access switches and H hosts per switch, node rH + o attaches at (r, o).
Connecting each first-half node to its peer SH/2 positions later preserves o
and moves r by S/2.

Hong, Caesar and Godfrey, "Finishing Flows Quickly with Preemptive Scheduling",
SIGCOMM 2012, §5.3, "Impact of Sending Pattern" (ii), and Fig. 4:
https://caesar.cs.illinois.edu/papers/pdq-sigcomm12.pdf#page=8
Stride(d) sends position x to (x + d) mod N. The paper uses both d = 1 and
d = N/2. Apply the former along a row and the latter down a column.

## Differences from the standard

* Days uses a nonempty uniform grid of configured attachments with unique host IDs.
  Rank switches with hosts in ascending switch ID order and rank hosts within
  each row in ascending host ID order. These coordinates allow sparse identities.
* SwitchOffsetHalf uses the GeDES peer in both directions on any even number
  of rows. SameSwitchNext cycles within each row of at least two hosts.
* A declaration selects a prefix in global host ID order. An empty request
  still requires a valid grid and policy. Neither policy uses randomness.

See Days `docs/content/docs/configuration/topology.mdx`, "Flow-set pairing",
and `lean/LeanGuard/Days/EcmpEventLog.lean`, `checkFlowSets`.
-/

namespace GridSpec

open EndpointSpec

/-- Attachment switch ID and host ID. -/
abbrev Entry := Nat × Nat

inductive Policy where
  | random
  | switchOffsetHalf
  | sameSwitchNext
  deriving DecidableEq

inductive Rejection where
  | empty
  | ragged
  | tooManySources (count hosts : Nat)
  | random
  | oddSwitches (switches : Nat)
  | tooFewOrdinals
  deriving DecidableEq

def Ranked (entries layout : List Entry) : Prop :=
  layout.Perm entries ∧
  layout.Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

/-- Each occupied switch owns exactly one complete row of the ranked layout. -/
structure Rectangle (layout : List Entry) (switches width : Nat) : Prop where
  rows : 0 < switches
  cols : 0 < width
  size : layout.length = switches * width
  ranks : ∀ (i j : Nat) (hi : i < layout.length) (hj : j < layout.length),
    layout[i].1 = layout[j].1 ↔ i / width = j / width

def refusal (policy : Policy) (k switches width : Nat) : Option Rejection :=
  if k > switches * width then some (.tooManySources k (switches * width))
  else match policy with
    | .random => some .random
    | .switchOffsetHalf => if switches % 2 = 0 then none else some (.oddSwitches switches)
    | .sameSwitchNext => if width < 2 then some .tooFewOrdinals else none

def Refused (entries : List Entry) (policy : Policy) (k : Nat) (why : Rejection) : Prop :=
  (entries = [] ∧ why = .empty) ∨
  ∃ layout, Ranked entries layout ∧ layout ≠ [] ∧
    ((why = .ragged ∧ ¬ ∃ s w, Rectangle layout s w) ∨
      ∃ s w, Rectangle layout s w ∧ refusal policy k s w = some why)

/-- Coordinates are (switch rank, ordinal), using row-major positions. -/
def Shift (policy : Policy) (s w i j : Nat) : Prop :=
  match policy with
  | .random => False
  | .switchOffsetHalf => j / w = (i / w + s / 2) % s ∧ j % w = i % w
  | .sameSwitchNext => j / w = i / w ∧ j % w = (i % w + 1) % w

structure Structural (entries : List Entry) (policy : Policy) (k : Nat) (pairs : List Pair) :
    Prop extends Batch (entries.map Prod.snd) k pairs where
  sources : (pairs.map Prod.fst).Nodup
  targets : (pairs.map Prod.snd).Nodup
  ordered : ∃ ids : List Nat, ids.Perm (entries.map Prod.snd) ∧ ids.Pairwise (· < ·) ∧
    pairs.map Prod.fst = ids.take k
  pattern : ∃ layout s w, Ranked entries layout ∧ Rectangle layout s w ∧
    refusal policy k s w = none ∧
    ∀ p ∈ pairs, ∃ i j, (layout.map Prod.snd)[i]? = some p.1 ∧
      (layout.map Prod.snd)[j]? = some p.2 ∧ Shift policy s w i j

end GridSpec
