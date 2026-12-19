import Std

/-!
# Random traffic endpoints

Hong, Caesar and Godfrey, "Finishing Flows Quickly with Preemptive Scheduling",
SIGCOMM 2012, §5.3, "Impact of Sending Pattern", (ii) and Fig. 4
(https://conferences.sigcomm.org/sigcomm/2012/paper/sigcomm/p127.pdf#page=8).
In Stride(i), position x sends to
(x + i) mod N. We use the half-network stride. The two columns below are the
host order and its cyclic left rotation.

rand 0.10.5, `seq::SliceRandom::shuffle` and `seq::index::sample` specify a
permutation and distinct in-range indices, respectively.
https://github.com/rust-random/rand/blob/8833a502d339ae0a6a2be6272d5404a5b6eb8d54/src/seq/slice.rs#L403-L421
https://github.com/rust-random/rand/blob/8833a502d339ae0a6a2be6272d5404a5b6eb8d54/src/seq/index.rs#L217-L240

## Differences from the standard

* Days uses configured host identities. The compiler requires unique identities.
  A uniform grid needs room for the hosts and a switch port in the u32 port
  space. Every random declaration requires at least two hosts.
* With multiple hosts on a switch, Days first permutes the hosts, rounds N/2
  down and takes a requested prefix of the full stride pattern. The rotation
  uses all N hosts even for short prefixes. An empty prefix still uses one
  shuffle. No source can be used twice in that declaration.
* With one host per switch, Days takes a fresh two-position sample per member.
  Reuse across members is allowed. An empty set takes no samples.
* Random sets share the generator state. The contract ranges over all allowed
  draws, with no distribution, seed expansion or shuffle algorithm in scope.

See also `docs/content/docs/configuration/flows.mdx`, "Random sets", and
`lean/LeanGuard/Days/EcmpEventLog.lean`, "Differences from the standard" for
the Days conventions.
-/

namespace EndpointSpec

abbrev Pair := Nat × Nat

def gridFits (switches perSwitch : Nat) : Prop :=
  switches * perSwitch + 1 ≤ 2 ^ 32 - 1

inductive Rejection where
  | tooFewHosts
  | tooManySources
  deriving DecidableEq

def refusal (hosts members : Nat) (distinct : Bool) : Option Rejection :=
  if hosts < 2 then some .tooFewHosts
  else if distinct && members > hosts then some .tooManySources
  else none

structure Batch (hosts : List Nat) (members : Nat) (pairs : List Pair) : Prop where
  count : pairs.length = members
  valid : ∀ p ∈ pairs, p.1 ∈ hosts ∧ p.2 ∈ hosts ∧ p.1 ≠ p.2

def stride (order : List Nat) (members : Nat) : List Pair :=
  let half := order.length / 2
  (order.zip (order.drop half ++ order.take half)).take members

structure Distinct (hosts order : List Nat) (members : Nat) (pairs : List Pair) : Prop
    extends Batch hosts members pairs where
  shuffled : order.Perm hosts
  pattern : pairs = stride order members
  sources : (pairs.map Prod.fst).Nodup
  targets : (pairs.map Prod.snd).Nodup

/-- One transition of the supplied draw relation per pair, in declaration order. -/
inductive Samples {State : Type} (draw : State → Nat → Nat → Nat → State → Prop)
    (hosts : List Nat) : State → List Pair → State → Prop where
  | empty {s} : Samples draw hosts s [] s
  | next {s t u i j src dst pairs} :
      draw s hosts.length i j t → hosts[i]? = some src → hosts[j]? = some dst →
      Samples draw hosts t pairs u → Samples draw hosts s ((src, dst) :: pairs) u

end EndpointSpec
