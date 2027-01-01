import Proof.Stage.OrderSpec

/-!
# Admitted stage tables and one release batch

The Chakra parent relation, ASTRA-sim feeder and workload issue rule and
MPI 4.1 §6.1 are cited with revisions in `Proof.Stage.Spec`. The Days rules
are in `docs/content/docs/workloads/collectives.mdx` (“Stages”),
`workloads/order.mdx` (“What waits for what”) and `reference/transitions.mdx`
(“collective.csv”), the host table contract in
`executor/src/image.rs` and the per-event order of
`LeanGuard.Days.CollectiveEventLog`.

## Differences from the standard

* A host can omit an empty table. Otherwise stage slots line up with the
  generators. Stream zero is implicit and explicit bindings are a strictly
  ordered partial map over existing operations.
* Joins store distinct ordered parents. On import, local completions and
  the prefix of each inbound transfer count towards the very same wait.
  The parent must be local or deliver to this host, respectively.
* Issue is local, in table order. Each release spends one matching cause.
  The Full trace numbers releases before unused causes, starting from zero
  on each parent event. The child list preserves each opening's own order.
* A released queue pair has its first tick at the release, with its
  reserved token. The tick takes it to the card of its host, which lets
  its waiting senders send in turn (`LeanGuard.Days.Turn`).
-/

namespace StageSpec

def TableShape (generators slots : Nat) (occupied : Bool) : Prop :=
  slots = 0 ∨ (slots = generators ∧ occupied = true)

inductive Operation
  | collective (id : Nat)
  | compute (id : Nat)
  deriving DecidableEq

def Before : Operation → Operation → Prop
  | .collective a, .collective b | .compute a, .compute b => a < b
  | .collective _, .compute _ => True
  | .compute _, .collective _ => False

def Bindings (existsOp : Operation → Prop) (xs : List (Operation × Nat)) : Prop :=
  xs.Pairwise (fun x y => Before x.1 y.1) ∧ ∀ x ∈ xs, x.2 ≠ 0 ∧ existsOp x.1

def Join (count : Nat) (parents : List Nat) : Prop :=
  2 ≤ count ∧ parents.length = count ∧ parents.Pairwise (· < ·)

structure Local where
  flow : Nat
  source : Option Nat
  stage : Bool
  finished : Bool

structure Inbound where
  target : Option Nat
  collective : Bool
  bytes : Option Nat
  prefixBytes : Option Nat

def Local.Valid (flow host : Nat) (p : Local) : Prop :=
  p.stage = true ∧ p.flow ≠ flow ∧ p.source = some host

def Inbound.Valid (host : Nat) (p : Inbound) (size delivered : Nat) : Prop :=
  p.collective = true ∧ p.target = some host ∧
  p.bytes = some size ∧ p.prefixBytes = some delivered

def Totals (localBits : List Bool) (transfers : List (Nat × Nat))
    (required current : Counts) (activated : Bool) : Prop :=
  required = ⟨localBits.length, (transfers.map Prod.fst).sum⟩ ∧
  current = ⟨(localBits.map Bool.toNat).sum, (transfers.map Prod.snd).sum⟩ ∧
  activated = ready required current

/-- Removing a cause leaves every other occurrence in its original order. -/
def Spent {α : Type} (c : α) (pending remaining : List α) : Prop :=
  ∃ left right, pending = left ++ c :: right ∧ remaining = left ++ right

structure Release (α β : Type) where
  cause : α
  children : List β

def rows {α β : Type} (rs : List (Release α β)) (rest : List α) : List (α × Bool) :=
  rs.map (fun r => (r.cause, true)) ++ rest.map (fun c => (c, false))

def batch {α β : Type} (rs : List (Release α β)) (rest : List α)
    (first : Nat) (full : Bool) : List ((α × Bool) × Nat) × List β :=
  (if full then (rows rs rest).zipIdx first else [], rs.flatMap Release.children)

def Paced (now host reserved anchor : Nat) (armed : Bool)
    (departure token target tick payload : Nat) : Prop :=
  anchor = now ∧ armed = true ∧ departure = now ∧ token = reserved ∧
  target = host ∧ tick = now ∧ payload = reserved

end StageSpec
