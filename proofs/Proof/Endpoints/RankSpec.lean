import Std

/-!
# Canonical queue-pair keys

PostgreSQL 18 §9.22, Table 9.67, `dense_rank` and its definition of peers
(https://www.postgresql.org/docs/18/functions-window.html) assign successive
ranks to distinct ordering keys. Each key has as many earlier peer groups
as there are distinct keys strictly below it.

Rust std, `Ord`, “Derivable” and “Lexicographical comparison”
(https://doc.rust-lang.org/std/cmp/trait.Ord.html#derivable) define field
and variant order. The library contracts for a sorted sequence are
`Vec::dedup` (https://doc.rust-lang.org/std/vec/struct.Vec.html#method.dedup)
and slice `binary_search`
(https://doc.rust-lang.org/std/primitive.slice.html#method.binary_search).

## Differences from the standard

* Days numbers keys from zero. One scenario shares a table across explicit
  flows, flow sets (including empty declarations) and collectives. Peers have
  identical queue-pair settings, including the control mode, feedback class,
  reliability and window parameters. See `docs/content/docs/configuration/flows.mdx`,
  “RoCE queue pairs” and “Without congestion control”, and
  `lean/LeanGuard/Days/EcmpEventLog.lean`, `TrafficInputs.ordKey`.
* During input collection an existing key retains its slot. A new key extends
  the table without invalidating earlier references. Canonicalization replaces
  each slot by its dense rank. It preserves declaration order and all other
  fields. The semantic key is independent of its table position.
-/

namespace RankSpec

variable {α δ : Type}

/-- Interning returns a usable slot and leaves all prior references valid. -/
structure Interned (before : List α) (key : α) (after : List α) (slot : Nat) : Prop where
  lookup : after[slot]? = some key
  preserves : ∀ (i : Nat) k, before[i]? = some k → after[i]? = some k
  existing : key ∈ before → after = before
  fresh : key ∉ before → after = before ++ [key]

/-- Exactly one representative of each key in strictly increasing order. -/
structure Canonical (words : α → List Nat) (recorded sorted : List α) : Prop where
  ordered : sorted.Pairwise (fun a b => words a < words b)
  same : ∀ k, k ∈ sorted ↔ k ∈ recorded

/-- Count strictly earlier peer groups in the canonical table. -/
def denseRank (words : α → List Nat) (sorted : List α) (key : α) : Nat :=
  (sorted.filter fun k => decide (words k < words key)).length

/-- Every recorded index resolves to the same key through its new rank. -/
structure Ranking (words : α → List Nat) (recorded sorted : List α) (ranks : List Nat) : Prop
    extends Canonical words recorded sorted where
  count : ranks.length = recorded.length
  lookup : ∀ (i : Nat) k, recorded[i]? = some k →
    ∃ j : Nat, ranks[i]? = some j ∧ sorted[j]? = some k ∧ j = denseRank words sorted k

/-- Only RoCE traffic refers to the table. -/
def Valid (slot : δ → Option Nat) (table : List α) (decls : List δ) : Prop :=
  ∀ d ∈ decls, ∀ i, slot d = some i → i < table.length

/-- `fields` erases only the RoCE slot. Both list equalities are positional,
including repeated declarations and traffic that uses no slot. -/
structure Rewritten (slot : δ → Option Nat) (fields : δ → δ)
    (ranks : List Nat) (before after : List δ) : Prop where
  preserved : after.map fields = before.map fields
  remapped : after.map slot = before.map fun d => (slot d).bind fun i => ranks[i]?

end RankSpec
