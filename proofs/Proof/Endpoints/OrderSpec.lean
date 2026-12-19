import LeanGuard.Days.EcmpEventLog

/-!
# Canonical declaration order

Rust `core::cmp::Ord`, “Derivable” and “Lexicographical comparison”,
https://github.com/rust-lang/rust/blob/739adecd444342128b4ef32cbbd8352856cb1651/library/core/src/cmp.rs#L828-L873
specifies comparison in field order for records and by discriminant then fields
for variants. The first unequal component determines the order. Boolean fields
use false before true (same source, lines 2357–2369).

## Differences from the standard

Days chooses the fields and their precedence. Explicit declarations start with
source and target. Sets start with member count, including zero, and compare
the pairing policy last. Duplicate and member ordinals are assigned after
declaration ordering. RoCE compares the full controller and reliability fields
even when a table stores those fields once for many declarations.

The executable reference is LeanGuard's `TrafficInputs.ordKey`, `Pairing.ordTag`
and `flowSetOrdKey` in
https://github.com/iqua/days/blob/db8dd73ac01df303f51c95f2fbe7ffff2c6e61b8/lean/LeanGuard/Days/EcmpEventLog.lean#L875-L897
and the adjacent declaration checks at lines 1061–1069.
-/

namespace FlowSpec

open LeanGuard.Days.MechanismEventLog.EcmpLog

structure SetKey where
  count : Nat
  priority : Nat
  traffic : TrafficInputs
  pairing : Pairing
  deriving DecidableEq, Repr

structure ExplicitKey where
  source : Nat
  target : Nat
  priority : Nat
  traffic : TrafficInputs
  deriving DecidableEq, Repr

def SetKey.words (s : SetKey) : List Nat :=
  [s.count, s.priority] ++ s.traffic.ordKey ++ [s.pairing.ordTag]

def ExplicitKey.words (e : ExplicitKey) : List Nat :=
  [e.source, e.target, e.priority] ++ e.traffic.ordKey

/-- Remove the three timing and size fields and the two termination words.
For RoCE the suffix includes the controller tag and the queue pair parameters. -/
def kindWords (k : TrafficKindInputs) : List Nat :=
  (TrafficInputs.ordKey ⟨0, 0, 0, .bytes 0, k⟩).drop 5

end FlowSpec
