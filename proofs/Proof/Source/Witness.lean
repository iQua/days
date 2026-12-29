import Proof.Source.Preserve

/-! `tests/source_witness.rs` captures the FIFO fixture with a 2,501-byte bound
(three 1,000-byte packets) and a 600 ns duration (packets at 0 and 300 ns).
Both sources meet the premises of `lowering_admitted` and start at
`SourceSpec.Constant.start`. Each step starts in a consistent state, and its
successor is `SourceSpec.Constant.emit`. -/

namespace SourceWitness

open SourceSpec

structure Run where
  params : List Nat
  steps : List (List Nat)
  deriving Repr, DecidableEq

structure Capture where
  stop : Nat
  constants : List Run
  deriving Repr, DecidableEq

def captured : Capture where
  stop := 100000
  constants := [
    ⟨[0, 500, 1000, 0, 2501], [[0, 0, 0, 0], [1, 1000, 0, 500], [2, 2000, 0, 1000],
      [3, 3000, 2, 1000]]⟩,
    ⟨[0, 300, 500, 1, 600], [[0, 0, 0, 0], [1, 500, 0, 300], [2, 1000, 2, 300]]⟩]

def status : Nat → Status
  | 0 => .scheduled
  | 1 => .blocked
  | 2 => .finished
  | _ => .stopped

def constantOf (p : List Nat) : Constant :=
  ⟨p[0]!, p[1]!, p[2]!, if p[3]! = 0 then .bytes p[4]! else .duration p[4]!⟩

def nextOf (s : List Nat) : Next := ⟨status s[2]!, s[3]!⟩

instance (c : Constant) (stop k b : Nat) (n : Next) : Decidable (c.Consistent stop k b n) := by
  unfold Constant.Consistent; cases n.status <;> infer_instance

/-- A constant step: a scheduled, consistent state, and its successor is the emission. -/
def constantStep (c : Constant) (stop : Nat) (s t : List Nat) : Bool :=
  decide (status s[2]! = .scheduled) &&
  decide (c.Consistent stop s[0]! s[1]! (nextOf s)) &&
  decide (c.emit stop s[0]! = ⟨t[0]!, t[1]!, nextOf t⟩)

/-- The packets a constant source sends in all, as `packet_count` counts them. -/
def count (p : List Nat) : Nat :=
  if p[4]! = 0 then 0 else 1 + (p[4]! - 1) / (if p[3]! = 0 then p[2]! else p[1]!)

/-- A lowered constant source: a positive interval and packet size, a duration end and byte
count within `u64` (the premises of `lowering_admitted`), and a first state with no emissions at
the specification's start. -/
def lowered (p : List Nat) (s : List Nat) : Bool :=
  decide (0 < p[1]! ∧ 0 < p[2]!) && decide (p[3]! = 0 ∨ p[0]! + p[4]! ≤ 2 ^ 64 - 1) &&
  decide (p[2]! * count p ≤ 2 ^ 64 - 1) &&
  decide (s[0]! = 0 ∧ s[1]! = 0 ∧ nextOf s = (constantOf p).start)

def pairs : List (List Nat) → List (List Nat × List Nat)
  | a :: b :: rest => (a, b) :: pairs (b :: rest)
  | _ => []

def Realized (c : Capture) : Prop :=
  (c.constants.all fun run => lowered run.params run.steps[0]! &&
    (pairs run.steps).all fun (s, t) => constantStep (constantOf run.params) c.stop s t) = true

theorem applies : Realized captured := by
  unfold Realized
  decide +kernel

end SourceWitness
