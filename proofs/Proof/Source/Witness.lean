import Proof.Source.Preserve
import Proof.Source.Bucket

/-! CI runs the FIFO fixture with a 2,501-byte bound (three 1,000-byte packets) and a 600 ns
duration (packets at 0 and 300 ns; the one due at the exclusive end, 600 ns, is not sent), and
the standalone rational rate source of `tests/leanguard_capture_transport.rs` (10/3 Gbit/s,
1,000 ns ticks, 1,250 bytes, stop 3,000 ns). `tests/source_witness.rs` compares every distinct
generator state of both runs with this instance. Each lowered constant source meets the premises
of `lowering_admitted` and starts as `SourceSpec.Constant.start`; each constant state is
consistent and its successor is `SourceSpec.Constant.emit`; each rate state's successor is the
specification's tick from the bucket its credit represents, with the next emission of
`Rate.after`. -/

namespace SourceWitness

open SourceSpec

structure Run where
  params : List Nat
  steps : List (List Nat)
  deriving Repr, DecidableEq

structure Capture where
  stop : Nat
  rateStop : Nat
  constants : List Run
  rate : Run
  deriving Repr, DecidableEq

def captured : Capture where
  stop := 100000
  rateStop := 3000
  constants := [
    ⟨[0, 500, 1000, 0, 2501], [[0, 0, 0, 0], [1, 1000, 0, 500], [2, 2000, 0, 1000],
      [3, 3000, 2, 1000]]⟩,
    ⟨[0, 300, 500, 1, 600], [[0, 0, 0, 0], [1, 500, 0, 300], [2, 1000, 2, 300]]⟩]
  rate := ⟨[0, 1000, 1000, 1250, 10000000000, 3],
    [[0, 0, 1, 0, 0], [0, 0, 1, 1000, 10000000000000], [0, 0, 0, 2000, 20000000000000],
      [1, 1000, 0, 3000, 6000000000000], [2, 1250, 2, 3000, 10000000000000]]⟩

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

def rateOf (p : List Nat) : Rate :=
  ⟨p[0]!, p[1]!, p[2]!, p[3]!, (p[4]! : ℚ) / p[5]!⟩

def quanta (p : List Nat) : ℚ := (p[5]! : ℚ) * 1000000000

def senderOf (p s : List Nat) : Rate.Sender := ⟨s[1]!, s[0]!, (s[4]! : ℚ) / quanta p⟩

/-- A rate step: a pending state with room for two ticks below `u128::MAX`, and its successor is
the specification's tick and next emission. -/
def rateStep (p : List Nat) (stop : Nat) (s t : List Nat) : Bool :=
  let r := rateOf p
  let tick := r.tick (senderOf p s)
  decide (status s[2]! = .scheduled ∨ status s[2]! = .blocked) &&
  decide (s[4]! + 2 * (p[4]! * p[1]!) ≤ 2 ^ 128 - 1) &&
  decide (tick.1.sent = t[1]!) && decide (tick.1.packets = t[0]!) &&
  decide (tick.1.bucket = (t[4]! : ℚ) / quanta p) &&
  decide (r.after stop s[3]! tick.1 = nextOf t)

def Realized (c : Capture) : Prop :=
  (c.constants.all fun run => lowered run.params run.steps[0]! &&
    (pairs run.steps).all fun (s, t) => constantStep (constantOf run.params) c.stop s t) = true ∧
  ((pairs c.rate.steps).all fun (s, t) => rateStep c.rate.params c.rateStop s t) = true

theorem applies : Realized captured := by
  refine ⟨by decide +kernel, by decide +kernel⟩

end SourceWitness
