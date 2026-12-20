import Proof.Credit.Ledger

/-! The CI oracle for credit conservation. `tests/credit_witness.rs` runs
the four-flow fat-tree incast in `tests/credit_witness.toml` on Scalar,
validates each unedited cut, and projects every credited link at that cut:
its grant, free balance, data in flight on it, every downstream tracker with
the packets that crossed it and wait there, and the returns in flight back
to it. The kernel checks that each projection meets the per-link premises
of the step theorems (`Ledger.conserved` and `Pool.valid`). -/

namespace CreditWitness

open CreditSpec

structure LinkRow where
  link : Nat
  units : Nat
  quantum : Nat
  free : Nat
  forward : List Nat
  pools : List (List Nat)
  waiting : List (List Nat)
  returns : List Nat
  deriving DecidableEq, Repr

structure Cut where
  time : Nat
  links : List LinkRow
  deriving DecidableEq, Repr

structure Capture where
  cuts : List Cut
  deriving DecidableEq, Repr

/-- A tracker row is `[occupancy, pending return, coalescing threshold]`. -/
def tracker (p : List Nat) : Pool := ⟨p.getD 0 0, p.getD 1 0⟩
def threshold (p : List Nat) : Nat := p.getD 2 0

def LinkRow.grant (x : LinkRow) : Grant := ⟨x.units, x.quantum⟩

def LinkRow.ledger (x : LinkRow) : Ledger :=
  inventory x.quantum x.free x.forward (x.pools.map tracker) x.returns

def LinkRow.check (x : LinkRow) : Bool :=
  x.ledger.total == x.units && decide (0 < x.quantum) && x.pools.length == x.waiting.length &&
    (x.pools.zip x.waiting).all fun pw =>
      (tracker pw.1).held == (pw.2.map (cost x.quantum)).sum &&
        decide ((tracker pw.1).owed < threshold pw.1) &&
        ((tracker pw.1).held != 0 || (tracker pw.1).owed == 0)

/-- The per-link premises the arrival, release and return theorems take. -/
structure LinkRow.Holds (x : LinkRow) : Prop where
  conserved : x.ledger.conserved x.grant
  quantum : 0 < x.quantum
  aligned : x.pools.length = x.waiting.length
  pools : ∀ pw ∈ x.pools.zip x.waiting, (tracker pw.1).valid x.quantum (threshold pw.1) pw.2

theorem LinkRow.check_sound (x : LinkRow) (h : x.check = true) : x.Holds := by
  simp only [LinkRow.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨total, positive⟩, aligned⟩, pools⟩ := h
  refine ⟨total, positive, aligned, fun pw mem => ?_⟩
  obtain ⟨⟨held, owed⟩, empty⟩ := pools pw mem
  refine ⟨held, owed, fun zero => ?_⟩
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at empty
  omega

def Capture.check (c : Capture) : Bool := c.cuts.all fun cut => cut.links.all LinkRow.check

def Realized (c : Capture) : Prop := ∀ cut ∈ c.cuts, ∀ x ∈ cut.links, x.Holds

theorem sound (c : Capture) (h : c.check = true) : Realized c := by
  simp only [Capture.check, List.all_eq_true] at h
  exact fun cut mem x row => LinkRow.check_sound x (h cut mem x row)

def captured : Capture := ⟨[
  ⟨400, [
      ⟨1, 4, 1000, 3, [1000], [[0, 0, 2]], [[]], []⟩,
      ⟨2, 4, 1000, 0, [1500, 1500], [[0, 0, 2]], [[]], []⟩,
      ⟨4, 4, 1000, 3, [1000], [[0, 0, 2]], [[]], []⟩,
      ⟨6, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨13, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨15, 4, 1000, 2, [1500], [[0, 0, 2]], [[]], []⟩,
      ⟨22, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨27, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨32, 4, 1000, 4, [], [[0, 0, 2]], [[]], []⟩,
      ⟨36, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨42, 4, 1000, 2, [1500], [[0, 0, 2]], [[]], []⟩,
      ⟨54, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨59, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨64, 4, 1000, 4, [], [[0, 0, 2]], [[]], []⟩,
      ⟨68, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨72, 4, 1000, 3, [1000], [[0, 0, 2]], [[]], []⟩]⟩,
  ⟨1000, [
      ⟨1, 4, 1000, 2, [1000], [[1, 0, 2]], [[1000]], []⟩,
      ⟨2, 4, 1000, 2, [1500], [[0, 0, 2]], [[]], []⟩,
      ⟨4, 4, 1000, 3, [1000], [[0, 0, 2]], [[]], []⟩,
      ⟨6, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨13, 4, 1000, 0, [], [[3, 1, 2]], [[1000, 1000, 1000]], []⟩,
      ⟨15, 4, 1000, 0, [1500], [[2, 0, 2]], [[1500]], []⟩,
      ⟨22, 4, 1000, 2, [1000], [[0, 0, 2]], [[]], [1]⟩,
      ⟨27, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨32, 4, 1000, 1, [], [[3, 0, 2]], [[1500, 700]], []⟩,
      ⟨36, 4, 1000, 1, [1000], [[1, 1, 2]], [[1000]], []⟩,
      ⟨42, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨54, 4, 1000, 2, [1000], [[1, 0, 2]], [[1000]], []⟩,
      ⟨59, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨64, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨68, 4, 1000, 1, [700], [[2, 0, 2]], [[700, 700]], []⟩,
      ⟨72, 4, 1000, 0, [1000], [[2, 1, 2]], [[1000, 1000]], []⟩]⟩,
  ⟨1500, [
      ⟨1, 4, 1000, 2, [], [[2, 0, 2]], [[1000, 1000]], []⟩,
      ⟨2, 4, 1000, 4, [], [[0, 0, 2]], [[]], []⟩,
      ⟨4, 4, 1000, 4, [], [[0, 0, 2]], [[]], []⟩,
      ⟨6, 4, 1000, 3, [700], [[0, 0, 2]], [[]], []⟩,
      ⟨13, 4, 1000, 0, [], [[3, 1, 2]], [[1000, 1000, 1000]], []⟩,
      ⟨15, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨22, 4, 1000, 2, [], [[1, 1, 2]], [[1000]], []⟩,
      ⟨27, 4, 1000, 2, [700], [[1, 0, 2]], [[700]], []⟩,
      ⟨32, 4, 1000, 1, [], [[1, 0, 2]], [[700]], [2]⟩,
      ⟨36, 4, 1000, 1, [1000, 1000], [[1, 0, 2]], [[1000]], []⟩,
      ⟨42, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨54, 4, 1000, 1, [1000], [[2, 0, 2]], [[1000, 1000]], []⟩,
      ⟨59, 4, 1000, 0, [], [[4, 0, 2]], [[700, 700, 700, 700]], []⟩,
      ⟨64, 4, 1000, 0, [], [[4, 0, 2]], [[1500, 1500]], []⟩,
      ⟨68, 4, 1000, 0, [], [[3, 1, 2]], [[700, 700, 700]], []⟩,
      ⟨72, 4, 1000, 0, [1000], [[2, 1, 2]], [[1000, 1000]], []⟩]⟩]⟩

theorem applies : Realized captured := sound captured (by decide +kernel)

theorem witnessed {c : Capture} (h : c = captured) : Realized c := h ▸ applies

end CreditWitness
