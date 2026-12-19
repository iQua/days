import Proof.Seeded.Mix

/-! Vocabulary relating the extracted matrix to its specification. -/

namespace SeededProof

open Aeneas Aeneas.Std Result Protocols RustSeeded SeededSpec

def vals (xs : List U64) : List Nat := xs.map (·.val)

def skewOf : seeded_matrix.RoutingSkew → Skew
  | .Uniform => .uniform
  | .Zipf1 => .zipf1

/-- The specification's parameters of a Rust matrix. -/
def params (p : seeded_matrix.SeededAllToAll) : Params where
  seed := p.seed.val
  matrix := p.matrix.val
  group := p.group.val
  transpose := p.transpose
  experts := p.experts.val
  topk := p.topk.val
  tokens := p.tokens.val
  bytesPerCopy := p.bytes_per_copy.val
  skew := skewOf p.skew

/-- The start of expert `e`'s interval in the cumulative weights. -/
def pre (ws : List Nat) (e : Nat) : Nat := (ws.take e).sum

/-- Cumulative weights: entry `e` ends expert `e`'s interval. -/
def cumulative (ws : List Nat) : List Nat := (List.range ws.length).map fun e => pre ws (e + 1)

/-- Each reservation returns an empty vector or a refusal. -/
def Reserves {T : Type} (R : seeded_matrix.Reserve T) (r : T) : Prop :=
  (∀ len, ∃ res, R.words r len = ok res ∧ ∀ v, res = .Ok v → v.length = 0) ∧
  (∀ len, ∃ res, R.intervals r len = ok res ∧ ∀ v, res = .Ok v → v.length = 0)

/-- Every reservation returns an empty vector. -/
def Unbounded {T : Type} (R : seeded_matrix.Reserve T) (r : T) : Prop :=
  (∀ len, ∃ v, R.words r len = ok (.Ok v) ∧ v.length = 0) ∧
  (∀ len, ∃ v, R.intervals r len = ok (.Ok v) ∧ v.length = 0)

/-- A value only where the specification has the same value. A refusal can stand
for any specified result, as a reservation can fail. -/
def Agrees : core.result.Result (alloc.vec.Vec U64) seeded_matrix.Refused → Option (List Nat) → Prop
  | .Ok v, some xs => vals v.val = xs
  | .Ok _, none => False
  | .Err _, _ => True

/-- Exactly the specified value or refusal. -/
def Exact : core.result.Result (alloc.vec.Vec U64) seeded_matrix.Refused → Option (List Nat) → Prop
  | .Ok v, some xs => vals v.val = xs
  | .Err _, none => True
  | _, _ => False

theorem Exact.agrees {r o} (h : Exact r o) : Agrees r o := by
  cases r <;> cases o <;> simp_all [Exact, Agrees]

/-- The receipts of a dispatch matrix of `n` ranks: column sums. -/
def columns (n : Nat) (counts : List Nat) : Option (List Nat) :=
  let column t := ((List.range n).map fun s => counts[s * n + t]!).sum
  if (List.range n).any fun t => word ≤ column t then none
  else some ((List.range n).map column)

theorem received_eq (index : Nat) (p : Params) (n : Nat) :
    received index p n = (dispatch index p n).bind (columns n) := rfl

end SeededProof
