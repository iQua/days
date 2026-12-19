import Proof.Time.Funs
import Proof.Wfq.Spec

/-! Interpret the extracted words and big integers. These library
contracts do not choose a class, advance time, compute a rank or select
a packet. The proofs below the boundary must justify every partial
operation, including subtraction of unsigned rationals. -/

namespace WfqProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.scalar
open LeanGuard.Days.Semantics

abbrev Big := num_bigint.biguint.BigUint
abbrev Q := num_rational.Ratio Big
abbrev State := model.WfqSchedulerState

/-- Least significant 64-bit limb first, including the small-value case. -/
def nat (n : Big) : Nat :=
  match n.data with
  | .Inline none => 0
  | .Inline (some d) => d.val
  | .Heap ds => ds.val.foldr (fun d acc => d.val + 2^64 * acc) 0

def rat (q : Q) : Rat := (nat q.numer : Rat) / nat q.denom

def Good (q : Q) : Prop := 0 < nat q.denom

theorem nonneg (q : Q) : 0 ≤ rat q :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A result with a positive denominator. No reduced-form premise. -/
def Represents (r : Result Q) (v : Rat) : Prop :=
  ∃ x, r = ok x ∧ Good x ∧ rat x = v

/-- The operations in the production Exact implementation, including the
collection operations on non-Copy values. Comparisons see rational values,
even on a raw checkpoint with common factors. -/
structure Exact {A : Type} (a : wfq.Arithmetic A) : Prop where
  zero : Represents a.zero 0
  copy : ∀ x, a.copy x = ok x
  repeated : ∀ x (n : Usize), ∃ xs, a.repeated x n = ok xs ∧ xs.val = List.replicate n.val x
  fill : ∀ xs x, ∃ ys, a.fill xs x = ok ys ∧ ys.val = List.replicate xs.val.length x
  copy_slice : ∀ xs, ∃ ys, a.copy_slice xs = ok ys ∧ ys.val = xs.val
  fraction : ∀ (x y d : U64), 0 < d.val →
    Represents (a.fraction x y d) (((x.val * y.val : Nat) : Rat) / d.val)
  less : ∀ {x y}, Good x → Good y → a.less x y = ok (decide (rat x < rat y))
  equal : ∀ {x y}, Good x → Good y → a.equal x y = ok (decide (rat x = rat y))
  add : ∀ {x y}, Good x → Good y → Represents (a.add x y) (rat x + rat y)
  sub : ∀ {x y}, Good x → Good y → rat y ≤ rat x →
    Represents (a.sub x y) (rat x - rat y)
  mul : ∀ {x}, Good x → ∀ n, Represents (a.mul x n) (rat x * nat n)
  div : ∀ {x n}, Good x → 0 < nat n → Represents (a.div x n) (rat x / nat n)
  natural : ∀ n, ∃ b, a.natural n = ok b ∧ nat b = n.val
  increase : ∀ n w, ∃ b, a.increase n w = ok b ∧ nat b = nat n + w.val

abbrev Lookup (T : Type) := T → Nat → Option Q

/-- A finite map operation changes only its key and reports the previous
binding. The tree representation and allocation are library boundaries. -/
structure Table {T : Type} (ops : wfq.Tags T) (get : Lookup T) : Prop where
  empty : ∃ t, ops.empty = ok t ∧ ∀ i, get t i = none
  read : ∀ t (id : PayloadId), ops.read t id = ok (get t id.val)
  store : ∀ t (id : PayloadId) tag,
    ∃ t', ops.store t id tag = ok (get t id.val, t') ∧
      ∀ i, get t' i = if i = id.val then some tag else get t i
  erase : ∀ t (id : PayloadId),
    ∃ t', ops.erase t id = ok (get t id.val, t') ∧
      ∀ i, get t' i = if i = id.val then none else get t i

variable {T : Type}

def weights (s : State T) := s.weights.val.map UScalar.val

def clock (s : State T) : Wfq.State :=
  ⟨rat s.virtual_time, s.last_updated_ns.val, s.finish_times.val.map rat,
    s.active_packets.val.map UScalar.val⟩

def tags (get : Lookup T) (t : T) : WfqSpec.Tags := fun i => (get t i).map rat

def port (get : Lookup T) (s : State T) (waiting : List PayloadId) (busy : Option PayloadId) :
    WfqSpec.Port :=
  ⟨weights s, clock s, tags get s.packet_finish_times,
    waiting.map UScalar.val, busy.map UScalar.val⟩

def packet (p : image.PacketDescriptor) : Packet := ⟨p.id.val, p.flow.val, p.size_bytes.val⟩

structure Valid (s : State T) : Prop where
  classes : 0 < s.weights.val.length
  positive : ∀ w ∈ s.weights.val, 0 < w.val
  finishes : s.finish_times.val.length = s.weights.val.length
  counts : s.active_packets.val.length = s.weights.val.length
  time : Good s.virtual_time
  good : ∀ x ∈ s.finish_times.val, Good x

def Bound (get : Lookup T) (t : T) (id : Nat) : Prop :=
  ∃ x, get t id = some x ∧ Good x

theorem Bound.tag {get : Lookup T} {t : T} {id : Nat} (h : Bound get t id) :
    ∃ x, get t id = some x ∧ Good x ∧ (tags get t id).getD 0 = rat x := by
  obtain ⟨x, eq, good⟩ := h
  exact ⟨x, eq, good, by simp [tags, eq]⟩

end WfqProof
