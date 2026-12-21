import Proof.Dcqcn.Bounds
import Proof.Source.RateToken

/-! The exact integer operations of num-bigint, at the boundary of the
extracted validation code. Subtraction and division can fail. The proofs
below establish the precondition of each such call in the Rust. -/

namespace DcqcnProof.RateBounds

open Aeneas Aeneas.Std Result RustTime RustTime.image RustTime.validate
open DcqcnProof.Bounds

def narrow (n : ℕ) : Option U64 :=
  if h : n < 2 ^ UScalarTy.U64.numBits then some (UScalar.ofNatCore n h) else none

def arithmetic : pacing.Natural ℕ where
  word x := ok x.val
  wide x := ok x.val
  narrow x := ok (narrow x)
  less x y := ok (decide (x < y))
  equal x y := ok (decide (x = y))
  smaller x y := ok (min x y)
  larger x y := ok (max x y)
  plus x y := ok (x + y)
  minus x y := if y ≤ x then ok (x - y) else fail .integerOverflow
  times x y := ok (x * y)
  over x y := if 0 < y then ok (x / y) else fail .divisionByZero

structure Positive (r : RateGenerator) : Prop where
  size : 0 < r.packet_size_bytes.val
  den : 0 < r.rate_denominator.val
  rate : 0 < r.rate_numerator_bits_per_second.val
  interval : 0 < r.pacing_interval_ns.val

variable {r : RateGenerator} {g : FlowGeneratorState}

def scale (r : RateGenerator) := r.rate_denominator.val * 1000000000
def gain (r : RateGenerator) := r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val
def whole (g : FlowGeneratorState) (r : RateGenerator) :=
  (r.total_bytes.val - g.bytes_emitted.val) / r.packet_size_bytes.val
def tail (g : FlowGeneratorState) (r : RateGenerator) :=
  (r.total_bytes.val - g.bytes_emitted.val) % r.packet_size_bytes.val
def price (r : RateGenerator) := cost (scale r) r.packet_size_bytes.val
def finish (g : FlowGeneratorState) (r : RateGenerator) :=
  rounds (whole g r) (tail g r) (price r) (cost (scale r) (tail g r)) r.credit_quanta.val (gain r)
def packets (g : FlowGeneratorState) (r : RateGenerator) :=
  within (whole g r) (tail g r) (price r) (cost (scale r) (tail g r)) r.credit_quanta.val (gain r)

theorem Positive.gain_pos (p : Positive r) : 0 < gain r := Nat.mul_pos p.rate p.interval

theorem Positive.price_pos (p : Positive r) : 0 < price r :=
  Nat.mul_pos (Nat.mul_pos p.size (by decide)) (Nat.mul_pos p.den (by decide))

theorem division (p : Positive r) (bytes : g.bytes_emitted.val ≤ r.total_bytes.val) :
    ∃ b n t : U64, r.total_bytes - g.bytes_emitted = ok b ∧
      b / r.packet_size_bytes = ok n ∧ b % r.packet_size_bytes = ok t ∧
      n.val = whole g r ∧ t.val = tail g r := by
  obtain ⟨b, sub, v, -⟩ := Protocols.success (U64.sub_spec (x := r.total_bytes)
    (y := g.bytes_emitted) bytes)
  obtain ⟨n, div, nv⟩ := Protocols.success (U64.div_spec b (y := r.packet_size_bytes) p.size.ne')
  obtain ⟨t, mod, tv⟩ := Protocols.success (U64.rem_spec b (y := r.packet_size_bytes) p.size.ne')
  exact ⟨b, n, t, sub, div, mod, by rw [nv, v]; rfl, by rw [tv, v]; rfl⟩

theorem cost_eq (bytes : U64) (r : RateGenerator) :
    pacing.cost arithmetic bytes r = ok (cost (scale r) bytes.val) := by
  simp only [pacing.cost, arithmetic, bind_ok]
  rfl

theorem gain_eq (r : RateGenerator) :
    pacing.tick_credit arithmetic r = ok (gain r) := by
  simp only [pacing.tick_credit, arithmetic, bind_ok]
  rfl

theorem wait_eq (x b v : ℕ) (hv : 0 < v) : pacing.wait arithmetic x b v = ok (wait x b v) := by
  by_cases h : b < x
  · simp [pacing.wait, arithmetic, wait, h, h.le, hv, show 1 ≤ x - b + v by omega]
  · simp [pacing.wait, arithmetic, wait, h]

/-- The unbounded finishing time, including an arbitrary head start
in credit and a possible short packet after the last full packet. -/
theorem remaining_eq (p : Positive r) (bytes : g.bytes_emitted.val ≤ r.total_bytes.val) :
    pacing.remaining_rate_pacing_ticks arithmetic g r = ok (finish g r) := by
  obtain ⟨b, n, t, sub, div, mod, nv, tv⟩ := division p bytes
  have pay := ((full_iff (n := whole g r) (price := price r) (b := r.credit_quanta.val)
    p.gain_pos _).mp le_rfl).2
  have w := fun x b => wait_eq x b (gain r) p.gain_pos
  simp only [arithmetic] at w
  simp only [pacing.remaining_rate_pacing_ticks, sub, div, mod, bind_ok, gain_eq, cost_eq,
    bne_iff_ne, tv,
    show cost (scale r) r.packet_size_bytes.val = price r from rfl]
  unfold finish rounds
  by_cases hn : whole g r = 0
  · have z : fullTicks 0 (price r) r.credit_quanta.val (gain r) = 0 := by
      simp [fullTicks, wait]
    by_cases ht : tail g r = 0 <;> simp [nv, tv, hn, ht, z, arithmetic, w]
  · unfold fullTicks at pay ⊢
    by_cases ht : tail g r = 0 <;> simp [nv, tv, hn, ht, arithmetic, w, pay]

theorem remaining (p : Positive r) (bytes : g.bytes_emitted.val ≤ r.total_bytes.val) :
    ∃ n, pacing.remaining_rate_pacing_ticks arithmetic g r = ok n ∧
      (SourceProof.rspec r).RemainingTicks (SourceProof.sender g r) n :=
  ⟨finish g r, remaining_eq p bytes, (generator r g 0#u64 p.size p.den p.rate p.interval).1⟩

end DcqcnProof.RateBounds
