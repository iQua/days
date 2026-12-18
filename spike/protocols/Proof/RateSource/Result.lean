import Proof.RateSource.Funs
import Proof.Rate.Result
import LeanGuard.Days.Sources

namespace RateSourceProof
open Aeneas Aeneas.Std Result Protocols RustRate.image RustRateSource RateProof
open LeanGuard.Days.Semantics LeanGuard.Days.Sources
open private RateProof.operands_iff from Proof.Rate.Tick
open private Source Sender Source.limit Source.first Source.rate
  Source.packet Source.start Source.step Sender.count Sender.bytes Sender.time
  Sender.payload Sender.credit from LeanGuard.Days.Sources

theorem gcd_refines (a b : U64) :
    ∃ r, validate.gcd_u64 a b = ok r ∧ r.val = Nat.gcd a.val b.val := by
  unfold validate.gcd_u64
  induction hbval : b.val using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    subst n
    rw [validate.gcd_u64_loop.eq_1]
    by_cases hb : b = 0#u64
    · subst b
      refine ⟨a, rfl, ?_⟩
      exact (Nat.gcd_zero_right a.val).symm
    rw [ite_eq_left (bne_iff_ne.mpr hb)]
    have hn : b.val ≠ 0 := fun e => hb (UScalar.eq_imp _ _ e)
    obtain ⟨c, hc, cv⟩ := success (U64.rem_spec a hn)
    have lt : c.val < b.val := by
      rw [cv]
      exact Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
    obtain ⟨r, hr, rv⟩ := ih c.val lt b c rfl
    refine ⟨r, ?_, ?_⟩
    · simp only [hc, bind_ok, hr]
    · rw [rv, cv, Nat.gcd_comm b.val, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Numeric part of Sources.declarations for an aligned byte-limited
    rational rate source. Matching manifest fields are supplied separately. -/
def Declaration (r : RateGenerator) : Prop :=
  0 < r.pacing_interval_ns.val ∧ 0 < r.packet_size_bytes.val ∧ 0 < r.total_bytes.val ∧
  0 < r.rate_numerator_bits_per_second.val ∧ 0 < r.rate_denominator.val ∧
  Nat.gcd r.rate_numerator_bits_per_second.val r.rate_denominator.val = 1 ∧
  earned r ≤ price r r.packet_size_bytes.val

/-- Hand composition of validate.rs:3570–3634 for a fresh sender,
    using the equivalent Scalar operands and the extracted validator GCD. -/
def guard (r : RateGenerator) : Prop :=
  0 < r.pacing_interval_ns.val ∧ 0 < r.packet_size_bytes.val ∧ 0 < r.total_bytes.val ∧
  0 < r.rate_numerator_bits_per_second.val ∧ 0 < r.rate_denominator.val ∧
  validate.gcd_u64 r.rate_numerator_bits_per_second r.rate_denominator = ok 1#u64 ∧
  operands r r.packet_size_bytes fun tick cost =>
    tick.val ≤ cost.val ∧ cost.val - 1 + tick.val ≤ U128.max

theorem guard_iff (r : RateGenerator) :
    guard r ↔ Declaration r ∧ price r r.packet_size_bytes.val ≤ U128.max ∧
      price r r.packet_size_bytes.val - 1 + earned r ≤ U128.max := by
  obtain ⟨d, run, eq⟩ := gcd_refines r.rate_numerator_bits_per_second r.rate_denominator
  have one : d = 1#u64 ↔ Nat.gcd r.rate_numerator_bits_per_second.val r.rate_denominator.val = 1 :=
    (UScalar.eq_equiv d 1#u64).trans (by rw [eq]; rfl)
  have bounds := RateProof.operands_iff r r.packet_size_bytes
    (fun t c => t.val ≤ c.val ∧ c.val - 1 + t.val ≤ U128.max)
    (fun t c => t ≤ c ∧ c - 1 + t ≤ U128.max) (fun _ _ => Iff.rfl)
  simp only [guard, Declaration, run, ok.injEq, one, bounds, and_assoc]
  tauto

def source (r : RateGenerator) (node : Nat) : Source :=
  Source.mk node r.first_pacing_time_ns.val r.pacing_interval_ns.val r.packet_size_bytes.val
    false r.total_bytes.val (some {state r 0 with creditQuanta := 0})

/-- A startup decision uses no credit from earlier ticks. -/
def starts (r : RateGenerator) (payload : Nat) (out : Sender) : Prop :=
  if r.total_bytes.val = 0 then out = Sender.mk 0 0 .finished 0 0 0
  else ∃ status, predicts r 0 0 status ∧
    out = Sender.mk 0 0 status r.first_pacing_time_ns.val payload 0

private theorem start_formula (g : Source) (s : Rate.State) (payload : Nat)
    (mode : Source.rate g = some s) (h : Source.limit g ≠ 0) :
    Source.start g payload =
      Sender.mk 0 0
        (if Rate.packetCost s (Source.packet g 0) ≤ Rate.tickCredit s
        then .scheduled else .blocked) (Source.first g) payload 0 := by
  have formula (earn : Rate.State → Nat) (cost : Rate.State → Nat → Nat) :
      (if Source.limit g == 0 then Sender.mk 0 0 .finished 0 0 0
       else
         let blocked := (Source.rate g).any (fun r => earn r < cost r (Source.packet g 0))
         Sender.mk 0 0 (if blocked then .blocked else .scheduled) (Source.first g) payload 0) =
       Sender.mk 0 0 (if cost s (Source.packet g 0) ≤ earn s then .scheduled else .blocked)
         (Source.first g) payload 0 := by
    simp only [beq_iff_eq, h, ite_false, mode, Option.any_some, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  exact formula Rate.tickCredit Rate.packetCost

theorem start_iff (r : RateGenerator) (node payload : Nat) (out : Sender) :
    starts r payload out ↔ price r (nextSize r 0) ≤ U128.max ∧
      out = Source.start (source r node) payload := by
  by_cases h : r.total_bytes.val = 0
  · simp [starts, source, Source.start, h, nextSize, price, Rate.packetCost]
  have lim : earned r ≤ U128.max := by
    obtain ⟨x, _, v⟩ := tick_refines r.rate_numerator_bits_per_second r.pacing_interval_ns
    change x.val = earned r at v
    rw [← v, U128.max_eq]
    exact U128.le_max x
  have init : Source.start (source r node) payload =
      Sender.mk 0 0 (if price r (nextSize r 0) ≤ earned r then .scheduled else .blocked)
        r.first_pacing_time_ns.val payload 0 :=
    start_formula (source r node) {state r 0 with creditQuanta := 0} payload rfl h
  simp only [starts, h, ite_false, predicts_iff, Nat.zero_add, lim, true_and, and_assoc,
    exists_and_left, exists_eq_left, init]

/-- Sender projection. The packet allocator supplies the next payload.
    It is retained only on an emitting tick with a live successor. -/
def update (s : Sender) (next bytes balance time : Nat) (status : Rate.Status) : Sender :=
  let emitted := bytes > Sender.bytes s
  let allocate := emitted && (status == .scheduled || status == .blocked)
  Sender.mk (Sender.count s + (if emitted then 1 else 0)) bytes status time
    (if allocate then next else Sender.payload s) balance

def runs (r : RateGenerator) (n : U64) (s : Sender) (stop next : Nat) (out : Sender) : Prop :=
  ∃ emitted bytes balance time status,
    runTick r n (Sender.bytes s) (Sender.time s) stop emitted bytes balance time status ∧
    out = update s next bytes balance time status

private theorem deadline (a : Rate.State) (size now stop : Nat) :
    let t := Rate.tick a size now stop
    (if t.nextStatus == .finished then now else now + a.pacingIntervalNs) =
      t.nextTimeNs.getD now := by
  simp only [Rate.tick]
  split_ifs <;> first | rfl | (exfalso; rename_i h; exact h rfl) | (rename_i h; cases h)

theorem reference (r : RateGenerator) (node : Nat) (n : U64) (s : Sender) (stop next : Nat)
    (packet : n.val = nextSize r (Sender.bytes s)) (balance : Sender.credit s = r.credit_quanta.val) :
    let t := Rate.tick (state r (Sender.bytes s)) n.val (Sender.time s) stop
    Source.step (source r node) s stop next =
      update s next t.state.emittedBytes t.state.creditQuanta (t.nextTimeNs.getD (Sender.time s))
        t.nextStatus := by
  have formula (f : Rate.State → Nat → Nat → Nat → Rate.TickResult) :
      let a := {state r 0 with creditQuanta := 0}
      let t := f {a with emittedBytes := Sender.bytes s, creditQuanta := Sender.credit s}
        (Source.packet (source r node) (Sender.bytes s)) (Sender.time s) stop
      let result := f (state r (Sender.bytes s)) n.val (Sender.time s) stop
      t = result := by
    dsimp only
    rw [balance, packet]
    rfl
  dsimp only
  rw [← deadline, ← formula Rate.tick]
  rfl

theorem step_iff (r : RateGenerator) (node : Nat) (n : U64) (s : Sender) (stop next : Nat)
    (out : Sender) (packet : n.val = nextSize r (Sender.bytes s))
    (balance : Sender.credit s = r.credit_quanta.val) :
    let t := Rate.tick (state r (Sender.bytes s)) n.val (Sender.time s) stop
    runs r n s stop next out ↔ chargeFits r n ∧
      scheduleFits r t.state.emittedBytes t.state.creditQuanta (Sender.time s) stop ∧
      out = Source.step (source r node) s stop next := by
  dsimp only
  rw [reference r node n s stop next packet balance]
  constructor
  · rintro ⟨emitted, bytes, left, time, status, run, rfl⟩
    obtain ⟨fits, schedule, _, rfl, rfl, rfl, rfl⟩ := (tick_iff ..).mp run
    exact ⟨fits, schedule, rfl⟩
  · rintro ⟨fits, schedule, rfl⟩
    exact ⟨_, _, _, _, _, (tick_iff ..).mpr ⟨fits, schedule, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end RateSourceProof
