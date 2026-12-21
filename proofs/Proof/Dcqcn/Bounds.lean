import Proof.Dcqcn.Quanta
import Proof.Dcqcn.CoverageSpec

/-! Arithmetic of the three rate bounds in executor/src/validate.rs.
BigUint expressions are interpreted here as naturals. The recurrence
argument for full packets adapts FlowLimit/Cost (protocol campaign
97493f6f). The result includes every prefix, a partial final packet,
arbitrarily much initial credit and the last-tick descriptor rule.
The correspondence of the *callers* of BigUint to these expressions
requires a separate extraction. -/

namespace DcqcnProof.Bounds

open SourceSpec DcqcnProof.Quanta

def wait (cost balance gain : ℕ) : ℕ :=
  if balance < cost then (cost - balance + gain - 1) / gain else 0

def fullTicks (n price balance gain : ℕ) : ℕ :=
  max n (wait (n * price) balance gain)

/-- First complete all full packets. A tail, if any, needs a separate tick. -/
def rounds (n tail price last balance gain : ℕ) : ℕ :=
  let f := fullTicks n price balance gain
  if tail = 0 then f else f + max (wait last (balance + f * gain - n * price) gain) 1

def full (n price balance gain k : ℕ) : ℕ :=
  min (min n k) ((balance + k * gain) / price)

/-- The floor by full-packet cost does not count a shorter tail. -/
def within (n tail price last balance gain k : ℕ) : ℕ :=
  let count := full n price balance gain k
  count + if tail ≠ 0 ∧ count = n ∧ rounds n tail price last balance gain ≤ k then 1 else 0

private theorem full_iff {n price b g : ℕ} (hg : 0 < g) (t : ℕ) :
    fullTicks n price b g ≤ t ↔ n ≤ t ∧ n * price ≤ b + t * g := by
  rw [fullTicks, Nat.max_le]
  apply and_congr_right
  intro _
  unfold wait
  split
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hg, Nat.succ_mul]; omega
  · omega

private theorem full_send {n price b g : ℕ} (hg : 0 < g) (ready : price ≤ b + g) :
    fullTicks (n + 1) price b g = fullTicks n price (b + g - price) g + 1 := by
  have step (t : ℕ) : fullTicks (n + 1) price b g ≤ t + 1 ↔
      fullTicks n price (b + g - price) g ≤ t := by
    rw [full_iff hg, full_iff hg, Nat.succ_mul, Nat.succ_mul]
    omega
  have h := (step _).mpr (Nat.le_refl _)
  have j := (step (fullTicks (n + 1) price b g - 1)).mp (by omega)
  have : n + 1 ≤ fullTicks (n + 1) price b g := Nat.le_max_left ..
  omega

private theorem full_block {n price b g : ℕ} (hg : 0 < g) (blocked : b + g < price) :
    fullTicks (n + 1) price b g = fullTicks (n + 1) price (b + g) g + 1 := by
  have step (t : ℕ) : fullTicks (n + 1) price b g ≤ t + 1 ↔
      fullTicks (n + 1) price (b + g) g ≤ t := by
    rw [full_iff hg, full_iff hg, Nat.succ_mul, Nat.succ_mul]
    have gap : t * g ≤ t * price := Nat.mul_le_mul_left _ (by omega)
    constructor
    · rintro ⟨len, credit⟩
      by_cases h : n = t
      · subst n; omega
      · omega
    · omega
  have h := (step _).mpr (Nat.le_refl _)
  have j := (step (fullTicks (n + 1) price b g - 1)).mp (by omega)
  have : n + 1 ≤ fullTicks (n + 1) price b g := Nat.le_max_left ..
  omega

private theorem send {n tail price last b g : ℕ} (hg : 0 < g) (hp : 0 < price)
    (ready : price ≤ b + g) (k : ℕ) :
    rounds (n+1) tail price last b g = rounds n tail price last (b+g-price) g + 1 ∧
    within (n+1) tail price last b g (k+1) = within n tail price last (b+g-price) g k + 1 := by
  have eq : rounds (n+1) tail price last b g = rounds n tail price last (b+g-price) g + 1 := by
    unfold rounds
    rw [full_send hg ready]
    generalize fullTicks n price (b + g - price) g = f
    have h : b + (f+1) * g - (n+1) * price = b + g - price + f * g - n * price := by
      rw [Nat.succ_mul, Nat.succ_mul]; omega
    simp only [h]
    split <;> omega
  have more : full (n+1) price b g (k+1) = full n price (b+g-price) g k + 1 := by
    have h : b + (k+1) * g = (b+g-price+k*g) + price := by rw [Nat.succ_mul]; omega
    rw [full, full, h, Nat.add_div_right _ hp]
    omega
  refine ⟨eq, ?_⟩
  simp only [within, eq, more, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff]
  split <;> omega

private theorem miss {n tail price last b g : ℕ} (hg : 0 < g)
    (blocked : b + g < price) (k : ℕ) :
    rounds (n+1) tail price last b g = rounds (n+1) tail price last (b+g) g + 1 ∧
    within (n+1) tail price last b g (k+1) = within (n+1) tail price last (b+g) g k := by
  have eq : rounds (n+1) tail price last b g = rounds (n+1) tail price last (b+g) g + 1 := by
    unfold rounds
    rw [full_block hg blocked]
    generalize fullTicks (n+1) price (b+g) g = f
    have h : b + (f + 1) * g = b + g + f * g := by rw [Nat.succ_mul]; omega
    simp only [h]
    split <;> omega
  have same : full (n+1) price b g (k+1) = full (n+1) price (b+g) g k := by
    have gap : k * g ≤ k * price := Nat.mul_le_mul_left _ (by omega)
    have low : (b + g + k * g) / price < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]; omega
    have h : b + (k+1)*g = b+g+k*g := by rw [Nat.succ_mul]; omega
    rw [full, full, h]
    omega
  exact ⟨eq, by simp only [within, eq, same, Nat.add_le_add_iff_right]⟩

private theorem last_round {tail price last b g : ℕ} (pos : tail ≠ 0) :
    rounds 0 tail price last b g = fullTicks 1 last b g := by
  have zero : fullTicks 0 price b g = 0 := by simp [fullTicks, wait]
  simp [rounds, zero, pos]
  simp [fullTicks, Nat.max_comm]

def cost (scale size : ℕ) : ℕ := size * 8 * scale

private theorem run_prefix (r : Rate) {z g : ℕ} (scale : 0 < z) (gain : 0 < g)
    (deposit : r.gain = (g : ℚ) / z) (k n tail a packets b : ℕ)
    (small : tail < r.size) (rem : r.total - a = n * r.size + tail)
    (bound : k ≤ rounds n tail (cost z r.size) (cost z tail) b g) :
    let after := r.run k (holder a packets b z)
    (r.total ≤ after.sent ↔ rounds n tail (cost z r.size) (cost z tail) b g ≤ k) ∧
    after.packets = packets + within n tail (cost z r.size) (cost z tail) b g k := by
  have hp : 0 < cost z r.size := Nat.mul_pos (Nat.mul_pos (by omega) (by decide)) scale
  induction k generalizing n a packets b with
  | zero =>
    have finish : rounds n tail (cost z r.size) (cost z tail) b g ≤ 0 ↔ n = 0 ∧ tail = 0 := by
      by_cases e : tail = 0
      · simp [rounds, e, full_iff gain]; rintro rfl; simp
      · simp [rounds, e]
    have length : r.total ≤ a ↔ n = 0 ∧ tail = 0 := by
      have : 0 < r.size := by omega
      rw [← Nat.sub_eq_zero_iff_le, rem, Nat.add_eq_zero_iff, Nat.mul_eq_zero]
      omega
    simp [Rate.run, holder, within, full, length, finish]
    tauto
  | succ k ih =>
    rw [Rate.run]
    cases n with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add] at rem
      have ht : tail ≠ 0 := by
        rintro rfl
        simp [rounds, fullTicks, wait] at bound
      have head : r.head a = tail := by rw [Rate.head, rem, min_eq_right small.le]
      rw [last_round ht] at bound
      by_cases ready : cost z tail ≤ b + g
      · have paid : fullTicks 1 (cost z tail) b g ≤ 1 :=
          (full_iff gain _).mpr ⟨le_rfl, by simpa using ready⟩
        have endEq : k = 0 := by omega
        subst k
        rw [sent (b := b) scale deposit a packets (by rw [head]; exact ready), Rate.run]
        have final : r.total ≤ a + tail := by omega
        simp [holder, head, within, full, ht, last_round ht, paid, final]
      · have missed : fullTicks 1 (cost z tail) b g =
            fullTicks 1 (cost z tail) (b+g) g + 1 :=
          full_block (n := 0) gain (Nat.lt_of_not_ge ready)
        rw [blocked (b := b) scale deposit a packets (by rw [head]; exact ready)]
        have step := ih 0 a packets (b+g) (by simpa using rem)
          (by rw [last_round ht]; omega)
        simp only [within, full, Nat.zero_min, last_round ht, missed,
          Nat.add_le_add_iff_right] at step ⊢
        exact step
    | succ n =>
      rw [Nat.succ_mul] at rem
      have head : r.head a = r.size := by rw [Rate.head, min_eq_left (by omega)]
      by_cases ready : cost z r.size ≤ b + g
      · obtain ⟨roundsEq, countEq⟩ := send (n := n) (tail := tail) (last := cost z tail) gain hp ready k
        rw [sent (b := b) scale deposit a packets (by rw [head]; exact ready), head]
        have step := ih n (a+r.size) (packets+1) (b+g-cost z r.size) (by omega) (by omega)
        simp only [roundsEq, countEq, Nat.add_le_add_iff_right]
        simp only [cost] at step ⊢
        exact ⟨step.1, by rw [step.2]; omega⟩
      · obtain ⟨roundsEq, countEq⟩ := miss (n := n) (tail := tail) (last := cost z tail)
          gain (Nat.lt_of_not_ge ready) k
        rw [blocked (b := b) scale deposit a packets (by rw [head]; exact ready)]
        have step := ih (n+1) a packets (b+g) (by rw [Nat.succ_mul]; exact rem) (by omega)
        simp only [roundsEq, countEq, Nat.add_le_add_iff_right]
        exact step

private theorem within_done {n tail p last b g k : ℕ} (hg : 0 < g) (hp : 0 < p)
    (done : rounds n tail p last b g ≤ k) :
    within n tail p last b g k = n + if tail = 0 then 0 else 1 := by
  have all : fullTicks n p b g ≤ k := by simp only [rounds] at done; split at done <;> omega
  obtain ⟨ticks, paid⟩ := (full_iff hg _).mp all
  have credit := (Nat.le_div_iff_mul_le hp).mpr paid
  have eq : full n p b g k = n := by unfold full; omega
  by_cases e : tail = 0 <;> simp [within, done, eq, e]

/-- Large horizons still stop counting at completion. The payload bound
uses exactly the sends that have an executable successor, even on a cut
where the sender will finish after stop. -/
theorem formulas (r : Rate) {z g : ℕ} (scale : 0 < z) (gain : 0 < g)
    (deposit : r.gain = (g : ℚ) / z) (size : 0 < r.size)
    (a packets b : ℕ) (next : Next) (stop : ℕ) :
    let n := (r.total - a) / r.size
    let tail := (r.total - a) % r.size
    let time := rounds n tail (cost z r.size) (cost z tail) b g
    let count := within n tail (cost z r.size) (cost z tail) b g
    let s := holder a packets b z
    r.RemainingTicks s time ∧
      (∀ k, DcqcnHostSpec.Packets r s k (count k) ∧ count k ≤ r.total - a) ∧
      DcqcnHostSpec.Allocations r s next stop
        (count (min time (DcqcnHostSpec.future next r.interval stop) - 1)) := by
  let n := (r.total - a) / r.size
  let tail := (r.total - a) % r.size
  let time := rounds n tail (cost z r.size) (cost z tail) b g
  let count := within n tail (cost z r.size) (cost z tail) b g
  let s := holder a packets b z
  have hp : 0 < cost z r.size := Nat.mul_pos (Nat.mul_pos size (by decide)) scale
  have small : tail < r.size := Nat.mod_lt _ size
  have rem : r.total - a = n * r.size + tail := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have finite (k : ℕ) (hk : k ≤ time) := run_prefix r scale gain deposit k n tail a packets b small rem hk
  have finish : r.RemainingTicks s time := by
    refine ⟨(finite time le_rfl).1.mpr le_rfl, fun k less => ?_⟩
    exact Nat.lt_of_not_ge (fun done => (Nat.not_le_of_lt less) ((finite k less.le).1.mp done))
  refine ⟨finish, fun k => ⟨⟨time, ?_⟩, ?_⟩, ⟨time, finish, ?_⟩⟩
  · refine ⟨finish, ?_⟩
    have run := (finite (min k time) (min_le_right ..)).2
    change (r.run (min k time) s).packets = packets + count (min k time) at run
    by_cases past : time ≤ k
    · have same : count time = count k :=
        (within_done gain hp (show rounds n tail (cost z r.size) (cost z tail) b g ≤ time from le_rfl)).trans
          (within_done gain hp past).symm
      rw [min_eq_right past, same] at run
      simpa only [min_eq_right past, s, holder] using run
    · simpa only [min_eq_left (le_of_not_ge past), s, holder] using run
  · have large : n ≤ n * r.size := Nat.le_mul_of_pos_right _ size
    change within n tail (cost z r.size) (cost z tail) b g k ≤ _
    unfold within
    dsimp only
    have upper : full n (cost z r.size) b g k ≤ n :=
      le_trans (min_le_left ..) (min_le_left ..)
    split <;> omega
  · rw [min_comm]
    exact (finite _ (le_trans (Nat.sub_le _ _) (min_le_left ..))).2

open Aeneas Aeneas.Std RustTime.image

/-- Instantiate the formulas at the generator's actual word values.
This also covers a DCQCN pacer set to its maximum for the forecast. -/
theorem generator (r : RateGenerator) (g : FlowGeneratorState) (stop : U64)
    (size : 0 < r.packet_size_bytes.val) (den : 0 < r.rate_denominator.val)
    (rate : 0 < r.rate_numerator_bits_per_second.val) (interval : 0 < r.pacing_interval_ns.val) :
    let left := r.total_bytes.val - g.bytes_emitted.val
    let n := left / r.packet_size_bytes.val
    let tail := left % r.packet_size_bytes.val
    let z := r.rate_denominator.val * 1000000000
    let gain := r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val
    let time := rounds n tail (cost z r.packet_size_bytes.val) (cost z tail) r.credit_quanta.val gain
    let count := within n tail (cost z r.packet_size_bytes.val) (cost z tail) r.credit_quanta.val gain
    let next := SourceProof.next g.next_emission
    let spec := SourceProof.rspec r
    let s := SourceProof.sender g r
    spec.RemainingTicks s time ∧
      (∀ k, DcqcnHostSpec.Packets spec s k (count k) ∧ count k ≤ U64.max) ∧
      DcqcnHostSpec.Allocations spec s next stop.val
        (count (min time (DcqcnHostSpec.future next r.pacing_interval_ns.val stop.val) - 1)) := by
  have hg := SourceProof.gain_eq r den
  have q : SourceProof.quanta r = ((r.rate_denominator.val * 1000000000 : ℕ) : ℚ) := by
    simp [SourceProof.quanta]
  rw [q] at hg
  have hs : SourceProof.sender g r = holder g.bytes_emitted.val g.packets_emitted.val
      r.credit_quanta.val (r.rate_denominator.val * 1000000000) := by
    simp only [SourceProof.sender, holder, q]
  dsimp only
  rw [hs]
  obtain ⟨finish, packets, alloc⟩ := formulas (SourceProof.rspec r)
    (Nat.mul_pos den (by decide)) (Nat.mul_pos rate interval) hg size
    g.bytes_emitted.val g.packets_emitted.val r.credit_quanta.val
    (SourceProof.next g.next_emission) stop.val
  exact ⟨finish, fun k => ⟨(packets k).1, (packets k).2.trans
    ((Nat.sub_le _ _).trans (by rw [U64.max_eq]; exact U64.le_max r.total_bytes))⟩, alloc⟩

end DcqcnProof.Bounds
