import Proof.Rate.Arithmetic

namespace RateProof

open Aeneas Aeneas.Std Result Protocols RustRate LeanGuard.Days Semantics

def price (r : image.RateGenerator) (n : Nat) : Nat := Rate.packetCost (state r 0) n

def earned (r : image.RateGenerator) : Nat := Rate.tickCredit (state r 0)

/-- The calls at scalar.rs:4896–4902 and :5101–5109, with the rate for this tick. -/
def operands (r : image.RateGenerator) (n : U64) (use : U128 → U128 → Prop) : Prop :=
  ∃ tick, scalar.pacing_tick_credit r.rate_numerator_bits_per_second r.pacing_interval_ns =
    ok (some tick) ∧
  ∃ scale, scalar.pacing_credit_scale r.rate_denominator = ok (some scale) ∧
  ∃ cost, scalar.paced_packet_cost n scale = ok (some cost) ∧ use tick cost

private theorem operands_iff (r : image.RateGenerator) (n : U64)
    (use : U128 → U128 → Prop) (p : Nat → Nat → Prop)
    (h : ∀ t c, use t c ↔ p t.val c.val) :
    operands r n use ↔ price r n.val ≤ U128.max ∧ p (earned r) (price r n.val) := by
  obtain ⟨tick, scale, cost, ht, tv, hs, hc, cv⟩ := arithmetic_refines r 0 n
  change tick.val = earned r at tv
  change cost.map UScalar.val = bounded (price r n.val) at cv
  simp only [operands, ht, hs, hc, ok.injEq, Option.some.injEq, exists_eq_left', h, tv]
  unfold bounded at cv
  cases cost with
  | none =>
    split at cv
    · cases cv
    · rename_i hi
      simp [hi]
  | some x =>
    split at cv
    · rename_i hi
      simp [hi, Option.some.inj cv]
    · cases cv

/-- The subtraction and addition are inline. This relation applies Aeneas'
    word operations to the three extracted operands. -/
def charge (r : image.RateGenerator) (n : U64) (emitted balance : Nat) : Prop :=
  operands r n fun tick cost =>
    ∃ available, r.credit_quanta.checked_add tick = some available ∧
      if cost.val ≤ available.val then
        emitted = n.val ∧ ∃ left, available - cost = ok left ∧ balance = left.val
      else emitted = 0 ∧ balance = available.val

def chargeFits (r : image.RateGenerator) (n : U64) : Prop :=
  price r n.val ≤ U128.max ∧ credit r ≤ U128.max

private theorem payment (s : Rate.State) (n available : Nat) :
    let emitted := if Rate.packetCost s n ≤ available then n else 0
    (if emitted = 0 then available else available - Rate.packetCost s emitted) =
      if Rate.packetCost s n ≤ available then available - Rate.packetCost s n else available := by
  dsimp only
  split
  · split
    · rename_i h
      simp only [h, Rate.packetCost, Nat.zero_mul, Nat.sub_zero]
    · rfl
  · rfl

private theorem tick_values (r : image.RateGenerator) (n : U64) (sent now stop : Nat) :
    let t := Rate.tick (state r sent) n.val now stop
    t.emittedBytes = (if price r n.val ≤ credit r then n.val else 0) ∧
    t.state.creditQuanta = (if price r n.val ≤ credit r then credit r - price r n.val else credit r) ∧
    t.state.emittedBytes = sent + t.emittedBytes := by
  change let s := state r sent
         let a := s.creditQuanta + Rate.tickCredit s
         let c := Rate.packetCost s n.val
         let t := Rate.tick s n.val now stop
         t.emittedBytes = (if c ≤ a then n.val else 0) ∧
         t.state.creditQuanta = (if c ≤ a then a - c else a) ∧
         t.state.emittedBytes = sent + t.emittedBytes
  simp only [Rate.tick, payment]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem charge_iff (r : image.RateGenerator) (n : U64) (sent now stop emitted balance : Nat) :
    let t := Rate.tick (state r sent) n.val now stop
    charge r n emitted balance ↔
      chargeFits r n ∧ emitted = t.emittedBytes ∧ balance = t.state.creditQuanta := by
  dsimp only
  have ⟨emit, left, _⟩ := tick_values r n sent now stop
  rw [emit, left]
  unfold charge chargeFits
  let p := fun tick cost : Nat =>
    let a := r.credit_quanta.val + tick
    a ≤ U128.max ∧ emitted = (if cost ≤ a then n.val else 0) ∧
      balance = if cost ≤ a then a - cost else a
  rw [and_assoc]
  refine operands_iff r n _ p ?_
  intro tick cost
  have ha := U128.checked_add_bv_spec r.credit_quanta tick
  cases hv : r.credit_quanta.checked_add tick with
  | none =>
    rw [hv] at ha
    simp [p, Nat.not_le_of_gt ha]
  | some a =>
    rw [hv] at ha
    simp only [p, ha.1, true_and, Option.some.injEq, exists_eq_left']
    rw [← ha.2.1]
    split
    · rename_i h
      obtain ⟨rest, hr, rv, _⟩ := success (U128.sub_spec h)
      simp only [hr, ok.injEq, exists_eq_left', rv]
    · rfl

/-- The same helper supplies the sender witness and both rate-log status columns. -/
def label (s : image.GeneratorStatus) (v : Rate.Status) : Prop :=
  (∃ h, mechanism_trace.status s = ok (toStr (statusName s) h)) ∧
    MechanismEventLog.parseStatus (statusName s) = .ok v

theorem label_iff (s : image.GeneratorStatus) (v : Rate.Status) :
    label s v ↔ v = statusValue s := by
  obtain ⟨h, parse⟩ := status_label_refines s
  simp only [label, h, true_and, parse, Except.ok.injEq, eq_comm]

/-- The inline checked comparison at scalar.rs:4950–4958. -/
def forecast (balance tick cost : U128) : image.GeneratorStatus :=
  if (balance.checked_add tick).any (fun x => cost.val ≤ x.val) then .Scheduled else .Blocked

theorem forecast_iff (balance tick cost : U128) :
    label (forecast balance tick cost)
      (if cost.val ≤ balance.val + tick.val then .scheduled else .blocked) ↔
      balance.val + tick.val ≤ U128.max := by
  have ha := U128.checked_add_bv_spec balance tick
  rw [label_iff]
  cases h : balance.checked_add tick with
  | none =>
    rw [h] at ha
    have hc : cost.val ≤ balance.val + tick.val := by
      have bound := U128.le_max cost
      rw [U128.max_eq] at ha
      omega
    simp [forecast, h, hc, statusValue, Nat.not_le_of_gt ha]
  | some a =>
    rw [h] at ha
    simp only [forecast, h, Option.any_some, decide_eq_true_eq, ha.2.1, ha.1]
    split <;> simp [statusValue]

def nextSize (r : image.RateGenerator) (sent : Nat) : Nat :=
  min r.packet_size_bytes.val (r.total_bytes.val - sent)

def predicts (r : image.RateGenerator) (sent balance : Nat) (v : Rate.Status) : Prop :=
  ∃ b : U128, b.val = balance ∧
  ∃ n : U64, n.val = nextSize r sent ∧
    operands r n fun tick cost =>
      (b.checked_add tick).isSome ∧ label (forecast b tick cost) v

private theorem predict_operands (r : image.RateGenerator) (n : U64) (b : U128) (v : Rate.Status) :
    (operands r n fun tick cost =>
      (b.checked_add tick).isSome ∧ label (forecast b tick cost) v) ↔
      price r n.val ≤ U128.max ∧ b.val + earned r ≤ U128.max ∧
      v = (if price r n.val ≤ b.val + earned r then .scheduled else .blocked) := by
  refine operands_iff r n _ (fun t c => b.val + t ≤ U128.max ∧
    v = (if c ≤ b.val + t then .scheduled else .blocked)) ?_
  intro t c
  have ha := U128.checked_add_bv_spec b t
  cases h : b.checked_add t with
  | none =>
    rw [h] at ha
    simp [Nat.not_le_of_gt ha]
  | some a =>
    rw [h] at ha
    simp only [label_iff, forecast, h, Option.any_some, decide_eq_true_eq, ha.2.1, ha.1,
      Option.isSome_some, true_and]
    split <;> rfl

private theorem size_word (x : Nat) (h : x ≤ U64.max) : ∃ n : U64, n.val = x := by
  have fits : x < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalarTy.U64_numBits_eq]
    rw [U64.max_eq] at h
    omega
  exact ⟨UScalar.ofNatCore x fits, UScalar.ofNatCore_val_eq fits⟩

private theorem credit_word (x : Nat) (h : x ≤ U128.max) : ∃ n : U128, n.val = x := by
  have fits : x < 2 ^ UScalarTy.U128.numBits := by
    rw [UScalarTy.U128_numBits_eq]
    rw [U128.max_eq] at h
    omega
  exact ⟨UScalar.ofNatCore x fits, UScalar.ofNatCore_val_eq fits⟩

theorem predicts_iff (r : image.RateGenerator) (sent balance : Nat) (v : Rate.Status) :
    predicts r sent balance v ↔
      price r (nextSize r sent) ≤ U128.max ∧ balance + earned r ≤ U128.max ∧
      v = (if price r (nextSize r sent) ≤ balance + earned r then .scheduled else .blocked) := by
  simp only [predicts, predict_operands]
  constructor
  · rintro ⟨b, rfl, n, hv, h⟩
    rw [hv] at h
    exact h
  · intro h
    obtain ⟨b, hb⟩ := credit_word balance (by have := h.2.1; omega)
    have bound : nextSize r sent ≤ U64.max := by
      rw [U64.max_eq]
      exact (min_le_left _ _).trans (U64.le_max _)
    obtain ⟨n, hn⟩ := size_word _ bound
    refine ⟨b, hb, n, hn, ?_⟩
    rw [hb, hn]
    exact h

/-- The finished, stopped and live branches at scalar.rs:4924–4981.
    A live prediction is required to have a representable credit sum.
    The separate forecast_iff proves exactly what happens on overflow. -/
def settles (r : image.RateGenerator) (sent balance now stop time : Nat) (v : Rate.Status) : Prop :=
  if r.total_bytes.val ≤ sent then time = now ∧ label .Finished v
  else
    ∃ start : U64, start.val = now ∧
    ∃ t, start.checked_add r.pacing_interval_ns = some t ∧ time = t.val ∧
      if stop < t.val then label .Stopped v else predicts r sent balance v

def scheduleFits (r : image.RateGenerator) (sent balance now stop : Nat) : Prop :=
  if r.total_bytes.val ≤ sent then True
  else
    let time := now + r.pacing_interval_ns.val
    time ≤ U64.max ∧
      (time ≤ stop → price r (nextSize r sent) ≤ U128.max ∧ balance + earned r ≤ U128.max)

private def nextTime (r : image.RateGenerator) (sent now : Nat) : Nat :=
  if r.total_bytes.val ≤ sent then now else now + r.pacing_interval_ns.val

private def nextStatus (r : image.RateGenerator) (sent balance now stop : Nat) : Rate.Status :=
  if r.total_bytes.val ≤ sent then .finished
  else if stop < now + r.pacing_interval_ns.val then .stopped
  else if price r (nextSize r sent) ≤ balance + earned r then .scheduled else .blocked

private theorem clock_iff (now : Nat) (interval : U64) (p : Nat → Prop) :
    (∃ start : U64, start.val = now ∧
      ∃ t, start.checked_add interval = some t ∧ p t.val) ↔
    now + interval.val ≤ U64.max ∧ p (now + interval.val) := by
  constructor
  · rintro ⟨start, rfl, t, h, ht⟩
    have ha := U64.checked_add_bv_spec start interval
    rw [h] at ha
    exact ⟨ha.1, ha.2.1 ▸ ht⟩
  · rintro ⟨fits, h⟩
    obtain ⟨start, rfl⟩ := size_word now (by omega)
    have ha := U64.checked_add_bv_spec start interval
    cases hv : start.checked_add interval with
    | none =>
      rw [hv] at ha
      exact False.elim (Nat.not_lt_of_le fits ha)
    | some t =>
      rw [hv] at ha
      exact ⟨start, rfl, t, hv, ha.2.1.symm ▸ h⟩

private theorem settles_iff (r : image.RateGenerator) (sent balance now stop time : Nat)
    (v : Rate.Status) :
    settles r sent balance now stop time v ↔
      scheduleFits r sent balance now stop ∧ time = nextTime r sent now ∧
      v = nextStatus r sent balance now stop := by
  unfold settles scheduleFits nextTime nextStatus
  split
  · simp [label_iff, statusValue]
  · rw [clock_iff now r.pacing_interval_ns (fun t =>
      time = t ∧ if stop < t then label .Stopped v else predicts r sent balance v)]
    by_cases past : stop < now + r.pacing_interval_ns.val
    · simp [past, Nat.not_le_of_gt past, label_iff, statusValue]
    · simp only [past, ite_false, Nat.le_of_not_gt past, true_implies, predicts_iff]
      tauto

theorem settlement_refines (r : image.RateGenerator) (n : U64) (sent now stop time : Nat)
    (v : Rate.Status) :
    let t := Rate.tick (state r sent) n.val now stop
    settles r t.state.emittedBytes t.state.creditQuanta now stop time v ↔
      scheduleFits r t.state.emittedBytes t.state.creditQuanta now stop ∧
      time = t.nextTimeNs.getD now ∧ v = t.nextStatus := by
  dsimp only
  rw [settles_iff]
  refine and_congr_right fun _ => ?_
  simp only [Rate.tick]
  split_ifs <;> simp_all only [nextTime, nextStatus, price, nextSize, earned, Rate.packetCost,
    Rate.tickCredit, state, ite_true, ite_false, Option.getD_some, Option.getD_none,
    not_true_eq_false, Nat.add_zero, Nat.zero_mul]

/-- A composition of the extracted calls and the indicated inline arithmetic.
    It leaves packet allocation, counters, dispatch and queue mutations to the caller. -/
def runTick (r : image.RateGenerator) (n : U64) (sent now stop emitted bytes balance time : Nat)
    (v : Rate.Status) : Prop :=
  charge r n emitted balance ∧ bytes = sent + emitted ∧
    settles r bytes balance now stop time v

theorem tick_iff (r : image.RateGenerator) (n : U64) (sent now stop emitted bytes balance time : Nat)
    (v : Rate.Status) :
    let t := Rate.tick (state r sent) n.val now stop
    runTick r n sent now stop emitted bytes balance time v ↔
      chargeFits r n ∧ scheduleFits r bytes balance now stop ∧
      emitted = t.emittedBytes ∧ bytes = t.state.emittedBytes ∧ balance = t.state.creditQuanta ∧
      time = t.nextTimeNs.getD now ∧ v = t.nextStatus := by
  dsimp only
  have ⟨_, _, total⟩ := tick_values r n sent now stop
  have charged := charge_iff r n sent now stop emitted balance
  dsimp only at charged
  rw [runTick, charged]
  constructor
  · rintro ⟨⟨fits, rfl, rfl⟩, count, step⟩
    rw [← total] at count
    subst bytes
    obtain ⟨schedule, deadline, status⟩ := (settlement_refines r n sent now stop time v).mp step
    exact ⟨fits, schedule, rfl, rfl, rfl, deadline, status⟩
  · rintro ⟨fits, schedule, rfl, rfl, rfl, deadline, status⟩
    exact ⟨⟨fits, rfl, rfl⟩, total,
      (settlement_refines r n sent now stop time v).mpr ⟨schedule, deadline, status⟩⟩

end RateProof
