import Proof.Source.Tick
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The quanta of `RateGenerator` represent the specification's bucket of
bits exactly: `rate_denominator · 10⁹` quanta per bit, one tick adding
`rate_numerator · interval` quanta. A tick of the shipped rate source is
the specification's tick (`SourceSpec.Rate.tick`) and next emission. -/

namespace SourceProof

open Aeneas Aeneas.Std Result RustTime RustTime.event RustTime.image RustTime.scalar

def rspec (r : RateGenerator) : SourceSpec.Rate :=
  ⟨r.first_pacing_time_ns.val, r.pacing_interval_ns.val, r.packet_size_bytes.val,
    r.total_bytes.val, (r.rate_numerator_bits_per_second.val : ℚ) / r.rate_denominator.val⟩

@[simp] theorem rspec_total (r : RateGenerator) : (rspec r).total = r.total_bytes.val := rfl
@[simp] theorem rspec_interval (r : RateGenerator) :
    (rspec r).interval = r.pacing_interval_ns.val := rfl
@[simp] theorem rspec_size (r : RateGenerator) : (rspec r).size = r.packet_size_bytes.val := rfl

/-- Quanta per bit. -/
def quanta (r : RateGenerator) : ℚ := (r.rate_denominator.val : ℚ) * 1000000000

/-- The sender a generator records: bytes and packets sent, and its credit as bits. -/
def sender (g : FlowGeneratorState) (r : RateGenerator) : SourceSpec.Rate.Sender :=
  ⟨g.bytes_emitted.val, g.packets_emitted.val, (r.credit_quanta.val : ℚ) / quanta r⟩

theorem gain_eq (r : RateGenerator) (den : 0 < r.rate_denominator.val) :
    (rspec r).gain =
      ((r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val : ℕ) : ℚ) / quanta r := by
  have : (r.rate_denominator.val : ℚ) ≠ 0 := by exact_mod_cast den.ne'
  simp only [SourceSpec.Rate.gain, rspec, quanta]
  push_cast
  field_simp

/-- A packet's bits fit in the bucket plus one tick exactly when its quanta
fit in the credit plus one tick. -/
theorem fits_iff (r : RateGenerator) (den : 0 < r.rate_denominator.val) (h c : ℕ) :
    (8 * (h : ℚ) ≤ (c : ℚ) / quanta r + (rspec r).gain) ↔
      h * 8 * (r.rate_denominator.val * 1000000000) ≤
        c + r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val := by
  have hq : (0 : ℚ) < quanta r := by
    simp only [quanta]; have : (0 : ℚ) < r.rate_denominator.val := by exact_mod_cast den
    positivity
  rw [gain_eq r den, ← add_div, le_div_iff₀ hq]
  have e1 : 8 * (h : ℚ) * quanta r = ((h * 8 * (r.rate_denominator.val * 1000000000) : ℕ) : ℚ) := by
    simp only [quanta]; push_cast; ring
  have e2 : (c : ℚ) + ((r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val : ℕ) : ℚ) =
      ((c + r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val : ℕ) : ℚ) := by
    push_cast; ring
  rw [e1, e2, Nat.cast_le]

/-- The shipped status rule of a pending tick is the specification's
`ready`, once the credit plus one tick fits in `u128`. -/
theorem status_agrees (r : RateGenerator) (den : 0 < r.rate_denominator.val) (c scale tick : U128)
    (hsv : scale.val = r.rate_denominator.val * 1000000000)
    (htv : tick.val = r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val)
    (head : ℕ) (fits : c.val + tick.val ≤ U128.max) :
    status (if c.val + tick.val ≤ U128.max ∧ head * 8 * scale.val ≤ c.val + tick.val
      then .Scheduled else .Blocked) =
    if 8 * (head : ℚ) ≤ (c.val : ℚ) / quanta r + (rspec r).gain then .scheduled else .blocked := by
  have h := fits_iff r den head c.val
  rw [← hsv, ← htv] at h
  by_cases hc : head * 8 * scale.val ≤ c.val + tick.val
  · simp [hc, fits, h.mpr hc, status]
  · have : ¬ (8 * (head : ℚ) ≤ (c.val : ℚ) / quanta r + (rspec r).gain) := fun x => hc (h.mp x)
    simp [hc, this, status]

/-- The pending emission after a tick, when the specification keeps one. -/
def Pending (n : SourceSpec.Next) : Prop := n.status = .scheduled ∨ n.status = .blocked

instance (n : SourceSpec.Next) : Decidable (Pending n) := by unfold Pending; infer_instance

/-- A shipped tick agrees with the specification's tick from the generator's
sender: emission, bytes, packets, bucket, next emission and host count, the
token or fresh packet of a pending next tick, and the typed record. -/
def Refines (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (seq sourced : U64) (t : source.Tick)
    (g' : FlowGeneratorState) (seq' sourced' : U64) : Prop :=
  let R := rspec r
  let s := R.tick (sender g r)
  let after := R.after stop.val parent.key.time_ns.val s.1
  ∃ r' : RateGenerator, g'.kind = .Rate r' ∧ r' = {r with credit_quanta := r'.credit_quanta} ∧
    t.emitted = s.2 ∧ sender g' r' = s.1 ∧ next g'.next_emission = after ∧
    sourced'.val = sourced.val + (if s.2 then 1 else 0) ∧
    g'.flow = g.flow ∧ g'.rng_state = g.rng_state ∧ g'.feedback = g.feedback ∧
    t.record = record node stop parent packet g g' r r'.credit_quanta ∧
    if Pending after then
      t.next = some (g'.next_emission.payload, g'.next_emission.departure_time_ns) ∧
        t.terminal = false ∧
        if s.2 then
          g'.next_emission.payload.val = node.val + nc.val * seq.val ∧ seq'.val = seq.val + 1 ∧
            ∃ size : U64, size.val = R.head s.1.sent ∧
              t.fresh = some ⟨g'.next_emission.payload, packet.flow, size, false, .Data⟩
        else g'.next_emission.payload = packet.id ∧ seq' = seq ∧ t.fresh = none
    else t.next = none ∧ t.fresh = none ∧ t.terminal = !s.2 ∧ seq' = seq ∧
      g'.next_emission.payload = g.next_emission.payload

/-- **A tick of the shipped source that returns is a tick of the specification.** `cheap` and `space` are what the validator checks
of the configuration (`rate_shape_ok`): one tick pays at most one full packet, and the credit below a full packet has room for
one more tick. -/
theorem rate_refines (node : NodeId) (nc stop : U64) (parent : Event) (packet : PacketDescriptor)
    (g : FlowGeneratorState) (r : RateGenerator) (seq sourced : U64) (due : Due g r parent)
    (den : 0 < r.rate_denominator.val)
    (cheap : r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ≤
      r.packet_size_bytes.val * 8 * (r.rate_denominator.val * 1000000000))
    (space : r.packet_size_bytes.val * 8 * (r.rate_denominator.val * 1000000000) - 1 +
      r.rate_numerator_bits_per_second.val * r.pacing_interval_ns.val ≤ U128.max) :
    ∃ res g' seq' sourced',
      source.rate node nc stop parent packet g seq sourced = ok (res, g', seq', sourced') ∧
      match res with
      | .Ok t => Refines node nc stop parent packet g r seq sourced t g' seq' sourced'
      | .Err e => e = .GeneratorTimeOverflow packet.flow ∨ e = .PayloadSequenceOverflow node ∨
          e = .CounterOverflow node ∨
          ¬ Next packet r g ∧ e = .InconsistentSourcePacket packet.flow packet.id := by
  obtain ⟨res, g', seq', sourced', hrun, hres⟩ :=
    rate_composes node nc stop parent packet g r seq sourced due
  refine ⟨res, g', seq', sourced', hrun, ?_⟩
  rcases res with t | e
  · obtain ⟨token, scale, tick, hsv, htv, c', hroom, hem, hc', g1, g2, hcount, hsucc, hg', hrec⟩ := hres
    obtain ⟨-, hst, -, ht⟩ := due
    subst hg'
    have hfit := fits_iff r den packet.size_bytes.val r.credit_quanta.val
    rw [← hsv, ← htv] at hfit
    have hsize : packet.size_bytes.val = min r.packet_size_bytes.val
        (r.total_bytes.val - g.bytes_emitted.val) := token
    rw [← hsv, ← htv] at cheap space
    refine ⟨{r with credit_quanta := c'}, rfl, rfl, ?_⟩
    have hq : quanta {r with credit_quanta := c'} = quanta r := rfl
    have hq0 : (0 : ℚ) < quanta r := by
      simp only [quanta]; have : (0 : ℚ) < r.rate_denominator.val := by exact_mod_cast den
      positivity
    have hgain := gain_eq r den
    rw [← htv] at hgain
    obtain ⟨hp2, hb2, hf2, hr2, hfb2, hk2, hsucc⟩ := hsucc
    have hhead : (rspec r).head g.bytes_emitted.val = packet.size_bytes.val := Eq.symm token
    cases hE : t.emitted
    · rw [hE] at hem hc' hcount
      have hno : ¬ (8 * ((rspec r).head g.bytes_emitted.val : ℚ) ≤
          (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain) := by
        rw [hhead, hfit]; simpa using hem
      obtain ⟨hg1, hso⟩ := hcount
      rw [hg1] at hp2 hb2 hf2 hr2 hfb2 hk2 hsucc
      have hs : (rspec r).tick (sender g r) = (⟨g.bytes_emitted.val, g.packets_emitted.val,
          (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain⟩, false) := by
        simp only [SourceSpec.Rate.tick, sender, hno, ↓reduceIte]
      have hbucket : (c'.val : ℚ) / quanta r =
          (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain := by
        rw [hc', hgain]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
      simp only [hs, hE]
      have hnow : g.next_emission.departure_time_ns = parent.key.time_ns := ht
      by_cases hf : r.total_bytes.val ≤ g.bytes_emitted.val
      · simp only [hf, ↓reduceIte] at hsucc
        obtain ⟨hnx, hne, hseq⟩ := hsucc
        simp only [SourceSpec.Rate.after, rspec_total, hf, ↓reduceIte, Pending]
        simp only [source.Successor.mk.injEq] at hnx
        obtain ⟨hn1, hn2, hn3⟩ := hnx
        refine ⟨trivial, ?_, ?_, by simp [hso], hf2, hr2, hfb2, by rw [hrec]; simp [record], ?_⟩
        · simp only [sender, hp2, hb2, hq, hbucket]
        · simp [next, hne, status, ht]
        · simp [hn1, hn2, hn3, hseq, hne, hE]
      · simp only [hf, ↓reduceIte] at hsucc
        rw [hE] at hsucc
        by_cases hs2 : stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val
        · simp only [hs2, ↓reduceIte] at hsucc
          obtain ⟨hnx, hstat, hdep, hpay, hseq⟩ := hsucc
          simp only [SourceSpec.Rate.after, rspec_total, rspec_interval, hf, hs2, ↓reduceIte,
            Pending]
          simp only [source.Successor.mk.injEq] at hnx
          obtain ⟨hn1, hn2, hn3⟩ := hnx
          refine ⟨trivial, ?_, ?_, by simp [hso], hf2, hr2, hfb2, by rw [hrec]; simp [record], ?_⟩
          · simp only [sender, hp2, hb2, hq, hbucket]
          · simp [next, hstat, status, hdep]
          · simp [hn1, hn2, hn3, hseq, hpay, hE]
        · simp only [hs2, ↓reduceIte, Bool.false_eq_true] at hsucc
          obtain ⟨hdep, hstat, hnx, hterm, hpay, hseq, hfr⟩ := hsucc
          have hfits : c'.val + tick.val ≤ U128.max := by
            have short : packet.size_bytes.val * 8 * scale.val ≤ r.packet_size_bytes.val * 8 * scale.val :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
            have unpaid : r.credit_quanta.val + tick.val < packet.size_bytes.val * 8 * scale.val := by simpa using hem
            rw [hc']; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          have hagree := status_agrees r den c' scale tick hsv htv
            (min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val)) hfits
          have hhd : (rspec r).head g.bytes_emitted.val =
              min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) := rfl
          rw [← hbucket, hhd]
          have hst2 : status g2.next_emission.status =
              if 8 * ((min r.packet_size_bytes.val (r.total_bytes.val - g.bytes_emitted.val) : ℕ) : ℚ)
                ≤ (c'.val : ℚ) / quanta r + (rspec r).gain then .scheduled else .blocked := by
            rw [hstat]; exact hagree
          simp only [SourceSpec.Rate.after, rspec_total, rspec_interval, hf, hs2, ↓reduceIte,
            Pending, SourceSpec.Rate.ready]
          refine ⟨trivial, ?_, ?_, by simp [hso], hf2, hr2, hfb2, by rw [hrec]; simp [record], ?_⟩
          · simp only [sender, hp2, hb2, hq, hbucket]
          · simp only [next, hst2, hdep, decide_eq_true_eq, hhd]
          · rw [if_pos (by split_ifs <;> simp <;> exact le_or_gt _ _)]
            exact ⟨hnx, hterm, by simpa using ⟨hpay, hseq, hfr⟩⟩
    · rw [hE] at hem hc' hcount
      have hyes : 8 * ((rspec r).head g.bytes_emitted.val : ℚ) ≤
          (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain := by
        rw [hhead, hfit]; simpa using hem.symm
      have hle : packet.size_bytes.val * 8 * scale.val ≤ r.credit_quanta.val + tick.val := by
        simpa using hem.symm
      obtain ⟨hf1, hn1, hr1, hfb1, hk1, hpk1, hby1, hso⟩ := hcount
      have hs : (rspec r).tick (sender g r) = (⟨g.bytes_emitted.val + packet.size_bytes.val,
          g.packets_emitted.val + 1, (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain -
            8 * packet.size_bytes.val⟩, true) := by
        have hyes' : 8 * (packet.size_bytes.val : ℚ) ≤
            (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain := by rwa [hhead] at hyes
        simp only [SourceSpec.Rate.tick, sender, hhead, hyes', ↓reduceIte]
      have hbucket : (c'.val : ℚ) / quanta r =
          (r.credit_quanta.val : ℚ) / quanta r + (rspec r).gain - 8 * packet.size_bytes.val := by
        rw [hc', hgain]; simp only [↓reduceIte]
        rw [Nat.cast_sub hle]; push_cast; field_simp; simp only [quanta, hsv]; push_cast; ring
      simp only [hs]
      by_cases hf : r.total_bytes.val ≤ g.bytes_emitted.val + packet.size_bytes.val
      · simp only [hby1, hf, ↓reduceIte] at hsucc
        obtain ⟨hnx, hne, hseq⟩ := hsucc
        simp only [SourceSpec.Rate.after, rspec_total, hf, ↓reduceIte, Pending]
        simp only [source.Successor.mk.injEq] at hnx
        obtain ⟨hn1', hn2', hn3'⟩ := hnx
        refine ⟨trivial, ?_, ?_, by simp [hso], by rw [hf2, hf1], by rw [hr2, hr1],
          by rw [hfb2, hfb1], by rw [hrec]; simp [record], ?_⟩
        · simp only [sender, hp2, hb2, hq, hbucket, hpk1, hby1]
        · simp [next, hne, hn1, status, ht]
        · simp [hn1', hn2', hn3', hseq, hne, hE, hn1]
      · simp only [hby1, hf, ↓reduceIte] at hsucc
        rw [hE] at hsucc
        by_cases hs2 : stop.val < parent.key.time_ns.val + r.pacing_interval_ns.val
        · simp only [hs2, ↓reduceIte] at hsucc
          obtain ⟨hnx, hstat, hdep, hpay, hseq⟩ := hsucc
          simp only [SourceSpec.Rate.after, rspec_total, rspec_interval, hf, hs2, ↓reduceIte,
            Pending]
          simp only [source.Successor.mk.injEq] at hnx
          obtain ⟨hn1', hn2', hn3'⟩ := hnx
          refine ⟨trivial, ?_, ?_, by simp [hso], by rw [hf2, hf1], by rw [hr2, hr1],
            by rw [hfb2, hfb1], by rw [hrec]; simp [record], ?_⟩
          · simp only [sender, hp2, hb2, hq, hbucket, hpk1, hby1]
          · simp [next, hstat, status, hdep]
          · simp [hn1', hn2', hn3', hseq, hpay, hn1, hE]
        · simp only [hs2, ↓reduceIte] at hsucc
          obtain ⟨hdep, hstat, hnx, hterm, hpv, hseq, size, hsz, hfr⟩ := hsucc
          have hfits : c'.val + tick.val ≤ U128.max := by
            have full : packet.size_bytes.val = r.packet_size_bytes.val := by omega
            rw [hc', full]; simp only [↓reduceIte]; omega
          have hagree := status_agrees r den c' scale tick hsv htv
            (min r.packet_size_bytes.val (r.total_bytes.val - g1.bytes_emitted.val)) hfits
          rw [hby1] at hagree
          have hhd : (rspec r).head (g.bytes_emitted.val + packet.size_bytes.val) =
              min r.packet_size_bytes.val
                (r.total_bytes.val - (g.bytes_emitted.val + packet.size_bytes.val)) := rfl
          rw [← hbucket, hhd]
          have hst2 : status g2.next_emission.status =
              if 8 * ((min r.packet_size_bytes.val
                  (r.total_bytes.val - (g.bytes_emitted.val + packet.size_bytes.val)) : ℕ) : ℚ)
                ≤ (c'.val : ℚ) / quanta r + (rspec r).gain then .scheduled else .blocked := by
            rw [hstat]; exact hagree
          simp only [SourceSpec.Rate.after, rspec_total, rspec_interval, hf, hs2, ↓reduceIte,
            Pending, SourceSpec.Rate.ready]
          refine ⟨trivial, ?_, ?_, by simp [hso], by rw [hf2, hf1], by rw [hr2, hr1],
            by rw [hfb2, hfb1], by rw [hrec]; simp [record], ?_⟩
          · simp only [sender, hp2, hb2, hq, hbucket, hpk1, hby1]
          · simp only [next, hst2, hdep, decide_eq_true_eq, hhd]
          · rw [if_pos (by split_ifs <;> simp <;> exact le_or_gt _ _)]
            refine ⟨hnx, hterm, ?_⟩
            exact ⟨hpv, hseq, size, by rw [hsz], hfr⟩
  · exact hres

end SourceProof
